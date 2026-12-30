#!/usr/bin/env python3
"""gate_runner.py — Steward fleet gate-runner (builder seat Claude, 2026-12-28).

Order: COMMAND-STEWARD-GATE-RUNNER-2026-12-28.md (sha256 db9b9cbb...).

    python3 gate_runner.py <label> <tree-dir> [--jobs N] [--modules M1,M2,...] --out <report-dir>

The runner produces EVIDENCE for Talitha's gate. It never issues a verdict:
every report ends with the line `GATE: PENDING TALITHA`, whatever it found.

Steps, in order, each recorded in the report:
  1. Identity. The tree hash is recomputed exactly as emit_tree.py computes it
     and compared against the tree's EMISSION.txt. On any difference the runner
     HOLDs: it writes the report with the differing files named and exits 2.
     Extra evidence beyond the order: the tree is re-emitted from the pinned
     ledger with emit_tree.py into a scratch folder, and the two are compared.
     A difference is a finding, not a HOLD. It catches a planted change whose
     planter also rewrote EMISSION.txt.
  2. Build. `lake build` with jobs capped by memory: default N = floor(available
     GB / 8), clamped to 1..8. Lake 5.0 (Lean 4.36) has no -j flag, so the cap is
     applied through LEAN_NUM_THREADS=N; it was measured to bound concurrent
     Lean processes. A nonzero exit is a FINDING line with the first error kept
     verbatim, not a crash. The peak RSS of the largest Lean process is recorded
     in the run log.
  3. Census, two independent ways: (a) sorry/admit and native_decide tokens in
     code, with comments stripped; (b) theorems whose axioms include sorryAx.
     A disagreement between (a) and (b) is itself a finding.
  4. Axiom audit of every theorem declared in the tree's modules. Each is
     classified: axiom-free / trio-only / outside-trio / sorryAx / not printed.
  5. Ledger verification. Every banked entry is recomputed with
     StewardGen/ledger_compute.py and compared with the entry lists, the
     per-prime theorem statements, the CrossCheck list and the ledger_length
     literal. Any mismatch is named by prime. Layout v1 trees (EMISSION.txt
     without a layout line) are read through their Chunk files. Layout v2
     trees (EMISSION.txt "layout: v2") are read through their Bundle lists and
     Prime<p> theorems, with three structural checks: each Prime file holds
     exactly one theorem and one decide, for its own prime; no Bundle holds a
     decide; each bundle uses exactly the prime theorems of the primes it lists,
     and imports exactly those modules.
  6. Pack: GATE-REPORT-<label>.md (deterministic, no timings),
     RUN-LOG-<label>.txt (timings and raw output, not deterministic), and a
     zip in Drive-returns shape whose name carries the UTC timestamp.

Layout v2-local (Brick B trees, StewardLocal<label>, EMISSION.txt "layout: v2-local"):
re-emission runs emit_local.py; the ledger stage checks three sides per entry: the banked
count, the Brick B tree's stated a_p (requiring a_p + count = p, the affine convention),
and the gated Brick A value (read from a re-emitted Brick A module whose sha256 must equal
the gated GATE-REPORT's), plus the Q block against its banked source line.

--modules builds and audits only the named modules (with their dependencies).
The report then says SCOPE: PARTIAL on its first lines. This is for triage,
and for validation on a machine too small for a full tree. Identity, census and
ledger always cover the whole tree.
Values stay COMPUTED in every report. The runner types nothing PROVED.
"""
import datetime, glob, hashlib, importlib.util, json, os, re, resource, shutil
import subprocess, sys, tempfile, time, zipfile

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
TRIO = {"propext", "Classical.choice", "Quot.sound"}
SPLIT = 6_000_000
VERDICT = "GATE: PENDING TALITHA"


def sha_bytes(b):
    return hashlib.sha256(b).hexdigest()


def sha_file(p):
    return sha_bytes(open(p, "rb").read())


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


# ---------------------------------------------------------------- Lean source handling

def strip_comments(src):
    """Blank out Lean comments (nested /- -/, docstrings, --) and string literals,
    keeping every newline so line numbers survive."""
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        c2 = src[i:i + 2]
        if depth:
            if c2 == "/-":
                depth += 1; out.append("  "); i += 2
            elif c2 == "-/":
                depth -= 1; out.append("  "); i += 2
            else:
                out.append("\n" if src[i] == "\n" else " "); i += 1
        elif c2 == "/-":
            depth = 1; out.append("  "); i += 2
        elif c2 == "--":
            j = src.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i)); i = j
        elif src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            seg = src[i:j + 1]
            out.append('"' + "".join("\n" if ch == "\n" else " " for ch in seg[1:-1]) + '"')
            i = j + 1
        else:
            out.append(src[i]); i += 1
    return "".join(out)


THM = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*(theorem|lemma)\s+([^\s:(\[{]+)", re.M)


def theorems_in(path):
    code = strip_comments(open(path, encoding="utf-8").read())
    stack, names = [], []
    for line in code.split("\n"):
        m = re.match(r"^\s*namespace\s+(\S+)", line)
        if m:
            stack.append(m.group(1)); continue
        m = re.match(r"^\s*end\s+(\S+)", line)
        if m and stack and stack[-1] == m.group(1):
            stack.pop(); continue
        m = THM.match(line)
        if m:
            nm = m.group(2)
            names.append(nm if nm.startswith("_root_.") else ".".join(stack + [nm]))
    return [n.replace("_root_.", "") for n in names]


def lib(tree, label):
    """The tree's library directory name: StewardLocal<label> (v2-local) or StewardHasse<label>."""
    return f"StewardLocal{label}" if os.path.isdir(os.path.join(tree, f"StewardLocal{label}")) else f"StewardHasse{label}"


def module_file(tree, mod):
    return os.path.join(tree, *mod.split(".")) + ".lean"


# ---------------------------------------------------------------- steps

def tree_listing(tree):
    files = []
    for root, dirs, fs in os.walk(tree):
        dirs[:] = sorted(d for d in dirs if not (root == tree and d == ".lake"))
        for f in fs:
            rel = os.path.relpath(os.path.join(root, f), tree).replace(os.sep, "/")
            files.append(rel)
    return sorted(files)


def identity(label, tree):
    files = tree_listing(tree)
    sums = {rel: sha_file(os.path.join(tree, rel)) for rel in files}
    em = os.path.join(tree, "EMISSION.txt")
    res = {"sums": sums, "hold": False, "lines": []}
    if not os.path.isfile(em):
        res["hold"] = True; res["lines"].append("EMISSION.txt missing")
        return res
    text = open(em, encoding="utf-8").read()
    res["layout"] = ("v2-local" if re.search(r"^layout: v2-local\b", text, re.M)
                     else "v2" if re.search(r"^layout: v2\b", text, re.M) else "v1")
    ml = re.search(r"^layout: v2-local\+(C|CD) ", text, re.M)
    res["layers"] = ml.group(1) if ml else ""
    m = re.search(r"tree hash \(sha256 of the file list below\): ([0-9a-f]{64})", text)
    recorded = {}
    for line in text.split("\n"):
        mm = re.match(r"^([0-9a-f]{64})  (\S.*)$", line)
        if mm:
            recorded[mm.group(2)] = mm.group(1)
    lines = [f"{sums[r]}  {r}" for r in files if r != "EMISSION.txt"]
    tree_hash = sha_bytes(("\n".join(lines) + "\n").encode("utf-8"))
    res["tree_hash"], res["recorded_hash"] = tree_hash, (m.group(1) if m else None)
    listed_ok = sha_bytes(("\n".join(f"{h}  {r}" for r, h in sorted(recorded.items())) + "\n").encode()) == res["recorded_hash"]
    res["lines"].append(f"tree hash recomputed: {tree_hash}")
    res["lines"].append(f"tree hash in EMISSION.txt: {res['recorded_hash']}")
    res["lines"].append(f"EMISSION.txt file list hashes to its own tree hash: {'yes' if listed_ok else 'NO'}")
    actual = {r: sums[r] for r in files if r != "EMISSION.txt"}
    changed = sorted(r for r in actual if r in recorded and actual[r] != recorded[r])
    extra = sorted(r for r in actual if r not in recorded)
    missing = sorted(r for r in recorded if r not in actual)
    for tag, lst in (("changed", changed), ("not in EMISSION.txt", extra), ("missing from tree", missing)):
        for r in lst:
            res["lines"].append(f"DIFFERS ({tag}): {r}")
    if tree_hash != res["recorded_hash"] or changed or extra or missing or not listed_ok:
        res["hold"] = True
    if res["layout"] == "v2":
        res["lines"].append("layout: v2 (EMISSION.txt declares it): prime modules + bundles")
    elif res["layout"] == "v2-local":
        res["lines"].append("layout: v2-local" + (f"+{res['layers']}" if res["layers"] else "")
                            + " (EMISSION.txt declares it): Brick B local-data tree (APrime modules + bundles + QBlock"
                            + ("; Brick C RankBlock" if res["layers"] else "") + ("; Brick D Capstone" if res["layers"] == "CD" else "") + ")")
    res["lines"].append("identity: " + ("HOLD — the tree is not the tree its EMISSION.txt records" if res["hold"]
                                        else f"match, {len(actual)} files"))
    # extra evidence: re-emission from the pinned ledger
    with tempfile.TemporaryDirectory() as td:
        out = os.path.join(td, "re")
        emitter = "emit_local.py" if res["layout"] == "v2-local" else "emit_tree.py"
        r = subprocess.run([sys.executable, "-I", os.path.join(HERE, emitter), label, "--out", out]
                           + ([] if res["layout"] == "v2-local" else ["--layout", res["layout"]])
                           + (["--layers", res["layers"]] if res.get("layers") else []),
                           capture_output=True, text=True)
        if r.returncode != 0:
            res["reemit"] = ["re-emission: emitter refused — " + (r.stderr.strip().splitlines() or ["?"])[-1]]
            res["reemit_differs"] = True
        else:
            ref = {rel: sha_file(os.path.join(out, rel)) for rel in tree_listing(out) if rel != "EMISSION.txt"}
            dif = sorted(set(k for k in set(ref) | set(actual) if ref.get(k) != actual.get(k)))
            res["reemit_differs"] = bool(dif)
            res["reemit"] = ([f"re-emission from the pinned ledger ({emitter} sha256 {sha_file(os.path.join(HERE, emitter))}): "
                              + ("identical, every file" if not dif else f"DIFFERS in {len(dif)} file(s)")]
                             + [f"FINDING re-emission differs: {d}" for d in dif])
    return res


def default_jobs():
    kb = 0
    for line in open("/proc/meminfo"):
        if line.startswith("MemAvailable:"):
            kb = int(line.split()[1])
    return max(1, min(8, int(kb / (1024 * 1024) // 8))), kb


def build(tree, jobs, modules):
    env = dict(os.environ, LEAN_NUM_THREADS=str(jobs), ELAN_NO_OVERRIDE_NOTICE="1")
    cmd = ["lake", "build"] + (modules or [])
    helper = ("import resource, subprocess, sys, time\n"
              "t=time.time(); r=subprocess.run(sys.argv[1:], capture_output=True, text=True)\n"
              "sys.stdout.write(r.stdout + r.stderr)\n"
              "sys.stdout.write('\\n@@RUNNER exit=%d wall=%.0f peak_kb=%d\\n' % (r.returncode, time.time()-t,"
              " resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss))\n")
    r = subprocess.run([sys.executable, "-I", "-c", helper] + cmd, cwd=tree, env=env, capture_output=True, text=True)
    out = r.stdout
    m = re.search(r"@@RUNNER exit=(-?\d+) wall=(\d+) peak_kb=(\d+)", out)
    rc, wall, peak = (int(m.group(1)), int(m.group(2)), int(m.group(3))) if m else (r.returncode, -1, -1)
    errs = [l.strip() for l in out.splitlines() if re.search(r"\berror\b", l) and not l.startswith("@@RUNNER")]

    def key(l):   # file, then numeric line and column: the first error by position, not by text
        m2 = re.search(r"([\w./-]+\.lean):(\d+):(\d+)", l)
        return (0, m2.group(1), int(m2.group(2)), int(m2.group(3)), l) if m2 else (1, "", 0, 0, l)
    errs = sorted(set(errs), key=key)
    located = []
    for l in errs:
        m2 = re.search(r"([\w./-]+\.lean):(\d+):\d+", l)
        if m2 and os.path.isfile(os.path.join(tree, m2.group(1))):
            src = open(os.path.join(tree, m2.group(1)), encoding="utf-8").read().split("\n")[:int(m2.group(2))]
            names = [THM.match(x).group(2) for x in src if THM.match(x)]
            located.append(f"{m2.group(1)}:{m2.group(2)} in theorem {names[-1] if names else '(none above)'}")
    failed = sorted(set(l.strip()[2:] for l in out.splitlines() if re.match(r"^- \S+$", l.strip())))
    killed = "137" in " ".join(errs) or "exited with code 137" in out
    return {"cmd": " ".join(cmd), "rc": rc, "wall": wall, "peak_mb": peak // 1024 if peak > 0 else -1,
            "errors": errs, "located": located, "failed": failed, "killed": killed, "raw": out}


def census_tokens(tree, label):
    files = sorted(glob.glob(os.path.join(tree, lib(tree, label), "*.lean")))
    files += [p for p in (os.path.join(tree, f"{lib(tree, label)}.lean"), os.path.join(tree, "AxiomCheck.lean"))
              if os.path.isfile(p)]
    hits = {"sorry/admit": [], "native_decide": [], "axiom declaration": []}
    for f in files:
        code = strip_comments(open(f, encoding="utf-8").read())
        rel = os.path.relpath(f, tree)
        for ln, line in enumerate(code.split("\n"), 1):
            for _ in re.findall(r"\b(?:sorry|admit)\b", line):
                hits["sorry/admit"].append(f"{rel}:{ln}")
            for _ in re.findall(r"\bnative_decide\b", line):
                hits["native_decide"].append(f"{rel}:{ln}")
            if re.match(r"^\s*(?:private\s+)?axiom\s", line):
                hits["axiom declaration"].append(f"{rel}:{ln}")
    return hits, len(files)


def lib_modules(tree, label):
    mods = [f"{lib(tree, label)}." + os.path.basename(p)[:-5]
            for p in glob.glob(os.path.join(tree, lib(tree, label), "*.lean"))]
    return sorted(mods)


def axiom_audit(tree, label, modules, outdir):
    mods = modules or lib_modules(tree, label)
    thms = []
    for m in mods:
        thms += theorems_in(module_file(tree, m))
    imports = modules or [lib(tree, label)]
    audit = os.path.join(outdir, f"axiom-audit-{label}.lean")
    with open(audit, "w", encoding="utf-8") as fh:
        fh.write("".join(f"import {m}\n" for m in imports) + "\n"
                 + "".join(f"#print axioms {t}\n" for t in thms))
    env = dict(os.environ, ELAN_NO_OVERRIDE_NOTICE="1")
    r = subprocess.run(["lake", "env", "lean", audit], cwd=tree, env=env, capture_output=True, text=True)
    out = re.sub(r"\n\s+", " ", r.stdout + r.stderr)
    got = {}
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out):
        got[m.group(1)] = [a.strip() for a in m.group(2).split(",") if a.strip()]
    for m in re.finditer(r"'([^']+)' does not depend on any axioms", out):
        got[m.group(1)] = []
    cls = {"axiom-free": [], "trio-only": [], "outside-trio": [], "sorryAx": [], "not printed": []}
    detail = {}
    for t in thms:
        if t not in got:
            cls["not printed"].append(t); continue
        ax = got[t]
        if "sorryAx" in ax:
            cls["sorryAx"].append(t); detail[t] = ax
        elif not ax:
            cls["axiom-free"].append(t)
        elif set(ax) <= TRIO:
            cls["trio-only"].append(t)
        else:
            cls["outside-trio"].append(t); detail[t] = ax
    first_err = next((l for l in (r.stdout + r.stderr).splitlines() if "error" in l), "")
    return {"thms": thms, "cls": cls, "detail": detail, "rc": r.returncode, "first_err": first_err,
            "audit_sha": sha_file(audit), "imports": imports, "raw": r.stdout + r.stderr}


def ledger_verify(tree, label, layout="v1", layers=""):
    em = load("emit_tree", os.path.join(HERE, "emit_tree.py"))
    lc = load("ledger_compute", os.path.join(HERE, "ledger_compute.py"))
    led_path = os.path.join(HERE, "ledgers", f"ledger-{label}.json")
    d = json.load(open(led_path, encoding="utf-8"))
    banked = d["entries"] if isinstance(d, dict) else d
    ainvs = d["ainvs"] if isinstance(d, dict) else em.CURVES[label]
    lines, findings = [], []
    lines.append(f"ledger file StewardGen/ledgers/ledger-{label}.json sha256 {sha_file(led_path)}; "
                 f"instrument StewardGen/ledger_compute.py sha256 {sha_file(os.path.join(HERE, 'ledger_compute.py'))}")
    lines.append(f"a-invariants used: {ainvs}" + ("" if isinstance(d, dict) else " (from emit_tree.py's order table; this ledger file has no header)"))
    recomputed = {e["p"]: lc.count_p(ainvs, e["p"]) for e in banked}
    bank = {e["p"]: e["count"] for e in banked}
    listv, thmv = {}, {}
    pat_e = re.compile(r"⟨(\d+), (\d+), \"")
    pat_t = re.compile(r"^theorem chunk\d+_p(\d+) : decide \(recount (\d+) = (\d+)\) = true", re.M)
    if layout == "v2":
        return ledger_verify_v2(tree, label, banked, recomputed, bank, lines, findings, pat_e)
    if layout == "v2-local":
        return ledger_verify_local(tree, label, banked, recomputed, bank, lines, findings, layers)
    for f in sorted(glob.glob(os.path.join(tree, f"StewardHasse{label}", "Chunk*.lean"))):
        src = open(f, encoding="utf-8").read()
        body = src.split(":= [", 1)[1].split("\n]", 1)[0] if ":= [" in src else ""
        for p, c in pat_e.findall(body):
            if int(p) in listv:
                findings.append(f"prime {p}: listed twice in the chunks")
            listv[int(p)] = int(c)
        for pn, p2, c in pat_t.findall(src):
            if pn != p2:
                findings.append(f"theorem chunk…_p{pn} states recount {p2}: name and prime disagree")
            thmv[int(p2)] = int(c)
    xc = {}
    ccf = os.path.join(tree, f"StewardHasse{label}", "CrossCheck.lean")
    if os.path.isfile(ccf):
        src = open(ccf, encoding="utf-8").read()
        body = src.split(":= [", 1)[1].split("\n]", 1)[0] if ":= [" in src else ""
        xc = {int(p): int(c) for p, c in pat_e.findall(body)}
    ok = 0
    for p in sorted(set(bank) | set(listv) | set(thmv)):
        vals = {"banked": bank.get(p), "recomputed": recomputed.get(p), "chunk list": listv.get(p),
                "chunk theorem": thmv.get(p)}
        if len(set(vals.values())) == 1 and None not in vals.values():
            ok += 1
        else:
            findings.append(f"prime {p}: " + ", ".join(f"{k} {v}" for k, v in vals.items()))
    for p, c in sorted(xc.items()):
        if bank.get(p) != c:
            findings.append(f"prime {p}: CrossCheck list {c}, banked {bank.get(p)}")
    vf = os.path.join(tree, f"StewardHasse{label}", "Verify.lean")
    m = re.search(r"theorem ledger_length : ledger\.length = (\d+)", open(vf, encoding="utf-8").read()) if os.path.isfile(vf) else None
    if not m or int(m.group(1)) != len(banked):
        findings.append(f"ledger_length literal {m.group(1) if m else 'absent'} vs banked {len(banked)}")
    lines.append(f"entries equal on all four sides (banked, recomputed, chunk list, chunk theorem): {ok}/{len(banked)}")
    lines.append(f"CrossCheck list entries checked against the bank: {len(xc)}")
    lines.append("Ledger.lean carries the Entry structure and the custody header; the entries live in the chunk lists.")
    return lines, findings, ok, len(banked)


def ledger_verify_v2(tree, label, banked, recomputed, bank, lines, findings, pat_e):
    d = os.path.join(tree, f"StewardHasse{label}")
    pat_p = re.compile(r"^theorem prime(\d+)_recount : decide \(recount (\d+) = (\d+)\) = true", re.M)
    listv, thmv, owner = {}, {}, {}
    nprime = nbundle = 0
    for f in sorted(glob.glob(os.path.join(d, "Prime*.lean"))):
        nprime += 1
        rel = os.path.relpath(f, tree)
        raw = open(f, encoding="utf-8").read()
        code = strip_comments(raw)
        fp = re.search(r"Prime(\d+)\.lean$", f).group(1)
        ms = pat_p.findall(code)
        nd = len(re.findall(r"\bdecide\s*\+kernel\b|\bdecide\b(?!\s*\()", code))
        if len(ms) != 1 or len(theorems_in(f)) != 1:
            findings.append(f"{rel}: holds {len(theorems_in(f))} theorem(s); v2 allows exactly one prime theorem")
        if nd != 1:
            findings.append(f"{rel}: holds {nd} decide call(s); v2 allows exactly one per prime module")
        for p2, c in re.findall(r"recount (\d+) = (\d+)", code):
            if bank.get(int(p2)) != int(c):
                findings.append(f"{rel}: states recount {p2} = {c}; banked {bank.get(int(p2))}")
        for pn, p2, c in ms:
            if int(p2) in thmv:
                findings.append(f"prime {p2}: stated by more than one prime theorem")
            if not (pn == p2 == fp):
                findings.append(f"{rel}: file prime {fp}, theorem name prime {pn}, statement prime {p2} disagree")
            thmv[int(p2)] = int(c)
    for f in sorted(glob.glob(os.path.join(d, "Bundle*.lean"))):
        nbundle += 1
        rel = os.path.relpath(f, tree)
        raw = open(f, encoding="utf-8").read()
        code = strip_comments(raw)
        if re.search(r"\bdecide\s*\+kernel\b|\bnative_decide\b|:=\s*by\s+decide\b", code):
            findings.append(f"{rel}: runs a decide; v2 bundles assemble only")
        for p2, c in re.findall(r"recount (\d+) = (\d+)", code):
            findings.append(f"{rel}: states recount {p2} = {c} directly; v2 bundles take values only from prime theorems")
        body = raw.split(":= [", 1)[1].split("\n]", 1)[0] if ":= [" in raw else ""
        listed = []
        for p, c in pat_e.findall(body):
            if int(p) in listv:
                findings.append(f"prime {p}: listed in two bundles")
            listv[int(p)] = int(c)
            owner[int(p)] = rel
            listed.append(int(p))
        used = [int(x) for x in re.findall(r"\bprime(\d+)_recount\b", code)]
        imported = [int(x) for x in re.findall(rf"^import StewardHasse{label}\.Prime(\d+)\s*$", code, re.M)]
        if sorted(used) != sorted(listed):
            findings.append(f"{rel}: closes cases with primes {sorted(set(used) ^ set(listed))} that it does not list (or the reverse)")
        if sorted(imported) != sorted(listed):
            findings.append(f"{rel}: imports prime modules {sorted(set(imported) ^ set(listed))} that it does not list (or the reverse)")
    ok = 0
    for p in sorted(set(bank) | set(listv) | set(thmv)):
        vals = {"banked": bank.get(p), "recomputed": recomputed.get(p), "bundle list": listv.get(p),
                "prime theorem": thmv.get(p)}
        if len(set(vals.values())) == 1 and None not in vals.values():
            ok += 1
        else:
            findings.append(f"prime {p}: " + ", ".join(f"{k} {v}" for k, v in vals.items()))
    xc = {}
    ccf = os.path.join(d, "CrossCheck.lean")
    if os.path.isfile(ccf):
        src = open(ccf, encoding="utf-8").read()
        body = src.split(":= [", 1)[1].split("\n]", 1)[0] if ":= [" in src else ""
        xc = {int(p): int(c) for p, c in pat_e.findall(body)}
    for p, c in sorted(xc.items()):
        if bank.get(p) != c:
            findings.append(f"prime {p}: CrossCheck list {c}, banked {bank.get(p)}")
    vf = os.path.join(d, "Verify.lean")
    m = re.search(r"theorem ledger_length : ledger\.length = (\d+)", open(vf, encoding="utf-8").read()) if os.path.isfile(vf) else None
    if not m or int(m.group(1)) != len(banked):
        findings.append(f"ledger_length literal {m.group(1) if m else 'absent'} vs banked {len(banked)}")
    lines.append(f"layout v2: {nprime} prime modules, {nbundle} bundles")
    lines.append(f"entries equal on all four sides (banked, recomputed, bundle list, prime theorem): {ok}/{len(banked)}")
    lines.append(f"CrossCheck list entries checked against the bank: {len(xc)}")
    lines.append("structure: one theorem and one decide per prime module, no decide in any bundle, each bundle's cases"
                 " and imports exactly its listed primes (findings below if not)")
    lines.append("Ledger.lean carries the Entry structure and the custody header; the entries live in the bundle lists.")
    return lines, findings, ok, len(banked)


def ledger_verify_local(tree, label, banked, recomputed, bank, lines, findings, layers=""):
    """v2-local: three sides per entry (banked count; Brick B stated a_p with a_p + count = p;
    gated Brick A value), the structure of APrime modules and bundles, and the Q block."""
    d = os.path.join(tree, f"StewardLocal{label}")
    el = load("emit_local", os.path.join(HERE, "emit_local.py"))
    # gated Brick A values: re-emit Brick A, bind each module to the gate report, read its value
    rep_path = os.path.join(HERE, "gate-reports", f"GATE-REPORT-{label}.md")
    gated_sums = {}
    if os.path.isfile(rep_path):
        for mm in re.finditer(r"^([0-9a-f]{64})  (StewardHasse\S+)$", open(rep_path, encoding="utf-8").read(), re.M):
            gated_sums[mm.group(2)] = mm.group(1)
    else:
        findings.append(f"gate report for {label} missing: no gated Brick A values")
    gated = {}
    with tempfile.TemporaryDirectory() as td:
        r = subprocess.run([sys.executable, "-I", os.path.join(HERE, "emit_tree.py"), label, "--out", os.path.join(td, "A")],
                           capture_output=True, text=True)
        if r.returncode != 0:
            findings.append("Brick A re-emission refused: " + (r.stderr.strip().splitlines() or ["?"])[-1])
        else:
            unbound = 0
            for f in glob.glob(os.path.join(td, "A", f"StewardHasse{label}", "Prime*.lean")):
                rel = os.path.relpath(f, os.path.join(td, "A")).replace(os.sep, "/")
                raw = open(f, "rb").read()
                if gated_sums.get(rel) != sha_bytes(raw):
                    unbound += 1
                    continue
                mm = re.search(r"theorem prime(\d+)_recount : decide \(recount (\d+) = (\d+)\) = true", raw.decode("utf-8"))
                gated[int(mm.group(2))] = int(mm.group(3))
            if unbound:
                findings.append(f"{unbound} re-emitted Brick A module(s) do not match the gated report's sha256")
            ra = os.path.join(td, "A", f"StewardHasse{label}", "Recount.lean")
            rb = os.path.join(d, "Recount.lean")
            if not os.path.isfile(rb) or sha_file(rb) != gated_sums.get(f"StewardHasse{label}/Recount.lean") or sha_file(ra) != sha_file(rb):
                findings.append("StewardLocal Recount.lean is not byte-identical to Brick A's gated Recount.lean")
    pat_a = re.compile(r"^theorem aprime(\d+)_value : ap (\d+) = (-?\d+) := by", re.M)
    pat_l = re.compile(r"⟨(\d+), (-?\d+), (\d+), \"")
    stated, listed, listed_count = {}, {}, {}
    nprime = nbundle = 0
    for f in sorted(glob.glob(os.path.join(d, "APrime*.lean"))):
        nprime += 1
        rel = os.path.relpath(f, tree)
        code = strip_comments(open(f, encoding="utf-8").read())
        fp = re.search(r"APrime(\d+)\.lean$", f).group(1)
        ms = pat_a.findall(code)
        nd = len(re.findall(r"\bdecide\s*\+kernel\b|\bnative_decide\b|:=\s*by\s+decide\b", code))
        if len(ms) != 1 or len(theorems_in(f)) != 1:
            findings.append(f"{rel}: holds {len(theorems_in(f))} theorem(s); v2-local allows exactly one a_p theorem")
        if nd != 1:
            findings.append(f"{rel}: holds {nd} decide call(s); v2-local allows exactly one per APrime module")
        for p2, a2 in re.findall(r"\bap (\d+) = (-?\d+)", code):
            if bank.get(int(p2)) is not None and int(a2) != int(p2) - bank[int(p2)]:
                findings.append(f"{rel}: states ap {p2} = {a2}; banked count {bank[int(p2)]} gives a_p = {int(p2) - bank[int(p2)]}")
        for pn, p2, a2 in ms:
            if not (pn == p2 == fp):
                findings.append(f"{rel}: file prime {fp}, theorem name prime {pn}, statement prime {p2} disagree")
            if int(p2) in stated:
                findings.append(f"prime {p2}: stated by more than one APrime theorem")
            stated[int(p2)] = int(a2)
    for f in sorted(glob.glob(os.path.join(d, "Bundle*.lean"))):
        nbundle += 1
        rel = os.path.relpath(f, tree)
        raw = open(f, encoding="utf-8").read()
        code = strip_comments(raw)
        if re.search(r"\bdecide\s*\+kernel\b|\bnative_decide\b|:=\s*by\s+decide\b|\bset_option\b", code):
            findings.append(f"{rel}: runs a decide or raises a limit; v2-local bundles assemble only")
        body = raw.split(":= [", 1)[1].split("\n]", 1)[0] if ":= [" in raw else ""
        lp = []
        for p, a2, c in pat_l.findall(body):
            if int(p) in listed:
                findings.append(f"prime {p}: listed in two bundles")
            listed[int(p)], listed_count[int(p)] = int(a2), int(c)
            lp.append(int(p))
        used = [int(x) for x in re.findall(r"\baprime(\d+)_value\b", code)]
        imported = [int(x) for x in re.findall(rf"^import StewardLocal{label}\.APrime(\d+)\s*$", code, re.M)]
        if sorted(used) != sorted(lp):
            findings.append(f"{rel}: uses a_p theorems {sorted(set(used) ^ set(lp))} that it does not list (or the reverse)")
        if sorted(imported) != sorted(lp):
            findings.append(f"{rel}: imports APrime modules {sorted(set(imported) ^ set(lp))} that it does not list (or the reverse)")
    ok = 0
    for p in sorted(set(bank) | set(stated) | set(listed)):
        c, a2 = bank.get(p), stated.get(p)
        vals = {"banked count": c, "recomputed count": recomputed.get(p), "gated Brick A count": gated.get(p),
                "bundle count": listed_count.get(p)}
        good = (None not in vals.values() and len(set(vals.values())) == 1
                and a2 is not None and listed.get(p) == a2 and a2 + c == p)
        if good:
            ok += 1
        else:
            why = ", ".join(f"{k} {v}" for k, v in vals.items())
            why += f"; Brick B a_p {a2}, bundle a_p {listed.get(p)}"
            if a2 is not None and c is not None and a2 + c != p:
                why += f"; a_p + count = {a2 + c}, not p = {p}"
            findings.append(f"prime {p}: {why}")
    vf = os.path.join(d, "Verify.lean")
    m = re.search(r"theorem ledger_length : ledger\.length = (\d+)", open(vf, encoding="utf-8").read()) if os.path.isfile(vf) else None
    if not m or int(m.group(1)) != len(banked):
        findings.append(f"ledger_length literal {m.group(1) if m else 'absent'} vs banked {len(banked)}")
    # Q block (Brick B Q amendment): Q computed as a product over cited local records
    qf = os.path.join(d, "QBlock.lean")
    qline = "Q block: MISSING"
    if not os.path.isfile(qf):
        findings.append("QBlock.lean missing")
    else:
        try:
            qi = el.q_inputs(label)
        except SystemExit:
            qi = None
            findings.append("QBlock: the Q inputs no longer parse or agree in the repo sources (emit_local.q_inputs held)")
        raw = open(qf, encoding="utf-8").read()
        qc = strip_comments(raw)
        mdef = re.search(r"def qComputed : Nat :=\s*([^\n]*)", qc)
        body = mdef.group(1).strip() if mdef else ""
        if not mdef:
            findings.append("QBlock: no `def qComputed : Nat`")
        elif re.fullmatch(r"\(?\s*\d+\s*\)?", body) or "localData" not in body:
            findings.append(f"QBlock: qComputed is not a computation over localData (body: `{body[:60]}`)")
        recs = re.findall(r"⟨(\d+), RedKind\.(\w+), (\d+), (\d+), (\d+),\s*\"([^\"]*)\"⟩", raw.split("def localData", 1)[1].split("\n]", 1)[0]
                          if "def localData" in raw else "")
        if not recs:
            findings.append("QBlock: no localData records parsed")
        for p_, k, f_, c_, e_, cite in recs:
            if not cite.strip():
                findings.append(f"QBlock: localData record p = {p_} carries no citation")
            elif "D5.html:" not in cite or not ("Steinberg rule" in cite or "CITED local input" in cite):
                findings.append(f"QBlock: localData record p = {p_} citation lacks its D5 record line or its exponent source")
        if qi is not None:
            want = [(r["p"], r["kind"], r["f"], r["c"], r["e"]) for r in qi["records"]]
            got = [(int(p_), k, int(f_), int(c_), int(e_)) for p_, k, f_, c_, e_, _ in recs]
            for w in want:
                if w not in got:
                    hit = [g for g in got if g[0] == w[0]]
                    findings.append(f"QBlock: record p = {w[0]} is {hit[0] if hit else 'absent'}; the cited sources give "
                                    f"(kind {w[1]}, f {w[2]}, c {w[3]}, e {w[4]})")
            for g in got:
                if g[0] not in [w[0] for w in want]:
                    findings.append(f"QBlock: record p = {g[0]} is not a bad prime in the cited sources")
            for name, val in (("q_computed_eq", qi["Q"]), ("n_computed_eq", qi["N"])):
                mt = re.search(rf"theorem {name} : (?:qComputed|nComputed) = (\d+) := by", qc)
                if not mt:
                    findings.append(f"QBlock: theorem {name} absent")
                elif int(mt.group(1)) != val:
                    findings.append(f"QBlock: {name} states {mt.group(1)}; the banked value is {val} "
                                    f"(D5.html:{qi['Q_line'] if name == 'q_computed_eq' else qi['N_line']})")
            for name in ("mult_rule", "cited"):
                if not re.search(rf"theorem {name} :", qc):
                    findings.append(f"QBlock: theorem {name} absent")
            if qi["semistable"]:
                mt = re.search(r"theorem q_computed_eq_N_sq : qComputed = (\d+) \^ 2 := by", qc)
                if not mt or int(mt.group(1)) != qi["N"]:
                    findings.append(f"QBlock: q_computed_eq_N_sq absent or not N = {qi['N']}")
            qline = (f"Q block: qComputed = product over {len(recs)} localData record(s); banked Q {qi['Q']} "
                     f"(D5.html:{qi['Q_line']}), N {qi['N']} (D5.html:{qi['N_line']}); records re-derived from the cited "
                     f"sources and compared; {'semistable (Q = N^2 checked)' if qi['semistable'] else 'additive exponents CITED'}")
    extra_lines = rank_capstone_stage(d, label, el, layers, findings) if layers else []
    lines.append(f"layout v2-local: {nprime} APrime modules, {nbundle} bundles")
    lines.append(f"gated Brick A values read from re-emitted modules bound to the gate report: {len(gated)}")
    lines.append(f"entries agreeing on every side (banked = recomputed = gated Brick A = bundle count; Brick B a_p = bundle a_p; a_p + count = p): {ok}/{len(banked)}")
    lines.append(qline)
    lines.extend(extra_lines)
    lines.append("structure: one theorem and one decide per APrime module, no decide or set_option in any bundle, each bundle's uses and imports exactly its listed primes (findings below if not)")
    return lines, findings, ok, len(banked)


# ---------------------------------------------------------------- pack

CAP_TYPES = {"counts #E(F_p) (affine)": "proved", "a_p": "proved", "Q": "computed", "rank": "cited",
             "token map": "cited", "B-L5 assembly": "cited"}
CAP_THEOREMS = {"capstone_assembly", "capstone_sourced", "capstone_rank_not_proved"}
RANK_THEOREMS = {"rank_typing_cited", "rank_sourced", "rank_support_sourced"}


def rank_capstone_stage(d, label, el, layers, findings):
    """Brick C (RankBlock) and Brick D (Capstone): re-read every cited source and compare value and typing."""
    out = []
    rf = os.path.join(d, "RankBlock.lean")
    try:
        ri = el.rank_inputs(label)
    except SystemExit:
        ri = None
        findings.append("RankBlock: the rank source no longer reads or agrees (emit_local.rank_inputs held)")
    if not os.path.isfile(rf):
        findings.append("RankBlock.lean missing (layout declares Brick C)")
        return out
    raw = open(rf, encoding="utf-8").read()
    code = strip_comments(raw)
    m = re.search(r'def rankRecord : RankRec := ⟨(\d+), ValType\.(\w+),\s*"([^"]*)",\s*"([^"]*)"⟩', raw)
    if not m:
        findings.append("RankBlock: rankRecord not in the record shape ⟨value, ValType.t, source, words⟩")
        return out
    val, typ, src, words = int(m.group(1)), m.group(2), m.group(3), m.group(4)
    if typ != "cited":
        findings.append(f"RankBlock: the rank is typed {typ.upper()}; every rank is typed CITED (AMENDMENT-2)")
    if re.search(r"ValType\.proved", code.split("def rankSupport", 1)[0].split("def rankRecord", 1)[-1]):
        findings.append("RankBlock: rankRecord carries ValType.proved")
    for name, stmt in re.findall(r"theorem (\w+)\s*:(.*?):=", code, re.S):
        if re.search(r"rankRecord\.value|\.value\s*=", stmt):
            findings.append(f"RankBlock: theorem {name} states a rank value (G28: a constant is not a proof)")
        if name not in RANK_THEOREMS:
            findings.append(f"RankBlock: unexpected theorem {name}")
    if ri is not None:
        if val != ri["value"]:
            findings.append(f"RankBlock: rank {val}; the cited source gives {ri['value']} ({ri['source']})")
        if src != el.lean_str(ri["source"]):
            findings.append(f"RankBlock: source `{src[:80]}` is not the citation re-read from the repo (`{ri['source'][:80]}`)")
        sup = re.findall(r'\(ValType\.(\w+), "([^"]*)"\)', raw.split("def rankSupport", 1)[1].split("def rankNotProof", 1)[0]
                         if "def rankSupport" in raw else "")
        want = [(t, el.lean_str(x)) for t, x in ri["support"]]
        if sup != want:
            findings.append(f"RankBlock: rankSupport ({len(sup)} line(s)) differs from the pin-tree support re-read ({len(want)})")
        out.append(f"Rank block: rank {val} typed {typ.upper()}, source re-read and compared ({ri['source']}); "
                   f"support lines {len(sup)}/{len(want)} agree with the pin tree; no theorem states a rank value")
    if layers != "CD":
        return out
    cf = os.path.join(d, "Capstone.lean")
    if not os.path.isfile(cf):
        findings.append("Capstone.lean missing (layout declares Brick D)")
        return out
    raw = open(cf, encoding="utf-8").read()
    code = strip_comments(raw)
    if not re.search(r'^def fence : String := "No finiteness claim on BSD, anywhere\."$', raw, re.M):
        findings.append("Capstone: the fence is not verbatim")
    socks = re.findall(r'^  "([^"]*)"', raw.split("def sockets", 1)[1].split("\n]", 1)[0], re.M) if "def sockets" in raw else []
    if el.SOCKET_SYM2 not in socks:
        findings.append("Capstone: the additive Sym² socket is not verbatim")
    if not any(s_.startswith("The analytic side") for s_ in socks):
        findings.append("Capstone: the analytic-side socket is absent")
    if label == "143a1" and not (any("K12" in s_ and "GZ + KOLYVAGIN" in s_ for s_ in socks)
                                 and any(el.BL5_INPUTS in s_ for s_ in socks)):
        findings.append("Capstone (143a1): the GZ+K socket or the five B-L5 inputs are not carried")
    recs = re.findall(r'⟨"([^"]*)", ValType\.(\w+), "([^"]*)",\s*"([^"]*)"⟩', raw.split("def stewardRecord", 1)[1].split("\n]", 1)[0]
                      if "def stewardRecord" in raw else "")
    items = [r_[0] for r_ in recs]
    want_items = [k for k in CAP_TYPES if k != "B-L5 assembly" or label == "143a1"]
    if sorted(items) != sorted(want_items):
        findings.append(f"Capstone: record items {items} are not {want_items}")
    for it, ty, v, src in recs:
        if CAP_TYPES.get(it) and ty != CAP_TYPES[it]:
            findings.append(f"Capstone: {it} typed {ty.upper()}; its measured type is {CAP_TYPES[it].upper()}")
        if not src.strip():
            findings.append(f"Capstone: {it} carries no source")
        if it == "rank" and ri is not None and (v != str(ri["value"]) or src != el.lean_str(ri["source"])):
            findings.append(f"Capstone: rank line ({v}; {src[:60]}) disagrees with its citation ({ri['value']}; {ri['source'][:60]})")
        if it == "Q":
            qi = el.q_inputs(label)
            if v != f"Q = {qi['Q']}":
                findings.append(f"Capstone: Q line `{v}` is not the banked Q {qi['Q']}")
        if it == "token map" and el.TOKENMAP_HASH not in v:
            findings.append("Capstone: token-map line does not carry the map hash")
        if it == "counts #E(F_p) (affine)":
            rp = os.path.join(HERE, "gate-reports", f"GATE-REPORT-{label}.md")
            if sha_file(rp) not in src:
                findings.append("Capstone: counts line does not cite the Brick A gate report by its sha256")
    thms = re.findall(r"theorem (\w+)\s*:(.*?):=\s*(.*?)(?=\n\n|\ntheorem|\Z)", code, re.S)
    for name, stmt, proof in thms:
        if name not in CAP_THEOREMS:
            findings.append(f"Capstone: theorem {name} is not one of the assembly identities")
    asm = [t for t in thms if t[0] == "capstone_assembly"]
    if not asm:
        findings.append("Capstone: capstone_assembly absent")
    else:
        stmt, proof = asm[0][1], asm[0][2]
        qi = el.q_inputs(label)
        if f"qComputed = {qi['Q']}" not in stmt:
            findings.append("Capstone: capstone_assembly does not state the banked Q")
        if "decide" in proof or "by" in proof.split("\n")[0]:
            findings.append("Capstone: capstone_assembly runs a tactic; it must assemble landed theorems only")
        for need in ("ledger_count_all", "ledger_ap_all", "q_computed_eq", "rank_typing_cited"):
            if need not in proof:
                findings.append(f"Capstone: capstone_assembly does not use {need}")
    out.append(f"Capstone: {len(recs)} record lines at measured types checked against the sources; {len(socks)} sockets; "
               "fence verbatim; theorems are the assembly identities only")
    return out


def write_zip(path, members):
    with zipfile.ZipFile(path, "w", zipfile.ZIP_DEFLATED) as z:
        for arc, data in sorted(members.items()):
            zi = zipfile.ZipInfo(arc, date_time=(1980, 1, 1, 0, 0, 0))
            zi.compress_type = zipfile.ZIP_DEFLATED
            zi.external_attr = 0o644 << 16
            z.writestr(zi, data)


def main(argv):
    a = argv[1:]
    def opt(name, default=None):
        if name in a:
            i = a.index(name)
            v = a[i + 1] if i + 1 < len(a) else None
            del a[i:i + 2]
            return v
        return default
    jobs_arg, mods_arg, out = opt("--jobs"), opt("--modules"), opt("--out")
    if len(a) != 2 or not out:
        sys.stderr.write("usage: python3 gate_runner.py <label> <tree-dir> [--jobs N] [--modules M1,M2] --out <report-dir>\n")
        return 2
    label, tree = a[0], os.path.abspath(a[1])
    out = os.path.abspath(out)
    os.makedirs(out, exist_ok=True)
    modules = [m.strip() for m in mods_arg.split(",")] if mods_arg else None
    R, LOG, findings = [], [], []
    scope = "PARTIAL — modules " + ", ".join(modules) if modules else "FULL TREE"
    R += [f"# GATE REPORT — Steward Hasse {label}", "",
          f"SCOPE: {scope}", "",
          f"Runner: StewardGen/gate_runner.py sha256 {sha_file(os.path.abspath(__file__))}",
          "Values are COMPUTED. This report types nothing PROVED; the verdict is Talitha's.", ""]

    # 1
    idn = identity(label, tree)
    R += ["## 1. Identity", ""] + [f"- {l}" for l in idn["lines"] + idn.get("reemit", [])] + [""]
    if idn.get("reemit_differs"):
        findings.append("re-emission from the pinned ledger differs from the tree (files named in §1)")
    sums_text = "".join(f"{h}  {r}\n" for r, h in sorted(idn["sums"].items()))
    if idn["hold"]:
        findings.append("HOLD at identity")
        R += ["HOLD: steps 2–5 not run. The runner stops at an identity mismatch (order, step 1).", ""]
        return finish(label, tree, out, R, LOG, findings, sums_text, idn["sums"], code=2)

    # 2
    jobs, kb = default_jobs()
    if jobs_arg:
        jobs = max(1, int(jobs_arg))
    b = build(tree, jobs, modules)
    R += ["## 2. Build", "",
          f"- command: `{b['cmd']}` with LEAN_NUM_THREADS={jobs} (jobs capped by memory: "
          + ("given with --jobs" if jobs_arg else "default floor(available GB / 8), clamped to 1..8") + ")",
          f"- exit: {b['rc']}"]
    if b["rc"] != 0:
        findings.append(f"build exit {b['rc']}")
        R.append(f"- FINDING build failed. First error (verbatim): `{b['errors'][0] if b['errors'] else '(no error line captured)'}`")
        if b["located"]:
            R.append(f"- error locations ({len(b['located'])}): " + "; ".join(b["located"]))
        if b["failed"]:
            R.append("- targets that logged failures: " + ", ".join(b["failed"]))
        if b["killed"]:
            R.append("- a Lean process was killed (exit 137: out of memory). Rerun with more memory per job or fewer jobs.")
    R += ["- wall time and peak memory: RUN-LOG (not deterministic, so not in this report)", ""]
    LOG += [f"build: {b['cmd']} LEAN_NUM_THREADS={jobs}; MemAvailable {kb} kB; exit {b['rc']}; wall {b['wall']} s; "
            f"peak RSS of the largest process in the build (lake or a Lean worker) {b["peak_mb"]} MB", "----- build output -----", b["raw"]]

    # 3a + 4
    hits, nfiles = census_tokens(tree, label)
    au = axiom_audit(tree, label, modules, out)
    c = au["cls"]
    sorry_b = len(c["sorryAx"])
    R += ["## 3. Census, two ways", "",
          f"- (a) tokens in code, comments and strings stripped, {nfiles} files: sorry/admit {len(hits['sorry/admit'])}, "
          f"native_decide {len(hits['native_decide'])}, axiom declarations {len(hits['axiom declaration'])}"]
    for k, v in hits.items():
        for loc in v:
            R.append(f"  - FINDING {k} at {loc}")
            findings.append(f"{k} at {loc}")
    R.append(f"- (b) theorems depending on sorryAx (from the audit): {sorry_b}")
    if (len(hits["sorry/admit"]) > 0) != (sorry_b > 0):
        R.append(f"- FINDING the two ways disagree: (a) {len(hits['sorry/admit'])} token(s), (b) {sorry_b} theorem(s). "
                 "A sorry is present that one way did not see.")
        findings.append("census ways disagree")
    R += ["", "## 4. Axiom audit, every theorem", "",
          f"- audit file: imports {', '.join(au['imports'])}; {len(au['thms'])} `#print axioms` lines; sha256 {au['audit_sha']}; lean exit {au['rc']}"]
    for k in ("axiom-free", "trio-only", "outside-trio", "sorryAx", "not printed"):
        R.append(f"- {k}: {len(c[k])}")
    for t in c["outside-trio"]:
        R.append(f"  - FINDING outside the trio: `{t}` depends on {au['detail'][t]}")
        findings.append(f"outside-trio {t}")
    for t in c["sorryAx"]:
        R.append(f"  - FINDING sorryAx: `{t}` depends on {au['detail'][t]}")
        findings.append(f"sorryAx {t}")
    if c["not printed"]:
        findings.append(f"{len(c['not printed'])} theorem(s) not printed by the audit")
        shown = c["not printed"][:20]
        R.append(f"  - FINDING not printed (first {len(shown)}): " + ", ".join(f"`{t}`" for t in shown))
        if au["first_err"]:
            R.append(f"  - first audit error (verbatim): `{au['first_err'].strip()}`")
    if idn.get("layout") == "v2-local":
        qnames = [t for t in au["thms"] if t in ("q_computed_eq", "n_computed_eq", "mult_rule", "cited", "q_computed_eq_N_sq")]
        if not qnames:
            R.append("- Q theorems: not in this run's audit scope (QBlock not among the built modules)")
        else:
            okq = [t for t in qnames if t in c["axiom-free"] or t in c["trio-only"]]
            R.append(f"- Q theorems in the audit: {len(okq)}/{len(qnames)} printed and trio-only or less ({', '.join(qnames)})")
            for t in qnames:
                if t not in okq:
                    findings.append(f"Q theorem {t} not printed or outside the trio")
    if idn.get("layers"):
        names = sorted(RANK_THEOREMS | (CAP_THEOREMS if idn["layers"] == "CD" else set()))
        got = [t for t in au["thms"] if t in names]
        okr = [t for t in got if t in c["axiom-free"] or t in c["trio-only"]]
        R.append(f"- Rank/Capstone theorems in the audit: {len(okr)}/{len(got)} printed and trio-only or less"
                 + (f" ({', '.join(got)})" if got else " (not in this run's audit scope)"))
        for t in got:
            if t not in okr:
                findings.append(f"Rank/Capstone theorem {t} not printed or outside the trio")
    R.append("")
    LOG += ["----- axiom audit output -----", au["raw"]]

    # 5
    lines, lf, ok, tot = ledger_verify(tree, label, idn.get("layout", "v1"), idn.get("layers", ""))
    R += ["## 5. Ledger verification", ""] + [f"- {l}" for l in lines]
    for f in lf:
        R.append(f"  - FINDING {f}")
        findings.append(f)
    R.append("")
    return finish(label, tree, out, R, LOG, findings, sums_text, idn["sums"], code=1 if findings else 0)


def finish(label, tree, out, R, LOG, findings, sums_text, sums, code):
    R += ["## 6. Pack", "",
          f"- SHA256SUMS of the tree (every file outside .lake): {len(sums)} files, list sha256 {sha_bytes(sums_text.encode())}",
          f"- findings: {len(findings)}"] + [f"  - {f}" for f in findings] + ["", "```", sums_text.rstrip(), "```", "",
          "Values are COMPUTED. No finiteness claim is made or implied.", "", VERDICT, ""]
    report = "\n".join(R)
    rp = os.path.join(out, f"GATE-REPORT-{label}.md")
    open(rp, "w", encoding="utf-8").write(report)
    open(os.path.join(out, f"RUN-LOG-{label}.txt"), "w", encoding="utf-8").write("\n".join(LOG) + "\n")
    stamp = datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    members = {f"tree-{label}/{rel}": open(os.path.join(tree, rel), "rb").read() for rel in sorted(sums)}
    members[f"GATE-REPORT-{label}.md"] = report.encode("utf-8")
    members[f"RUN-LOG-{label}.txt"] = ("\n".join(LOG) + "\n").encode("utf-8")
    members["SHA256SUMS"] = "".join(f"{sha_bytes(v)}  {k}\n" for k, v in sorted(members.items())).encode()
    zp = os.path.join(out, f"gate-{label}-{stamp}.zip")
    write_zip(zp, members)
    size = os.path.getsize(zp)
    if size > SPLIT:
        data = open(zp, "rb").read()
        parts = [data[i:i + SPLIT] for i in range(0, len(data), SPLIT)]
        for i, part in enumerate(parts, 1):
            open(f"{zp}.part{i:02d}", "wb").write(part)
        open(os.path.join(out, f"JOIN-gate-{label}-{stamp}.txt"), "w").write(
            f"cat {' '.join(os.path.basename(zp) + f'.part{i:02d}' for i in range(1, len(parts) + 1))} > {os.path.basename(zp)}\n"
            f"sha256 {sha_bytes(data)}  {os.path.basename(zp)}\n")
        os.remove(zp)
    print(f"{label}: report {rp} (sha256 {sha_file(rp)}); findings {len(findings)}; zip {os.path.basename(zp)} {size} B")
    print(VERDICT)
    return code


if __name__ == "__main__":
    sys.exit(main(sys.argv))
