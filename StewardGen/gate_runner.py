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
    res["layout"] = "v2" if re.search(r"^layout: v2\b", text, re.M) else "v1"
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
    res["lines"].append("identity: " + ("HOLD — the tree is not the tree its EMISSION.txt records" if res["hold"]
                                        else f"match, {len(actual)} files"))
    # extra evidence: re-emission from the pinned ledger
    with tempfile.TemporaryDirectory() as td:
        out = os.path.join(td, "re")
        r = subprocess.run([sys.executable, "-I", os.path.join(HERE, "emit_tree.py"), label, "--out", out,
                            "--layout", res["layout"]],
                           capture_output=True, text=True)
        if r.returncode != 0:
            res["reemit"] = ["re-emission: emitter refused — " + (r.stderr.strip().splitlines() or ["?"])[-1]]
            res["reemit_differs"] = True
        else:
            ref = {rel: sha_file(os.path.join(out, rel)) for rel in tree_listing(out) if rel != "EMISSION.txt"}
            dif = sorted(set(k for k in set(ref) | set(actual) if ref.get(k) != actual.get(k)))
            res["reemit_differs"] = bool(dif)
            res["reemit"] = ([f"re-emission from the pinned ledger (emit_tree.py sha256 {sha_file(os.path.join(HERE, 'emit_tree.py'))}): "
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
    files = sorted(glob.glob(os.path.join(tree, f"StewardHasse{label}", "*.lean")))
    files += [p for p in (os.path.join(tree, f"StewardHasse{label}.lean"), os.path.join(tree, "AxiomCheck.lean"))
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
    mods = [f"StewardHasse{label}." + os.path.basename(p)[:-5]
            for p in glob.glob(os.path.join(tree, f"StewardHasse{label}", "*.lean"))]
    return sorted(mods)


def axiom_audit(tree, label, modules, outdir):
    mods = modules or lib_modules(tree, label)
    thms = []
    for m in mods:
        thms += theorems_in(module_file(tree, m))
    imports = modules or [f"StewardHasse{label}"]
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


def ledger_verify(tree, label, layout="v1"):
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


# ---------------------------------------------------------------- pack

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
    R.append("")
    LOG += ["----- axiom audit output -----", au["raw"]]

    # 5
    lines, lf, ok, tot = ledger_verify(tree, label, idn.get("layout", "v1"))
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
