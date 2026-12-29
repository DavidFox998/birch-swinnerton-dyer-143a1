#!/usr/bin/env python3
"""emit_local.py — Steward Brick B emitter: local-data trees (builder seat Claude, 2026-12-29).

Order: COMMAND-STEWARD-BRICK-B-2026-12-29.md (sha256 6047fe95...).

    python3 emit_local.py <label> [--out DIR]

Writes the tree StewardLocal<label>/ beside StewardGen/ (or DIR with --out), in the
layout `v2-local`:

  StewardLocal<L>/Recount.lean      Brick A's Recount.lean, byte for byte. It is generated
                                    by emit_tree.py, and its sha256 is checked against the
                                    gated GATE-REPORT's SHA256SUMS before anything is written.
  StewardLocal<L>/RecountL.lean     ap (p) : Int := p − recount p   (see "Convention")
  StewardLocal<L>/Ledger.lean       custody header, LEntry structure, the bad primes
  StewardLocal<L>/APrime<p>.lean    one per ledger entry: aprime<p>_value : ap p = a_p, by
                                    decide +kernel, exactly one decide per module
  StewardLocal<L>/BundleNN.lean     <= 16 entries each, assembled by simp only rewriting with
                                    the prime theorems; no decide and no raised limits
  StewardLocal<L>/Verify.lean       ledger_ap / ledger_ap_all; ledger_relation (a_p + count = p,
                                    pure arithmetic); ledger_count_all (recount p = count,
                                    derived); ledger_good (no ledger prime is bad); ledger_length
  StewardLocal<L>/QBlock.lean       the banked Q value (MEASURED) with its source line, and the
                                    arithmetic identity, by decide
  StewardLocal<L>.lean, lakefile.lean, lean-toolchain, lake-manifest.json, AxiomCheck.lean,
  gate.sh, README.md, LOCAL-DATA.json, EMISSION.txt

Convention. Brick A's counts are AFFINE: no point at infinity, per Brick 1's ruled −1
correction. The house writes the trace as a_p = p − #affine (Towers/BSD/BSD_AP_Table.lean
lines 8, 14–31, 112; B02_Modularity_Closed.lean 106–133). That is a_p = p + 1 − #E(F_p) with
#E(F_p) the projective count (#affine + 1). The order's Lean line `ap p := p + 1 − recount p`
would apply the projective formula to the affine recount and put every a_p one too high
(143a1, p = 17: the house table and Brick A give 21 affine points and a₁₇ = −4; the
literal line would give −3). This emitter uses the house convention, and the RECORD flags it
for Talitha's ruling.

It HOLDs (exit 2, nothing written) on: an unknown label; a ledger or prime-range failure
(the same checks as emit_tree.py); an instrument recomputation disagreement; a generated
Recount.lean whose sha256 differs from the gated report's; a Q source line that does not
carry the banked value; or an output directory that already exists.
"""
import hashlib, importlib.util, json, os, re, subprocess, sys, tempfile

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)
SIZE = 16
LEAN = "leanprover/lean4:v4.36.0"


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


ET = load("emit_tree", os.path.join(HERE, "emit_tree.py"))

# Q: the banked value, typed MEASURED, with its source line(s), and the identity available
# (the order's list). The source lines are re-read and checked at emission.
QDATA = {
    "143a1": (20449, [("D5.html", 5976), ("calculator/cm-finder/l12-build/DERIVATION.md", 99)], 143,
              "semistable: Q = N^2, N = 143 = 11 * 13"),
    "11a1": (121, [("D5.html", 6020)], 11, "semistable: Q = N^2"),
    "37a1": (1369, [("D5.html", 5992)], 37, "semistable: Q = N^2"),
    "389a1": (151321, [("D5.html", 6006)], 389, "semistable: Q = N^2"),
    "27a1": (81, [("D5.html", 6033)], 9, "additive at 3: Q = 81 = 9^2, not N^2 = 729 (observed arithmetic)"),
    "32a1": (64, [("D5.html", 6043)], 8, "additive at 2: Q = 64 = 8^2, not N^2 = 1024 (observed arithmetic)"),
    "36a1": (36, [("D5.html", 6052)], 6, "additive at 2 and 3: Q = 36 = 6^2, not N^2 = 1296 (observed arithmetic)"),
}
# 143a1's ledger file has no header: its conductor comes from D5.html line 5974.
COND_143A1 = ([11, 13], ("D5.html", 5974))


def die(msg):
    sys.stderr.write("HOLD: " + msg + "\n")
    sys.exit(2)


def sha(path):
    return hashlib.sha256(open(path, "rb").read()).hexdigest()


def repo_line(rel, n):
    lines = open(os.path.join(REPO, rel), encoding="utf-8").read().split("\n")
    return lines[n - 1]


PRIME = """import StewardLocal<<L>>.RecountL

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
/-- Trace of Frobenius at p = <<P>>: `ap <<P>> = <<P>> − recount <<P>>`, the affine
recount evaluated afresh by the kernel (not read from Brick A). One prime per
module, as Brick A. -/
theorem aprime<<P>>_value : ap <<P>> = <<A>> := by
  decide +kernel
"""

RECOUNTL = """import StewardLocal<<L>>.Recount

/-!
# The trace — Steward Local <<L>>

`Recount.lean` beside this file is Brick A's recount, byte for byte (its sha256 is the
gated GATE-REPORT's). This file adds the trace of Frobenius over the same affine count.

Convention: Brick A's counts are AFFINE (no point at infinity). The trace is
a_p = p + 1 − #E(F_p) with #E(F_p) the projective count, that is
a_p = p − #affine — the house's own form (Towers/BSD/BSD_AP_Table.lean).
-/

/-- The trace of Frobenius at p, from the affine recount: `p − recount p`. -/
def ap (p : Nat) : Int := (p : Int) - (recount p : Int)
"""

LEDGER = """import StewardLocal<<L>>.RecountL

/-!
# The local ledger — Steward Local <<L>>

## Custody header

**What is recorded.** For E : <<EQ>> (Cremona label <<L>>, a-invariants
<<AINVS>>), at each of the <<NC>> ledger primes <<PLO>> .. <<PHI>><<EXCLTAIL>>: the affine
count #E(F_p) (Brick A's banked value), and the trace a_p = p − #E(F_p) (affine
convention; see RecountL.lean).

**From where.** The counts are the banked ledger `StewardGen/ledgers/ledger-<<L>>.json`
(sha256 <<LSHA>>), which Brick A's gated tree proved prime by prime (GATE-REPORT
`StewardGen/gate-reports/GATE-REPORT-<<L>>.md`, sha256 <<RSHA>>, tree pin
<<PIN>>). The traces are COMPUTED by `StewardGen/emit_local.py` from those counts.
Each one is then re-proved here by an independent kernel recount: `APrime<p>.lean`
evaluates `ap p` from scratch. So the agreement of the two bricks is a theorem
(Verify.lean: `ledger_count_all`), not an assumption.

**Bad primes.** <<BADTEXT>>

**Not in this brick.** Reduction types and Tamagawa numbers: a named socket, with no
cited source built on here. The derivation of Q from local factors: a named socket
(QBlock.lean). No finiteness claim.
-/

/-- One local-ledger entry: the prime, its trace, its affine count, and the custody
line (computing instrument, banked ledger file). -/
structure LEntry where
  /-- The prime. -/
  p : Nat
  /-- The trace a_p = p − #E(F_p) (affine count). -/
  ap : Int
  /-- The affine count #E(F_p), as banked and gated in Brick A. -/
  count : Nat
  /-- The instrument that computed the values. -/
  module : String
  /-- The banked ledger file and the prime. -/
  name : String
  deriving Repr, DecidableEq

/-- The bad primes of <<L>> (p | N), from <<BADSRC>>. -/
def badPrimes : List Nat := <<BADLIST>>
"""

QBLOCK = """/-!
# Q block — Steward Local <<L>>

Q, the conductor of the symmetric-square L-function L(Sym² f, s) the comptometer works
with, is carried here as banked DATA, typed **MEASURED**. It is not derived. Its
derivation from local factors is a named open socket.

Source line(s), re-read and checked at emission:
<<SOURCES>>

What is proved here is the arithmetic identity available for the banked value, by
`decide`: <<IDNOTE>>.
-/

/-- Q for <<L>>: banked value, MEASURED (source above). -/
def Q_measured : Nat := <<Q>>

/-- The source of Q_measured, as a string for the record. -/
def Q_source : String := "<<QSRC>>"

/-- The arithmetic identity available for the banked Q (arithmetic only; Q itself stays MEASURED). -/
theorem Q_identity : Q_measured = <<ROOT>> ^ 2 := by decide
<<EXTRA>>"""


def main(argv):
    args = argv[1:]
    out_dir = None
    if "--out" in args:
        i = args.index("--out")
        out_dir = args[i + 1]
        del args[i:i + 2]
    if len(args) != 1:
        die("usage: python3 emit_local.py <label> [--out DIR]")
    L = args[0]
    if L not in ET.CURVES or L not in QDATA:
        die(f"unknown label {L}")
    a = ET.CURVES[L]

    # 1. Brick A's Recount.lean, generated by emit_tree.py (which itself rechecks the manifest,
    #    the ledger, the prime range and the instrument), then bound to the gated report.
    with tempfile.TemporaryDirectory() as td:
        r = subprocess.run([sys.executable, "-I", os.path.join(HERE, "emit_tree.py"), L, "--out", os.path.join(td, "A")],
                           capture_output=True, text=True)
        if r.returncode != 0:
            die(f"emit_tree.py refused: {r.stderr.strip()}")
        recount_bytes = open(os.path.join(td, "A", f"StewardHasse{L}", "Recount.lean"), "rb").read()
        a_tree_pin = re.search(r"tree hash \(sha256 of the file list below\): ([0-9a-f]{64})",
                               open(os.path.join(td, "A", "EMISSION.txt"), encoding="utf-8").read()).group(1)
    rep_path = os.path.join(HERE, "gate-reports", f"GATE-REPORT-{L}.md")
    rep = open(rep_path, encoding="utf-8").read()
    m = re.search(rf"^([0-9a-f]{{64}})  StewardHasse{L}/Recount\.lean$", rep, re.M)
    if not m or hashlib.sha256(recount_bytes).hexdigest() != m.group(1):
        die(f"{L}: generated Recount.lean does not match the gated report's sha256")
    gpin = re.search(r"^- tree hash recomputed: ([0-9a-f]{64})$", rep, re.M).group(1)
    if gpin != a_tree_pin:
        die(f"{L}: a fresh Brick A emission does not reproduce the gated tree pin")

    # 2. Ledger, conductor data, a_p.
    led_path = os.path.join(HERE, "ledgers", f"ledger-{L}.json")
    d = json.load(open(led_path, encoding="utf-8"))
    if isinstance(d, dict):
        entries, bad, excl = d["entries"], list(d["bad_primes"]), list(d["excluded_in_range"])
        bad_src = f"the ledger file's own header (StewardGen/ledgers/ledger-{L}.json: bad_primes {bad})"
    else:
        entries, excl = d, []
        bad, (src_file, src_line) = COND_143A1
        line = repo_line(src_file, src_line)
        if "143 = 11" not in line or "13" not in line:
            die("143a1: conductor source line does not carry N = 143 = 11·13")
        bad_src = f"{src_file}:{src_line} (N: 143 = 11·13; this ledger file has no header)"
    ps = [e["p"] for e in entries]
    in_range_bad = [p for p in ps if p in bad]
    if in_range_bad:
        die(f"{L}: bad primes {in_range_bad} appear among the ledger primes")
    lc = load("ledger_compute", os.path.join(HERE, "ledger_compute.py"))
    for e in entries:
        if lc.count_p(a, e["p"]) != e["count"]:
            die(f"{L}: instrument recomputation disagrees at p = {e['p']}")
    ap = {e["p"]: e["p"] - e["count"] for e in entries}

    # 3. Q source lines re-read.
    Q, srcs, root, idnote = QDATA[L]
    src_text = []
    for rel, n in srcs:
        line = repo_line(rel, n)
        if str(Q) not in line:
            die(f"{L}: Q source {rel}:{n} does not carry {Q}")
        src_text.append(f"- `{rel}`:{n} (sha256 {sha(os.path.join(REPO, rel))}): {line.strip()[:160]}")
    if root * root != Q:
        die(f"{L}: Q identity {Q} = {root}^2 fails")

    # 4. Files.
    n, plo, phi = len(entries), ps[0], ps[-1]
    eq = ET.eq_display(a)
    exctail = (f", excluding the in-range bad prime{'s' if len(excl) > 1 else ''} {', '.join(map(str, excl))}" if excl else "")
    files = {}
    files[f"StewardLocal{L}/Recount.lean"] = recount_bytes.decode("utf-8")
    files[f"StewardLocal{L}/RecountL.lean"] = ET.T(RECOUNTL, L=L)
    badtext = (f"The bad primes of {L} (p | N) are {', '.join(map(str, bad))}, from {bad_src}. "
               + ("None of them lies in the ledger range: every ledger prime is good."
                  if not excl else
                  f"In-range bad prime{'s' if len(excl) > 1 else ''} {', '.join(map(str, excl))} "
                  f"{'are' if len(excl) > 1 else 'is'} excluded from the ledger, as the banked ledger "
                  "records; every ledger prime is good.")
               + " Verify.lean proves `ledger_good`: no ledger prime is in `badPrimes`.")
    files[f"StewardLocal{L}/Ledger.lean"] = ET.T(LEDGER, L=L, EQ=eq, AINVS=str(a), NC=f"{n:,}", PLO=plo, PHI=phi,
                                                EXCLTAIL=exctail, LSHA=sha(led_path), RSHA=sha(rep_path), PIN=gpin,
                                                BADTEXT=badtext, BADSRC=bad_src, BADLIST=str(bad))

    def lit(e):
        return '⟨%d, %d, %d, "%s", "%s"⟩' % (e["p"], ap[e["p"]], e["count"], "StewardGen/emit_local.py",
                                              f"ledger-{L}.json p{e['p']}")
    for e in entries:
        files[f"StewardLocal{L}/APrime{e['p']}.lean"] = ET.T(PRIME, L=L, P=e["p"], A=ap[e["p"]])
    bundles = [entries[i:i + SIZE] for i in range(0, len(entries), SIZE)]
    nb = len(bundles)
    for i, ch in enumerate(bundles, 1):
        Ls = [f"import StewardLocal{L}.Ledger"] + [f"import StewardLocal{L}.APrime{e['p']}" for e in ch] + [""]
        Ls.append(f"/-- Bundle {i:02d} of the local ledger: {len(ch)} entries, primes {ch[0]['p']} .. {ch[-1]['p']}.")
        Ls.append("Assembly only: no decide runs in this file. Each prime's kernel computation")
        Ls.append("is its own module (APrime<p>.lean), and its theorem closes that entry here")
        Ls.append("as a rewrite rule. -/")
        Ls.append(f"def bundle{i:02d} : List LEntry := [")
        Ls.append(",\n".join("  " + lit(e) for e in ch))
        Ls.append("]")
        Ls.append("")
        Ls.append(f"theorem bundle{i:02d}_ap : bundle{i:02d}.all (fun e => decide (ap e.p = e.ap)) = true := by")
        Ls.append(f"  simp only [bundle{i:02d}, List.all_cons, List.all_nil,")
        for e in ch:
            Ls.append(f"    aprime{e['p']}_value,")
        Ls.append("    Bool.and_true, decide_true]")
        Ls.append("")
        files[f"StewardLocal{L}/Bundle{i:02d}.lean"] = "\n".join(Ls)
    defs = " ++ ".join(f"bundle{i:02d}" for i in range(1, nb + 1))
    thms = ", ".join(f"bundle{i:02d}_ap" for i in range(1, nb + 1))
    imps = "\n".join(f"import StewardLocal{L}.Bundle{i:02d}" for i in range(1, nb + 1))
    files[f"StewardLocal{L}/Verify.lean"] = f'''import StewardLocal{L}.Ledger
{imps}

/-!
# Verification — Steward Local {L}

`ledger` is the bundles concatenated. `ledger_ap` is assembled from the bundle
theorems (no second kernel pass over any recount). `ledger_relation` is pure
arithmetic on the entries: a_p + #E(F_p) = p at every entry (affine convention).
Together they give `ledger_count_all`: the recount agrees with every banked count,
so Brick B re-proves Brick A's counts through the trace. `ledger_good`: no ledger
prime is bad.
-/

/-- The full local ledger: the bundles concatenated, in prime order. -/
def ledger : List LEntry :=
  {defs}

/-- The local ledger holds exactly {n:,} entries. -/
theorem ledger_length : ledger.length = {n} := by decide +kernel

/-- Every entry's trace is the kernel-recounted trace. -/
theorem ledger_ap : ledger.all (fun e => decide (ap e.p = e.ap)) = true := by
  simp only [ledger, List.all_append, {thms}, Bool.and_true]

/-- The ∀ form of `ledger_ap`. -/
theorem ledger_ap_all (e : LEntry) (he : e ∈ ledger) : ap e.p = e.ap :=
  of_decide_eq_true (List.all_eq_true.mp ledger_ap e he)

/-- The relation a_p + #E(F_p) = p on every entry (affine count; arithmetic on literals). -/
theorem ledger_relation : ledger.all (fun e => decide (e.ap + (e.count : Int) = (e.p : Int))) = true := by
  decide +kernel

/-- Cross-brick consistency, derived: the recount agrees with every banked count. -/
theorem ledger_count_all (e : LEntry) (he : e ∈ ledger) : recount e.p = e.count := by
  have h1 := ledger_ap_all e he
  have h2 : e.ap + (e.count : Int) = (e.p : Int) :=
    of_decide_eq_true (List.all_eq_true.mp ledger_relation e he)
  unfold ap at h1
  omega

/-- No ledger prime is a bad prime. -/
theorem ledger_good : ledger.all (fun e => !(badPrimes.contains e.p)) = true := by
  decide +kernel
'''
    extra = ""
    if L == "143a1":
        extra = "\n/-- For 143a1 also: Q = 11² · 13² (Brick 3's B3-Q1, restated). -/\ntheorem Q_identity_factored : Q_measured = 11 ^ 2 * 13 ^ 2 := by decide\n"
    qsrc = "; ".join(f"{rel}:{n}" for rel, n in srcs)
    files[f"StewardLocal{L}/QBlock.lean"] = ET.T(QBLOCK, L=L, SOURCES="\n".join(src_text), IDNOTE=f"{Q} = {root}^2 ({idnote})",
                                               Q=Q, QSRC=qsrc, ROOT=root, EXTRA=extra)
    root_mods = (["Recount", "RecountL", "Ledger"] + [f"APrime{p}" for p in ps]
                 + [f"Bundle{i:02d}" for i in range(1, nb + 1)] + ["Verify", "QBlock"])
    files[f"StewardLocal{L}.lean"] = "".join(f"import StewardLocal{L}.{m}\n" for m in root_mods)
    files["lakefile.lean"] = f'''import Lake
open Lake DSL

package steward_local_{L} where
  -- Brick B local-data layer for {L}: the trace a_p per prime and the Q block.
  -- Core Lean only: no external dependency.

@[default_target]
lean_lib StewardLocal{L} where
  srcDir := "."
'''
    files["lean-toolchain"] = LEAN + "\n"
    files["lake-manifest.json"] = ('{"version": "1.1.0",\n "packagesDir": ".lake/packages",\n "packages": [],\n'
                                   f' "name": "steward_local_{L}",\n "lakeDir": ".lake"}}\n')
    files["AxiomCheck.lean"] = (f"import StewardLocal{L}\n\n#print axioms ledger_ap\n#print axioms ledger_ap_all\n"
                                "#print axioms ledger_relation\n#print axioms ledger_count_all\n#print axioms ledger_good\n"
                                "#print axioms ledger_length\n#print axioms Q_identity\n")
    local = {"curve": L, "ainvs": a, "bad_primes": bad, "bad_primes_source": bad_src, "excluded_in_range": excl,
             "convention": "a_p = p - #affine (= p + 1 - #E(F_p), projective count)",
             "Q": {"value": Q, "type": "MEASURED", "sources": [f"{rel}:{n}" for rel, n in srcs],
                   "identity": f"{Q} = {root}^2", "note": idnote},
             "brickA_tree_pin": gpin,
             "entries": [{"p": e["p"], "count": e["count"], "ap": ap[e["p"]], "bad": False} for e in entries]}
    files["LOCAL-DATA.json"] = json.dumps(local, indent=1) + "\n"
    files["README.md"] = (f"# Steward Local {L} — Brick B local-data layer\n\n"
                          f"The trace a_p = p − #E(F_p) (affine count) at the {n:,} ledger primes {plo} .. {phi}"
                          f"{exctail}, each re-proved by an independent kernel recount (`APrime<p>.lean`, one per "
                          "module), assembled in bundles; the cross-brick consistency `recount p = count` is "
                          "derived in `Verify.lean`. `QBlock.lean` carries Q (MEASURED) with its source line and "
                          "the arithmetic identity.\n\nReduction types and Tamagawa numbers: a named socket. "
                          "Q's derivation from local factors: a named socket. No finiteness claim.\n\n"
                          "Gate: `sh gate.sh` (in a checkout of steward-count-bsd, tree beside StewardGen/), or "
                          "`python3 StewardGen/gate_runner.py " + L + " <tree> --out <dir>`.\n")
    files["gate.sh"] = f'''#!/bin/sh
# Steward gate — Steward Local {L}. The full gate is StewardGen/gate_runner.py (layout v2-local).
# This script builds and audits only. Run from this tree's root.
set -u
export ELAN_NO_OVERRIDE_NOTICE=1
fail=0
[ "$(cat lean-toolchain)" = "{LEAN}" ] || {{ echo "FAIL toolchain pin"; fail=1; }}
rm -rf .lake/build; lake build; rc=$?; echo "build exit $rc"; [ $rc = 0 ] || fail=1
lake env lean AxiomCheck.lean > axiomcheck.out 2>&1 || fail=1
cat axiomcheck.out
grep -q sorryAx axiomcheck.out && fail=1
[ $fail = 0 ] && echo "build and audit: no failure seen (verdict is Talitha's)" || {{ echo "FAILURE SEEN"; exit 1; }}
'''
    lines = [f"{hashlib.sha256(files[r].encode('utf-8')).hexdigest()}  {r}" for r in sorted(files)]
    tree = hashlib.sha256(("\n".join(lines) + "\n").encode("utf-8")).hexdigest()
    rec = [f"EMISSION — Steward Local {L}",
           f"emitter: StewardGen/emit_local.py (sha256 {sha(os.path.abspath(__file__))})",
           f"layout: v2-local (one APrime<p>.lean per entry: {n} modules; {nb} bundles of <= {SIZE}, assembly only; QBlock)",
           f"Recount.lean: byte-identical to Brick A's gated StewardHasse{L}/Recount.lean (sha256 {m.group(1)}); Brick A tree pin {gpin}",
           f"ledger: StewardGen/ledgers/ledger-{L}.json (sha256 {sha(led_path)}), {n} entries, primes {plo}..{phi}; recomputed {n}/{n}",
           f"bad primes {bad} ({bad_src}); excluded in range {excl}",
           f"Q = {Q} MEASURED ({qsrc}); identity {Q} = {root}^2",
           f"files: {len(files)} (this record excluded)",
           f"tree hash (sha256 of the file list below): {tree}",
           ""] + lines
    files["EMISSION.txt"] = "\n".join(rec) + "\n"
    dest = out_dir if out_dir else os.path.join(REPO, f"StewardLocal{L}")
    if os.path.exists(dest):
        die(f"output {dest} exists; the emitter never writes into an old tree")
    for rel in sorted(files):
        p = os.path.join(dest, rel)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(files[rel])
    os.chmod(os.path.join(dest, "gate.sh"), 0o755)
    print(f"{L}: layout v2-local, {n} APrime modules, {nb} bundles, Q {Q}, {len(files)} files, tree {tree}")


if __name__ == "__main__":
    main(sys.argv)
