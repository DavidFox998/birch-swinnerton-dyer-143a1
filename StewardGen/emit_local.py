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

# Q (Brick B Q amendment, COMMAND-STEWARD-BRICK-B-Q-2026-12-29.md, sha256 b596dd31...):
# Q is the conductor of the symmetric-square motive L(Sym^2 f, s) (DERIVATION.md section D3),
# computed in Lean as the product of p^e over the curve's bad-prime records. The records are
# PARSED from the repo at emission, never typed in here:
#   - D5.html, the curve's record (the line `{curve:"<L>"`, then its `primes:` and `Q:` lines):
#     kind, conductor exponent f (additive), Tamagawa c, banked N and banked Q;
#   - f at a multiplicative prime: v_p(N) of the banked N (a computation on a cited input);
#     every f is then checked: the product of p^f must equal N;
#   - the Sym^2 exponent e: StewardGen/q-sources/README.md, the amendment's source table;
#     e = 2 at a multiplicative prime is the Steinberg rule (DERIVATION.md:99), and the table
#     must agree with it.
D5 = "D5.html"
QREADME = "StewardGen/q-sources/README.md"
STEINBERG = ("calculator/cm-finder/l12-build/DERIVATION.md", 99)
SEMISTABLE = {"143a1", "11a1", "37a1", "389a1"}


def vp(n, p):
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def q_inputs(L):
    """Parse the curve's Q inputs from the repo. HOLD on anything that does not parse or agree."""
    lines = open(os.path.join(REPO, D5), encoding="utf-8").read().split("\n")
    start = [i for i, l in enumerate(lines) if l.startswith(f' {{curve:"{L}"') or l.startswith(f'{{curve:"{L}"')
             or l.lstrip().startswith(f'{{curve:"{L}"')]
    start = [i for i in start if "&quot;" not in lines[i]]
    if not start:
        die(f"{L}: no D5.html record found")
    # D5 v3 carries the VALS block twice (the calculator's record, and a copy headed "verbatim from
    # D5.html (VALS)"). Several copies are accepted only if every copy's record block is byte-identical
    # (the record line and the lines up to the next record or the block's end); the first is cited.
    def rec_block(k):
        out = [lines[k]]
        for j in range(k + 1, len(lines)):
            t = lines[j].lstrip()
            if t.startswith("{curve:") or t.startswith("];"):
                break
            out.append(lines[j])
        return out
    if any(rec_block(k) != rec_block(start[0]) for k in start[1:]):
        die(f"{L}: D5.html carries {len(start)} copies of the record (lines {[k + 1 for k in start]}) that differ")
    i0 = start[0]
    D5_COPIES[L] = [k + 1 for k in start]
    mN = re.search(r'N:"(\d+)', lines[i0])
    pl = next((j for j in range(i0, i0 + 4) if lines[j].lstrip().startswith("primes:")), None)
    ql = next((j for j in range(i0, i0 + 5) if lines[j].lstrip().startswith("Q:")), None)
    if not mN or pl is None or ql is None:
        die(f"{L}: D5.html record at line {i0 + 1} lacks N, primes or Q")
    N = int(mN.group(1))
    mQ = re.search(r'Q:"(\d+)"', lines[ql])
    Q = int(mQ.group(1))
    ptxt = re.search(r'primes:"([^"]*)"', lines[pl]).group(1)
    recs = []
    for seg in ptxt.split("\\u00B7"):
        m = re.match(r"\s*(\d+) (multiplicative|additive)(?: \([^)]*\))?(?:, f = (\d+))?, c = (\d+)", seg)
        if m:
            p, kind, f, c = int(m.group(1)), m.group(2), m.group(3), int(m.group(4))
            if kind == "multiplicative":
                if f is not None:
                    die(f"{L}: multiplicative record states f")
                f = vp(N, p)
                fsrc = f"f = v_{p}(N) = {f}, N = {N} ({D5}:{i0 + 1})"
            else:
                f = int(f)
                fsrc = f"f = {f} ({D5}:{pl + 1})"
            recs.append({"p": p, "kind": kind, "f": f, "c": c, "fsrc": fsrc})
    if not recs:
        die(f"{L}: no bad-prime records parsed from {D5}:{pl + 1}")
    prod_f = 1
    for r in recs:
        prod_f *= r["p"] ** r["f"]
    if prod_f != N:
        die(f"{L}: product of p^f over the D5 records is {prod_f}, not N = {N}")
    # Sym^2 exponents from the amendment's source table
    rows = [l for l in open(os.path.join(REPO, QREADME), encoding="utf-8").read().split("\n")
            if l.startswith(f"| {L} |")]
    if len(rows) != 1:
        die(f"{L}: expected one row in {QREADME}, found {len(rows)}")
    cells = [c.strip() for c in rows[0].strip().strip("|").split("|")]
    es = [int(x) for x in cells[-1].split(",")]
    if len(es) != len(recs):
        die(f"{L}: {QREADME} gives {len(es)} Sym^2 exponent(s) for {len(recs)} bad prime(s)")
    rline = open(os.path.join(REPO, QREADME), encoding="utf-8").read().split("\n").index(rows[0]) + 1
    st = open(os.path.join(REPO, STEINBERG[0]), encoding="utf-8").read().split("\n")[STEINBERG[1] - 1]
    if "exponent 2 per Steinberg prime" not in st:
        die("DERIVATION.md:99 no longer states the Steinberg rule")
    for r, e in zip(recs, es):
        r["e"] = e
        if r["kind"] == "multiplicative" and e != 2:
            die(f"{L}: {QREADME} gives e = {e} at multiplicative prime {r['p']}; the Steinberg rule gives 2")
        esrc = (f"e = 2, Steinberg rule ({STEINBERG[0]}:{STEINBERG[1]}; {QREADME}:{rline})" if r["kind"] == "multiplicative"
                else f"e = {e}, CITED local input ({QREADME}:{rline}, PARI lfunsympow method per DERIVATION section D3)")
        r["cite"] = (f"{D5}:{pl + 1} ({r['p']} {r['kind']}, c = {r['c']}); {r['fsrc']}; {esrc}")
    qc = 1
    for r in recs:
        qc *= r["p"] ** r["e"]
    if qc != Q:
        die(f"{L}: product of p^e is {qc}, not the banked Q = {Q} ({D5}:{ql + 1})")
    return {"N": N, "N_line": i0 + 1, "primes_line": pl + 1, "Q": Q, "Q_line": ql + 1,
            "records": recs, "readme_line": rline, "semistable": L in SEMISTABLE}


# 143a1's ledger file has no header: its conductor comes from its D5.html record line (the N field),
# located by the same parse as the Q inputs (D5 v3: line 6021; the 370aff7e file: line 5974).
COND_143A1_BAD = [11, 13]
D5_COPIES = {}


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

**Local data and Q.** QBlock.lean carries the bad-prime records (reduction kind,
conductor exponent, Tamagawa number as banked in the D5 records, and the Sym² exponent),
each cited, and computes Q from them. Kodaira types are not recorded. Deriving the additive
Sym² exponents from first principles is a named open socket. No finiteness claim.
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
# Q block — Steward Local <<L>> (Brick B Q amendment)

Q is the conductor of the symmetric-square motive L(Sym² f, s) (DERIVATION.md §D3;
StewardGen/q-sources/DERIVATION-D3.txt). It factors over the curve's bad primes,
Q = ∏ p^e, where e is the Sym² conductor exponent at p:

* e = 2 at a multiplicative (Steinberg) prime: the rule cited to DERIVATION.md:99,
  "exponent 2 per Steinberg prime, a(St₃) = 2";
* e at an additive prime: a CITED local input (q-sources/README.md, the amendment's
  source table; PARI `lfunsympow` method, the §D3 pattern).

`localData` below is the curve's bad-prime records. Every record carries its citation:
the D5.html record line (kind, Tamagawa c), the conductor exponent f (from D5.html at an
additive prime; v_p of the banked N at a multiplicative prime), and e. The emitter parsed
them from those files at emission. Banked N = <<N>> (D5.html:<<NLINE>>). Banked Q = <<Q>>
(D5.html:<<QLINE>>, MEASURED there).

**Typing.** `qComputed` is COMPUTED in Lean from the cited local inputs: a product over
`localData`, not a literal. `q_computed_eq` shows that the computation reproduces the banked
Q. <<HONEST>>

**Open socket, verbatim.** Deriving the additive exponents from first principles
(Tate/Kodaira type → Sym² exponent) inside Lean is a named open socket, not part of this
amendment. No finiteness claim.
-/

/-- Reduction kind at a bad prime. -/
inductive RedKind where
  | multiplicative
  | additive
  deriving DecidableEq, Repr

/-- One bad-prime record: the prime, its reduction kind, the conductor exponent f, the
Tamagawa number c (as banked in the D5 record), the Sym² conductor exponent e, and the
record's citation. -/
structure LocalRec where
  p : Nat
  kind : RedKind
  f : Nat
  c : Nat
  e : Nat
  cite : String
  deriving DecidableEq, Repr

/-- The bad-prime records of <<L>> (citations in each record). -/
def localData : List LocalRec := [
<<RECS>>
]

/-- Q, computed: the product of p^e over the bad-prime records. -/
def qComputed : Nat := localData.foldr (fun r acc => r.p ^ r.e * acc) 1

/-- The conductor N recomputed from the records: the product of p^f. -/
def nComputed : Nat := localData.foldr (fun r acc => r.p ^ r.f * acc) 1

/-- The computation reproduces the banked Q (D5.html:<<QLINE>>). -/
theorem q_computed_eq : qComputed = <<Q>> := by
  decide +kernel

/-- The records' conductor exponents reproduce the banked N (D5.html:<<NLINE>>). -/
theorem n_computed_eq : nComputed = <<N>> := by
  decide +kernel

/-- The multiplicative (Steinberg) rule, over the list: every multiplicative record has e = 2. -/
theorem mult_rule : localData.all (fun r => r.kind != RedKind.multiplicative || r.e == 2) = true := by
  decide +kernel

/-- Every record carries a citation. -/
theorem cited : localData.all (fun r => r.cite != "") = true := by
  decide +kernel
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
    if L not in ET.CURVES:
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
        bad, src_file, src_line = COND_143A1_BAD, D5, q_inputs("143a1")["N_line"]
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

    # 3. Q inputs, parsed from the repo.
    qi = q_inputs(L)
    Q = qi["Q"]
    bad_q = sorted(r["p"] for r in qi["records"])
    if bad_q != sorted(bad):
        die(f"{L}: D5 bad primes {bad_q} disagree with the ledger's {sorted(bad)}")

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
    def lean_rec(r):
        return ('  ⟨%d, RedKind.%s, %d, %d, %d,\n    "%s"⟩'
                % (r["p"], r["kind"], r["f"], r["c"], r["e"], r["cite"].replace('"', "'")))
    extra = ""
    if qi["semistable"]:
        extra = (f"\n/-- Semistable: Q = N². -/\ntheorem q_computed_eq_N_sq : qComputed = {qi['N']} ^ 2 := by\n"
                 "  decide +kernel\n")
    honest = ("Every bad prime is multiplicative, so this Q is DERIVED from the banked N and the cited "
              "Steinberg rule, and q_computed_eq (with q_computed_eq_N_sq) is an independent check of the banked value."
              if qi["semistable"] else
              "Here the additive exponents are the ones the banked Q factors into (q-sources/README.md says "
              "so), so q_computed_eq checks that the cited inputs are consistent with each other and with N "
              "(n_computed_eq). It is not an independent derivation of Q; that is the open socket below.")
    files[f"StewardLocal{L}/QBlock.lean"] = ET.T(QBLOCK, L=L, N=qi["N"], NLINE=qi["N_line"], Q=Q, QLINE=qi["Q_line"],
                                               RECS=",\n".join(lean_rec(r) for r in qi["records"]),
                                               HONEST=honest, EXTRA=extra)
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
                                "#print axioms ledger_length\n#print axioms q_computed_eq\n#print axioms n_computed_eq\n"
                                "#print axioms mult_rule\n#print axioms cited\n"
                                + ("#print axioms q_computed_eq_N_sq\n" if qi["semistable"] else ""))
    local = {"curve": L, "ainvs": a, "bad_primes": bad, "bad_primes_source": bad_src, "excluded_in_range": excl,
             "convention": "a_p = p - #affine (= p + 1 - #E(F_p), projective count)",
             "Q": {"banked": Q, "banked_source": f"{D5}:{qi['Q_line']}", "N": qi["N"],
                   "type": "COMPUTED in Lean (qComputed) from cited local inputs; additive exponents CITED",
                   "records": [{k: r[k] for k in ("p", "kind", "f", "c", "e", "cite")} for r in qi["records"]]},
             "brickA_tree_pin": gpin,
             "entries": [{"p": e["p"], "count": e["count"], "ap": ap[e["p"]], "bad": False} for e in entries]}
    files["LOCAL-DATA.json"] = json.dumps(local, indent=1) + "\n"
    files["README.md"] = (f"# Steward Local {L} — Brick B local-data layer\n\n"
                          f"The trace a_p = p − #E(F_p) (affine count) at the {n:,} ledger primes {plo} .. {phi}"
                          f"{exctail}, each re-proved by an independent kernel recount (`APrime<p>.lean`, one per "
                          "module), assembled in bundles; the cross-brick consistency `recount p = count` is "
                          "derived in `Verify.lean`. `QBlock.lean` computes Q as a product over the cited bad-prime "
                          "records and proves it equals the banked value.\n\nReduction types and Tamagawa numbers: a named socket. "
                          "Q is computed in QBlock.lean from cited local data; the additive exponents' derivation from first principles is a named socket. No finiteness claim.\n\n"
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
           f"Q: qComputed = product of p^e over {len(qi['records'])} record(s) = {Q} = banked ({D5}:{qi['Q_line']}); N = {qi['N']}",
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
