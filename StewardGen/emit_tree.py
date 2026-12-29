#!/usr/bin/env python3
"""emit_tree.py: Steward tree emitter (builder seat Claude, 2026-12-28).

Order: COMMAND-STEWARD-EMITTER-2026-12-28.md (sha256 3eec93b1...).

    python3 emit_tree.py <label> [--out DIR] [--layout v2|v1]

Layout v2 (default; order COMMAND-STEWARD-EMITTER-V2-2026-12-29.md, sha256
6477932f...): one Prime<p>.lean module per ledger entry, holding that prime's
single kernel decide, plus Bundle01..NN files of at most 16 consecutive entries
that only assemble (no decide is run in a bundle). Layout v1 is the chunk
layout (16 decides per Chunk file). It is kept byte-for-byte so that v1 trees
can still be re-emitted; the v1 measurement that retired it is in the v2 order.

Run from a checkout of branch steward-count-bsd. Reads only files inside
StewardGen/ (this script's folder): ledgers/ledger-<label>.json, the
instrument ledger_compute.py, MANIFEST.sha256, and for 143a1 the Genesis
custody lines in reference-143a1/work/ledger.json. Writes one complete,
standalone, Brick-1-shaped tree to StewardHasse<label>/ beside StewardGen/
(or to DIR with --out). No network, no clock, no absolute path written
anywhere. Two runs produce byte-identical trees.

Before writing anything, the emitter refuses (exit 2, nothing written)
if any of these fails:
  - MANIFEST.sha256 rechecked: every input it lists has its listed sha256.
  - The a-invariants in the ledger file (where the file carries them) equal
    the table below. That table is copied from the order.
  - Every ledger value, recomputed with the instrument's own count_p,
    equals the banked value. This is the emitter's check only. The values
    stay COMPUTED, and the kernel decide in each chunk is the verdict.
  - The ledger's prime list is exactly the primes in [17, 9973] minus the
    in-range exclusions, and every exclusion is a bad prime.
  - For 143a1, the Genesis custody file carries the same (p, count) pairs.
  - The output directory does not exist yet. The emitter never merges into
    an old tree.
"""
import hashlib, importlib.util, json, os, re, sys

sys.dont_write_bytecode = True   # importing the instrument must not write __pycache__ into the checkout

HERE = os.path.dirname(os.path.abspath(__file__))   # used to read inputs; never written
PMIN, PMAX = 17, 9973
SIZE = 16                                           # chunk size; the reference gen_chunks.py value
XCHECK_MAX, SPOT = 200, 499                         # cross-check primes, as in the reference
LEAN = "leanprover/lean4:v4.36.0"
MATHLIB_REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

# The seven curves' a-invariants [a1, a2, a3, a4, a6], from the order (Ophanim Q-CURVESET).
CURVES = {
    "143a1": [0, -1, 1, -1, -2],
    "11a1":  [0, -1, 1, -10, -20],
    "37a1":  [0, 0, 1, -1, 0],
    "389a1": [0, 1, 1, -2, 0],
    "27a1":  [0, 0, 1, 0, -7],
    "32a1":  [0, 0, 0, 4, 0],
    "36a1":  [0, 0, 0, 0, 1],
}
GENESIS = "143a1"   # custody strings come from the Genesis extraction (order, Ledger.lean exception)


def die(msg):
    sys.stderr.write("HOLD: " + msg + "\n")
    sys.exit(2)


def sha(path):
    return hashlib.sha256(open(path, "rb").read()).hexdigest()


def primes_in(lo, hi):
    s = bytearray([1]) * (hi + 1)
    s[0] = s[1] = 0
    for i in range(2, int(hi ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [p for p in range(lo, hi + 1) if s[p]]


# ---------------------------------------------------------------- text helpers

def cf(c, term, first=False):
    """A signed term in Unicode display form: ' − x²', ' + 10x', ' − 2'."""
    mag = abs(c)
    body = (term if mag == 1 and term else f"{mag}{term}")
    if first:
        return ("−" if c < 0 else "") + body
    return (" − " if c < 0 else " + ") + body


def eq_display(a):
    a1, a2, a3, a4, a6 = a
    lhs = "y²" + (cf(a1, "xy") if a1 else "") + (cf(a3, "y") if a3 else "")
    return lhs + " = " + f_display(a)


def f_display(a):
    _, a2, _, a4, a6 = a
    return "x³" + (cf(a2, "x²") if a2 else "") + (cf(a4, "x") if a4 else "") + (cf(a6, "") if a6 else "")


def lean_zmod_eq(a):
    """The curve over ZMod p, as the reference writes it (ASCII operators)."""
    a1, a2, a3, a4, a6 = a

    def t(c, term):
        op = " - " if c < 0 else " + "
        m = abs(c)
        return op + (term if m == 1 else f"{m} * {term}")
    lhs = "pt.2 ^ 2" + (t(a1, "pt.1 * pt.2") if a1 else "") + (t(a3, "pt.2") if a3 else "")
    rhs = "pt.1 ^ 3" + (t(a2, "pt.1 ^ 2") if a2 else "") + (t(a4, "pt.1") if a4 else "")
    if a6:
        rhs += (" - " if a6 < 0 else " + ") + str(abs(a6))
    return lhs + " = " + rhs


def nat_terms(a):
    """f(x) = x³ + a2 x² + a4 x + a6 split into Nat-positive and Nat-negative parts."""
    _, a2, _, a4, a6 = a
    pos, neg = ["x3"], []
    for c, v in ((a2, "x2"), (a4, "x"), (a6, None)):
        if c == 0:
            continue
        m = abs(c)
        s = str(m) if v is None else (v if m == 1 else f"{m} * {v}")
        (pos if c > 0 else neg).append(s)
    return pos, neg


def offset_k(a, primes):
    """The least K with K·p ≥ (largest negative part) at every prime the tree evaluates.
    x2 and x are residues below p, so the negative part is at most
    |a2⁻|(p−1) + |a4⁻|(p−1) + |a6⁻|. The reference's pattern adds K·p before
    reducing (143a1: K = 2)."""
    _, a2, _, a4, a6 = a
    k = 0
    for p in primes:
        mx = (abs(a2) if a2 < 0 else 0) * (p - 1) + (abs(a4) if a4 < 0 else 0) * (p - 1) + (abs(a6) if a6 < 0 else 0)
        k = max(k, -(-mx // p))
    return k


def fmod_body(a, k):
    pos, neg = nat_terms(a)
    if not neg:
        return "(" + " + ".join(pos) + ") % p"
    return "(" + " + ".join(pos) + f" + {k} * p - (" + " + ".join(neg) + ")) % p"


def brute_lhs(a):
    a3 = a[2]
    if a3 == 0:
        return "y * y"
    if a3 > 0:
        return "y * y + " + ("y" if a3 == 1 else f"{a3} * y")
    return "y * y + " + (f"(p - y)" if a3 == -1 else f"{-a3} * (p - y)")


def disc_arg(a):
    s = a[2] * a[2]
    return "4 * fMod p x" if s == 0 else f"{s} + 4 * fMod p x"


def commas(n):
    return f"{n:,}"


def T(s, **kw):
    for k, v in kw.items():
        s = s.replace("<<" + k + ">>", str(v))
    if "<<" in s and ">>" in s.split("<<", 1)[1]:
        die("unfilled template field in: " + s.split("<<", 1)[1][:40])
    return s


# ---------------------------------------------------------------- file emitters

LAKEFILE = """import Lake
open Lake DSL

package steward_hasse_<<L>> where
  -- The <<L>> Hasse primeset under steward custody: a standalone ledger
  -- and recount. Sole external dependency: Mathlib at the house pin.

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib StewardHasse<<L>> where
  srcDir := "."
"""

RECOUNT = """/-!
# The recount — Steward Hasse <<L>>

The independent counting function of this brick. Core Lean only: nothing
here is imported from <<SRC>>, and nothing
from Mathlib — a stranger needs only this file and the ledger to recount.

The curve is E : <<EQ>> (Cremona label <<L>>).
For an odd prime p, the affine point count is

  #E(F_p) = Σ_{x ∈ F_p} #{y ∈ F_p : <<LHS>> = f(x)},   f(x) = <<F>>.

For each x, the values <<LHS>> are counted through z = <<Z>>, a bijection
of F_p (p odd): <<LHS>> = c ⟺ z² = <<ZC>>. So #{y} = #{z : z² = <<ZF>>},
and the number of square roots of a residue is read off by Euler's
criterion. `recount` is that character sum. `brute` is the same count by
direct enumeration of all pairs (x, y) — slow, and used in this brick only
as the cross-check on the small primes (see CrossCheck.lean), where the two
are proved equal. The agreement of `recount` with every ledger entry is
the brick's main theorem (Verify.lean).
-/

/-- Right-hand side of E: <<EQ>>, reduced mod p (Nat arithmetic). -/
def fMod (p x : Nat) : Nat :=
  let x2 := (x * x) % p
  let x3 := (x2 * x) % p
  <<FBODY>>

/-- Modular exponentiation by squaring: powMod p a e = a^e % p.
    All intermediates stay below p². The fuel (64) bounds the bit loop;
    the loop exits as soon as the exponent is consumed (at most 13
    iterations for any exponent below 2^13). Plain `a ^ e` is NOT used:
    measured at this pin it builds the full power (a ~20,000-digit
    intermediate at p = 9929) and was OOM-killed in benchmarking. -/
def powMod (p a e : Nat) : Nat :=
  go 64 a e 1
where
  go (fuel : Nat) (a e acc : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | fuel + 1 =>
        if e = 0 then acc
        else
          let acc' := if e % 2 = 1 then (acc * a) % p else acc
          go fuel ((a * a) % p) (e / 2) acc'

/-- Number of square roots of d in F_p (p odd), by Euler's criterion:
    1 if d = 0, 2 if d is a nonzero square, 0 otherwise. -/
def sqRoots (p d : Nat) : Nat :=
  if d % p = 0 then 1
  else if powMod p d ((p - 1) / 2) = 1 then 2
  else 0

/-- The recount: affine #E(F_p) as a character sum (see the file header). -/
def recount (p : Nat) : Nat :=
  (List.range p).foldl (fun acc x => acc + sqRoots p ((<<DARG>>) % p)) 0

/-- Direct enumeration: count the pairs (x, y), x y < p, satisfying the
    equation mod p. The obvious count, at O(p²); the cross-check anchor. -/
def brute (p : Nat) : Nat :=
  (List.range p).foldl (fun acc x =>
    acc + (List.range p).countP (fun y => (<<BLHS>>) % p == fMod p x)) 0
"""

CURVE = """import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum.Prime
import StewardHasse<<L>>.Recount

/-!
# The curve, stated over F_p — Steward Hasse <<L>>

The specification the ledger counts: E : <<EQ>> over
ZMod p, as a Finset of affine points. The brick's counting is done by the
Nat functions in Recount.lean (`brute` is this same set counted by
enumeration over `List.range p`; `recount` is the fast form proved equal
to it on the small-prime prefix in CrossCheck.lean). The two bridge examples
below tie the ZMod statement to the Nat count at the two smallest
ledger primes, by `decide`.
-/

/-- The affine points of E over `ZMod p`, as a Finset. -/
def E<<N>>Points (p : ℕ) [Fact p.Prime] : Finset (ZMod p × ZMod p) :=
  Finset.univ.filter fun pt => <<ZEQ>>

private instance : Fact (Nat.Prime <<P1>>) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime <<P2>>) := ⟨by norm_num⟩

/-- Bridge at p = <<P1>>: the ZMod point set has the Nat enumeration's count. -/
example : (E<<N>>Points <<P1>>).card = brute <<P1>> := by decide

/-- Bridge at p = <<P2>>. -/
example : (E<<N>>Points <<P2>>).card = brute <<P2>> := by decide
"""

LEDGER_GENESIS = """/-!
# The ledger — Steward Hasse <<L>>

## Custody header (this file answers a stranger without any other document)

**What was counted.** The affine point counts #E(F_p) of the elliptic
curve E : <<EQ>> (Cremona label <<L>>), one entry per
prime, <<NC>> entries, primes <<PLO>> .. <<PHI>>. Each entry carries the prime,
the count, and its custody line: the source module and statement name
the count was taken from.

**From where.** The counts are the statements of the Genesis card
family in the repository clones/143, branch `card-pinlift-v436`, head
a6a74c464fc544ba23a2d880e7d6f55029234151, extracted mechanically
(read-only `git grep` over the statement form
`theorem BSD_E143_card_p<P> : (E143_Finset <P>).card = <N>`;
script `work/extract.py` in this project). Statements only: the Genesis
files' header comments still carry superseded values and were not read
as data.

**Steward emission.** This tree was emitted by `StewardGen/emit_tree.py`
from the steward branch: ledger file `StewardGen/ledgers/ledger-<<L>>.json`
(sha256 <<LSHA>>), recomputed by
the instrument `StewardGen/ledger_compute.py` (sha256 <<ISHA>>)
before emission and found equal entry by entry; custody lines from
`StewardGen/reference-143a1/work/ledger.json` (sha256 <<WSHA>>).

**The convention, and the correction on the face of the ledger.** The
counts are AFFINE: points (x, y) ∈ F_p × F_p, no point at infinity.
The Genesis family was originally stated with the PROJECTIVE count
(affine + 1) against the affine Finset — false as written at 1,061 of
its 1,223 roots, measured in the CARD pin-lift probe (banked:
SCOPE-CARD-PINLIFT-PROBE-RECORD-2026-12-28, landing-B-L5). David Fox
ruled the −1 affine correction on 2026-12-28 ("Rule the −1 affine
correction — restate and lift"), and the source branch carries the
restated values; this ledger is extracted from the restated branch.
Split of the 1,223: 1,061 restated (projective → affine), 162 already
affine. The extraction was counted two ways and agrees both ways:
against the CARD fleet's census (worklist.json, 1,223 entries,
AFFINE/PROJECTIVE split as above, value rule matched 1,223/1,223), and
against the probe census (1,061 + 162 = 1,223).

**Refused / excluded, filed with the same care.** Four further
statements of the same form sit outside the Genesis files, in
BSD/BSD_HasseBridge_CLOSED.lean — p = 2, 3, 5, 7 with counts 2, 4, 6, 9.
They are outside this brick's scoped census and are NOT in the ledger.
Their values were verified true by direct enumeration before being set
aside (at p = 2 the Euler form does not apply; enumeration gives the
stated 2). Nothing else of the statement form exists in the source
tree: the extraction found 1,227 matches in total, all accounted for
above.

<<RECOUNTPARA>>
"""

LEDGER_COMPUTED = """/-!
# The ledger — Steward Hasse <<L>>

## Custody header (this file answers a stranger without any other document)

**What was counted.** The affine point counts #E(F_p) of the elliptic
curve E : <<EQ>> (Cremona label <<L>>, a-invariants
<<AINVS>>), one entry per prime, <<NC>> entries, primes <<PLO>> .. <<PHI>><<EXCLTAIL>>.
Each entry carries the prime, the count, and its custody line: the
instrument that computed the count and the ledger file it is banked in.

**From where.** The counts were COMPUTED by the steward instrument
`StewardGen/ledger_compute.py` (sha256 <<ISHA>>)
from the a-invariants, and banked in `StewardGen/ledgers/ledger-<<L>>.json`
(sha256 <<LSHA>>) on branch
`steward-count-bsd` of DavidFox998/birch-swinnerton-dyer-143a1. The
instrument's sum is the one `recount` computes here (Recount.lean). The
emitter `StewardGen/emit_tree.py` recomputed every entry with the
instrument before writing this tree and found them equal. The values
stay COMPUTED: the kernel decide in each chunk is the verdict on each
one, and a wrong value fails its chunk loudly, never silently.

**The convention.** The counts are AFFINE: points (x, y) ∈ F_p × F_p,
no point at infinity.

**Refused / excluded, filed with the same care.** <<BADS>> of
<<L>>: <<BAD>>. <<EXCLPARA>>

<<RECOUNTPARA>>
"""

RECOUNT_PARA = """**The recount.** `StewardHasse<<L>>.Recount.recount` — a self-contained
character sum (Euler's criterion; see Recount.lean). It imports nothing
from <<SRC>>; Mathlib
enters this project only in Curve.lean, where the curve is stated over
ZMod p and tied to the count at the smallest primes. The per-prime theorems (one kernel computation per prime,
`decide +kernel`; Chunk01–Chunk<<NCH>>) prove the recount equal to the
count at every prime; each chunk assembles its primes into an `all`
theorem, and Verify.lean assembles those into `ledger_recount` over
all <<NC>> entries and pins `ledger_length = <<N>>`. CrossCheck.lean proves the fast recount equal
to direct enumeration (`brute`) at every ledger prime ≤ 200 and at the
spot prime 499, so the fast form is itself anchored to the obvious
count wherever enumeration is affordable; a stranger doubting any
single entry can recount that prime by enumeration alone.

**Pin.** Lean toolchain leanprover/lean4:v4.36.0; Mathlib rev
fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (the house pin). Gates:
build exit 0, no `sorry` (counted two ways), `#print axioms` trio-only
on the recount theorems, no `native_decide` anywhere in the project.
-/

/-- One ledger entry: a prime, its affine point count, and the custody
    line (<<CUSTDOC>>) the count was <<VERB>> from. -/
structure Entry where
  /-- The prime. -/
  p : Nat
  /-- The affine point count #E(F_p). -/
  count : Nat
  /-- <<MODDOC>> -/
  module : String
  /-- <<NAMEDOC>> -/
  name : String
  deriving Repr, DecidableEq"""

README_GENESIS = """# Steward Hasse <<L>> — the Hasse primeset under custody

A steward brick: the affine point counts #E(F_p) of E : <<EQA>>
<<EQB>> (<<L>>), <<NC>> primes from <<PLO>> to <<PHI>>, held as a
ledger and proved again by an independent recount.

- **Ledger** (`StewardHasse<<L>>/Ledger.lean`, `Chunk01`–`Chunk<<NCH>>`):
  every entry carries its custody line — source module and statement
  name in clones/143, branch `card-pinlift-v436`, head
  a6a74c464fc544ba23a2d880e7d6f55029234151. The full custody header
  (what was counted, from where, the affine convention and the ruled
  −1 correction, what was refused and why) is the header of
  `Ledger.lean`.
- **Recount** (`StewardHasse<<L>>/Recount.lean`): a self-contained
  character sum (Euler's criterion), importing nothing from the source
  tree. `Verify.lean` assembles the chunk theorems into
  `ledger_recount` over all <<NC>> entries; `CrossCheck.lean`
  cross-checks the fast recount against direct enumeration at every
  ledger prime ≤ 200 and at 499.
- **Pin**: Lean `leanprover/lean4:v4.36.0`, Mathlib rev
  fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (used only in `Curve.lean`,
  where the curve is stated over `ZMod p`).

Gates: build exit 0 · no `sorry` · `#print axioms` trio-only on the
recount theorems · no `native_decide` anywhere. Local commits only;
not pushed, not minted (mint is a separate word).

Record: `STEWARD-HASSE-RECORD-2026-12-28.md` in the landing-B-L5 bank
(`~/workspace/bsd-consolidation/referee-audit-2026-12-19/landing-B-L5/`).
<<EMITNOTE>>"""

README_COMPUTED = """# Steward Hasse <<L>> — the Hasse primeset under custody

A steward brick: the affine point counts #E(F_p) of E : <<EQA>>
<<EQB>> (<<L>>), <<NC>> primes from <<PLO>> to <<PHI>><<EXCLTAIL>>, held as a
ledger and proved again by an independent recount.

- **Ledger** (`StewardHasse<<L>>/Ledger.lean`, `Chunk01`–`Chunk<<NCH>>`):
  every entry carries its custody line — the instrument
  `StewardGen/ledger_compute.py` and the ledger file
  `StewardGen/ledgers/ledger-<<L>>.json` on branch `steward-count-bsd`.
  Values are COMPUTED; the kernel decide in each chunk is the verdict.
  The full custody header (what was counted, from where, by which
  instrument at which sha256, the affine convention, the bad primes and
  any in-range exclusions) is the header of `Ledger.lean`.
- **Recount** (`StewardHasse<<L>>/Recount.lean`): a self-contained
  character sum (Euler's criterion), importing nothing from the
  instrument. `Verify.lean` assembles the chunk theorems into
  `ledger_recount` over all <<NC>> entries; `CrossCheck.lean`
  cross-checks the fast recount against direct enumeration at every
  ledger prime ≤ 200 and at 499.
- **Pin**: Lean `leanprover/lean4:v4.36.0`, Mathlib rev
  fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (used only in `Curve.lean`,
  where the curve is stated over `ZMod p`).

Gates: `sh gate.sh` — build exit 0 · no `sorry` (counted two ways) ·
`#print axioms` trio-only on the assembly and cross-check theorems ·
no `native_decide` anywhere · ledger hash and entries checked against
`StewardGen/ledgers/`. Nothing here is a finiteness claim. Not pushed
or minted by this tree; that is a separate word.
<<EMITNOTE>>"""

AXIOMCHECK = """import StewardHasse<<L>>

#print axioms ledger_recount
#print axioms ledger_recount_all
#print axioms ledger_length
#print axioms recount_eq_brute_small
#print axioms brute_499
"""

GATE = r"""#!/bin/sh
# Steward gate — Steward Hasse <<L>>. Run from this tree's root, in a checkout of
# steward-count-bsd (the tree sits beside StewardGen/): sh gate.sh
# Toolchain pin; fresh build exit 0; sorry/admit census 0 two ways (code tokens
# with comments stripped, and no sorryAx in any axiom list); native_decide in
# no code; #print axioms on the assembly and cross-check theorems, trio only
# (propext, Classical.choice, Quot.sound); ledger and instrument sha256 against
# StewardGen/, and every chunk entry against the banked ledger file.
set -u
export ELAN_NO_OVERRIDE_NOTICE=1
fail=0
echo "toolchain: $(cat lean-toolchain)"; lean --version
[ "$(cat lean-toolchain)" = "<<LEAN>>" ] || { echo "FAIL toolchain pin"; fail=1; }
lake exe cache get >/dev/null 2>&1 || echo "note: mathlib cache get failed; build will compile what Curve.lean needs"
rm -rf .lake/build
start=$(date +%s); lake build; rc=$?
echo "build exit $rc, $(( $(date +%s) - start ))s"; [ $rc = 0 ] || fail=1
python3 -I - <<'P' || fail=1
import glob, hashlib, json, re, sys
L = "<<L>>"
ok = True
def strip(src):
    src = re.sub(r"/-.*?-/", " ", src, flags=re.S)
    return re.sub(r"--[^\n]*", " ", src)
files = sorted(glob.glob("StewardHasse%s/*.lean" % L)) + ["StewardHasse%s.lean" % L, "AxiomCheck.lean"]
code = {f: strip(open(f, encoding="utf-8").read()) for f in files}
s = sum(len(re.findall(r"\b(sorry|admit)\b", c)) for c in code.values())
n = sum(len(re.findall(r"\bnative_decide\b", c)) for c in code.values())
a = sum(len(re.findall(r"^\s*axiom\s", c, flags=re.M)) for c in code.values())
print("sorry/admit tokens in code: %d  native_decide in code: %d  axiom declarations: %d" % (s, n, a))
ok &= (s == 0 and n == 0 and a == 0)
led = "../StewardGen/ledgers/ledger-%s.json" % L
inst = "../StewardGen/ledger_compute.py"
for path, want in ((led, "<<LSHA>>"), (inst, "<<ISHA>>")):
    try:
        got = hashlib.sha256(open(path, "rb").read()).hexdigest()
    except OSError:
        print("FAIL missing", path); ok = False; continue
    print("sha256 %s: %s" % (path, "match" if got == want else "MISMATCH " + got))
    ok &= (got == want)
d = json.load(open(led))
banked = [(e["p"], e["count"]) for e in (d["entries"] if isinstance(d, dict) else d)]
pat = re.compile(r"⟨(\d+), (\d+), \"")
chunks = sorted(glob.glob("StewardHasse%s/Chunk*.lean" % L))
emitted = []
for f in chunks:
    src = open(f, encoding="utf-8").read()
    body = src.split(":= [", 1)[1].split("\n]", 1)[0]
    emitted += [(int(p), int(c)) for p, c in pat.findall(body)]
print("chunk entries: %d in %d chunks; banked: %d; equal: %s" % (len(emitted), len(chunks), len(banked), emitted == banked))
ok &= (emitted == banked)
sys.exit(0 if ok else 1)
P
lake env lean AxiomCheck.lean > axiomcheck.out 2>&1 || fail=1
listed=$(grep -c '^#print axioms' AxiomCheck.lean); printed=$(grep -c -e 'does not depend on any axioms' -e 'depends on axioms' axiomcheck.out)
bad=$(grep 'depends on axioms' axiomcheck.out | sed 's/.*\[//; s/\]//' | tr ',' '\n' | sed 's/ //g' | grep -v -x -e propext -e Classical.choice -e Quot.sound | grep -c .)
sx=$(grep -c sorryAx axiomcheck.out)
echo "axioms: listed $listed, printed $printed, outside the trio $bad, sorryAx $sx"
[ "$listed" = "$printed" ] && [ "$bad" = 0 ] && [ "$sx" = 0 ] || fail=1
cat axiomcheck.out
[ $fail = 0 ] && echo "GATE: PASS" || { echo "GATE: FAIL"; exit 1; }
"""


def chunk_files(L, entries, lit):
    OPTS = "set_option maxHeartbeats 0 in\nset_option maxRecDepth 1048576 in\n"
    chunks = [entries[i:i + SIZE] for i in range(0, len(entries), SIZE)]
    out = {}
    for i, ch in enumerate(chunks, 1):
        nm = f"Chunk{i:02d}"
        Ls = [f"import StewardHasse{L}.Ledger", f"import StewardHasse{L}.Recount", ""]
        Ls.append(f"/-- Chunk {i:02d} of the ledger: {len(ch)} entries, primes "
                  f"{ch[0]['p']} .. {ch[-1]['p']}. -/")
        Ls.append(f"def chunk{i:02d} : List Entry := [")
        Ls.append(",\n".join("  " + lit(e) for e in ch))
        Ls.append("]")
        Ls.append("")
        for e in ch:
            Ls.append(OPTS.rstrip())
            Ls.append(f"theorem chunk{i:02d}_p{e['p']} : decide (recount {e['p']} = {e['count']}) = true := by")
            Ls.append("  decide +kernel")
            Ls.append("")
        Ls.append(OPTS.rstrip())
        Ls.append(f"theorem chunk{i:02d}_recount : chunk{i:02d}.all (fun e => decide (recount e.p = e.count)) = true := by")
        Ls.append("  rw [List.all_eq_true]")
        Ls.append("  intro e he")
        Ls.append(f"  simp only [chunk{i:02d}, List.mem_cons, List.not_mem_nil, or_false] at he")
        Ls.append("  rcases he with " + " | ".join(["rfl"] * len(ch)))
        for e in ch:
            Ls.append(f"  · exact chunk{i:02d}_p{e['p']}")
        Ls.append("")
        out[f"StewardHasse{L}/{nm}.lean"] = "\n".join(Ls)
    return out, len(chunks)


def crosscheck_file(L, entries, lit):
    OPTS = "set_option maxHeartbeats 0 in\nset_option maxRecDepth 1048576 in\n"
    small = [e for e in entries if e["p"] <= XCHECK_MAX]
    Ls = [f"import StewardHasse{L}.Ledger", f"import StewardHasse{L}.Recount", ""]
    Ls.append(f"/-- The cross-check list: every ledger entry at a prime ≤ {XCHECK_MAX}. -/")
    Ls.append("def xcheckList : List Entry := [")
    Ls.append(",\n".join("  " + lit(e) for e in small))
    Ls.append("]")
    Ls.append("")
    for e in small:
        Ls.append(OPTS.rstrip())
        Ls.append(f"theorem xcheck_p{e['p']} : decide (brute {e['p']} = recount {e['p']}) = true := by")
        Ls.append("  decide +kernel")
        Ls.append("")
    Ls.append(OPTS.rstrip())
    Ls.append("theorem recount_eq_brute_small : xcheckList.all (fun e => decide (brute e.p = recount e.p)) = true := by")
    Ls.append("  rw [List.all_eq_true]")
    Ls.append("  intro e he")
    Ls.append("  simp only [xcheckList, List.mem_cons, List.not_mem_nil, or_false] at he")
    Ls.append("  rcases he with " + " | ".join(["rfl"] * len(small)))
    for e in small:
        Ls.append(f"  · exact xcheck_p{e['p']}")
    Ls.append("")
    Ls.append(OPTS.rstrip())
    Ls.append(f"theorem brute_{SPOT} : brute {SPOT} = recount {SPOT} := by decide +kernel")
    Ls.append("")
    return "\n".join(Ls), len(small)


def verify_file(L, nc, n):
    chunk_defs = " ++ ".join(f"chunk{i:02d}" for i in range(1, nc + 1))
    chunk_thms = ", ".join(f"chunk{i:02d}_recount" for i in range(1, nc + 1))
    chunk_imports = "\n".join(f"import StewardHasse{L}.Chunk{i:02d}" for i in range(1, nc + 1))
    return f'''import StewardHasse{L}.Ledger
import StewardHasse{L}.Recount
{chunk_imports}
import StewardHasse{L}.CrossCheck

/-!
# Verification — Steward Hasse {L}

The master recount theorem. `ledger` is the concatenation of the chunk
lists; `ledger_recount` is assembled from the chunk theorems by
`List.all_append` (no second kernel pass over the entries), and
`ledger_length` pins the entry count. The enumeration cross-checks
(fast recount = direct enumeration on the small primes) live in
CrossCheck.lean.
-/

/-- The full ledger: the chunks concatenated, in prime order. -/
def ledger : List Entry :=
  {chunk_defs}

/-- The ledger holds exactly {commas(n)} entries. -/
theorem ledger_length : ledger.length = {n} := by decide +kernel

/-- The master recount theorem: the recount agrees with every ledger entry. -/
theorem ledger_recount : ledger.all (fun e => decide (recount e.p = e.count)) = true := by
  simp only [ledger, List.all_append, {chunk_thms}, Bool.and_true]

/-- The master theorem in ∀ form: any entry of the ledger recounts to its count. -/
theorem ledger_recount_all (e : Entry) (he : e ∈ ledger) : recount e.p = e.count :=
  of_decide_eq_true (List.all_eq_true.mp ledger_recount e he)
'''


def root_file(L, nc):
    chunk_imports = "\n".join(f"import StewardHasse{L}.Chunk{i:02d}" for i in range(1, nc + 1))
    return (f"import StewardHasse{L}.Recount\nimport StewardHasse{L}.Curve\nimport StewardHasse{L}.Ledger\n"
            + chunk_imports + f"\nimport StewardHasse{L}.CrossCheck\nimport StewardHasse{L}.Verify\n")


def manifest_file(L):
    """The reference's lake-manifest.json with the root name set to this package's own name."""
    src = open(os.path.join(HERE, "reference-143a1", "lake-manifest.json"), encoding="utf-8").read()
    key = '"name": "birch_swinnerton_dyer_143a1"'
    if src.count(key) != 1:
        die("reference lake-manifest.json root name not as pinned")
    return src.replace(key, f'"name": "steward_hasse_{L}"')


PRIME_V2 = """import StewardHasse<<L>>.Recount

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
/-- Recount of the single ledger entry at p = <<P>>: the independent
recount (powMod character sum) evaluated by the kernel. One prime per
module by measured necessity: a fresh process peaks at ~0.82 GB for
any single prime, while decides accumulated in one process retain
~0.28 GB each and OOM this VM from 16 primes up.
(Options precede the docstring: a docstring may not precede
`set_option ... in` — parse error, caught by the first box build.) -/
theorem prime<<P>>_recount : decide (recount <<P>> = <<C>>) = true := by
  decide +kernel
"""


def prime_files_v2(L, entries):
    return {f"StewardHasse{L}/Prime{e['p']}.lean": T(PRIME_V2, L=L, P=e["p"], C=e["count"]) for e in entries}


def bundle_files_v2(L, entries, lit):
    """Bundles assemble by rewriting with the prime theorems (simp only over
    List.all_cons), the same style as Verify's assembly. The order's membership
    split ("rcases ... rfl; exact prime<p>_recount") was measured to make Lean's
    definitional-equality check unfold `recount` at the top primes, and with the
    raised recursion depth that check ran the computation: Bundle77 of 37a1 was
    killed at about 6 GB after 164 s. No set_option lines are emitted here. Without
    the raised depth, an unwanted unfolding fails fast with a recursion error
    instead of running until the process is killed."""
    bundles = [entries[i:i + SIZE] for i in range(0, len(entries), SIZE)]
    out = {}
    for i, ch in enumerate(bundles, 1):
        Ls = [f"import StewardHasse{L}.Ledger"] + [f"import StewardHasse{L}.Prime{e['p']}" for e in ch] + [""]
        Ls.append(f"/-- Bundle {i:02d} of the ledger: {len(ch)} entries, primes {ch[0]['p']} .. {ch[-1]['p']}.")
        Ls.append("Assembly only: no decide runs in this file. Each prime's kernel")
        Ls.append("computation is its own module (Prime<p>.lean), and its theorem closes")
        Ls.append("that entry here as a rewrite rule. -/")
        Ls.append(f"def bundle{i:02d} : List Entry := [")
        Ls.append(",\n".join("  " + lit(e) for e in ch))
        Ls.append("]")
        Ls.append("")
        Ls.append(f"theorem bundle{i:02d}_recount : bundle{i:02d}.all (fun e => decide (recount e.p = e.count)) = true := by")
        Ls.append(f"  simp only [bundle{i:02d}, List.all_cons, List.all_nil,")
        for e in ch:
            Ls.append(f"    prime{e['p']}_recount,")
        Ls.append("    Bool.and_true]")
        Ls.append("")
        out[f"StewardHasse{L}/Bundle{i:02d}.lean"] = "\n".join(Ls)
    return out, len(bundles)


def verify_file_v2(L, nb, n):
    defs = " ++ ".join(f"bundle{i:02d}" for i in range(1, nb + 1))
    thms = ", ".join(f"bundle{i:02d}_recount" for i in range(1, nb + 1))
    imps = "\n".join(f"import StewardHasse{L}.Bundle{i:02d}" for i in range(1, nb + 1))
    return f'''import StewardHasse{L}.Ledger
import StewardHasse{L}.Recount
{imps}
import StewardHasse{L}.CrossCheck

/-!
# Verification — Steward Hasse {L}

The master recount theorem. `ledger` is the concatenation of the bundle
lists; `ledger_recount` is assembled from the bundle theorems by
`List.all_append` (no second kernel pass over the entries: each prime's
decide ran once, in its own Prime<p> module), and `ledger_length` pins
the entry count. The enumeration cross-checks (fast recount = direct
enumeration on the small primes) live in CrossCheck.lean.
-/

/-- The full ledger: the bundles concatenated, in prime order. -/
def ledger : List Entry :=
  {defs}

/-- The ledger holds exactly {commas(n)} entries. -/
theorem ledger_length : ledger.length = {n} := by decide +kernel

/-- The master recount theorem: the recount agrees with every ledger entry. -/
theorem ledger_recount : ledger.all (fun e => decide (recount e.p = e.count)) = true := by
  simp only [ledger, List.all_append, {thms}, Bool.and_true]

/-- The master theorem in ∀ form: any entry of the ledger recounts to its count. -/
theorem ledger_recount_all (e : Entry) (he : e ∈ ledger) : recount e.p = e.count :=
  of_decide_eq_true (List.all_eq_true.mp ledger_recount e he)
'''


def root_file_v2(L, entries, nb):
    return (f"import StewardHasse{L}.Recount\nimport StewardHasse{L}.Curve\nimport StewardHasse{L}.Ledger\n"
            + "".join(f"import StewardHasse{L}.Prime{e['p']}\n" for e in entries)
            + "".join(f"import StewardHasse{L}.Bundle{i:02d}\n" for i in range(1, nb + 1))
            + f"import StewardHasse{L}.CrossCheck\nimport StewardHasse{L}.Verify\n")


def v2_text(s, pairs, what):
    """Apply v2 wording to a v1-rendered text: each old phrase must occur exactly once."""
    for old, new in pairs:
        if s.count(old) != 1:
            die(f"v2 wording: phrase not found once in {what}: {old[:50]!r}")
        s = s.replace(old, new)
    return s


# ---------------------------------------------------------------- main

def main(argv):
    args = [a for a in argv[1:]]
    out_dir = None
    if "--out" in args:
        i = args.index("--out")
        if i + 1 >= len(args):
            die("--out needs a directory")
        out_dir = args[i + 1]
        del args[i:i + 2]
    layout = "v2"
    if "--layout" in args:
        i = args.index("--layout")
        if i + 1 >= len(args) or args[i + 1] not in ("v1", "v2"):
            die("--layout takes v1 or v2")
        layout = args[i + 1]
        del args[i:i + 2]
    if len(args) != 1:
        die("usage: python3 emit_tree.py <label> [--out DIR] [--layout v2|v1]")
    L = args[0]
    if L not in CURVES:
        die(f"unknown label {L}; the order names {sorted(CURVES)}")
    a = CURVES[L]
    if a[0] != 0:
        die(f"{L}: a1 = {a[0]} ≠ 0; this emitter's Nat transform covers a1 = 0 only (all seven curves)")

    # 1. manifest
    man = os.path.join(HERE, "MANIFEST.sha256")
    repo = os.path.dirname(HERE)
    for line in open(man, encoding="utf-8"):
        if not line.strip():
            continue
        h, rel = line.split(None, 1)
        rel = rel.strip()
        p = os.path.join(repo, rel)
        if not os.path.isfile(p) or sha(p) != h:
            die(f"manifest mismatch at {rel}")

    # 2. ledger, a-invariants, prime range
    led_path = os.path.join(HERE, "ledgers", f"ledger-{L}.json")
    d = json.load(open(led_path, encoding="utf-8"))
    if isinstance(d, dict):
        if d.get("label") != L or d.get("ainvs") != a:
            die(f"{L}: ledger header label/ainvs disagree with the order's table")
        entries = d["entries"]
        bad = list(d["bad_primes"])
        excl = list(d["excluded_in_range"])
    else:
        entries = d               # 143a1: the bare banked list; header facts below
        bad, excl = [11, 13], []
        if L != GENESIS:
            die(f"{L}: ledger file has no header")
    ps = [e["p"] for e in entries]
    want = [p for p in primes_in(PMIN, PMAX) if p not in excl]
    if ps != want:
        die(f"{L}: ledger primes are not the primes {PMIN}..{PMAX} minus {excl}")
    if any(x not in bad for x in excl):
        die(f"{L}: an exclusion is not a bad prime")
    # bad primes of 143a1 (11, 13) and of the others are checked by the instrument: a bad
    # prime p divides the discriminant, so the curve's affine cubic has a repeated root mod p;
    # the emitter does not use bad primes beyond the header text and the exclusion check above.

    # 3. recompute with the instrument
    spec = importlib.util.spec_from_file_location("ledger_compute", os.path.join(HERE, "ledger_compute.py"))
    lc = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(lc)
    for e in entries:
        if lc.count_p(a, e["p"]) != e["count"]:
            die(f"{L}: instrument recomputation disagrees at p = {e['p']}")

    lsha = sha(led_path)
    isha = sha(os.path.join(HERE, "ledger_compute.py"))
    wsha = ""
    if L == GENESIS:
        wpath = os.path.join(HERE, "reference-143a1", "work", "ledger.json")
        w = json.load(open(wpath, encoding="utf-8"))
        if [(e["p"], e["count"]) for e in w] != [(e["p"], e["count"]) for e in entries]:
            die("143a1: Genesis custody file disagrees with the banked ledger")
        entries = w
        wsha = sha(wpath)

        def lit(e):
            return '⟨%d, %d, "%s", "%s"⟩' % (e["p"], e["count"], e["module"], e["name"])
    else:
        def lit(e):
            return '⟨%d, %d, "%s", "%s"⟩' % (e["p"], e["count"], "StewardGen/ledger_compute.py",
                                              f"ledger-{L}.json p{e['p']}")

    # 4. derived quantities
    n = len(entries)
    eval_primes = sorted(set(ps) | {SPOT})
    k = offset_k(a, eval_primes)
    N = L[:-2] if L.endswith("a1") else L       # E143Points, E37Points, ... (the reference's name form)
    x = {"L": L, "EQ": eq_display(a), "F": f_display(a), "N": N, "NC": commas(n),
         "PLO": ps[0], "PHI": ps[-1], "LSHA": lsha, "ISHA": isha, "WSHA": wsha, "LEAN": LEAN}
    lhs_y = "y²" + (cf(a[2], "y") if a[2] else "")
    s3 = a[2] * a[2]
    x.update(LHS=lhs_y,
             Z=("2y" if a[2] == 0 else "2y" + cf(a[2], "")),
             ZC=("4c" if s3 == 0 else f"{s3} + 4c"),
             ZF=("4·f(x)" if s3 == 0 else f"{s3} + 4·f(x)"),
             FBODY=fmod_body(a, k), DARG=disc_arg(a), BLHS=brute_lhs(a),
             ZEQ=lean_zmod_eq(a), P1=ps[0], P2=ps[1])
    if L == GENESIS:
        x["SRC"] = "the tree the ledger was extracted from"
    else:
        x["SRC"] = "the instrument that computed the ledger"

    files = {}
    chunks, nc = chunk_files(L, entries, lit)
    files.update(chunks)
    cc, nsmall = crosscheck_file(L, entries, lit)
    files[f"StewardHasse{L}/CrossCheck.lean"] = cc
    files[f"StewardHasse{L}/Verify.lean"] = verify_file(L, nc, n)
    files[f"StewardHasse{L}.lean"] = root_file(L, nc)
    files["lakefile.lean"] = T(LAKEFILE, L=L)
    files["lean-toolchain"] = LEAN + "\n"
    files["lake-manifest.json"] = manifest_file(L)
    files[f"StewardHasse{L}/Recount.lean"] = T(RECOUNT, **{k_: x[k_] for k_ in
        ("L", "SRC", "EQ", "LHS", "F", "Z", "ZC", "ZF", "FBODY", "DARG", "BLHS")})
    files[f"StewardHasse{L}/Curve.lean"] = T(CURVE, **{k_: x[k_] for k_ in ("L", "EQ", "N", "ZEQ", "P1", "P2")})

    rp = dict(L=L, NCH=f"{nc:02d}", NC=x["NC"], N=n)
    if L == GENESIS:
        rp.update(SRC="the source tree and nothing from the formalize tree",
                  CUSTDOC="source module and statement name in clones/143 at the pinned\n    head",
                  VERB="extracted",
                  MODDOC="Source module (repo-relative path in clones/143).",
                  NAMEDOC="Source statement name.")
        rpara = T(RECOUNT_PARA, **rp)
        files[f"StewardHasse{L}/Ledger.lean"] = T(LEDGER_GENESIS, L=L, EQ=x["EQ"], NC=x["NC"], PLO=x["PLO"],
                                                    PHI=x["PHI"], LSHA=lsha, ISHA=isha, WSHA=wsha,
                                                    RECOUNTPARA=rpara)
    else:
        rp.update(SRC="the instrument that computed the ledger",
                  CUSTDOC="the computing instrument and the ledger file\n    it is banked in",
                  VERB="computed by and banked",
                  MODDOC="The instrument that computed the count (repo-relative path).",
                  NAMEDOC="The ledger file the count is banked in, and the prime.")
        rpara = T(RECOUNT_PARA, **rp)
        if excl:
            excl_tail = f", excluding the in-range bad prime{'s' if len(excl) > 1 else ''} {', '.join(map(str, excl))}"
            excl_para = (f"Bad prime{'s' if len(excl) > 1 else ''} inside the range "
                         f"({', '.join(map(str, excl))}) {'are' if len(excl) > 1 else 'is'} EXCLUDED from this count\n"
                         "ledger, as the banked ledger file records in its header: a bad prime belongs to\n"
                         "the curve's local-data brick, not to the primeset."
                         + ("" if len(bad) == len(excl) else
                            f" The other bad primes lie\nbelow {PMIN}, outside the range."))
        else:
            excl_tail = ""
            excl_para = (f"All of them lie below {PMIN}, outside the range, so nothing in the range is\n"
                         "excluded.")
        files[f"StewardHasse{L}/Ledger.lean"] = T(LEDGER_COMPUTED, L=L, EQ=x["EQ"], AINVS=str(a), NC=x["NC"],
                                                    PLO=x["PLO"], PHI=x["PHI"], EXCLTAIL=excl_tail, ISHA=isha,
                                                    LSHA=lsha, BAD=", ".join(map(str, bad)), BADS=("The bad primes" if len(bad) > 1 else "The bad prime"),
                                                    EXCLPARA=excl_para, RECOUNTPARA=rpara)
        x["EXCLTAIL"] = excl_tail
    note = ("\nEmitted by `StewardGen/emit_tree.py` (branch `steward-count-bsd`); `sh gate.sh` is this\n"
            "tree's gate. EMISSION.txt lists every file's sha256 and the tree hash.\n")
    if L == GENESIS:
        files["README.md"] = T(README_GENESIS, L=L, EQA=x["EQ"].split(" = ")[0] + " =", EQB=x["EQ"].split(" = ")[1], NC=x["NC"], PLO=x["PLO"], PHI=x["PHI"],
                               NCH=f"{nc:02d}", EMITNOTE=note)
    else:
        files["README.md"] = T(README_COMPUTED, L=L, EQA=x["EQ"].split(" = ")[0] + " =", EQB=x["EQ"].split(" = ")[1], NC=x["NC"], PLO=x["PLO"], PHI=x["PHI"],
                               EXCLTAIL=x["EXCLTAIL"], NCH=f"{nc:02d}", EMITNOTE=note)
    files["AxiomCheck.lean"] = T(AXIOMCHECK, L=L)
    files["gate.sh"] = T(GATE, L=L, LEAN=LEAN, LSHA=lsha, ISHA=isha)

    nb = nc
    if layout == "v2":
        for rel in [r for r in files if re.match(rf"StewardHasse{L}/Chunk\d+\.lean$", r)]:
            del files[rel]
        files.update(prime_files_v2(L, entries))
        bundles, nb = bundle_files_v2(L, entries, lit)
        files.update(bundles)
        files[f"StewardHasse{L}/Verify.lean"] = verify_file_v2(L, nb, n)
        files[f"StewardHasse{L}.lean"] = root_file_v2(L, entries, nb)
        NB = f"{nb:02d}"
        led = f"StewardHasse{L}/Ledger.lean"
        pairs = [(f"""The per-prime theorems (one kernel computation per prime,
`decide +kernel`; Chunk01–Chunk{nc:02d}) prove the recount equal to the
count at every prime; each chunk assembles its primes into an `all`
theorem, and Verify.lean assembles those into `ledger_recount` over""",
                  f"""The per-prime theorems (one kernel computation per prime,
`decide +kernel`, each in its own module Prime<p>.lean: one prime per
module by measured necessity, as each prime module's header records)
prove the recount equal to the count at every prime; each bundle
(Bundle01–Bundle{NB}, at most 16 consecutive entries) assembles its
primes into an `all` theorem without re-running any decide, and
Verify.lean assembles those into `ledger_recount` over""")]
        if L != GENESIS:
            pairs.append(("""stay COMPUTED: the kernel decide in each chunk is the verdict on each
one, and a wrong value fails its chunk loudly, never silently.""",
                          """stay COMPUTED: the kernel decide in each prime module is the verdict
on each one, and a wrong value fails its module loudly, never silently."""))
        files[led] = v2_text(files[led], pairs, led)
        rpairs = [(f"(`StewardHasse{L}/Ledger.lean`, `Chunk01`–`Chunk{nc:02d}`)",
                   f"(`StewardHasse{L}/Ledger.lean`, `Bundle01`–`Bundle{NB}`, one\n  `Prime<p>.lean` per entry)"),
                  ("`Verify.lean` assembles the chunk theorems into", "`Verify.lean` assembles the bundle theorems into")]
        if L != GENESIS:
            rpairs.append(("Values are COMPUTED; the kernel decide in each chunk is the verdict.",
                           "Values are COMPUTED; the kernel decide in each prime module is the\n  verdict."))
        files["README.md"] = v2_text(files["README.md"], rpairs, "README.md")
        gpairs = [("every chunk entry against the banked ledger file.",
                   "every bundle entry and prime theorem against the banked ledger."),
                  ('chunks = sorted(glob.glob("StewardHasse%s/Chunk*.lean" % L))',
                   'chunks = sorted(glob.glob("StewardHasse%s/Bundle*.lean" % L))'),
                  ('print("chunk entries: %d in %d chunks; banked: %d; equal: %s"',
                   'print("bundle entries: %d in %d bundles; banked: %d; equal: %s"'),
                  ("ok &= (emitted == banked)\n",
                   """ok &= (emitted == banked)
pt, multi = [], []
for f in sorted(glob.glob("StewardHasse%s/Prime*.lean" % L)):
    src = open(f, encoding="utf-8").read()
    ms = re.findall(r"theorem prime(\\d+)_recount : decide \\(recount (\\d+) = (\\d+)\\) = true", src)
    if len(ms) != 1 or ms[0][0] != ms[0][1] or len(re.findall(r"decide \\+kernel", src)) != 1:
        multi.append(f)
    pt += [(int(p), int(c)) for _, p, c in ms]
pt.sort()
print("prime modules: %d; each states one prime with one decide: %s; statements equal the bank: %s" % (len(pt), not multi, pt == sorted(banked)))
ok &= (not multi) and pt == sorted(banked)
""")]
        files["gate.sh"] = v2_text(files["gate.sh"], gpairs, "gate.sh")

    # 5. emission record (deterministic; lists every other file's hash and the tree hash)
    lines = []
    for rel in sorted(files):
        lines.append(f"{hashlib.sha256(files[rel].encode('utf-8')).hexdigest()}  {rel}")
    tree = hashlib.sha256(("\n".join(lines) + "\n").encode("utf-8")).hexdigest()
    rec = [f"EMISSION — Steward Hasse {L}",
           f"emitter: StewardGen/emit_tree.py (sha256 {sha(os.path.abspath(__file__))})",
           f"ledger: StewardGen/ledgers/ledger-{L}.json (sha256 {lsha}), {n} entries, primes {ps[0]}..{ps[-1]}",
           f"instrument: StewardGen/ledger_compute.py (sha256 {isha}); recomputed {n}/{n}, equal",
           f"a-invariants: {a}; bad primes {bad}; excluded in range {excl}",
           f"Nat offset K in fMod: {k} (least K with K*p >= largest negative part, at every evaluated prime)",
           (f"chunks: {nc} (size <= {SIZE}); cross-check primes <= {XCHECK_MAX}: {nsmall}; spot prime {SPOT}" if layout == "v1" else
            f"layout: v2 (one Prime<p>.lean per entry: {n} prime modules; {nb} bundles of <= {SIZE}, assembly only); "
            f"cross-check primes <= {XCHECK_MAX}: {nsmall}; spot prime {SPOT}"),
           f"custody strings: " + ("Genesis (reference-143a1/work/ledger.json, sha256 " + wsha + ")" if L == GENESIS
                                   else "instrument + ledger file"),
           f"files: {len(files)} (this record excluded)",
           f"tree hash (sha256 of the file list below): {tree}",
           ""] + lines
    files["EMISSION.txt"] = "\n".join(rec) + "\n"

    dest = out_dir if out_dir else os.path.join(repo, f"StewardHasse{L}")
    if os.path.exists(dest):
        die(f"output {dest} exists; the emitter never writes into an old tree")
    for rel in sorted(files):
        p = os.path.join(dest, rel)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(files[rel])
    os.chmod(os.path.join(dest, "gate.sh"), 0o755)
    print(f"{L}: layout {layout}, {n} entries, " + (f"{nc} chunks" if layout == "v1" else f"{n} prime modules, {nb} bundles")
          + f", {len(files)} files, tree {tree}")


if __name__ == "__main__":
    main(sys.argv)
