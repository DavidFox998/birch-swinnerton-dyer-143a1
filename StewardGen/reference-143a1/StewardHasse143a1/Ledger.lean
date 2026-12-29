/-!
# The ledger — Steward Hasse 143a1

## Custody header (this file answers a stranger without any other document)

**What was counted.** The affine point counts #E(F_p) of the elliptic
curve E : y² + y = x³ − x² − x − 2 (Cremona label 143a1), one entry per
prime, 1,223 entries, primes 17 .. 9973. Each entry carries the prime,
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

**The recount.** `StewardHasse143a1.Recount.recount` — a self-contained
character sum (Euler's criterion; see Recount.lean). It imports nothing
from the source tree and nothing from the formalize tree; Mathlib
enters this project only in Curve.lean, where the curve is stated over
ZMod p and tied to the count at the smallest primes. The per-prime theorems (one kernel computation per prime,
`decide +kernel`; Chunk01–Chunk39) prove the recount equal to the
count at every prime; each chunk assembles its primes into an `all`
theorem, and Verify.lean assembles those into `ledger_recount` over
all 1,223 entries and pins `ledger_length = 1223`. Verify.lean also proves the fast recount equal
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
    line (source module and statement name in clones/143 at the pinned
    head) the count was extracted from. -/
structure Entry where
  /-- The prime. -/
  p : Nat
  /-- The affine point count #E(F_p). -/
  count : Nat
  /-- Source module (repo-relative path in clones/143). -/
  module : String
  /-- Source statement name. -/
  name : String
  deriving Repr, DecidableEq
