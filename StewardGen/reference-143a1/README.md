# Steward Hasse 143a1 — the Hasse primeset under custody

A steward brick: the affine point counts #E(F_p) of E : y² + y =
x³ − x² − x − 2 (143a1), 1,223 primes from 17 to 9973, held as a
ledger and proved again by an independent recount.

- **Ledger** (`StewardHasse143a1/Ledger.lean`, `Chunk01`–`Chunk39`):
  every entry carries its custody line — source module and statement
  name in clones/143, branch `card-pinlift-v436`, head
  a6a74c464fc544ba23a2d880e7d6f55029234151. The full custody header
  (what was counted, from where, the affine convention and the ruled
  −1 correction, what was refused and why) is the header of
  `Ledger.lean`.
- **Recount** (`StewardHasse143a1/Recount.lean`): a self-contained
  character sum (Euler's criterion), importing nothing from the source
  tree. `Verify.lean` assembles the band theorems into
  `ledger_recount` over all 1,223 entries and cross-checks the fast
  recount against direct enumeration at every ledger prime ≤ 200 and
  at 499.
- **Pin**: Lean `leanprover/lean4:v4.36.0`, Mathlib rev
  fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (used only in `Curve.lean`,
  where the curve is stated over `ZMod p`).

Gates: build exit 0 · no `sorry` · `#print axioms` trio-only on the
recount theorems · no `native_decide` anywhere. Local commits only;
not pushed, not minted (mint is a separate word).

Record: `STEWARD-HASSE-RECORD-2026-12-28.md` in the landing-B-L5 bank
(`~/workspace/bsd-consolidation/referee-audit-2026-12-19/landing-B-L5/`).
