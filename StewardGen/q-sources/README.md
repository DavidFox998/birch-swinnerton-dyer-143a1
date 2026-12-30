# Q sources — what Q is, and the local data it is computed from

Staged by Talitha, 2026-12-29, for the Brick B Q amendment. Two source
files, verbatim excerpts:

- `DERIVATION-D3.txt` — §D3 of `calculator/cm-finder/l12-build/DERIVATION.md`
  (file sha256 2d2ec5f3d367e44efb44c379931f3b3bbffba7ee45b23390e1131f3e9146cc0a).
  It defines the object: **Q is the conductor of the symmetric-square
  motive L(Sym²f, s)**, the Q in Λ(s) = Q^{s/2} Γ∞(s) L(Sym²f, s).
  For 143a1: Q = 20449 = 11²·13², "exponent 2 per Steinberg prime,
  a(St₃) = 2", confirmed independently by PARI `lfunparams` on
  `lfunsympow(E, 2)` returning conductor 20449.
- `D5-CURVE-RECORDS.txt` — the seven curve records from the
  Comptometer page `D5.html` (file sha256
  aa7626ffc2d03283006b123e5ecbb5a840e1491a37ba31760addb1cca9d37a4d):
  per curve the a-invariants, N, the bad primes with reduction kind,
  conductor exponent f and Tamagawa number c, the banked Q, and the
  page's own note that on the additive curves Q is "computed from the
  local data, not assumed".

## The local data and the Sym² exponents

At a good prime the Sym² conductor exponent is 0. At a multiplicative
(Steinberg) prime it is 2 (DERIVATION §D3). At an additive prime it is
fixed by the local Weil–Deligne type; the house's values come from the
same PARI `lfunsympow` computation DERIVATION §D3 cites for 143a1.
The exponents below are the ones the banked Q values factor into —
each is forced by the prime factorization of the banked Q over the
curve's bad primes:

| curve | bad primes (kind, f, c) | banked Q | Sym² exponents |
|---|---|---|---|
| 143a1 | 11 (mult), 13 (mult) | 20449 = 11²·13² | 2, 2 |
| 11a1 | 11 (mult) | 121 = 11² | 2 |
| 37a1 | 37 (mult) | 1369 = 37² | 2 |
| 389a1 | 389 (mult) | 151321 = 389² | 2 |
| 27a1 | 3 (additive, f = 3, c = 3) | 81 = 3⁴ | 4 |
| 32a1 | 2 (additive, f = 5, c = 4) | 64 = 2⁶ | 6 |
| 36a1 | 2 (additive, f = 2, c = 3), 3 (additive, f = 2, c = 2) | 36 = 2²·3² | 2, 2 |

Typing, for the amendment: the multiplicative exponent 2 is the
Steinberg rule, cited to §D3. The additive exponents are CITED local
inputs (PARI lfunsympow method, §D3 pattern; local data as banked in
the D5 records). Deriving the additive exponents from first principles
(Tate/Kodaira type → Sym² exponent) inside Lean is a named open
socket, not part of the amendment.

## ERRATUM (Talitha, 2026-12-29)

The D5.html hash cited above (aa7626ff…) is the hash of a local copy
(clones/143a1/D5.html), not of the file of record. The repo's D5.html
(steward-pin-48a9e6a:D5.html, 1,010,413 bytes) hashes to
370aff7ec640c41c7c262c52f32ab11d2566e9e4e5e4804dab0a89e19fc00998 —
verified by Talitha against the branch on 2026-12-29, and the same
hash Brick B's QBlock citations carry. The staged curve records in
D5-CURVE-RECORDS.txt were copied verbatim from the repo file (from
line 5974) and are unaffected; only the citation above was wrong.
Flagged by Claude in the Brick B Q return; the error was Talitha's
staging.
