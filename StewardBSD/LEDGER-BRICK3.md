# Steward Count BSD — Brick 3: the Kummer/descent ledger (E = 143a1)

**Custody.**
- Source of truth: the repo `DavidFox998/birch-swinnerton-dyer-143a1`, branch `steward-pin-48a9e6a` @ `138c826d`.
- The tree (`4cfbacc9…`, 942 blobs) and the descent blob (`995744bc…`) were verified. Brick 2's nine files were
  re-hashed: 9/9.
- The six files Brick 3 cites are hashed in the PINS Brick 3 addendum, which was written before any Brick 3 code.

**Recount.** Lean 4 v4.12.0 core only, with no house imports and no Mathlib. Every value is a kernel-checked
finite computation (`decide`, or `kernel_decide` where the elaborator's recursion limit stops `decide`; the
kernel evaluates the decision in full either way). native_decide appears nowhere.

**Types.** PROVED = checked here exactly. MEASURED = an outside measurement, never upgraded. CITED = a house fact
used but not recounted.

| id | object | value as recounted | type | house source (pin 138c826d) | steward theorem |
|---|---|---|---|---|---|
| B3-A1 | the ten rows | masks 4, 2, 56, 83 / 8, 103, 16 / 32, 26, 38 = the house's ten row vectors, bit for bit | PROVED | BSD_SchaeferLocalCondI.lean:58–68 | B3A1_rows_as_vectors |
| B3-A2 | **cert kernel** | over all 128 vectors, the rows kill exactly {0, 65} | PROVED | BSD_SchaeferF2Assembly.lean:48 (BSD_localRows_kernel_Q) | B3A2_cert_kernel |
| B3-B1 | the class 65 | 65 = U₀ + U₆ = [(−1)·π₁₃ᵦ]; 16 − θ = (−1)·π₁₃ᵦ·w², so CoordHom 65 = [16 − θ] | PROVED | F2Assembly.lean:200–227 | B3B1_65_is_sixteen |
| B3-B2 | **Φ-image** | {0, CoordHom 65} | CITED (cohomological; B3-A2 and B3-B1 are its arithmetic content) | BSD_SchaeferPhi*, B-L4 | — |
| B3-C1 | the basis on 1, ε, ε² | U = [−1, ε, 1−ε, −1+2ε, 2+ε², 1−2ε+2ε², −1+6ε−2ε²] | PROVED | BSD_SchaeferSpan.lean (cert order) | B3C1_coords |
| B3-C2 | residue row at 𝔭₁₁ᵦ (θ ↦ 4) | 10, 3, 9, 5, (0), 2, 10, equal to the house's §R row | PROVED | BplusG1.lean:424–426 | B3C2_row11b |
| B3-F | the residue field at 𝔭₁₃ᵦ | X³−X²+X+1 ≡ (X−11)(X²+10X+7) mod 13; the quadratic has no root; π₁₃ᵦ ≡ 0 | PROVED | — | B3F_13b_field |
| B3-D1 | unit parts | nonzero at all four primes, for all 128 vectors | PROVED | BplusG1.lean:158 (valuation 0) | B3D1_units_nonzero |
| B3-D2 | **span table** | Λ\*_pin(P(e)) = e 1 on **128/128** | PROVED | BplusG1.lean:1564 (BSD_LambdaStarPin_eq_coord_one_Q) | B3D2_span_table |
| B3-D3 | **masks 3 and 66** | Λ\* = 1 on both | PROVED (value); "genuine global classes" CITED | BSD_SchaeferFinal11b.lean:23 | B3D3_masks |
| B3-E1 | unit-part residues 8 and 3 (Brick 2 L4e) | against the pin −π₁₁ᵦ, the unit part of [π₁₁ᵦ] is −1 ≡ 10 (nonsquare) and of [−π₁₁ᵦ] is 1 (square). The house's 8 = 10·3 and 3 = 1·3 differ only by the square 3 = 5², a change of representative. Same verdicts | PROVED | BplusG1.lean:317–320 | B3E1_pin11b |
| B3-Q1 | **Q(143a1)** | 20,449 = 11²·13² = 143² | value MEASURED (PARI lfunsympow); arithmetic PROVED | calculator/cm-finder/l12-build/DERIVATION.md:99–101 | B3Q1_conductor_arith |
| B3-N1 | non-vacuity | a single leg is not e 1; the rows do not kill 3; Λ\*(65) = 0 | PROVED | — | B3N1 |

**The legs as computed** (transcribed from BplusG1.lean:158, 291, 314–339, 413). The leg at a prime is 0 if
P(e)·π^(−v) has a square residue and 1 otherwise, where π is the pinned uniformizer and v the valuation. Pins:
11 at 𝔭₁₁ₐ, −π₁₁ᵦ at 𝔭₁₁ᵦ, 13 at 𝔭₁₃ₐ, 13 at 𝔭₁₃ᵦ. The adjustments use Brick 2's L3c:
- π₁₁ₐ/11 = −π₁₁ᵦ⁻²;
- π₁₁ᵦ/(−π₁₁ᵦ) = −1;
- π₁₃ₐ/13 = −π₁₃ᵦ⁻¹;
- π₁₃ᵦ/13 = −π₁₃ₐ⁻¹.

Squares are decided by brute force in 𝔽₁₁, 𝔽₁₃ and 𝔽₁₆₉, with no character theory used.

**Failures filed: none.** Every recount agreed with the house. B3-E1 shows that the house's residues 8 and 3 and
Steward's 10 and 1 are the same square classes; the house values come from a different representative.

**Fences.** No finiteness claim on BSD and no Sha claim. The five B-L5 hypotheses are not touched here; they enter
at Brick 4 as named inputs.
