import Towers.BSD.BSD_SchaeferBplusBetaAssembly
import Towers.BSD.BSD_SchaeferBplusNuLeg
import Towers.BSD.BSD_SchaeferACoreCriteria
import Towers.BSD.BSD_SchaeferACoreRows
import Towers.BSD.BSD_SchaeferSUnitGen

/-!
# (d) BUILD, paired re-scope — `BSD_SchaeferBplusBetaPaired`

The paired-place re-scope of (d)'s headline
(DESIGN-PAIRED-RECORD-2026-12-27): the assembly
`BSD_LambdaStarPin_comparison_of_sign_Q` consumes the
false per-place hypothesis `hSign` (GEN-SIGN,
BUILD-GENSIGN-RECORD-2026-12-27); the re-scope replaces
it by the two pair sums, by rational prime:

  (P13) legPinA_13a (Φ c) + legPinA_13b (Φ c) = 0,
  (P11) legPinA_11a (Φ c) + legPinA_11b (Φ c) = 0,

with both pair conditions discharged inside (d), so the
re-scoped headline keeps the consumer signature
`(hS) (c) (hc)` of the conditional assembly.

This module lands the parts of the re-scope that close
from landed machinery:

* Part 1: (P13) in full, and the `11a` half of (P11) —
  both are A1's residue-norm character formulas
  (`BSD_legPinA_normSq_thirteenA_Q`,
  `BSD_legPinA_normSq_elevenA_Q`) evaluated at
  `NormSq (Φ c) = 1` (`BSD_normSq_comparison_Q`).
* Part 2: leg transport at `𝔭₁₁ᵦ` — the pinned leg at
  `11b` is a function of the `(δ_{Fix⊓D}, NormSq)` pair
  (design step 1 for the `11b` discharge).

The remaining socket is the `11b` base case
(design step 2): the evaluation
`legPinA_11b (Φ c) = 0` from `hc` at `𝔭₁₁ᵦ`.  It is
NOT discharged in this module; see
BUILD-PAIRED-RECORD-2026-12-27 for the exact
obstruction.  The re-scoped headline is therefore not
stated here.
-/

namespace Towers.BSD

/-- **(P13) for the comparison class**: the pinned legs
    of `Φ c` at the two primes above `13` cancel.  A1's
    residue-norm character formula at `𝔭₁₃ₐ`, evaluated
    at `NormSq (Φ c) = 1`: the left side is the leg of
    the trivial class. -/
theorem BSD_legPinA_thirteen_pair_comparison_Q
    (c : BSD_H1_contQ) :
    BSD_legPinA_Q BSD_place13aA_Q BSD_pin13aA_Q
        BSD_pin13aA_valuationFrac_placeA_Q
        (Additive.toMul (BSD_comparison_Q c))
      + BSD_legPinA_Q BSD_place13bA_Q BSD_pin13bA_Q
        BSD_pin13bA_valuationFrac_placeA_Q
        (Additive.toMul (BSD_comparison_Q c)) = 0 := by
  have h := BSD_legPinA_normSq_thirteenA_Q
    (Additive.toMul (BSD_comparison_Q c))
  rw [BSD_normSq_comparison_Q c,
    map_one BSD_ratClassOf_Q, BSD_legPinA_one_Q] at h
  exact h.symm

/-- **The `𝔭₁₁ₐ` leg of the comparison class
    vanishes**: A1's residue-norm character formula at
    `𝔭₁₁ₐ`, evaluated at `NormSq (Φ c) = 1`.  This is
    the `11a` half of (P11). -/
theorem BSD_legPinA_elevenA_comparison_Q
    (c : BSD_H1_contQ) :
    BSD_legPinA_Q BSD_place11aA_Q BSD_pin11aA_Q
        BSD_pin11aA_valuationFrac_placeA_Q
        (Additive.toMul (BSD_comparison_Q c)) = 0 := by
  have h := BSD_legPinA_normSq_elevenA_Q
    (Additive.toMul (BSD_comparison_Q c))
  rw [BSD_normSq_comparison_Q c,
    map_one BSD_ratClassOf_Q, BSD_legPinA_one_Q] at h
  exact h.symm

end Towers.BSD
