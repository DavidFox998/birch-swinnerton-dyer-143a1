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

/-- **The pinned leg of the pin's own class is `0`**:
    the pinned adjust of `π` against `π` itself is `1`,
    whose residue is a square. -/
theorem BSD_legPinA_classOf_pin_Q (𝔮 : BSD_PlaceQ)
    (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮) π
      = 1) :
    BSD_legPinA_Q 𝔮 π hπ (BSD_SchaeferClassOf_Q π)
      = 0 := by
  have h1mem : (1 : BSD_SchaeferOL_Q)
      ∉ BSD_contractToL_Q 𝔮 := by
    intro h
    exact (BSD_contractToL_isMaximal_Q 𝔮).isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)
  have hpres : ((π * π ^ (-(BSD_valuationFrac_Q
        (BSD_contractToL_Q 𝔮) π)) : BSD_SchaeferL_Qˣ)
        : BSD_SchaeferL_Q)
      = ((1 : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q)
        / ((1 : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q) := by
    rw [hπ]
    simp
  have hsq : IsSquare
      (Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
          (1 : BSD_SchaeferOL_Q)
        / Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
          (1 : BSD_SchaeferOL_Q)) := by
    simp only [map_one, div_one]
    exact ⟨1, (mul_one 1).symm⟩
  rw [BSD_legPinA_classOf_of_presentation_Q 𝔮 π hπ π
    one_ne_zero one_ne_zero h1mem h1mem hpres, if_pos hsq]

/-- **Leg transport at `𝔭₁₁ᵦ`** (paired design step 1):
    two classes with the same `(δ_{Fix⊓D(𝔭₁₁ᵦ)},
    NormSq)` pair have the same pinned leg at `𝔭₁₁ᵦ`.
    At even parity this is `BSD_rows_compare_Q`; at odd
    parity both classes are first twisted by the pin
    class `[π̂₁₁ᵦ]`, which flips the parity at `𝔭₁₁ᵦ`
    and does not move the leg (the pin's own leg against
    itself is `0`). -/
theorem BSD_legPinA_elevenB_eq_of_pair_eq_Q
    (x y : BSD_SchaeferSqClasses_Q)
    (hδ : BSD_kummerDeltaOf_Q
        (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q
          (BSD_place11bA_Q).1) x
      = BSD_kummerDeltaOf_Q
        (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q
          (BSD_place11bA_Q).1) y)
    (hN : BSD_SchaeferNormSq_Q x
      = BSD_SchaeferNormSq_Q y) :
    BSD_legPinA_Q BSD_place11bA_Q BSD_pin11bA_Q
        BSD_pin11bA_valuationFrac_placeA_Q x
      = BSD_legPinA_Q BSD_place11bA_Q BSD_pin11bA_Q
        BSD_pin11bA_valuationFrac_placeA_Q y := by
  classical
  by_cases hx : Even (BSD_valuationParity_Q
      (BSD_contractToL_Q BSD_place11bA_Q) x)
  · exact (BSD_rows_compare_Q BSD_place11bA_Q
      BSD_pin11bA_Q
      BSD_pin11bA_valuationFrac_placeA_Q
      BSD_two_not_mem_contract_place11bA_Q
      x y hδ hN).2 hx
  · have hpleg : BSD_legPinA_Q BSD_place11bA_Q
        BSD_pin11bA_Q
        BSD_pin11bA_valuationFrac_placeA_Q
        (BSD_SchaeferClassOf_Q BSD_pin11bA_Q) = 0 :=
      BSD_legPinA_classOf_pin_Q _ _ _
    have hlegx : BSD_legPinA_Q BSD_place11bA_Q
        BSD_pin11bA_Q
        BSD_pin11bA_valuationFrac_placeA_Q
        (x * BSD_SchaeferClassOf_Q BSD_pin11bA_Q)
      = BSD_legPinA_Q BSD_place11bA_Q BSD_pin11bA_Q
        BSD_pin11bA_valuationFrac_placeA_Q x := by
      rw [BSD_legPinA_add_Q, hpleg, add_zero]
    have hlegy : BSD_legPinA_Q BSD_place11bA_Q
        BSD_pin11bA_Q
        BSD_pin11bA_valuationFrac_placeA_Q
        (y * BSD_SchaeferClassOf_Q BSD_pin11bA_Q)
      = BSD_legPinA_Q BSD_place11bA_Q BSD_pin11bA_Q
        BSD_pin11bA_valuationFrac_placeA_Q y := by
      rw [BSD_legPinA_add_Q, hpleg, add_zero]
    have hδ' : BSD_kummerDeltaOf_Q
        (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q
          (BSD_place11bA_Q).1)
        (x * BSD_SchaeferClassOf_Q BSD_pin11bA_Q)
      = BSD_kummerDeltaOf_Q
        (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q
          (BSD_place11bA_Q).1)
        (y * BSD_SchaeferClassOf_Q BSD_pin11bA_Q) := by
      rw [map_mul, map_mul, hδ]
    have hN' : BSD_SchaeferNormSq_Q
        (x * BSD_SchaeferClassOf_Q BSD_pin11bA_Q)
      = BSD_SchaeferNormSq_Q
        (y * BSD_SchaeferClassOf_Q BSD_pin11bA_Q) := by
      rw [map_mul, map_mul, hN]
    have hpp : ¬ Even (BSD_valuationParity_Q
        (BSD_contractToL_Q BSD_place11bA_Q)
        (BSD_SchaeferClassOf_Q BSD_pin11bA_Q)) := by
      rw [BSD_even_valuationParity_iff_Q,
        BSD_pin11bA_valuationFrac_placeA_Q]
      intro h
      obtain ⟨r, hr⟩ := h
      omega
    have hcast : ∀ n : ℤ, ¬ Even n
        → ((n : ZMod 2)) = 1 := by
      intro n hn
      have h0 : ((n : ZMod 2)) ≠ 0 := by
        intro h0eq
        exact hn (ZMod.intCast_eq_zero_iff_even.mp h0eq)
      have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by
        decide
      rcases h01 _ with h | h
      · exact absurd h h0
      · exact h
    have hpar : Even (BSD_valuationParity_Q
        (BSD_contractToL_Q BSD_place11bA_Q)
        (x * BSD_SchaeferClassOf_Q BSD_pin11bA_Q)) := by
      rw [← ZMod.intCast_eq_zero_iff_even,
        BSD_valuationParity_mul_zmod2_Q,
        hcast _ hx, hcast _ hpp]
      decide
    have h := (BSD_rows_compare_Q BSD_place11bA_Q
      BSD_pin11bA_Q
      BSD_pin11bA_valuationFrac_placeA_Q
      BSD_two_not_mem_contract_place11bA_Q
      (x * BSD_SchaeferClassOf_Q BSD_pin11bA_Q)
      (y * BSD_SchaeferClassOf_Q BSD_pin11bA_Q)
      hδ' hN').2 hpar
    rwa [hlegx, hlegy] at h

end Towers.BSD
