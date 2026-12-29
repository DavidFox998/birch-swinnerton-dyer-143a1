import Towers.BSD.BSD_SchaeferACoreSigned
import Towers.BSD.BSD_SchaeferPlaceId
import Towers.BSD.BSD_SchaeferSUnitGen
import Towers.BSD.BSD_SchaeferSUnitPrimes
import Towers.BSD.BSD_SchaeferSplitCriterion
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace Towers.BSD

/-! # (A)-core ROW COMPLETION, infrastructure
    portion: the pinned (par, leg) bit calculus
    and the ν-par relations

FIRE 2 of the BOARD CLEARANCE T-MEP (2026-12-25
07:29 PST); the full row completion (A-SIGNED
α/β) was priced in the approved band
1,200–2,000.  Record: READOUT-RECORD-2026-12-24
§R1-SIGNED (the corrected (A-SIGNED) form +
resume point (1)), §R1-η.5, §FIRE2.

## What is in this file

The infrastructure named at §R1-η.5 as NOT in
tree, on which the signed criteria rest:

(1) The pinned leg package: Λ* in the pinned
form of David's ruling (T-MEP 2026-12-25 07:35,
§J.7-CONT).  The tree leg of
`BSD_SchaeferSplitCriterion` is NOT used for Λ*:
its diagonal values are uniformizer-choice
dependent (§J.7 FIRE-3 STOP).  Pins:
`π̂₁₁ₐ = (11 : L)`, `π̂₁₁ᵦ = (−π₁₁ᵦ : L)`,
`π̂₁₃ₐ = π̂₁₃ᵦ = (13 : L)`; places are the same
`Classical.choose` terms as the (B+) module's,
so the tail's agreement is definitional.  The
pinned unit part is characterized against ANY
presentation of the pinned adjust
(`BSD_unitPartPinA_eq_of_presentation_Q`) — the
agreement tool for the tail.

(2) The bit calculus on general classes:
representatives multiply up to squares
(`BSD_classRep_mulA_Q`); the pinned adjust and
the pinned unit part multiply up to squares
(`BSD_unitAdjustPinA_mul_Q`,
`BSD_unitPartPinA_mul_sq_Q`); squareness of a
product in a finite field is the equivalence of
the squarenesses (`BSD_isSquare_mul_iff_finA_Q`,
via the quadratic character); hence the pinned
leg and Λ*_pin are additive on classes
(`BSD_legPinA_add_Q`, `BSD_LambdaStarPinA_add_Q`).

(3) The ν relations, par forms, as class
statements: `v₁₁(N x) = par₁₁ₐ(x) + par₁₁ᵦ(x)`
and `v₁₃(N x) = par₁₃ₐ(x) + 2·par₁₃ᵦ(x)`, for
the canonical representative of the descended
norm class (`BSD_padicValRat_normSq_elevenA_Q`,
`BSD_padicValRat_normSq_thirteenA_Q`), from
`BSD_factorization_norm_Q` and the two-prime
support computations.

## What is NOT in this file (the resume point,
## named)

(D) The component-sign transport criteria at
general (δ, NormSq): reading the (par, leg)
rows of a general class off its
`δ_{Fix⊓D}`-class at general δ and general
NormSq — including the even-parity bridge
(pinned unit part vs `BSD_unitPart_Q`
squareness at even parity) and the ν-leg
forms.  (E) The evaluation of `∏ discr` and of
`NormSq(Ψ)` in the criteria, the rows of the
discrepancy class `z = Φ c/Ψ`, and the assembly
(A-SIGNED α/β).  (A)-core is therefore NOT
complete at this landing; this file is its
infrastructure portion, landed gated.  The
tail (mem pair, S-G5/S-G4, site 2) additionally
waits on (B+), not landed in tree at this
landing (head `3eff052`).

S-vanishing is nowhere used (the sign is
CARRIED); per-generator resSq is nowhere used;
(A-gen) is nowhere restated.  (BRIDGE) is not
consumed and is not described as discharged.
(A10)-at-cut is not consumed at this joint.
No finiteness / Sel² = 0 / Ш[2] = 0 claim.
(hγ) state, exact: held at (★), carried as a
named hypothesis in {SUnitGen, (hγ),
(A10)-at-cut}, NOT discharged.
-/

/-! ## The four chosen places (A-suffixed names;
    the choose terms are the SAME
    `Classical.choose` of the same existence lemmas
    as the (B+) module's places, so the tail's
    agreement is definitional). -/

/-- A chosen place of `ℚ̄` above `𝔭₁₁ₐ`. -/
noncomputable def BSD_place11aA_Q : BSD_PlaceQ :=
  Classical.choose BSD_exists_place_over_pi11aO_Q

theorem BSD_place11aA_contract_Q :
    BSD_contractToL_Q BSD_place11aA_Q
      = Ideal.span {BSD_SchaeferPi11aO_Q} :=
  Classical.choose_spec BSD_exists_place_over_pi11aO_Q

/-- A chosen place of `ℚ̄` above `𝔭₁₁ᵦ`. -/
noncomputable def BSD_place11bA_Q : BSD_PlaceQ :=
  Classical.choose BSD_exists_place_over_pi11bO_Q

theorem BSD_place11bA_contract_Q :
    BSD_contractToL_Q BSD_place11bA_Q
      = Ideal.span {BSD_SchaeferPi11bO_Q} :=
  Classical.choose_spec BSD_exists_place_over_pi11bO_Q

/-- A chosen place of `ℚ̄` above `𝔭₁₃ₐ`. -/
noncomputable def BSD_place13aA_Q : BSD_PlaceQ :=
  Classical.choose BSD_exists_place_over_pi13aO_Q

theorem BSD_place13aA_contract_Q :
    BSD_contractToL_Q BSD_place13aA_Q
      = Ideal.span {BSD_SchaeferPi13aO_Q} :=
  Classical.choose_spec BSD_exists_place_over_pi13aO_Q

/-- A chosen place of `ℚ̄` above `𝔭₁₃ᵦ`. -/
noncomputable def BSD_place13bA_Q : BSD_PlaceQ :=
  Classical.choose BSD_exists_place_over_pi13bO_Q

theorem BSD_place13bA_contract_Q :
    BSD_contractToL_Q BSD_place13bA_Q
      = Ideal.span {BSD_SchaeferPi13bO_Q} :=
  Classical.choose_spec BSD_exists_place_over_pi13bO_Q

/-! ## Distinctness of the two primes over `11`
    and over `13` (for the factorization
    evaluations). -/

/-! ## The pinned uniformizers (David's ruling,
    T-MEP 2026-12-25 07:35, §J.7-CONT: the pins are
    `11` at `𝔭₁₁ₐ`, `-π₁₁ᵦ` at `𝔭₁₁ᵦ`, `13` at
    `𝔭₁₃ₐ` and at `𝔭₁₃ᵦ`, as units of `L`). -/

/-- The pinned uniformizer at `𝔭₁₁ₐ`: `(11 : L)`. -/
noncomputable def BSD_pin11aA_Q : BSD_SchaeferL_Qˣ :=
  Units.mk0 (11 : BSD_SchaeferL_Q) (by norm_num)

/-- The pinned uniformizer at `𝔭₁₁ᵦ`: `-π₁₁ᵦ`. -/
noncomputable def BSD_pin11bA_Q : BSD_SchaeferL_Qˣ :=
  Units.mk0 (-(BSD_SchaeferPi11bO_Q
      : BSD_SchaeferL_Q))
    (neg_ne_zero.mpr (BSD_OL_coe_ne_zero_Q
      BSD_SchaeferPi11bO_ne_zero_Q))

/-- The pinned uniformizer at `𝔭₁₃ₐ`: `(13 : L)`. -/
noncomputable def BSD_pin13aA_Q : BSD_SchaeferL_Qˣ :=
  Units.mk0 (13 : BSD_SchaeferL_Q) (by norm_num)

/-- The pinned uniformizer at `𝔭₁₃ᵦ`: `(13 : L)`. -/
noncomputable def BSD_pin13bA_Q : BSD_SchaeferL_Qˣ :=
  Units.mk0 (13 : BSD_SchaeferL_Q) (by norm_num)

/-- The pin at `𝔭₁₁ₐ` has fractional valuation
    `1` at `𝔭₁₁ₐ` (from `(11) = 𝔭₁₁ₐ · 𝔭₁₁ᵦ²`). -/
theorem BSD_valuationFrac_pin11aA_Q :
    BSD_valuationFrac_Q
        (Ideal.span {BSD_SchaeferPi11aO_Q})
        BSD_pin11aA_Q = 1 := by
  have h := BSD_valuationFrac_coeUnit_Q
    (Ideal.span {BSD_SchaeferPi11aO_Q})
    (z := (11 : BSD_SchaeferOL_Q)) (by norm_num)
    BSD_pin11aA_Q (by
      show (BSD_pin11aA_Q : BSD_SchaeferL_Q)
        = ((11 : BSD_SchaeferOL_Q)
          : BSD_SchaeferL_Q)
      simp only [BSD_pin11aA_Q, Units.val_mk0]
      exact_mod_cast rfl)
  rw [h, BSD_SchaeferFactorization_eleven_Q,
    Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne
      BSD_span_pi11aO_ne_pi11bO_Q, add_zero]
  norm_num

/-- The pin at `𝔭₁₁ᵦ` has fractional valuation
    `1` at `𝔭₁₁ᵦ`. -/
theorem BSD_valuationFrac_pin11bA_Q :
    BSD_valuationFrac_Q
        (Ideal.span {BSD_SchaeferPi11bO_Q})
        BSD_pin11bA_Q = 1 := by
  have h := BSD_valuationFrac_coeUnit_Q
    (Ideal.span {BSD_SchaeferPi11bO_Q})
    (z := -BSD_SchaeferPi11bO_Q)
    (neg_ne_zero.mpr BSD_SchaeferPi11bO_ne_zero_Q)
    BSD_pin11bA_Q (by
      show (BSD_pin11bA_Q : BSD_SchaeferL_Q)
        = ((-BSD_SchaeferPi11bO_Q)
          : BSD_SchaeferL_Q)
      simp only [BSD_pin11bA_Q, Units.val_mk0])
  rw [h]
  have hspan : Ideal.span {-BSD_SchaeferPi11bO_Q}
      = Ideal.span {BSD_SchaeferPi11bO_Q} :=
    Ideal.span_singleton_neg _
  rw [hspan, BSD_SchaeferFactorization_pi11bO_Q,
    Finsupp.single_eq_same]
  norm_num

/-- The pin at `𝔭₁₃ₐ` has fractional valuation
    `1` at `𝔭₁₃ₐ` (from `(13) = 𝔭₁₃ₐ · 𝔭₁₃ᵦ`). -/
theorem BSD_valuationFrac_pin13aA_Q :
    BSD_valuationFrac_Q
        (Ideal.span {BSD_SchaeferPi13aO_Q})
        BSD_pin13aA_Q = 1 := by
  have h := BSD_valuationFrac_coeUnit_Q
    (Ideal.span {BSD_SchaeferPi13aO_Q})
    (z := (13 : BSD_SchaeferOL_Q)) (by norm_num)
    BSD_pin13aA_Q (by
      show (BSD_pin13aA_Q : BSD_SchaeferL_Q)
        = ((13 : BSD_SchaeferOL_Q)
          : BSD_SchaeferL_Q)
      simp only [BSD_pin13aA_Q, Units.val_mk0]
      exact_mod_cast rfl)
  rw [h, BSD_SchaeferFactorization_thirteen_Q,
    Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne
      BSD_span_pi13aO_ne_pi13bO_Q, add_zero]
  norm_num

/-- The pin at `𝔭₁₃ᵦ` has fractional valuation
    `1` at `𝔭₁₃ᵦ`. -/
theorem BSD_valuationFrac_pin13bA_Q :
    BSD_valuationFrac_Q
        (Ideal.span {BSD_SchaeferPi13bO_Q})
        BSD_pin13bA_Q = 1 := by
  have h := BSD_valuationFrac_coeUnit_Q
    (Ideal.span {BSD_SchaeferPi13bO_Q})
    (z := (13 : BSD_SchaeferOL_Q)) (by norm_num)
    BSD_pin13bA_Q (by
      show (BSD_pin13bA_Q : BSD_SchaeferL_Q)
        = ((13 : BSD_SchaeferOL_Q)
          : BSD_SchaeferL_Q)
      simp only [BSD_pin13bA_Q, Units.val_mk0]
      exact_mod_cast rfl)
  rw [h, BSD_SchaeferFactorization_thirteen_Q,
    Finsupp.add_apply,
    Finsupp.single_eq_of_ne (Ne.symm
      BSD_span_pi13aO_ne_pi13bO_Q),
    Finsupp.single_eq_same, zero_add]
  norm_num

/-! ## The pinned adjust, unit part, leg, Λ* -/

/-- **The pinned adjusted representative**: the
    class representative divided by the parity
    power of the pinned uniformizer `π` (the
    pinned form of `BSD_unitAdjust_Q`, with the
    pin in place of the chosen uniformizer). -/
noncomputable def BSD_unitAdjustPinA_Q
    (𝔮 : BSD_PlaceQ) (π : BSD_SchaeferL_Qˣ)
    (a : BSD_SchaeferSqClasses_Q) :
    BSD_SchaeferL_Qˣ :=
  BSD_classRep_Q a * π
    ^ (-(BSD_valuationParity_Q
      (BSD_contractToL_Q 𝔮) a))

/-- The pinned adjusted representative has
    fractional valuation `0` at the contracted
    prime, for any pin of valuation `1`. -/
theorem BSD_valuationFrac_unitAdjustPinA_Q
    (𝔮 : BSD_PlaceQ) (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q
      (BSD_contractToL_Q 𝔮) π = 1)
    (a : BSD_SchaeferSqClasses_Q) :
    BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮)
      (BSD_unitAdjustPinA_Q 𝔮 π a) = 0 := by
  have h1 : BSD_valuationParity_Q
        (BSD_contractToL_Q 𝔮) a
      = BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮)
        (BSD_classRep_Q a) := rfl
  rw [BSD_unitAdjustPinA_Q, BSD_valuationFrac_mul_Q,
    BSD_valuationFrac_zpow_Q, hπ, ← h1]
  ring

/-- The numerator of the pinned unit-part
    presentation. -/
noncomputable def BSD_unitPartPinZA_Q
    (𝔮 : BSD_PlaceQ) (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q
      (BSD_contractToL_Q 𝔮) π = 1)
    (a : BSD_SchaeferSqClasses_Q) :
    BSD_SchaeferOL_Q :=
  Classical.choose (BSD_exists_unitRep_Q 𝔮
    (BSD_unitAdjustPinA_Q 𝔮 π a)
    (BSD_valuationFrac_unitAdjustPinA_Q 𝔮 π hπ a))

/-- The denominator of the pinned unit-part
    presentation. -/
noncomputable def BSD_unitPartPinBA_Q
    (𝔮 : BSD_PlaceQ) (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q
      (BSD_contractToL_Q 𝔮) π = 1)
    (a : BSD_SchaeferSqClasses_Q) :
    BSD_SchaeferOL_Q :=
  Classical.choose (Classical.choose_spec
    (BSD_exists_unitRep_Q 𝔮
      (BSD_unitAdjustPinA_Q 𝔮 π a)
      (BSD_valuationFrac_unitAdjustPinA_Q 𝔮 π hπ a)))

/-- The pinned unit-part presentation: the pinned
    adjusted representative is `z / b` with
    `z, b ∈ 𝓞_L` both outside the contracted
    prime. -/
theorem BSD_unitPartPin_specA_Q
    (𝔮 : BSD_PlaceQ) (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q
      (BSD_contractToL_Q 𝔮) π = 1)
    (a : BSD_SchaeferSqClasses_Q) :
    BSD_unitPartPinZA_Q 𝔮 π hπ a ≠ 0
      ∧ BSD_unitPartPinBA_Q 𝔮 π hπ a ≠ 0
      ∧ BSD_unitPartPinZA_Q 𝔮 π hπ a
        ∉ BSD_contractToL_Q 𝔮
      ∧ BSD_unitPartPinBA_Q 𝔮 π hπ a
        ∉ BSD_contractToL_Q 𝔮
      ∧ (BSD_unitAdjustPinA_Q 𝔮 π a
          : BSD_SchaeferL_Q)
        = (BSD_unitPartPinZA_Q 𝔮 π hπ a
            : BSD_SchaeferL_Q)
          / (BSD_unitPartPinBA_Q 𝔮 π hπ a
            : BSD_SchaeferL_Q) :=
  Classical.choose_spec (Classical.choose_spec
    (BSD_exists_unitRep_Q 𝔮
      (BSD_unitAdjustPinA_Q 𝔮 π a)
      (BSD_valuationFrac_unitAdjustPinA_Q 𝔮 π hπ a)))

/-- **The pinned unit part** of a square class:
    the residue in `κ(𝔮)` of the pinned adjusted
    representative (the pinned form of
    `BSD_unitPart_Q`). -/
noncomputable def BSD_unitPartPinA_Q
    (𝔮 : BSD_PlaceQ) (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q
      (BSD_contractToL_Q 𝔮) π = 1)
    (a : BSD_SchaeferSqClasses_Q) :
    BSD_SchaeferOL_Q ⧸ BSD_contractToL_Q 𝔮 :=
  Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
      (BSD_unitPartPinZA_Q 𝔮 π hπ a)
    / Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
      (BSD_unitPartPinBA_Q 𝔮 π hπ a)

/-- **Characterization of the pinned unit part**:
    it is the residue quotient of EVERY
    presentation of the pinned adjusted
    representative — so any two constructions of
    the pinned unit part (in particular this one
    and the (B+) module's) agree. -/
theorem BSD_unitPartPinA_eq_of_presentation_Q
    (𝔮 : BSD_PlaceQ) (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q
      (BSD_contractToL_Q 𝔮) π = 1)
    (a : BSD_SchaeferSqClasses_Q)
    {z b : BSD_SchaeferOL_Q} (_hz : z ≠ 0)
    (hb : b ≠ 0)
    (_hzm : z ∉ BSD_contractToL_Q 𝔮)
    (hbm : b ∉ BSD_contractToL_Q 𝔮)
    (hpres : (BSD_unitAdjustPinA_Q 𝔮 π a
        : BSD_SchaeferL_Q)
      = (z : BSD_SchaeferL_Q)
        / (b : BSD_SchaeferL_Q)) :
    BSD_unitPartPinA_Q 𝔮 π hπ a
      = Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) z
        / Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
          b := by
  obtain ⟨hZ0, hB0, hZm, hBm, hZB⟩ :=
    BSD_unitPartPin_specA_Q 𝔮 π hπ a
  have hZB' : (BSD_unitPartPinZA_Q 𝔮 π hπ a
        : BSD_SchaeferL_Q)
      * (b : BSD_SchaeferL_Q)
      = (z : BSD_SchaeferL_Q)
        * (BSD_unitPartPinBA_Q 𝔮 π hπ a
          : BSD_SchaeferL_Q) := by
    have heq : (BSD_unitPartPinZA_Q 𝔮 π hπ a
          : BSD_SchaeferL_Q)
        / (BSD_unitPartPinBA_Q 𝔮 π hπ a
          : BSD_SchaeferL_Q)
        = (z : BSD_SchaeferL_Q)
          / (b : BSD_SchaeferL_Q) := by
      rw [← hZB, hpres]
    exact (div_eq_div_iff
      (BSD_OL_coe_ne_zero_Q hB0)
      (BSD_OL_coe_ne_zero_Q hb)).mp heq
  have hOL : BSD_unitPartPinZA_Q 𝔮 π hπ a * b
      = z * BSD_unitPartPinBA_Q 𝔮 π hπ a := by
    apply BSD_SchaeferOL_ext_Q
    show ((BSD_unitPartPinZA_Q 𝔮 π hπ a * b
        : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q)
      = ((z * BSD_unitPartPinBA_Q 𝔮 π hπ a
        : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q)
    push_cast
    exact hZB'
  have hmk : Ideal.Quotient.mk
        (BSD_contractToL_Q 𝔮)
        (BSD_unitPartPinZA_Q 𝔮 π hπ a)
      * Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) b
      = Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) z
        * Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
          (BSD_unitPartPinBA_Q 𝔮 π hπ a) := by
    rw [← map_mul, ← map_mul, hOL]
  have hBne : Ideal.Quotient.mk
        (BSD_contractToL_Q 𝔮)
        (BSD_unitPartPinBA_Q 𝔮 π hπ a) ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact hBm
  have hbne : Ideal.Quotient.mk
        (BSD_contractToL_Q 𝔮) b ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact hbm
  rw [BSD_unitPartPinA_Q, div_eq_div_iff hBne hbne]
  exact hmk

/-- The pinned unit part is nonzero. -/
theorem BSD_unitPartPinA_ne_zero_Q
    (𝔮 : BSD_PlaceQ) (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q
      (BSD_contractToL_Q 𝔮) π = 1)
    (a : BSD_SchaeferSqClasses_Q) :
    BSD_unitPartPinA_Q 𝔮 π hπ a ≠ 0 := by
  obtain ⟨hZ0, hB0, hZm, hBm, -⟩ :=
    BSD_unitPartPin_specA_Q 𝔮 π hπ a
  rw [BSD_unitPartPinA_Q]
  exact div_ne_zero
    (fun h => hZm (Ideal.Quotient.eq_zero_iff_mem.mp h))
    (fun h => hBm (Ideal.Quotient.eq_zero_iff_mem.mp h))

open Classical in
/-- **The pinned leg** of a square class at a
    place, against the pinned uniformizer `π`:
    `0` if the pinned unit part is a square in
    `κ(𝔮)`, else `1` (the pinned form of
    `BSD_legAt_Q`). -/
noncomputable def BSD_legPinA_Q
    (𝔮 : BSD_PlaceQ) (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q
      (BSD_contractToL_Q 𝔮) π = 1)
    (a : BSD_SchaeferSqClasses_Q) : ZMod 2 :=
  if IsSquare (BSD_unitPartPinA_Q 𝔮 π hπ a)
    then 0 else 1

/-- The pin at `𝔭₁₁ₐ` has valuation `1` at the
    contracted prime of the chosen place above
    `𝔭₁₁ₐ`. -/
theorem BSD_pin11aA_valuationFrac_placeA_Q :
    BSD_valuationFrac_Q
        (BSD_contractToL_Q BSD_place11aA_Q)
        BSD_pin11aA_Q = 1 := by
  rw [BSD_place11aA_contract_Q]
  exact BSD_valuationFrac_pin11aA_Q

/-- The pin at `𝔭₁₁ᵦ` has valuation `1` at the
    contracted prime of the chosen place above
    `𝔭₁₁ᵦ`. -/
theorem BSD_pin11bA_valuationFrac_placeA_Q :
    BSD_valuationFrac_Q
        (BSD_contractToL_Q BSD_place11bA_Q)
        BSD_pin11bA_Q = 1 := by
  rw [BSD_place11bA_contract_Q]
  exact BSD_valuationFrac_pin11bA_Q

/-- The pin at `𝔭₁₃ₐ` has valuation `1` at the
    contracted prime of the chosen place above
    `𝔭₁₃ₐ`. -/
theorem BSD_pin13aA_valuationFrac_placeA_Q :
    BSD_valuationFrac_Q
        (BSD_contractToL_Q BSD_place13aA_Q)
        BSD_pin13aA_Q = 1 := by
  rw [BSD_place13aA_contract_Q]
  exact BSD_valuationFrac_pin13aA_Q

/-- The pin at `𝔭₁₃ᵦ` has valuation `1` at the
    contracted prime of the chosen place above
    `𝔭₁₃ᵦ`. -/
theorem BSD_pin13bA_valuationFrac_placeA_Q :
    BSD_valuationFrac_Q
        (BSD_contractToL_Q BSD_place13bA_Q)
        BSD_pin13bA_Q = 1 := by
  rw [BSD_place13bA_contract_Q]
  exact BSD_valuationFrac_pin13bA_Q

/-- **Λ\* in pinned form** (A-suffixed): the sum
    of the four pinned legs at the pinned
    uniformizers (the pinned form of
    `BSD_LambdaStar_Q`, §J.7-CONT). -/
noncomputable def BSD_LambdaStarPinA_Q
    (a : BSD_SchaeferSqClasses_Q) : ZMod 2 :=
  BSD_legPinA_Q BSD_place11aA_Q BSD_pin11aA_Q
      BSD_pin11aA_valuationFrac_placeA_Q a
    + BSD_legPinA_Q BSD_place11bA_Q BSD_pin11bA_Q
      BSD_pin11bA_valuationFrac_placeA_Q a
    + BSD_legPinA_Q BSD_place13aA_Q BSD_pin13aA_Q
      BSD_pin13aA_valuationFrac_placeA_Q a
    + BSD_legPinA_Q BSD_place13bA_Q BSD_pin13bA_Q
      BSD_pin13bA_valuationFrac_placeA_Q a



/-! ## Additivity of the pinned leg and of Λ* -/

/-- `BSD_SchaeferClassOf_Q` is multiplicative
    (it is `QuotientGroup.mk'`). -/
theorem BSD_classOf_mulA_Q (u v : BSD_SchaeferL_Qˣ) :
    BSD_SchaeferClassOf_Q (u * v)
      = BSD_SchaeferClassOf_Q u
        * BSD_SchaeferClassOf_Q v := by
  show QuotientGroup.mk' _ (u * v)
    = QuotientGroup.mk' _ u * QuotientGroup.mk' _ v
  exact map_mul _ _ _

/-- `BSD_SchaeferClassOf_Q` preserves inverses. -/
theorem BSD_classOf_invA_Q (u : BSD_SchaeferL_Qˣ) :
    BSD_SchaeferClassOf_Q (u⁻¹)
      = (BSD_SchaeferClassOf_Q u)⁻¹ := by
  show QuotientGroup.mk' _ (u⁻¹)
    = (QuotientGroup.mk' _ u)⁻¹
  exact map_inv _ _

/-- Chosen representatives multiply up to a
    square: the representative of a product is
    the product of the representatives times a
    square unit. -/
theorem BSD_classRep_mulA_Q
    (a b : BSD_SchaeferSqClasses_Q) :
    ∃ t : BSD_SchaeferL_Qˣ,
      BSD_classRep_Q (a * b)
        = BSD_classRep_Q a * BSD_classRep_Q b
          * (t * t) := by
  have h1 : BSD_SchaeferClassOf_Q
        (BSD_classRep_Q a * BSD_classRep_Q b)
      = a * b := by
    rw [BSD_classOf_mulA_Q, BSD_classOf_classRep_Q,
      BSD_classOf_classRep_Q]
  have hmem : (BSD_classRep_Q a
        * BSD_classRep_Q b)⁻¹
      * BSD_classRep_Q (a * b)
      ∈ BSD_SchaeferSqSub_Q := by
    rw [← QuotientGroup.eq_one_iff]
    show BSD_SchaeferClassOf_Q
        ((BSD_classRep_Q a * BSD_classRep_Q b)⁻¹
          * BSD_classRep_Q (a * b)) = 1
    rw [BSD_classOf_mulA_Q, BSD_classOf_invA_Q,
      BSD_classOf_mulA_Q, BSD_classOf_classRep_Q,
      BSD_classOf_classRep_Q,
      BSD_classOf_classRep_Q, inv_mul_cancel]
  obtain ⟨t, ht⟩ :=
    (BSD_SchaeferSqSub_mem_Q _).mp hmem
  refine ⟨t, ?_⟩
  have heq : BSD_classRep_Q (a * b)
      = (BSD_classRep_Q a * BSD_classRep_Q b)
        * ((BSD_classRep_Q a
          * BSD_classRep_Q b)⁻¹
          * BSD_classRep_Q (a * b)) := by group
  rw [heq, ← ht]

/-- The pinned adjust of a product: the product
    of the pinned adjusts times a square of a
    valuation-`0` unit. -/
theorem BSD_unitAdjustPinA_mul_Q
    (𝔮 : BSD_PlaceQ) (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q
      (BSD_contractToL_Q 𝔮) π = 1)
    (a b : BSD_SchaeferSqClasses_Q) :
    ∃ s₀ : BSD_SchaeferL_Qˣ,
      BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮) s₀
        = 0
      ∧ BSD_unitAdjustPinA_Q 𝔮 π (a * b)
        = BSD_unitAdjustPinA_Q 𝔮 π a
          * BSD_unitAdjustPinA_Q 𝔮 π b
          * (s₀ * s₀) := by
  obtain ⟨t, ht⟩ := BSD_classRep_mulA_Q a b
  refine ⟨t * π ^ (-(BSD_valuationFrac_Q
    (BSD_contractToL_Q 𝔮) t)), ?_, ?_⟩
  · rw [BSD_valuationFrac_mul_Q,
      BSD_valuationFrac_zpow_Q, hπ]
    simp
  · have hpar : BSD_valuationParity_Q
          (BSD_contractToL_Q 𝔮) (a * b)
        = BSD_valuationParity_Q
            (BSD_contractToL_Q 𝔮) a
          + BSD_valuationParity_Q
            (BSD_contractToL_Q 𝔮) b
          + 2 * BSD_valuationFrac_Q
            (BSD_contractToL_Q 𝔮) t := by
      show BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮)
            (BSD_classRep_Q (a * b))
          = BSD_valuationFrac_Q
              (BSD_contractToL_Q 𝔮)
              (BSD_classRep_Q a)
            + BSD_valuationFrac_Q
              (BSD_contractToL_Q 𝔮)
              (BSD_classRep_Q b)
            + 2 * BSD_valuationFrac_Q
              (BSD_contractToL_Q 𝔮) t
      rw [ht, BSD_valuationFrac_mul_Q,
        BSD_valuationFrac_mul_Q,
        BSD_valuationFrac_mul_Q]
      ring
    have hpow : π ^ (-(BSD_valuationParity_Q
            (BSD_contractToL_Q 𝔮) a
          + BSD_valuationParity_Q
            (BSD_contractToL_Q 𝔮) b
          + 2 * BSD_valuationFrac_Q
            (BSD_contractToL_Q 𝔮) t))
        = π ^ (-(BSD_valuationParity_Q
              (BSD_contractToL_Q 𝔮) a))
          * (π ^ (-(BSD_valuationParity_Q
                (BSD_contractToL_Q 𝔮) b))
            * (π ^ (-(BSD_valuationFrac_Q
                  (BSD_contractToL_Q 𝔮) t))
              * π ^ (-(BSD_valuationFrac_Q
                  (BSD_contractToL_Q 𝔮) t)))) := by
      have e : -(BSD_valuationParity_Q
              (BSD_contractToL_Q 𝔮) a
            + BSD_valuationParity_Q
              (BSD_contractToL_Q 𝔮) b
            + 2 * BSD_valuationFrac_Q
              (BSD_contractToL_Q 𝔮) t)
          = -(BSD_valuationParity_Q
              (BSD_contractToL_Q 𝔮) a)
            + (-(BSD_valuationParity_Q
                (BSD_contractToL_Q 𝔮) b)
              + (-(BSD_valuationFrac_Q
                  (BSD_contractToL_Q 𝔮) t)
                + -(BSD_valuationFrac_Q
                  (BSD_contractToL_Q 𝔮) t))) := by
        ring
      rw [e, zpow_add, zpow_add, zpow_add]
    rw [BSD_unitAdjustPinA_Q, BSD_unitAdjustPinA_Q,
      BSD_unitAdjustPinA_Q, hpar, ht, hpow]
    ac_rfl

/-- The pinned unit part multiplies up to a
    square in `κ(𝔮)`. -/
theorem BSD_unitPartPinA_mul_sq_Q
    (𝔮 : BSD_PlaceQ) (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q
      (BSD_contractToL_Q 𝔮) π = 1)
    (a b : BSD_SchaeferSqClasses_Q) :
    ∃ w : BSD_SchaeferOL_Q ⧸ BSD_contractToL_Q 𝔮,
      w ≠ 0
      ∧ BSD_unitPartPinA_Q 𝔮 π hπ (a * b)
        = BSD_unitPartPinA_Q 𝔮 π hπ a
          * BSD_unitPartPinA_Q 𝔮 π hπ b
          * (w * w) := by
  obtain ⟨s₀, hs₀v, hs₀⟩ :=
    BSD_unitAdjustPinA_mul_Q 𝔮 π hπ a b
  obtain ⟨hZa0, hBa0, hZam, hBam, hZBa⟩ :=
    BSD_unitPartPin_specA_Q 𝔮 π hπ a
  obtain ⟨hZb0, hBb0, hZbm, hBbm, hZBb⟩ :=
    BSD_unitPartPin_specA_Q 𝔮 π hπ b
  obtain ⟨zs, bs, hzs0, hbs0, hzsm, hbsm, hs₀p⟩ :=
    BSD_exists_unitRep_Q 𝔮 s₀ hs₀v
  have hprime : (BSD_contractToL_Q 𝔮).IsPrime :=
    BSD_contractToL_isMaximal_Q 𝔮 |>.isPrime
  have hnum0 : BSD_unitPartPinZA_Q 𝔮 π hπ a
      * BSD_unitPartPinZA_Q 𝔮 π hπ b * zs * zs
      ≠ 0 :=
    mul_ne_zero (mul_ne_zero
      (mul_ne_zero hZa0 hZb0) hzs0) hzs0
  have hden0 : BSD_unitPartPinBA_Q 𝔮 π hπ a
      * BSD_unitPartPinBA_Q 𝔮 π hπ b * bs * bs
      ≠ 0 :=
    mul_ne_zero (mul_ne_zero
      (mul_ne_zero hBa0 hBb0) hbs0) hbs0
  have hnumm : BSD_unitPartPinZA_Q 𝔮 π hπ a
      * BSD_unitPartPinZA_Q 𝔮 π hπ b * zs * zs
      ∉ BSD_contractToL_Q 𝔮 := by
    intro hmem
    rw [hprime.mul_mem_iff_mem_or_mem] at hmem
    rcases hmem with h | h
    · rw [hprime.mul_mem_iff_mem_or_mem] at h
      rcases h with h | h
      · rw [hprime.mul_mem_iff_mem_or_mem] at h
        rcases h with h | h
        · exact hZam h
        · exact hZbm h
      · exact hzsm h
    · exact hzsm h
  have hdenm : BSD_unitPartPinBA_Q 𝔮 π hπ a
      * BSD_unitPartPinBA_Q 𝔮 π hπ b * bs * bs
      ∉ BSD_contractToL_Q 𝔮 := by
    intro hmem
    rw [hprime.mul_mem_iff_mem_or_mem] at hmem
    rcases hmem with h | h
    · rw [hprime.mul_mem_iff_mem_or_mem] at h
      rcases h with h | h
      · rw [hprime.mul_mem_iff_mem_or_mem] at h
        rcases h with h | h
        · exact hBam h
        · exact hBbm h
      · exact hbsm h
    · exact hbsm h
  have hpres : (BSD_unitAdjustPinA_Q 𝔮 π (a * b)
        : BSD_SchaeferL_Q)
      = ((BSD_unitPartPinZA_Q 𝔮 π hπ a
          * BSD_unitPartPinZA_Q 𝔮 π hπ b * zs * zs
          : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q)
        / ((BSD_unitPartPinBA_Q 𝔮 π hπ a
          * BSD_unitPartPinBA_Q 𝔮 π hπ b * bs * bs
          : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q) := by
    have hBaL : (BSD_unitPartPinBA_Q 𝔮 π hπ a
        : BSD_SchaeferL_Q) ≠ 0 :=
      BSD_OL_coe_ne_zero_Q hBa0
    have hBbL : (BSD_unitPartPinBA_Q 𝔮 π hπ b
        : BSD_SchaeferL_Q) ≠ 0 :=
      BSD_OL_coe_ne_zero_Q hBb0
    have hbsL : (bs : BSD_SchaeferL_Q) ≠ 0 :=
      BSD_OL_coe_ne_zero_Q hbs0
    rw [hs₀]
    simp only [Units.val_mul]
    rw [hZBa, hZBb, hs₀p]
    push_cast
    field_simp
  refine ⟨Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) zs
    / Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) bs,
    div_ne_zero
      (fun h => hzsm
        (Ideal.Quotient.eq_zero_iff_mem.mp h))
      (fun h => hbsm
        (Ideal.Quotient.eq_zero_iff_mem.mp h)), ?_⟩
  rw [BSD_unitPartPinA_eq_of_presentation_Q 𝔮 π hπ
    (a * b) hnum0 hden0 hnumm hdenm hpres]
  have hBa' : Ideal.Quotient.mk
        (BSD_contractToL_Q 𝔮)
        (BSD_unitPartPinBA_Q 𝔮 π hπ a) ≠ 0 :=
    fun h => hBam
      (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hBb' : Ideal.Quotient.mk
        (BSD_contractToL_Q 𝔮)
        (BSD_unitPartPinBA_Q 𝔮 π hπ b) ≠ 0 :=
    fun h => hBbm
      (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hbs' : Ideal.Quotient.mk
        (BSD_contractToL_Q 𝔮) bs ≠ 0 :=
    fun h => hbsm
      (Ideal.Quotient.eq_zero_iff_mem.mp h)
  show Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
        (BSD_unitPartPinZA_Q 𝔮 π hπ a
          * BSD_unitPartPinZA_Q 𝔮 π hπ b * zs * zs)
      / Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
        (BSD_unitPartPinBA_Q 𝔮 π hπ a
          * BSD_unitPartPinBA_Q 𝔮 π hπ b * bs * bs)
    = BSD_unitPartPinA_Q 𝔮 π hπ a
      * BSD_unitPartPinA_Q 𝔮 π hπ b
      * ((Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) zs
        / Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) bs)
        * (Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) zs
          / Ideal.Quotient.mk
            (BSD_contractToL_Q 𝔮) bs))
  rw [map_mul, map_mul, map_mul, map_mul, map_mul,
    map_mul]
  show _ = (Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
        (BSD_unitPartPinZA_Q 𝔮 π hπ a)
      / Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
        (BSD_unitPartPinBA_Q 𝔮 π hπ a))
    * (Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
        (BSD_unitPartPinZA_Q 𝔮 π hπ b)
      / Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
        (BSD_unitPartPinBA_Q 𝔮 π hπ b))
    * _
  field_simp

open Classical in
/-- In a finite field, squareness of a product of
    two nonzero elements is the equivalence of
    their squarenesses (via the quadratic
    character). -/
theorem BSD_isSquare_mul_iff_finA_Q
    {F : Type*} [Field F] [Fintype F]
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    IsSquare (x * y) ↔ (IsSquare x ↔ IsSquare y) := by
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have hv : ∀ a : F, a ≠ 0 →
      quadraticChar F a = 1
        ∨ quadraticChar F a = -1 := by
    intro a ha
    by_cases h : IsSquare a
    · exact Or.inl
        ((quadraticChar_one_iff_isSquare ha).mpr h)
    · exact Or.inr
        (quadraticChar_neg_one_iff_not_isSquare.mpr h)
  have e1 : IsSquare (x * y)
      ↔ quadraticChar F (x * y) = 1 :=
    (quadraticChar_one_iff_isSquare hxy).symm
  have e2 : IsSquare x ↔ quadraticChar F x = 1 :=
    (quadraticChar_one_iff_isSquare hx).symm
  have e3 : IsSquare y ↔ quadraticChar F y = 1 :=
    (quadraticChar_one_iff_isSquare hy).symm
  rw [e1, e2, e3, map_mul]
  rcases hv x hx with hx1 | hx1 <;>
    rcases hv y hy with hy1 | hy1 <;>
    rw [hx1, hy1] <;> norm_num

/-- **The pinned leg is additive**: the pinned
    leg of a product is the sum of the pinned
    legs. -/
theorem BSD_legPinA_add_Q
    (𝔮 : BSD_PlaceQ) (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q
      (BSD_contractToL_Q 𝔮) π = 1)
    (a b : BSD_SchaeferSqClasses_Q) :
    BSD_legPinA_Q 𝔮 π hπ (a * b)
      = BSD_legPinA_Q 𝔮 π hπ a
        + BSD_legPinA_Q 𝔮 π hπ b := by
  haveI : NeZero (BSD_contractToL_Q 𝔮) :=
    ⟨BSD_contractToL_ne_bot_Q 𝔮⟩
  haveI : Fintype (BSD_SchaeferOL_Q
      ⧸ BSD_contractToL_Q 𝔮) := Fintype.ofFinite _
  obtain ⟨w, hw0, hw⟩ :=
    BSD_unitPartPinA_mul_sq_Q 𝔮 π hπ a b
  have key : IsSquare
        (BSD_unitPartPinA_Q 𝔮 π hπ (a * b))
      ↔ (IsSquare (BSD_unitPartPinA_Q 𝔮 π hπ a)
        ↔ IsSquare
          (BSD_unitPartPinA_Q 𝔮 π hπ b)) := by
    have hpa : BSD_unitPartPinA_Q 𝔮 π hπ a ≠ 0 :=
      BSD_unitPartPinA_ne_zero_Q 𝔮 π hπ a
    have hpb : BSD_unitPartPinA_Q 𝔮 π hπ b ≠ 0 :=
      BSD_unitPartPinA_ne_zero_Q 𝔮 π hπ b
    have hww : w * w ≠ 0 := mul_ne_zero hw0 hw0
    have hsq : IsSquare (w * w) := ⟨w, by ring⟩
    rw [hw, BSD_isSquare_mul_iff_finA_Q
        (mul_ne_zero hpa hpb) hww,
      BSD_isSquare_mul_iff_finA_Q hpa hpb,
      eq_true hsq]
    simp only [iff_true]
  simp only [BSD_legPinA_Q]
  by_cases ha : IsSquare
      (BSD_unitPartPinA_Q 𝔮 π hπ a) <;>
    by_cases hb : IsSquare
      (BSD_unitPartPinA_Q 𝔮 π hπ b)
  · rw [if_pos (key.mpr (iff_of_true ha hb)),
      if_pos ha, if_pos hb]
    decide
  · rw [if_neg (fun h => hb ((key.mp h).mp ha)),
      if_pos ha, if_neg hb]
    decide
  · rw [if_neg (fun h => ha ((key.mp h).mpr hb)),
      if_neg ha, if_pos hb]
    decide
  · rw [if_pos (key.mpr (iff_of_false ha hb)),
      if_neg ha, if_neg hb]
    decide

/-- **Λ\* (pinned) is additive.** -/
theorem BSD_LambdaStarPinA_add_Q
    (a b : BSD_SchaeferSqClasses_Q) :
    BSD_LambdaStarPinA_Q (a * b)
      = BSD_LambdaStarPinA_Q a
        + BSD_LambdaStarPinA_Q b := by
  show BSD_legPinA_Q BSD_place11aA_Q BSD_pin11aA_Q
        BSD_pin11aA_valuationFrac_placeA_Q (a * b)
      + BSD_legPinA_Q BSD_place11bA_Q BSD_pin11bA_Q
        BSD_pin11bA_valuationFrac_placeA_Q (a * b)
      + BSD_legPinA_Q BSD_place13aA_Q BSD_pin13aA_Q
        BSD_pin13aA_valuationFrac_placeA_Q (a * b)
      + BSD_legPinA_Q BSD_place13bA_Q BSD_pin13bA_Q
        BSD_pin13bA_valuationFrac_placeA_Q (a * b)
    = (BSD_legPinA_Q BSD_place11aA_Q BSD_pin11aA_Q
        BSD_pin11aA_valuationFrac_placeA_Q a
      + BSD_legPinA_Q BSD_place11bA_Q BSD_pin11bA_Q
        BSD_pin11bA_valuationFrac_placeA_Q a
      + BSD_legPinA_Q BSD_place13aA_Q BSD_pin13aA_Q
        BSD_pin13aA_valuationFrac_placeA_Q a
      + BSD_legPinA_Q BSD_place13bA_Q BSD_pin13bA_Q
        BSD_pin13bA_valuationFrac_placeA_Q a)
    + (BSD_legPinA_Q BSD_place11aA_Q BSD_pin11aA_Q
        BSD_pin11aA_valuationFrac_placeA_Q b
      + BSD_legPinA_Q BSD_place11bA_Q BSD_pin11bA_Q
        BSD_pin11bA_valuationFrac_placeA_Q b
      + BSD_legPinA_Q BSD_place13aA_Q BSD_pin13aA_Q
        BSD_pin13aA_valuationFrac_placeA_Q b
      + BSD_legPinA_Q BSD_place13bA_Q BSD_pin13bA_Q
        BSD_pin13bA_valuationFrac_placeA_Q b)
  rw [BSD_legPinA_add_Q, BSD_legPinA_add_Q,
    BSD_legPinA_add_Q, BSD_legPinA_add_Q]
  abel

/-! ## Chunk C — the ν relations (par forms) -/

/-- Support of the factorization of `(11)`:
    the two primes above `11`. -/
theorem BSD_support_factorization_elevenA_Q :
    (factorization (Ideal.span
      {(11 : BSD_SchaeferOL_Q)})).support
      = {Ideal.span {BSD_SchaeferPi11aO_Q},
        Ideal.span {BSD_SchaeferPi11bO_Q}} := by
  have hdisj : Disjoint
      (Finsupp.single
        (Ideal.span {BSD_SchaeferPi11aO_Q}) 1).support
      (Finsupp.single
        (Ideal.span {BSD_SchaeferPi11bO_Q}) 2).support := by
    rw [Finsupp.support_single _
        (by norm_num : (1 : ℕ) ≠ 0),
      Finsupp.support_single _
        (by norm_num : (2 : ℕ) ≠ 0),
      Finset.disjoint_singleton]
    exact BSD_span_pi11aO_ne_pi11bO_Q
  rw [BSD_SchaeferFactorization_eleven_Q,
    Finsupp.support_add_eq hdisj,
    Finsupp.support_single _
      (by norm_num : (1 : ℕ) ≠ 0),
    Finsupp.support_single _
      (by norm_num : (2 : ℕ) ≠ 0),
    Finset.singleton_union]

/-- Support of the factorization of `(13)`:
    the two primes above `13`. -/
theorem BSD_support_factorization_thirteenA_Q :
    (factorization (Ideal.span
      {(13 : BSD_SchaeferOL_Q)})).support
      = {Ideal.span {BSD_SchaeferPi13aO_Q},
        Ideal.span {BSD_SchaeferPi13bO_Q}} := by
  have hdisj : Disjoint
      (Finsupp.single
        (Ideal.span {BSD_SchaeferPi13aO_Q}) 1).support
      (Finsupp.single
        (Ideal.span {BSD_SchaeferPi13bO_Q}) 1).support := by
    rw [Finsupp.support_single _
        (by norm_num : (1 : ℕ) ≠ 0),
      Finsupp.support_single _
        (by norm_num : (1 : ℕ) ≠ 0),
      Finset.disjoint_singleton]
    exact BSD_span_pi13aO_ne_pi13bO_Q
  rw [BSD_SchaeferFactorization_thirteen_Q,
    Finsupp.support_add_eq hdisj,
    Finsupp.support_single _
      (by norm_num : (1 : ℕ) ≠ 0),
    Finsupp.support_single _
      (by norm_num : (1 : ℕ) ≠ 0),
    Finset.singleton_union]

/-- **ν-par at 11, integral form**: the
    `11`-adic valuation of the norm of an integral
    element is the sum of its valuations at the
    two primes above `11` (both of residue
    degree `1`). -/
theorem BSD_padicValRat_norm_elevenA_Q
    (z : BSD_SchaeferOL_Q) (hz : z ≠ 0) :
    padicValRat 11 ((Algebra.norm ℤ z : ℤ) : ℚ)
      = (factorization (Ideal.span {z})
          (Ideal.span {BSD_SchaeferPi11aO_Q}) : ℤ)
        + (factorization (Ideal.span {z})
          (Ideal.span {BSD_SchaeferPi11bO_Q})
          : ℤ) := by
  have h1 : padicValInt 11 (Algebra.norm ℤ z)
      = Nat.factorization (Algebra.norm ℤ z).natAbs
        11 :=
    Nat.multiplicity_eq_factorization (by norm_num)
  have hsum : (Nat.factorization
        (Algebra.norm ℤ z).natAbs) 11
      = factorization (Ideal.span {z})
          (Ideal.span {BSD_SchaeferPi11aO_Q})
        + factorization (Ideal.span {z})
          (Ideal.span {BSD_SchaeferPi11bO_Q}) := by
    rw [BSD_factorization_norm_Q hz (by norm_num)]
    simp only [Nat.cast_ofNat]
    rw [BSD_support_factorization_elevenA_Q,
      Finset.sum_pair
        BSD_span_pi11aO_ne_pi11bO_Q,
      BSD_SchaeferPi11aO_absNorm_Q,
      BSD_SchaeferPi11bO_absNorm_Q,
      Nat.Prime.factorization_self
        (by norm_num : Nat.Prime 11),
      mul_one, mul_one]
  rw [padicValRat.of_int, h1, hsum]
  push_cast
  ring

/-- **ν-par at 13, integral form**: the
    `13`-adic valuation of the norm is the
    valuation at `𝔭₁₃ₐ` plus twice the valuation
    at `𝔭₁₃ᵦ` (residue degree `2`). -/
theorem BSD_padicValRat_norm_thirteenA_Q
    (z : BSD_SchaeferOL_Q) (hz : z ≠ 0) :
    padicValRat 13 ((Algebra.norm ℤ z : ℤ) : ℚ)
      = (factorization (Ideal.span {z})
          (Ideal.span {BSD_SchaeferPi13aO_Q}) : ℤ)
        + 2 * (factorization (Ideal.span {z})
          (Ideal.span {BSD_SchaeferPi13bO_Q})
          : ℤ) := by
  have h1 : padicValInt 13 (Algebra.norm ℤ z)
      = Nat.factorization (Algebra.norm ℤ z).natAbs
        13 :=
    Nat.multiplicity_eq_factorization (by norm_num)
  have h169 : Nat.factorization 169 13 = 2 := by
    have h : (169 : ℕ) = 13 ^ 2 := by norm_num
    rw [h, Nat.factorization_pow, Finsupp.smul_apply,
      Nat.Prime.factorization_self
        (by norm_num : Nat.Prime 13),
      smul_eq_mul, mul_one]
  have hsum : (Nat.factorization
        (Algebra.norm ℤ z).natAbs) 13
      = factorization (Ideal.span {z})
          (Ideal.span {BSD_SchaeferPi13aO_Q})
        + 2 * factorization (Ideal.span {z})
          (Ideal.span {BSD_SchaeferPi13bO_Q}) := by
    rw [BSD_factorization_norm_Q hz (by norm_num)]
    simp only [Nat.cast_ofNat]
    rw [BSD_support_factorization_thirteenA_Q,
      Finset.sum_pair
        BSD_span_pi13aO_ne_pi13bO_Q,
      BSD_SchaeferPi13aO_absNorm_Q,
      BSD_SchaeferPi13bO_absNorm_Q, h169,
      Nat.Prime.factorization_self
        (by norm_num : Nat.Prime 13),
      mul_one]
    ring
  rw [padicValRat.of_int, h1, hsum]
  push_cast
  ring

/-- The norm of a unit, as a rational number, is
    the quotient of the integral norms of any
    presentation's numerator and denominator. -/
theorem BSD_normUnit_val_divA_Q
    (u : BSD_SchaeferL_Qˣ) {z₁ z₂ : BSD_SchaeferOL_Q}
    (hz₂ : z₂ ≠ 0)
    (hpres : (u : BSD_SchaeferL_Q)
      = (z₁ : BSD_SchaeferL_Q)
        / (z₂ : BSD_SchaeferL_Q)) :
    ((BSD_SchaeferNormUnit_Q u : ℚˣ) : ℚ)
      = ((Algebra.norm ℤ z₁ : ℤ) : ℚ)
        / ((Algebra.norm ℤ z₂ : ℤ) : ℚ) := by
  have hz₁ : z₁ ≠ 0 := by
    intro h0
    have hcontra : (u : BSD_SchaeferL_Q) = 0 := by
      rw [hpres, h0]; simp
    exact (Units.ne_zero u) hcontra
  have h1L : (z₁ : BSD_SchaeferL_Q) ≠ 0 :=
    BSD_OL_coe_ne_zero_Q hz₁
  have h2L : (z₂ : BSD_SchaeferL_Q) ≠ 0 :=
    BSD_OL_coe_ne_zero_Q hz₂
  have hu : u = Units.mk0 (z₁ : BSD_SchaeferL_Q) h1L
      / Units.mk0 (z₂ : BSD_SchaeferL_Q) h2L := by
    apply Units.ext
    show (u : BSD_SchaeferL_Q)
      = ((Units.mk0 (z₁ : BSD_SchaeferL_Q) h1L
          / Units.mk0 (z₂ : BSD_SchaeferL_Q) h2L
          : BSD_SchaeferL_Qˣ)
        : BSD_SchaeferL_Q)
    rw [Units.val_div_eq_div_val, Units.val_mk0,
      Units.val_mk0]
    exact hpres
  have e1 : ((BSD_SchaeferNormUnit_Q
        (Units.mk0 (z₁ : BSD_SchaeferL_Q) h1L)
        : ℚˣ) : ℚ)
      = ((Algebra.norm ℤ z₁ : ℤ) : ℚ) := by
    rw [BSD_SchaeferNormUnit_apply_Q, Units.val_mk0]
    exact (Algebra.coe_norm_int _).symm
  have e2 : ((BSD_SchaeferNormUnit_Q
        (Units.mk0 (z₂ : BSD_SchaeferL_Q) h2L)
        : ℚˣ) : ℚ)
      = ((Algebra.norm ℤ z₂ : ℤ) : ℚ) := by
    rw [BSD_SchaeferNormUnit_apply_Q, Units.val_mk0]
    exact (Algebra.coe_norm_int _).symm
  rw [hu, map_div, Units.val_div_eq_div_val, e1, e2]

/-- **ν-par at 11, unit form.** -/
theorem BSD_padicValRat_normUnit_elevenA_Q
    (u : BSD_SchaeferL_Qˣ) :
    padicValRat 11
        ((BSD_SchaeferNormUnit_Q u : ℚˣ) : ℚ)
      = BSD_valuationFrac_Q
          (Ideal.span {BSD_SchaeferPi11aO_Q}) u
        + BSD_valuationFrac_Q
          (Ideal.span {BSD_SchaeferPi11bO_Q})
          u := by
  obtain ⟨⟨z₁, z₂⟩, hz₂, hpres⟩ :=
    BSD_exists_presentation_Q u
  have hz₁ : z₁ ≠ 0 := by
    intro h0
    have hcontra : (u : BSD_SchaeferL_Q) = 0 := by
      rw [hpres, h0]; simp
    exact (Units.ne_zero u) hcontra
  have hnz₁ : ((Algebra.norm ℤ z₁ : ℤ) : ℚ)
      ≠ 0 := by
    rw [Ne, Int.cast_eq_zero]
    intro hn
    have h0 : Algebra.norm ℚ
        (z₁ : BSD_SchaeferL_Q) = 0 := by
      rw [← Algebra.coe_norm_int, hn]; simp
    rw [Algebra.norm_eq_zero_iff] at h0
    exact BSD_OL_coe_ne_zero_Q hz₁ h0
  have hnz₂ : ((Algebra.norm ℤ z₂ : ℤ) : ℚ)
      ≠ 0 := by
    rw [Ne, Int.cast_eq_zero]
    intro hn
    have h0 : Algebra.norm ℚ
        (z₂ : BSD_SchaeferL_Q) = 0 := by
      rw [← Algebra.coe_norm_int, hn]; simp
    rw [Algebra.norm_eq_zero_iff] at h0
    exact BSD_OL_coe_ne_zero_Q hz₂ h0
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  rw [BSD_normUnit_val_divA_Q u hz₂ hpres,
    padicValRat.div hnz₁ hnz₂,
    BSD_padicValRat_norm_elevenA_Q z₁ hz₁,
    BSD_padicValRat_norm_elevenA_Q z₂ hz₂,
    BSD_valuationFrac_spec_Q _ hz₂ hpres,
    BSD_valuationFrac_spec_Q _ hz₂ hpres]
  ring

/-- **ν-par at 13, unit form.** -/
theorem BSD_padicValRat_normUnit_thirteenA_Q
    (u : BSD_SchaeferL_Qˣ) :
    padicValRat 13
        ((BSD_SchaeferNormUnit_Q u : ℚˣ) : ℚ)
      = BSD_valuationFrac_Q
          (Ideal.span {BSD_SchaeferPi13aO_Q}) u
        + 2 * BSD_valuationFrac_Q
          (Ideal.span {BSD_SchaeferPi13bO_Q})
          u := by
  obtain ⟨⟨z₁, z₂⟩, hz₂, hpres⟩ :=
    BSD_exists_presentation_Q u
  have hz₁ : z₁ ≠ 0 := by
    intro h0
    have hcontra : (u : BSD_SchaeferL_Q) = 0 := by
      rw [hpres, h0]; simp
    exact (Units.ne_zero u) hcontra
  have hnz₁ : ((Algebra.norm ℤ z₁ : ℤ) : ℚ)
      ≠ 0 := by
    rw [Ne, Int.cast_eq_zero]
    intro hn
    have h0 : Algebra.norm ℚ
        (z₁ : BSD_SchaeferL_Q) = 0 := by
      rw [← Algebra.coe_norm_int, hn]; simp
    rw [Algebra.norm_eq_zero_iff] at h0
    exact BSD_OL_coe_ne_zero_Q hz₁ h0
  have hnz₂ : ((Algebra.norm ℤ z₂ : ℤ) : ℚ)
      ≠ 0 := by
    rw [Ne, Int.cast_eq_zero]
    intro hn
    have h0 : Algebra.norm ℚ
        (z₂ : BSD_SchaeferL_Q) = 0 := by
      rw [← Algebra.coe_norm_int, hn]; simp
    rw [Algebra.norm_eq_zero_iff] at h0
    exact BSD_OL_coe_ne_zero_Q hz₂ h0
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  rw [BSD_normUnit_val_divA_Q u hz₂ hpres,
    padicValRat.div hnz₁ hnz₂,
    BSD_padicValRat_norm_thirteenA_Q z₁ hz₁,
    BSD_padicValRat_norm_thirteenA_Q z₂ hz₂,
    BSD_valuationFrac_spec_Q _ hz₂ hpres,
    BSD_valuationFrac_spec_Q _ hz₂ hpres]
  ring

/-- **ν-par at 11, class form**: the `11`-adic
    valuation of the norm class's canonical
    representative is the sum of the class
    parities at the two primes above `11`. -/
theorem BSD_padicValRat_normSq_elevenA_Q
    (x : BSD_SchaeferSqClasses_Q) :
    padicValRat 11
        ((BSD_SchaeferNormUnit_Q
          (BSD_classRep_Q x) : ℚˣ) : ℚ)
      = BSD_valuationParity_Q
          (Ideal.span {BSD_SchaeferPi11aO_Q}) x
        + BSD_valuationParity_Q
          (Ideal.span {BSD_SchaeferPi11bO_Q})
          x :=
  BSD_padicValRat_normUnit_elevenA_Q
    (BSD_classRep_Q x)

/-- **ν-par at 13, class form.** -/
theorem BSD_padicValRat_normSq_thirteenA_Q
    (x : BSD_SchaeferSqClasses_Q) :
    padicValRat 13
        ((BSD_SchaeferNormUnit_Q
          (BSD_classRep_Q x) : ℚˣ) : ℚ)
      = BSD_valuationParity_Q
          (Ideal.span {BSD_SchaeferPi13aO_Q}) x
        + 2 * BSD_valuationParity_Q
          (Ideal.span {BSD_SchaeferPi13bO_Q})
          x :=
  BSD_padicValRat_normUnit_thirteenA_Q
    (BSD_classRep_Q x)

end Towers.BSD
