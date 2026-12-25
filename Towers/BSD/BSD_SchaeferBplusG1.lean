import Towers.BSD.BSD_SchaeferTransferParity
import Towers.BSD.BSD_SchaeferKummerEvalE2
import Towers.BSD.BSD_SchaeferPlaceId
import Towers.BSD.BSD_SchaeferSpan
import Towers.BSD.BSD_SchaeferLiftQuad

namespace Towers.BSD

/-! # (B+) G1: the pinned `Λ*` row evaluation

LANDING under David's T-MEP 2026-12-25 08:45 PST
("LAND G1 NOW").  Record: READOUT-RECORD-2026-12-24
§J.7 (the (B+) gaps), §J.7-CONT (the leg-redefinition
diff, the consumer trace, the pinned probe, the G1
closure and the G2/G3/G4 stops).

## What is in this file

The G1 portion of (B+), extracted as the exact
dependency closure of
`BSD_LambdaStarPin_eq_coord_one_Q` from
scratch-bplus/Bplus.lean (2,078 ln): the pinned
unit-part machinery, the bridge `BSD_legPin_P_Q`
(the legw datum transported multiplicatively), the
σ₁₁ᵦ residue row `BSD_SchaeferResidue_pi11bO_Q`,
the four per-prime evaluations, and the assembly —
the pinned `Λ*` agrees with the coordinate `e 1`
on the span.  The four remaining (B+) targets —
(B+-par), (B+-par-E2), (B+-β) pinned, (B+-β-E2)
pinned — do NOT move: they stay in the scratch as
the G2–G4 resume point.

## The leg redefinition (David's ruling,
T-MEP 2026-12-25 07:35 PST)

The leg is redefined in the (B+) module only,
against pinned uniformizers in the probe's
canonical normalization, named exact:
`π̂₁₁ₐ = (11 : L)` at `𝔭₁₁ₐ`, `π̂₁₁ᵦ = (−π₁₁ᵦ : L)`
at `𝔭₁₁ᵦ`, `π̂₁₃ₐ = π̂₁₃ᵦ = (13 : L)` at `𝔭₁₃ₐ`,
`𝔭₁₃ᵦ`.  The correction term is explicit in
§J.7-CONT; at the four pins `c_𝔭 = 0`, so the
pinned leg equals the probe leg on every class
(probe-verified: pinned `Λ*` is `e 1` on all 128
span classes; leg_pin = leg_probe on all 512
pairs).  The choice-dependence is exactly the
diagonal: the four diagonal legs are `0` in the
πO-normalization and `1` in the pinned
normalization; the 24 off-diagonal basis leg
values are intrinsic, identical in both
normalizations, and cited unchanged.
`BSD_SchaeferSplitCriterion` is byte-untouched;
its opaque chosen uniformizer is not used here.
The pins are identical to the pinned package of
`BSD_SchaeferACoreRows` (the same
`Classical.choose` terms), so agreement with the
(A)-core rows is definitional.

## Standing state

Every `Λ*` consumer consumes the pinned form
(§J.7-CONT consumer trace).  (hγ) is held at (★),
a named hypothesis in {SUnitGen, (hγ),
(A10)-at-cut}, and is NOT discharged by this
module; nothing here consumes the (BRIDGE)
socket or (A10)-at-cut. -/

open Classical in
/-- A chosen place of `ℚ̄` above `𝔭₁₁ₐ`. -/
noncomputable def BSD_place11a_Q : BSD_PlaceQ :=
  Classical.choose BSD_exists_place_over_pi11aO_Q

theorem BSD_place11a_contract_Q :
    BSD_contractToL_Q BSD_place11a_Q
      = Ideal.span {BSD_SchaeferPi11aO_Q} :=
  Classical.choose_spec BSD_exists_place_over_pi11aO_Q

open Classical in
/-- A chosen place of `ℚ̄` above `𝔭₁₁ᵦ`. -/
noncomputable def BSD_place11b_Q : BSD_PlaceQ :=
  Classical.choose BSD_exists_place_over_pi11bO_Q

theorem BSD_place11b_contract_Q :
    BSD_contractToL_Q BSD_place11b_Q
      = Ideal.span {BSD_SchaeferPi11bO_Q} :=
  Classical.choose_spec BSD_exists_place_over_pi11bO_Q

open Classical in
/-- A chosen place of `ℚ̄` above `𝔭₁₃ₐ`. -/
noncomputable def BSD_place13a_Q : BSD_PlaceQ :=
  Classical.choose BSD_exists_place_over_pi13aO_Q

theorem BSD_place13a_contract_Q :
    BSD_contractToL_Q BSD_place13a_Q
      = Ideal.span {BSD_SchaeferPi13aO_Q} :=
  Classical.choose_spec BSD_exists_place_over_pi13aO_Q

open Classical in
/-- A chosen place of `ℚ̄` above `𝔭₁₃ᵦ`. -/
noncomputable def BSD_place13b_Q : BSD_PlaceQ :=
  Classical.choose BSD_exists_place_over_pi13bO_Q

theorem BSD_place13b_contract_Q :
    BSD_contractToL_Q BSD_place13b_Q
      = Ideal.span {BSD_SchaeferPi13bO_Q} :=
  Classical.choose_spec BSD_exists_place_over_pi13bO_Q

/-- In a finite field, a product of two nonzero
    elements is a square iff the factors are both
    squares or both nonsquares. -/
theorem BSD_isSquare_mul_iff_of_finiteField
    {κ : Type} [Field κ] [Fintype κ] {x y : κ}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    IsSquare (x * y) ↔ (IsSquare x ↔ IsSquare y) := by
  by_cases h2 : ringChar κ = 2
  · have hall : ∀ z : κ, z ≠ 0 → IsSquare z := by
      intro z hz
      have hP : CharP κ 2 := h2 ▸ ringChar.charP κ
      have hinj : Function.Injective (fun w : κ => w * w) := by
        intro u v huv
        have huv' : u * u = v * v := huv
        have h20 : (2 : κ) = 0 := by
          exact_mod_cast CharP.cast_eq_zero κ 2
        have hsq : (u - v) * (u - v) = 0 := by
          have e : (u - v) * (u - v) = u * u + v * v := by
            have hrw : (u - v) * (u - v)
                = u * u - (2 : κ) * (u * v) + v * v := by ring
            rw [h20] at hrw
            simpa using hrw
          rw [e, huv', ← two_mul (v * v), h20, zero_mul]
        have h0 : u - v = 0 := mul_self_eq_zero.mp hsq
        exact sub_eq_zero.mp h0
      obtain ⟨r, hr⟩ :=
        (Finite.injective_iff_surjective.mp hinj) z
      exact ⟨r, by simpa using hr.symm⟩
    exact ⟨fun _ => ⟨fun _ => hall y hy, fun _ => hall x hx⟩,
      fun _ => hall _ (mul_ne_zero hx hy)⟩
  · have hne : (-1 : κ) ≠ 1 :=
      Ring.neg_one_ne_one_of_char_ne_two h2
    rw [FiniteField.isSquare_iff h2 (mul_ne_zero hx hy),
      FiniteField.isSquare_iff h2 hx,
      FiniteField.isSquare_iff h2 hy, mul_pow]
    rcases FiniteField.pow_dichotomy h2 hx with h1 | h1 <;>
      rcases FiniteField.pow_dichotomy h2 hy with h2' | h2' <;>
      simp [h1, h2', hne]

/-! ## §P — pinned legs (leg-redefinition ruling, T-MEP
2026-12-25 07:35 PST; statement diff and probe banked in
READOUT-RECORD §J.7-CONT)

The leg is redefined in this module only, against pinned
uniformizers matching the probe's canonical normalization.
`BSD_SchaeferSplitCriterion` is untouched. -/

/-- The pinned unit adjustment at a place, against an
    explicit uniformizer unit `π` of `L` in place of the
    chosen `BSD_uniformizerUnit_Q`. -/
noncomputable def BSD_unitAdjustPin_Q (𝔮 : BSD_PlaceQ)
    (π : BSD_SchaeferL_Qˣ) (a : BSD_SchaeferSqClasses_Q) :
    BSD_SchaeferL_Qˣ :=
  BSD_classRep_Q a
    * π ^ (-(BSD_valuationParity_Q (BSD_contractToL_Q 𝔮) a))

/-- The pinned adjustment has valuation `0` at the
    contraction, provided `π` has valuation `1` there. -/
theorem BSD_valuationFrac_unitAdjustPin_Q (𝔮 : BSD_PlaceQ)
    (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮) π = 1)
    (a : BSD_SchaeferSqClasses_Q) :
    BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮)
      (BSD_unitAdjustPin_Q 𝔮 π a) = 0 := by
  have h1 : BSD_valuationParity_Q (BSD_contractToL_Q 𝔮) a
      = BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮)
        (BSD_classRep_Q a) := rfl
  rw [BSD_unitAdjustPin_Q, BSD_valuationFrac_mul_Q,
    BSD_valuationFrac_zpow_Q, hπ, ← h1]
  ring

/-- The numerator of the pinned unit part, from the chosen
    presentation of the pinned adjustment. -/
noncomputable def BSD_unitPartPinZ_Q (𝔮 : BSD_PlaceQ)
    (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮) π = 1)
    (a : BSD_SchaeferSqClasses_Q) : BSD_SchaeferOL_Q :=
  Classical.choose (BSD_exists_unitRep_Q 𝔮
    (BSD_unitAdjustPin_Q 𝔮 π a)
    (BSD_valuationFrac_unitAdjustPin_Q 𝔮 π hπ a))

/-- The denominator of the pinned unit part. -/
noncomputable def BSD_unitPartPinB_Q (𝔮 : BSD_PlaceQ)
    (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮) π = 1)
    (a : BSD_SchaeferSqClasses_Q) : BSD_SchaeferOL_Q :=
  Classical.choose (Classical.choose_spec
    (BSD_exists_unitRep_Q 𝔮 (BSD_unitAdjustPin_Q 𝔮 π a)
      (BSD_valuationFrac_unitAdjustPin_Q 𝔮 π hπ a)))

/-- The pinned unit part of a square class: the residue of
    the pinned adjustment at the contracted prime. -/
noncomputable def BSD_unitPartPin_Q (𝔮 : BSD_PlaceQ)
    (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮) π = 1)
    (a : BSD_SchaeferSqClasses_Q) :
    BSD_SchaeferOL_Q ⧸ BSD_contractToL_Q 𝔮 :=
  Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
      (BSD_unitPartPinZ_Q 𝔮 π hπ a)
    / Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
      (BSD_unitPartPinB_Q 𝔮 π hπ a)

theorem BSD_unitPartPin_eq_Q (𝔮 : BSD_PlaceQ)
    (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮) π = 1)
    (a : BSD_SchaeferSqClasses_Q) :
    BSD_unitPartPin_Q 𝔮 π hπ a
      = Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
          (BSD_unitPartPinZ_Q 𝔮 π hπ a)
        / Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
          (BSD_unitPartPinB_Q 𝔮 π hπ a) := rfl

/-- The presentation package of the pinned unit part. -/
theorem BSD_unitPartPin_spec_Q (𝔮 : BSD_PlaceQ)
    (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮) π = 1)
    (a : BSD_SchaeferSqClasses_Q) :
    BSD_unitPartPinZ_Q 𝔮 π hπ a ≠ 0
      ∧ BSD_unitPartPinB_Q 𝔮 π hπ a ≠ 0
      ∧ BSD_unitPartPinZ_Q 𝔮 π hπ a ∉ BSD_contractToL_Q 𝔮
      ∧ BSD_unitPartPinB_Q 𝔮 π hπ a ∉ BSD_contractToL_Q 𝔮
      ∧ (BSD_unitAdjustPin_Q 𝔮 π a : BSD_SchaeferL_Q)
        = (BSD_unitPartPinZ_Q 𝔮 π hπ a : BSD_SchaeferL_Q)
          / (BSD_unitPartPinB_Q 𝔮 π hπ a : BSD_SchaeferL_Q) :=
  Classical.choose_spec (Classical.choose_spec
    (BSD_exists_unitRep_Q 𝔮 (BSD_unitAdjustPin_Q 𝔮 π a)
      (BSD_valuationFrac_unitAdjustPin_Q 𝔮 π hπ a)))

/-- The pinned unit part computed from any presentation of
    the pinned adjustment (pinned mirror of
    `BSD_unitPart_eq_of_rep_Q`). -/
theorem BSD_unitPartPin_eq_of_rep_Q (𝔮 : BSD_PlaceQ)
    (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮) π = 1)
    (a : BSD_SchaeferSqClasses_Q) {z b : BSD_SchaeferOL_Q}
    (hz : z ≠ 0) (hb : b ≠ 0)
    (hz𝔭 : z ∉ BSD_contractToL_Q 𝔮)
    (hb𝔭 : b ∉ BSD_contractToL_Q 𝔮)
    (hrep : (BSD_unitAdjustPin_Q 𝔮 π a : BSD_SchaeferL_Q)
      = (z : BSD_SchaeferL_Q) / (b : BSD_SchaeferL_Q)) :
    BSD_unitPartPin_Q 𝔮 π hπ a
      = Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) z
        / Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) b := by
  obtain ⟨hZ, hB, hZ𝔭, hB𝔭, hrep0⟩ :=
    BSD_unitPartPin_spec_Q 𝔮 π hπ a
  have hzz : (z : BSD_SchaeferL_Q) / (b : BSD_SchaeferL_Q)
      = (BSD_unitPartPinZ_Q 𝔮 π hπ a : BSD_SchaeferL_Q)
        / (BSD_unitPartPinB_Q 𝔮 π hπ a : BSD_SchaeferL_Q) :=
    hrep.symm.trans hrep0
  have hcross : (z : BSD_SchaeferL_Q)
      * (BSD_unitPartPinB_Q 𝔮 π hπ a : BSD_SchaeferL_Q)
      = (BSD_unitPartPinZ_Q 𝔮 π hπ a : BSD_SchaeferL_Q)
        * (b : BSD_SchaeferL_Q) := by
    field_simp [BSD_OL_coe_ne_zero_Q hb,
      BSD_OL_coe_ne_zero_Q hB] at hzz
    linear_combination hzz
  have hOL : z * BSD_unitPartPinB_Q 𝔮 π hπ a
      = BSD_unitPartPinZ_Q 𝔮 π hπ a * b := by
    apply NumberField.RingOfIntegers.coe_injective
    push_cast
    exact hcross
  have hmk : Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) z
        * Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
          (BSD_unitPartPinB_Q 𝔮 π hπ a)
      = Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
          (BSD_unitPartPinZ_Q 𝔮 π hπ a)
        * Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) b := by
    have h := congrArg
      (Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)) hOL
    rwa [map_mul, map_mul] at h
  have hmkB : Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
      (BSD_unitPartPinB_Q 𝔮 π hπ a) ≠ 0 := by
    rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]; exact hB𝔭
  have hmkb : Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) b
      ≠ 0 := by
    rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]; exact hb𝔭
  rw [BSD_unitPartPin_eq_Q, div_eq_div_iff hmkB hmkb]
  exact hmk.symm

open Classical in
/-- The pinned leg of a square class at a place: `0` if the
    pinned unit part is a square in the residue field, `1`
    otherwise. -/
noncomputable def BSD_legPin_Q (𝔮 : BSD_PlaceQ)
    (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮) π = 1)
    (a : BSD_SchaeferSqClasses_Q) : ZMod 2 :=
  if IsSquare (BSD_unitPartPin_Q 𝔮 π hπ a) then 0 else 1

/-- Numerals of `𝓞_L` coerce to the same numerals of `L`. -/
theorem BSD_OL_coe_eleven_Q :
    ((11 : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q)
      = (11 : BSD_SchaeferL_Q) := by
  rw [← BSD_algebraMap_coe_Q, ← Nat.cast_ofNat, map_natCast,
    Nat.cast_ofNat]

theorem BSD_OL_coe_thirteen_Q :
    ((13 : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q)
      = (13 : BSD_SchaeferL_Q) := by
  rw [← BSD_algebraMap_coe_Q, ← Nat.cast_ofNat, map_natCast,
    Nat.cast_ofNat]

/-- The pinned uniformizer at `𝔭₁₁ₐ`: the rational prime
    `11` itself (the probe's canonical normalization at
    this place; `11 = π₁₁ₐ · π₁₁ᵦ²` up to the unit `-1`,
    and `𝔭₁₁ₐ` occurs in `(11)` to the first power). -/
noncomputable def BSD_pin11a_Q : BSD_SchaeferL_Qˣ :=
  Units.mk0 (11 : BSD_SchaeferL_Q) (by norm_num)

/-- The pinned uniformizer at `𝔭₁₁ᵦ`: `-π₁₁ᵦ`. The sign is
    forced by the `c = 0` condition (§J.7-CONT): `π₁₁ᵦ`
    itself has nonsquare unit part at `𝔭₁₁ᵦ` (residue `8`),
    `-π₁₁ᵦ` has square unit part (residue `3`). -/
noncomputable def BSD_pin11b_Q : BSD_SchaeferL_Qˣ :=
  Units.mk0 (-BSD_SchaeferPi11b_Q)
    (neg_ne_zero.mpr (by
      have h := BSD_OL_coe_ne_zero_Q
        BSD_SchaeferPi11bO_ne_zero_Q
      rw [show ((BSD_SchaeferPi11bO_Q : BSD_SchaeferOL_Q)
          : BSD_SchaeferL_Q) = BSD_SchaeferPi11b_Q from
        BSD_SchaeferPi11bO_coe_Q] at h
      exact h))

/-- The pinned uniformizer at `𝔭₁₃ₐ`: the rational prime
    `13`. -/
noncomputable def BSD_pin13a_Q : BSD_SchaeferL_Qˣ :=
  Units.mk0 (13 : BSD_SchaeferL_Q) (by norm_num)

/-- The pinned uniformizer at `𝔭₁₃ᵦ`: the rational prime
    `13`. -/
noncomputable def BSD_pin13b_Q : BSD_SchaeferL_Qˣ :=
  Units.mk0 (13 : BSD_SchaeferL_Q) (by norm_num)

/-- The pinned uniformizer at `𝔭₁₁ₐ` has valuation `1`. -/
theorem BSD_pin11a_val_Q :
    BSD_valuationFrac_Q (BSD_contractToL_Q BSD_place11a_Q)
      BSD_pin11a_Q = 1 := by
  rw [BSD_place11a_contract_Q,
    BSD_valuationFrac_coeUnit_Q _ (z := (11 : BSD_SchaeferOL_Q))
      (by norm_num) BSD_pin11a_Q ?_]
  · rw [BSD_SchaeferFactorization_eleven_Q, Finsupp.add_apply,
      Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne
        (a := Ideal.span {BSD_SchaeferPi11bO_Q})
        (a' := Ideal.span {BSD_SchaeferPi11aO_Q})
        (fun hEq => BSD_SchaeferPi11bO_not_mem_pi11aO_Q
          (hEq ▸ Ideal.mem_span_singleton_self _)), add_zero]
    norm_num
  · simp [BSD_pin11a_Q, BSD_OL_coe_eleven_Q]

/-- The pinned uniformizer at `𝔭₁₁ᵦ` has valuation `1`. -/
theorem BSD_pin11b_val_Q :
    BSD_valuationFrac_Q (BSD_contractToL_Q BSD_place11b_Q)
      BSD_pin11b_Q = 1 := by
  rw [BSD_place11b_contract_Q,
    BSD_valuationFrac_coeUnit_Q _
      (z := -BSD_SchaeferPi11bO_Q)
      (neg_ne_zero.mpr BSD_SchaeferPi11bO_ne_zero_Q)
      BSD_pin11b_Q ?_]
  · have hspan : Ideal.span {(-BSD_SchaeferPi11bO_Q)}
        = Ideal.span {BSD_SchaeferPi11bO_Q} := by
      rw [Ideal.span_singleton_eq_span_singleton]
      exact ⟨-1, by simp⟩
    rw [hspan, BSD_SchaeferFactorization_pi11bO_Q,
      Finsupp.single_eq_same]
    norm_num
  · simp only [BSD_pin11b_Q, Units.val_mk0, map_neg,
      BSD_SchaeferPi11bO_coe_Q]

/-- The pinned uniformizer at `𝔭₁₃ₐ` has valuation `1`. -/
theorem BSD_pin13a_val_Q :
    BSD_valuationFrac_Q (BSD_contractToL_Q BSD_place13a_Q)
      BSD_pin13a_Q = 1 := by
  rw [BSD_place13a_contract_Q,
    BSD_valuationFrac_coeUnit_Q _ (z := (13 : BSD_SchaeferOL_Q))
      (by norm_num) BSD_pin13a_Q ?_]
  · rw [BSD_SchaeferFactorization_thirteen_Q, Finsupp.add_apply,
      Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne
        (a := Ideal.span {BSD_SchaeferPi13bO_Q})
        (a' := Ideal.span {BSD_SchaeferPi13aO_Q})
        (fun hEq => BSD_SchaeferPi13bO_not_mem_pi13aO_Q
          (hEq ▸ Ideal.mem_span_singleton_self _)), add_zero]
    norm_num
  · simp [BSD_pin13a_Q, BSD_OL_coe_thirteen_Q]

/-- The pinned uniformizer at `𝔭₁₃ᵦ` has valuation `1`. -/
theorem BSD_pin13b_val_Q :
    BSD_valuationFrac_Q (BSD_contractToL_Q BSD_place13b_Q)
      BSD_pin13b_Q = 1 := by
  rw [BSD_place13b_contract_Q,
    BSD_valuationFrac_coeUnit_Q _ (z := (13 : BSD_SchaeferOL_Q))
      (by norm_num) BSD_pin13b_Q ?_]
  · rw [BSD_SchaeferFactorization_thirteen_Q, Finsupp.add_apply,
      Finsupp.single_eq_of_ne
        (a := Ideal.span {BSD_SchaeferPi13aO_Q})
        (a' := Ideal.span {BSD_SchaeferPi13bO_Q})
        (fun hEq => BSD_SchaeferPi13aO_not_mem_pi13bO_Q
          (hEq ▸ Ideal.mem_span_singleton_self _)),
      Finsupp.single_eq_same, zero_add]
    norm_num
  · simp [BSD_pin13b_Q, BSD_OL_coe_thirteen_Q]

/-- **Λ\* in pinned form** (§J.7-CONT, AFTER statement):
    the sum of the four pinned legs. -/
noncomputable def BSD_LambdaStarPin_Q
    (a : BSD_SchaeferSqClasses_Q) : ZMod 2 :=
  BSD_legPin_Q BSD_place11a_Q BSD_pin11a_Q BSD_pin11a_val_Q a
    + BSD_legPin_Q BSD_place11b_Q BSD_pin11b_Q
      BSD_pin11b_val_Q a
    + BSD_legPin_Q BSD_place13a_Q BSD_pin13a_Q
      BSD_pin13a_val_Q a
    + BSD_legPin_Q BSD_place13b_Q BSD_pin13b_Q
      BSD_pin13b_val_Q a

/-! ## §R — the residue row at `𝔭₁₁ᵦ` (new; the one row of
the four not previously in the tree). Residues of the basis
elements at `𝔭₁₁ᵦ` under `θ ↦ 4`: `UO 0 ↦ 10`, `UO 1 ↦ 3`,
`UO 2 ↦ 9`, `UO 3 ↦ 5`, `UO 5 ↦ 2`, `UO 6 ↦ 10`, against
`g = 2`, `σ = ![1,0,0,0,0,1,1]`, `ρ = ![4,5,3,4,1,1,4]`
(probe-verified, PINNED-PROBE-2026-12-25). The membership
identities are exact, with `linear_combination`
certificates computed over `ℚ`. -/

theorem BSD_zmod11_pin_t1_Q :
    ((3 : ℕ) : ZMod 11)
      = (2 : ZMod 11) ^ 0 * (5 : ZMod 11) ^ 2 := by
  decide

theorem BSD_zmod11_pin_t2_Q :
    ((9 : ℕ) : ZMod 11)
      = (2 : ZMod 11) ^ 0 * (3 : ZMod 11) ^ 2 := by
  decide

theorem BSD_zmod11_pin_t5_Q :
    ((2 : ℕ) : ZMod 11)
      = (2 : ZMod 11) ^ 1 * (1 : ZMod 11) ^ 2 := by
  decide

/-- The residue row at `𝔭₁₁ᵦ`: the unit part of `W0 e` is a
    square in `𝓞_L ⧸ 𝔭₁₁ᵦ` iff the row `![1,0,0,0,0,1,1]`
    kills `e`. -/
theorem BSD_SchaeferResidue_pi11bO_Q (e : Fin 7 → ZMod 2) :
    IsSquare (Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi11bO_Q})
        (BSD_SchaeferUPart_Q 4 e))
      ↔ BSD_SchaeferDot_Q ![1, 0, 0, 0, 0, 1, 1] e = 0 := by
  haveI : Finite
      (BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi11bO_Q}) :=
    (Nat.card_pos_iff.mp (by
      rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
        BSD_SchaeferPi11bO_absNorm_Q]; norm_num)).2
  haveI : Fintype
      (BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi11bO_Q}) :=
    Fintype.ofFinite _
  have hcard : Fintype.card
      (BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi11bO_Q})
      = 11 := by
    rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply,
      ← Ideal.absNorm_apply, BSD_SchaeferPi11bO_absNorm_Q]
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  haveI : CharP (BSD_SchaeferOL_Q ⧸ Ideal.span
      {BSD_SchaeferPi11bO_Q}) 11 := charP_of_card_eq_prime hcard
  let e11 : ZMod 11 ≃+*
      (BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi11bO_Q}) :=
    ZMod.ringEquiv _ hcard
  have hcast : ∀ n : ℕ, e11 (n : ZMod 11)
      = (n : BSD_SchaeferOL_Q ⧸ Ideal.span
        {BSD_SchaeferPi11bO_Q}) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, map_add, ih, map_one, Nat.cast_succ]
  have hnsq : ¬ IsSquare (2 : ZMod 11) :=
    BSD_not_isSquare_two_zmod11_Q
  have hσ0 : (![1, 0, 0, 0, 0, 1, 1] : Fin 7 → ZMod 2) 4 = 0 := by
    decide
  rw [BSD_isSquare_ringEquiv_symm_mk e11]
  refine BSD_SchaeferResidue_sq_iff_Q
    (φ := (e11.symm.toRingHom).comp
      (Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi11bO_Q})))
    (own := 4) (g := (2 : ZMod 11)) (σ := ![1, 0, 0, 0, 0, 1, 1])
    (ρ := ![4, 5, 3, 4, 1, 1, 4]) hnsq hσ0 ?_ ?_ e
  · intro j hj
    fin_cases j
    · show e11.symm (Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi11bO_Q}) (BSD_SchaeferUO_Q 0))
        = (2 : ZMod 11) ^ (1 : ℕ) * (4 : ZMod 11) ^ 2
      have hval : Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi11bO_Q})
            (BSD_SchaeferUO_Q 0)
          = ((10 : ℕ) : BSD_SchaeferOL_Q
              ⧸ Ideal.span {BSD_SchaeferPi11bO_Q}) := by
        rw [← map_natCast (Ideal.Quotient.mk _) (10 : ℕ),
          Ideal.Quotient.eq]
        refine BSD_SchaeferMem_span_of_basis_Q (a := -5) (b := 3)
          (c := 1) ?_
        show (-1 : BSD_SchaeferL_Q) - ((10 : ℕ) : BSD_SchaeferL_Q)
          = BSD_SchaeferPi11b_Q * (((-5 : ℤ) : BSD_SchaeferL_Q)
            + ((3 : ℤ) : BSD_SchaeferL_Q) * BSD_SchaeferEps_Q
            + ((1 : ℤ) : BSD_SchaeferL_Q)
              * (BSD_SchaeferEps_Q ^ 2 - BSD_SchaeferEps_Q + 1))
        simp only [BSD_SchaeferPi11b_Q, BSD_SchaeferEps_Q,
          BSD_SchaeferElt_Q, map_div₀, map_neg, map_one, map_ofNat,
          map_zero, Int.cast_neg, Int.cast_one, Int.cast_ofNat]
        linear_combination
          ((146/2197 - 153 * BSD_SchaeferTheta_Q / 17576
            + 11 * BSD_SchaeferTheta_Q ^ 2 / 17576
            - 3 * BSD_SchaeferTheta_Q ^ 3 / 140608 :
            BSD_SchaeferL_Q)) * BSD_SchaeferTheta_rel_Q
      rw [hval, ← hcast 10, RingEquiv.symm_apply_apply]
      exact BSD_zmod11_t1_Q
    · show e11.symm (Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi11bO_Q}) BSD_SchaeferEpsO_Q)
        = (2 : ZMod 11) ^ (0 : ℕ) * (5 : ZMod 11) ^ 2
      have hval : Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi11bO_Q})
            BSD_SchaeferEpsO_Q
          = ((3 : ℕ) : BSD_SchaeferOL_Q
              ⧸ Ideal.span {BSD_SchaeferPi11bO_Q}) := by
        rw [← map_natCast (Ideal.Quotient.mk _) (3 : ℕ),
          Ideal.Quotient.eq]
        refine BSD_SchaeferMem_span_of_basis_Q (a := -1) (b := 1)
          (c := 0) ?_
        show BSD_SchaeferEps_Q - ((3 : ℕ) : BSD_SchaeferL_Q)
          = BSD_SchaeferPi11b_Q * (((-1 : ℤ) : BSD_SchaeferL_Q)
            + ((1 : ℤ) : BSD_SchaeferL_Q) * BSD_SchaeferEps_Q
            + ((0 : ℤ) : BSD_SchaeferL_Q)
              * (BSD_SchaeferEps_Q ^ 2 - BSD_SchaeferEps_Q + 1))
        simp only [BSD_SchaeferPi11b_Q, BSD_SchaeferEps_Q,
          BSD_SchaeferElt_Q, map_div₀, map_neg, map_one, map_ofNat,
          map_zero, Int.cast_neg, Int.cast_one, Int.cast_ofNat]
        linear_combination
          ((23/1352 - 3 * BSD_SchaeferTheta_Q / 2704 :
            BSD_SchaeferL_Q)) * BSD_SchaeferTheta_rel_Q
      rw [hval, ← hcast 3, RingEquiv.symm_apply_apply]
      exact BSD_zmod11_pin_t1_Q
    · show e11.symm (Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi11bO_Q}) BSD_SchaeferPi2O_Q)
        = (2 : ZMod 11) ^ (0 : ℕ) * (3 : ZMod 11) ^ 2
      have hval : Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi11bO_Q})
            BSD_SchaeferPi2O_Q
          = ((9 : ℕ) : BSD_SchaeferOL_Q
              ⧸ Ideal.span {BSD_SchaeferPi11bO_Q}) := by
        rw [← map_natCast (Ideal.Quotient.mk _) (9 : ℕ),
          Ideal.Quotient.eq]
        refine BSD_SchaeferMem_span_of_basis_Q (a := -4) (b := 2)
          (c := 1) ?_
        show BSD_SchaeferPi2_Q - ((9 : ℕ) : BSD_SchaeferL_Q)
          = BSD_SchaeferPi11b_Q * (((-4 : ℤ) : BSD_SchaeferL_Q)
            + ((2 : ℤ) : BSD_SchaeferL_Q) * BSD_SchaeferEps_Q
            + ((1 : ℤ) : BSD_SchaeferL_Q)
              * (BSD_SchaeferEps_Q ^ 2 - BSD_SchaeferEps_Q + 1))
        simp only [BSD_SchaeferPi2_Q, BSD_SchaeferPi11b_Q,
          BSD_SchaeferEps_Q, BSD_SchaeferElt_Q, map_div₀, map_neg,
          map_one, map_ofNat, map_zero, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat]
        linear_combination
          ((869/17576 - 267 * BSD_SchaeferTheta_Q / 35152
            + 11 * BSD_SchaeferTheta_Q ^ 2 / 17576
            - 3 * BSD_SchaeferTheta_Q ^ 3 / 140608 :
            BSD_SchaeferL_Q)) * BSD_SchaeferTheta_rel_Q
      rw [hval, ← hcast 9, RingEquiv.symm_apply_apply]
      exact BSD_zmod11_pin_t2_Q
    · show e11.symm (Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi11bO_Q}) BSD_SchaeferPi11aO_Q)
        = (2 : ZMod 11) ^ (0 : ℕ) * (4 : ZMod 11) ^ 2
      have hval : Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi11bO_Q})
            BSD_SchaeferPi11aO_Q
          = ((5 : ℕ) : BSD_SchaeferOL_Q
              ⧸ Ideal.span {BSD_SchaeferPi11bO_Q}) := by
        rw [← map_natCast (Ideal.Quotient.mk _) (5 : ℕ),
          Ideal.Quotient.eq]
        refine BSD_SchaeferMem_span_of_basis_Q (a := -2) (b := 2)
          (c := 0) ?_
        show BSD_SchaeferPi11a_Q - ((5 : ℕ) : BSD_SchaeferL_Q)
          = BSD_SchaeferPi11b_Q * (((-2 : ℤ) : BSD_SchaeferL_Q)
            + ((2 : ℤ) : BSD_SchaeferL_Q) * BSD_SchaeferEps_Q
            + ((0 : ℤ) : BSD_SchaeferL_Q)
              * (BSD_SchaeferEps_Q ^ 2 - BSD_SchaeferEps_Q + 1))
        simp only [BSD_SchaeferPi11a_Q, BSD_SchaeferPi11b_Q,
          BSD_SchaeferEps_Q, BSD_SchaeferElt_Q, map_div₀, map_neg,
          map_one, map_ofNat, map_zero, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat]
        linear_combination
          ((23/676 - 3 * BSD_SchaeferTheta_Q / 1352 :
            BSD_SchaeferL_Q)) * BSD_SchaeferTheta_rel_Q
      rw [hval, ← hcast 5, RingEquiv.symm_apply_apply]
      exact BSD_zmod11_t3_Q
    · exact absurd rfl hj
    · show e11.symm (Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi11bO_Q}) BSD_SchaeferPi13aO_Q)
        = (2 : ZMod 11) ^ (1 : ℕ) * (1 : ZMod 11) ^ 2
      have hval : Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi11bO_Q})
            BSD_SchaeferPi13aO_Q
          = ((2 : ℕ) : BSD_SchaeferOL_Q
              ⧸ Ideal.span {BSD_SchaeferPi11bO_Q}) := by
        rw [← map_natCast (Ideal.Quotient.mk _) (2 : ℕ),
          Ideal.Quotient.eq]
        refine BSD_SchaeferMem_span_of_basis_Q (a := -1) (b := 1)
          (c := 1) ?_
        show BSD_SchaeferPi13a_Q - ((2 : ℕ) : BSD_SchaeferL_Q)
          = BSD_SchaeferPi11b_Q * (((-1 : ℤ) : BSD_SchaeferL_Q)
            + ((1 : ℤ) : BSD_SchaeferL_Q) * BSD_SchaeferEps_Q
            + ((1 : ℤ) : BSD_SchaeferL_Q)
              * (BSD_SchaeferEps_Q ^ 2 - BSD_SchaeferEps_Q + 1))
        simp only [BSD_SchaeferPi13a_Q, BSD_SchaeferPi11b_Q,
          BSD_SchaeferEps_Q, BSD_SchaeferElt_Q, map_div₀, map_neg,
          map_one, map_ofNat, map_zero, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat]
        linear_combination
          ((285/8788 - 57 * BSD_SchaeferTheta_Q / 8788
            + 11 * BSD_SchaeferTheta_Q ^ 2 / 17576
            - 3 * BSD_SchaeferTheta_Q ^ 3 / 140608 :
            BSD_SchaeferL_Q)) * BSD_SchaeferTheta_rel_Q
      rw [hval, ← hcast 2, RingEquiv.symm_apply_apply]
      exact BSD_zmod11_pin_t5_Q
    · show e11.symm (Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi11bO_Q}) BSD_SchaeferPi13bO_Q)
        = (2 : ZMod 11) ^ (1 : ℕ) * (4 : ZMod 11) ^ 2
      have hval : Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi11bO_Q})
            BSD_SchaeferPi13bO_Q
          = ((10 : ℕ) : BSD_SchaeferOL_Q
              ⧸ Ideal.span {BSD_SchaeferPi11bO_Q}) := by
        rw [← map_natCast (Ideal.Quotient.mk _) (10 : ℕ),
          Ideal.Quotient.eq]
        refine BSD_SchaeferMem_span_of_basis_Q (a := -3) (b := 3)
          (c := -1) ?_
        show BSD_SchaeferPi13b_Q - ((10 : ℕ) : BSD_SchaeferL_Q)
          = BSD_SchaeferPi11b_Q * (((-3 : ℤ) : BSD_SchaeferL_Q)
            + ((3 : ℤ) : BSD_SchaeferL_Q) * BSD_SchaeferEps_Q
            + ((-1 : ℤ) : BSD_SchaeferL_Q)
              * (BSD_SchaeferEps_Q ^ 2 - BSD_SchaeferEps_Q + 1))
        simp only [BSD_SchaeferPi13b_Q, BSD_SchaeferPi11b_Q,
          BSD_SchaeferEps_Q, BSD_SchaeferElt_Q, map_div₀, map_neg,
          map_one, map_ofNat, map_zero, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat]
        linear_combination
          ((313/8788 + 9 * BSD_SchaeferTheta_Q / 4394
            - 11 * BSD_SchaeferTheta_Q ^ 2 / 17576
            + 3 * BSD_SchaeferTheta_Q ^ 3 / 140608 :
            BSD_SchaeferL_Q)) * BSD_SchaeferTheta_rel_Q
      rw [hval, ← hcast 10, RingEquiv.symm_apply_apply]
      exact BSD_zmod11_t1_Q
  · intro j hj
    fin_cases j
    · show (4 : ZMod 11) ≠ 0; exact BSD_zmod11_ne4_Q
    · show (5 : ZMod 11) ≠ 0; exact BSD_zmod11_ne5_Q
    · show (3 : ZMod 11) ≠ 0; exact BSD_zmod11_ne3_Q
    · show (4 : ZMod 11) ≠ 0; exact BSD_zmod11_ne4_Q
    · exact absurd rfl hj
    · show (1 : ZMod 11) ≠ 0; exact one_ne_zero
    · show (4 : ZMod 11) ≠ 0; exact BSD_zmod11_ne4_Q

/-! ## §B — the pinned-leg bridge (G1) and the assembly.

At a prime `span {πO}` (the contraction of `𝔮`) whose
own-th basis element is `πO`, with valuation table `htab`,
residue row `σ`, and a pinned uniformizer `π` whose ratio
`πO / π` presents as `z / b` with leg-value `legw`, the
pinned leg of the span class `P e` is
`Dot σ e + (e own) * legw`. All four places have
`legw = 1` (PINNED-PROBE-2026-12-25). -/

/-- Square-times invariance of `IsSquare` in a field. -/
theorem BSD_isSquare_mul_sq_iff_Q {κ : Type} [Field κ]
    {X t : κ} (ht : t ≠ 0) :
    (IsSquare (X * (t * t)) ↔ IsSquare X) := by
  constructor
  · intro h
    have hsq : IsSquare (t * t)⁻¹ := ⟨t⁻¹, by rw [mul_inv_rev]⟩
    have h2 := IsSquare.mul h hsq
    rwa [mul_inv_cancel_right₀ (mul_ne_zero ht ht)] at h2
  · intro h
    exact IsSquare.mul h ⟨t, rfl⟩

open Classical in
/-- **The pinned-leg bridge.** -/
theorem BSD_legPin_P_Q {𝔮 : BSD_PlaceQ} {πO : BSD_SchaeferOL_Q}
    {own : Fin 7} {π : BSD_SchaeferL_Qˣ}
    {z b : BSD_SchaeferOL_Q} {σ : Fin 7 → ZMod 2} {legw : ZMod 2}
    (hcontract : BSD_contractToL_Q 𝔮 = Ideal.span {πO})
    (hUOown : BSD_SchaeferUO_Q own = πO)
    (htab : ∀ j, (factorization (Ideal.span {BSD_SchaeferUO_Q j}))
        (BSD_contractToL_Q 𝔮) = if j = own then 1 else 0)
    (hfactself : factorization (BSD_contractToL_Q 𝔮)
      = Finsupp.single (BSD_contractToL_Q 𝔮) 1)
    (hπ : BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮) π = 1)
    (hz : z ≠ 0) (hb : b ≠ 0)
    (hz𝔭 : z ∉ BSD_contractToL_Q 𝔮)
    (hb𝔭 : b ∉ BSD_contractToL_Q 𝔮)
    (hu : ((πO : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q)
        / (π : BSD_SchaeferL_Q)
        = (z : BSD_SchaeferL_Q) / (b : BSD_SchaeferL_Q))
    (hres : ∀ e, IsSquare (Ideal.Quotient.mk
        (BSD_contractToL_Q 𝔮) (BSD_SchaeferUPart_Q own e))
      ↔ BSD_SchaeferDot_Q σ e = 0)
    (hw : (if IsSquare (Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
        (z * b)) then (0 : ZMod 2) else 1) = legw)
    (e : Fin 7 → ZMod 2) :
    BSD_legPin_Q 𝔮 π hπ (BSD_SchaeferP_Q e)
      = BSD_SchaeferDot_Q σ e + (e own) * legw := by
  classical
  haveI : NeZero (BSD_contractToL_Q 𝔮) :=
    ⟨BSD_contractToL_ne_bot_Q 𝔮⟩
  haveI : Fintype (BSD_SchaeferOL_Q ⧸ BSD_contractToL_Q 𝔮) :=
    Fintype.ofFinite _
  have hprime : (BSD_contractToL_Q 𝔮).IsPrime :=
    BSD_contractToL_isPrime_Q 𝔮
  have hPrime : Prime (BSD_contractToL_Q 𝔮) :=
    (BSD_prime_of_mem_factorization_support_Q
      (I := BSD_contractToL_Q 𝔮) (𝔓 := BSD_contractToL_Q 𝔮) (by
        rw [Finsupp.mem_support_iff, hfactself,
          Finsupp.single_eq_same]; norm_num)).1
  have htop : BSD_contractToL_Q 𝔮 ≠ ⊤ :=
    fun h => hPrime.2.1 (Ideal.isUnit_iff.mpr h)
  have hUO0 : ∀ j, BSD_SchaeferUO_Q j ≠ 0 := by
    intro j hj
    have h0 : (BSD_SchaeferU_Q j : BSD_SchaeferL_Q) = 0 := by
      rw [← BSD_SchaeferUO_coe_Q j, hj]; rfl
    exact Units.ne_zero _ h0
  have hmul' : ∀ {x y : BSD_SchaeferOL_Q},
      x ∉ BSD_contractToL_Q 𝔮 → y ∉ BSD_contractToL_Q 𝔮
      → x * y ∉ BSD_contractToL_Q 𝔮 :=
    fun hx hy h => (hprime.mem_or_mem h).elim hx hy
  have hpow' : ∀ x : BSD_SchaeferOL_Q,
      x ∉ BSD_contractToL_Q 𝔮
      → x ^ 2 ∉ BSD_contractToL_Q 𝔮 := by
    intro x hx h
    rw [pow_two] at h
    exact hx ((hprime.mem_or_mem h).elim id id)
  have hUOnotmem : ∀ j, j ≠ own
      → BSD_SchaeferUO_Q j ∉ BSD_contractToL_Q 𝔮 := by
    intro j hj hmem
    have hdvd : BSD_contractToL_Q 𝔮
        ∣ Ideal.span {BSD_SchaeferUO_Q j} :=
      Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr
        (Set.singleton_subset_iff.mpr hmem))
    have hI : Ideal.span {BSD_SchaeferUO_Q j} ≠ ⊥ := by
      rw [ne_eq, Ideal.span_singleton_eq_bot]
      exact hUO0 j
    have hge : 1 ≤ (factorization
        (Ideal.span {BSD_SchaeferUO_Q j}))
        (BSD_contractToL_Q 𝔮) := by
      rw [BSD_le_factorization_of_prime_iff_Q hPrime hI 1,
        pow_one]
      exact hdvd
    rw [htab j, if_neg hj] at hge
    exact absurd hge (by decide)
  have hUPne : BSD_SchaeferUPart_Q own e ≠ 0 := by
    rw [BSD_SchaeferUPart_Q]
    exact Finset.prod_ne_zero_iff.mpr fun j _ =>
      pow_ne_zero _ (hUO0 j)
  have hUPnotmem : BSD_SchaeferUPart_Q own e
      ∉ BSD_contractToL_Q 𝔮 := by
    intro hmem
    have hprod : ∀ (s : Finset (Fin 7))
        (f : Fin 7 → BSD_SchaeferOL_Q),
        (∏ j ∈ s, f j) ∈ BSD_contractToL_Q 𝔮
        → ∃ j ∈ s, f j ∈ BSD_contractToL_Q 𝔮 := by
      intro s f
      induction s using Finset.induction_on with
      | empty =>
        intro h
        rw [Finset.prod_empty] at h
        exact (hprime.one_notMem h).elim
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        intro hm
        rcases hprime.mem_or_mem hm with h | h
        · exact ⟨a, Finset.mem_insert_self a s, h⟩
        · obtain ⟨j, hj, hjm⟩ := ih h
          exact ⟨j, Finset.mem_insert_of_mem hj, hjm⟩
    rw [BSD_SchaeferUPart_Q] at hmem
    obtain ⟨j, hj, hjm⟩ := hprod _ _ hmem
    have hj' : j ≠ own := fun h =>
      (Finset.mem_sdiff.mp hj).2 (Finset.mem_singleton.mpr h)
    have hval : (e j).val = 0 ∨ (e j).val = 1 := by
      have hlt : (e j).val < 2 := ZMod.val_lt (e j)
      omega
    rcases hval with h0 | h1
    · rw [h0, pow_zero] at hjm
      exact htop (Ideal.eq_top_iff_one _ |>.mpr hjm)
    · rw [h1, pow_one] at hjm
      exact hUOnotmem j hj' hjm
  obtain ⟨w, hwrep⟩ : ∃ w : BSD_SchaeferL_Qˣ,
      BSD_classRep_Q (BSD_SchaeferP_Q e)
        = BSD_SchaeferW0Unit_Q e * (w * w) := by
    have hrep : BSD_SchaeferClassOf_Q
        (BSD_classRep_Q (BSD_SchaeferP_Q e))
        = BSD_SchaeferClassOf_Q (BSD_SchaeferW0Unit_Q e) := by
      rw [BSD_classOf_classRep_Q, BSD_classOf_W0Unit_Q]
    have hmem : (BSD_classRep_Q (BSD_SchaeferP_Q e))⁻¹
        * BSD_SchaeferW0Unit_Q e ∈ BSD_SchaeferSqSub_Q :=
      (QuotientGroup.eq).mp hrep
    obtain ⟨w, hwrep⟩ := (BSD_SchaeferSqSub_mem_Q _).mp hmem
    refine ⟨w⁻¹, ?_⟩
    have hsq : (w⁻¹ * w⁻¹) = (w * w)⁻¹ := by
      rw [mul_inv_rev, mul_comm]
    rw [hsq, hwrep]
    group
  have hW0ne : BSD_SchaeferW0_Q e ≠ 0 := by
    rw [BSD_SchaeferW0_Q]
    exact Finset.prod_ne_zero_iff.mpr fun j _ =>
      pow_ne_zero _ (hUO0 j)
  have hvW : BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮)
      (BSD_SchaeferW0Unit_Q e) = ((e own).val : ℤ) := by
    rw [BSD_valuationFrac_coeUnit_Q _ hW0ne
      (BSD_SchaeferW0Unit_Q e) (BSD_W0Unit_coe_Q e),
      BSD_SchaeferFactorization_W0_Q htab e]
  have hpar : BSD_valuationParity_Q (BSD_contractToL_Q 𝔮)
      (BSD_SchaeferP_Q e)
      = ((e own).val : ℤ) + 2 * BSD_valuationFrac_Q
          (BSD_contractToL_Q 𝔮) w := by
    have h1 : BSD_valuationParity_Q (BSD_contractToL_Q 𝔮)
        (BSD_SchaeferP_Q e)
        = BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮)
          (BSD_classRep_Q (BSD_SchaeferP_Q e)) := rfl
    rw [h1, hwrep, BSD_valuationFrac_mul_Q,
      BSD_valuationFrac_mul_Q, hvW]
    ring
  set s : BSD_SchaeferL_Qˣ := w * π
    ^ (-(BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮) w)) with hsdef
  have hsval : BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮) s
      = 0 := by
    rw [hsdef, BSD_valuationFrac_mul_Q,
      BSD_valuationFrac_zpow_Q, hπ]
    ring
  obtain ⟨zs, bs, hzs, hbs, hzs𝔭, hbs𝔭, hs_eq⟩ :=
    BSD_exists_unitRep_Q 𝔮 s hsval
  have hadj : BSD_unitAdjustPin_Q 𝔮 π (BSD_SchaeferP_Q e)
      = BSD_SchaeferW0Unit_Q e
        * π ^ (-(((e own).val : ℤ))) * (s * s) := by
    rw [BSD_unitAdjustPin_Q, hwrep, hpar, hsdef,
      show (-(((e own).val : ℤ)
          + 2 * BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮) w))
        = -((e own).val : ℤ)
          + (-(BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮) w))
          + (-(BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮) w))
        by ring,
      zpow_add, zpow_add]
    ac_rfl
  have hπOne : ((πO : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q)
      ≠ 0 := BSD_OL_coe_ne_zero_Q (by
        rw [← hUOown]; exact hUO0 own)
  set πOu : BSD_SchaeferL_Qˣ :=
    Units.mk0 ((πO : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q) hπOne
    with hπOu
  set Uu : BSD_SchaeferL_Qˣ :=
    Units.mk0 ((BSD_SchaeferUPart_Q own e : BSD_SchaeferOL_Q)
      : BSD_SchaeferL_Q) (BSD_OL_coe_ne_zero_Q hUPne) with hUu
  have hW0split : BSD_SchaeferW0Unit_Q e
      = πOu ^ (e own).val * Uu := by
    have hOL : BSD_SchaeferW0_Q e
        = πO ^ (e own).val * BSD_SchaeferUPart_Q own e := by
      rw [← hUOown]; exact BSD_SchaeferW0_eq_mul_UPart_Q own e
    apply Units.ext
    rw [BSD_W0Unit_coe_Q]
    have h2 := congrArg (fun x : BSD_SchaeferOL_Q =>
      (x : BSD_SchaeferL_Q)) hOL
    rw [h2]
    simp only [hπOu, hUu, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_mk0, map_pow, map_mul]
  have hadj2 : BSD_unitAdjustPin_Q 𝔮 π (BSD_SchaeferP_Q e)
      = πOu ^ (e own).val * Uu
        * π ^ (-(((e own).val : ℤ))) * (s * s) := by
    rw [hadj, hW0split]
  have hmkUP : Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
      (BSD_SchaeferUPart_Q own e) ≠ 0 := by
    rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]; exact hUPnotmem
  have hmkzs : Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) zs
      ≠ 0 := by
    rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]; exact hzs𝔭
  have hmkbs : Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) bs
      ≠ 0 := by
    rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]; exact hbs𝔭
  have ht0 : (Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) zs
      / Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) bs) ≠ 0 :=
    div_ne_zero hmkzs hmkbs
  have hcases : (e own) = 0 ∨ (e own) = 1 := by
    have h : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
    exact h _
  have hmkb0 : (Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) b)
      ≠ 0 := by
    rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]; exact hb𝔭
  have hww : IsSquare (Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) z
        / Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) b)
      ↔ IsSquare (Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
        (z * b)) := by
    have hform : (Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) z
        / Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) b)
        * ((Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) b)
          * (Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) b))
        = Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) (z * b) := by
      rw [map_mul]
      field_simp [hmkb0]
    rw [← hform]
    exact (BSD_isSquare_mul_sq_iff_Q hmkb0).symm
  rcases hcases with hk0 | hk1
  · have hk : (e own).val = 0 := by rw [hk0]; decide
    have hadj0 : BSD_unitAdjustPin_Q 𝔮 π (BSD_SchaeferP_Q e)
        = Uu * (s * s) := by
      rw [hadj2, hk]
      simp only [pow_zero, Nat.cast_zero, neg_zero, zpow_zero,
        one_mul, mul_one]
    have hrep : (BSD_unitAdjustPin_Q 𝔮 π (BSD_SchaeferP_Q e)
          : BSD_SchaeferL_Q)
        = ((BSD_SchaeferUPart_Q own e * zs ^ 2
            : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q)
          / ((bs ^ 2 : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q) := by
      have h1 : (BSD_unitAdjustPin_Q 𝔮 π (BSD_SchaeferP_Q e)
            : BSD_SchaeferL_Q)
          = (BSD_SchaeferUPart_Q own e : BSD_SchaeferL_Q)
            * (((zs : BSD_SchaeferL_Q) / (bs : BSD_SchaeferL_Q))
              * ((zs : BSD_SchaeferL_Q)
                / (bs : BSD_SchaeferL_Q))) := by
        have h := congrArg (fun u : BSD_SchaeferL_Qˣ =>
          (u : BSD_SchaeferL_Q)) hadj0
        rw [hUu] at h
        push_cast at h
        rw [hs_eq] at h
        simp only [Units.val_mk0] at h
        exact h
      rw [h1]
      push_cast
      field_simp [BSD_OL_coe_ne_zero_Q hbs]
    have hUP0 : BSD_unitPartPin_Q 𝔮 π hπ (BSD_SchaeferP_Q e)
        = Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
            (BSD_SchaeferUPart_Q own e)
          * ((Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) zs
              / Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) bs)
            * (Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) zs
              / Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) bs)) := by
      rw [BSD_unitPartPin_eq_of_rep_Q 𝔮 π hπ _
        (mul_ne_zero hUPne (pow_ne_zero 2 hzs))
        (pow_ne_zero 2 hbs)
        (hmul' hUPnotmem (hpow' zs hzs𝔭))
        (hpow' bs hbs𝔭)
        hrep]
      simp only [map_mul, map_pow, pow_two]
      field_simp [hmkUP, hmkzs, hmkbs]
    have hsq0 : IsSquare (BSD_unitPartPin_Q 𝔮 π hπ
        (BSD_SchaeferP_Q e)) ↔ BSD_SchaeferDot_Q σ e = 0 := by
      rw [hUP0]
      exact (BSD_isSquare_mul_sq_iff_Q ht0).trans (hres e)
    rw [BSD_legPin_Q]
    by_cases hD : BSD_SchaeferDot_Q σ e = 0
    · rw [if_pos (hsq0.mpr hD), hk0, hD]
      simp
    · have hD1 : BSD_SchaeferDot_Q σ e = 1 := by
        have h : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
        rcases h _ with h' | h'
        · exact absurd h' hD
        · exact h'
      rw [if_neg (fun h => hD (hsq0.mp h)), hk0, hD1]
      simp
  · have hk : (e own).val = 1 := by rw [hk1]; decide
    have hadj1 : BSD_unitAdjustPin_Q 𝔮 π (BSD_SchaeferP_Q e)
        = Uu * (πOu * π⁻¹) * (s * s) := by
      rw [hadj2, hk]
      simp only [pow_one, Nat.cast_one, zpow_neg, zpow_one]
      ac_rfl
    have hu'' : (πOu : BSD_SchaeferL_Q)
        * (π : BSD_SchaeferL_Q)⁻¹
        = (z : BSD_SchaeferL_Q) / (b : BSD_SchaeferL_Q) := by
      rw [hπOu, Units.val_mk0, ← div_eq_mul_inv]
      exact hu
    have hmkz : Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) z
        ≠ 0 := by
      rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]; exact hz𝔭
    have hmkb : Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) b
        ≠ 0 := by
      rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]; exact hb𝔭
    have hrep : (BSD_unitAdjustPin_Q 𝔮 π (BSD_SchaeferP_Q e)
          : BSD_SchaeferL_Q)
        = ((BSD_SchaeferUPart_Q own e * z * zs ^ 2
            : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q)
          / ((b * bs ^ 2 : BSD_SchaeferOL_Q)
            : BSD_SchaeferL_Q) := by
      have h1 : (BSD_unitAdjustPin_Q 𝔮 π (BSD_SchaeferP_Q e)
            : BSD_SchaeferL_Q)
          = (BSD_SchaeferUPart_Q own e : BSD_SchaeferL_Q)
            * ((z : BSD_SchaeferL_Q) / (b : BSD_SchaeferL_Q))
            * (((zs : BSD_SchaeferL_Q) / (bs : BSD_SchaeferL_Q))
              * ((zs : BSD_SchaeferL_Q)
                / (bs : BSD_SchaeferL_Q))) := by
        have h := congrArg (fun u : BSD_SchaeferL_Qˣ =>
          (u : BSD_SchaeferL_Q)) hadj1
        rw [Units.val_mul, Units.val_mul, Units.val_mul,
          Units.val_mul, Units.val_inv_eq_inv_val] at h
        rw [hu''] at h
        rw [hs_eq] at h
        rw [hUu] at h
        simp only [Units.val_mk0] at h
        exact h
      rw [h1]
      push_cast
      field_simp [BSD_OL_coe_ne_zero_Q hb,
        BSD_OL_coe_ne_zero_Q hbs]
    have hUP1 : BSD_unitPartPin_Q 𝔮 π hπ (BSD_SchaeferP_Q e)
        = (Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
            (BSD_SchaeferUPart_Q own e)
          * (Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) z
            / Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) b))
          * ((Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) zs
              / Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) bs)
            * (Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) zs
              / Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) bs)) := by
      rw [BSD_unitPartPin_eq_of_rep_Q 𝔮 π hπ _
        (mul_ne_zero (mul_ne_zero hUPne hz) (pow_ne_zero 2 hzs))
        (mul_ne_zero hb (pow_ne_zero 2 hbs))
        (hmul' (hmul' hUPnotmem hz𝔭) (hpow' zs hzs𝔭))
        (hmul' hb𝔭 (hpow' bs hbs𝔭))
        hrep]
      simp only [map_mul, map_pow, pow_two]
      field_simp [hmkUP, hmkz, hmkb, hmkzs, hmkbs]
    have hsq1 : IsSquare (BSD_unitPartPin_Q 𝔮 π hπ
        (BSD_SchaeferP_Q e))
        ↔ (IsSquare (Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
            (BSD_SchaeferUPart_Q own e))
          ↔ IsSquare (Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
            (z * b))) := by
      rw [hUP1]
      refine ((BSD_isSquare_mul_sq_iff_Q ht0).trans
        (BSD_isSquare_mul_iff_of_finiteField hmkUP
          (div_ne_zero hmkz hmkb))).trans ?_
      constructor
      · intro h
        exact ⟨fun hU => hww.mp (h.mp hU),
          fun hW => h.mpr (hww.mpr hW)⟩
      · intro h
        exact ⟨fun hU => hww.mpr (h.mp hU),
          fun hW => h.mpr (hww.mp hW)⟩
    have hD : BSD_SchaeferDot_Q σ e = 0
        ∨ BSD_SchaeferDot_Q σ e = 1 := by
      have h : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
      exact h _
    rw [BSD_legPin_Q, hk1, ← hw]
    by_cases hU : IsSquare (Ideal.Quotient.mk
        (BSD_contractToL_Q 𝔮) (BSD_SchaeferUPart_Q own e)) <;>
      by_cases hW : IsSquare (Ideal.Quotient.mk
        (BSD_contractToL_Q 𝔮) (z * b))
    · have hD0 : BSD_SchaeferDot_Q σ e = 0 := (hres e).mp hU
      rw [if_pos (hsq1.mpr ⟨fun _ => hW, fun _ => hU⟩),
        if_pos hW, hD0]
      simp
    · have hD0 : BSD_SchaeferDot_Q σ e = 0 := (hres e).mp hU
      have hn : ¬ IsSquare (BSD_unitPartPin_Q 𝔮 π hπ
          (BSD_SchaeferP_Q e)) :=
        fun h => hW ((hsq1.mp h).mp hU)
      rw [if_neg hn, if_neg hW, hD0]
      simp
    · have hD1 : BSD_SchaeferDot_Q σ e = 1 := by
        rcases hD with h' | h'
        · exact absurd ((hres e).mpr h') hU
        · exact h'
      have hn : ¬ IsSquare (BSD_unitPartPin_Q 𝔮 π hπ
          (BSD_SchaeferP_Q e)) :=
        fun h => hU ((hsq1.mp h).mpr hW)
      rw [if_neg hn, if_pos hW, hD1]
      simp
    · have hD1 : BSD_SchaeferDot_Q σ e = 1 := by
        rcases hD with h' | h'
        · exact absurd ((hres e).mpr h') hU
        · exact h'
      have hsq : IsSquare (BSD_unitPartPin_Q 𝔮 π hπ
          (BSD_SchaeferP_Q e)) :=
        hsq1.mpr ⟨fun h => (hU h).elim, fun h => (hW h).elim⟩
      rw [if_pos hsq, if_neg hW, hD1]
      decide

/-- `-1` lies in no prime ideal (it is a unit). -/
theorem BSD_neg_one_notMem_of_isPrime_Q
    {𝔭 : Ideal BSD_SchaeferOL_Q} (h𝔭 : 𝔭.IsPrime) :
    (-1 : BSD_SchaeferOL_Q) ∉ 𝔭 := by
  intro h
  have h1 : Ideal.span {(-1 : BSD_SchaeferOL_Q)} = ⊤ :=
    Ideal.span_singleton_eq_top.mpr isUnit_one.neg
  have h2 : Ideal.span {(-1 : BSD_SchaeferOL_Q)} ≤ 𝔭 :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h)
  rw [h1] at h2
  exact h𝔭.ne_top (top_unique h2)

/-- The `𝔞`-side identity at `11`: `π₁₁ₐ · π₁₁ᵦ² = 11 · (-1)`
    in `L` (the `Associated` content of
    `BSD_SchaeferAssoc_eleven_Q`, as an `L`-identity). -/
theorem BSD_pi11a_mul_pi11b_sq_Q :
    BSD_SchaeferPi11a_Q * BSD_SchaeferPi11b_Q ^ 2
      = (11 : BSD_SchaeferL_Q) * (-1) := by
  simp only [BSD_SchaeferPi11a_Q, BSD_SchaeferPi11b_Q,
    BSD_SchaeferElt_Q, map_div₀, map_neg, map_one, map_ofNat]
  linear_combination ((9 * BSD_SchaeferTheta_Q ^ 3 / 70304
      - 93 * BSD_SchaeferTheta_Q ^ 2 / 35152
      + 653 * BSD_SchaeferTheta_Q / 35152 - 839 / 8788 :
      BSD_SchaeferL_Q)) * BSD_SchaeferTheta_rel_Q

/-- The identity at `13`: `π₁₃ₐ · π₁₃ᵦ = 13 · (-1)` in `L`. -/
theorem BSD_pi13a_mul_pi13b_Q :
    BSD_SchaeferPi13a_Q * BSD_SchaeferPi13b_Q
      = (13 : BSD_SchaeferL_Q) * (-1) := by
  simp only [BSD_SchaeferPi13a_Q, BSD_SchaeferPi13b_Q,
    BSD_SchaeferElt_Q, map_div₀, map_neg, map_one, map_ofNat,
    map_zero]
  linear_combination ((-1 / 13 : BSD_SchaeferL_Q))
    * BSD_SchaeferTheta_rel_Q

/-- `-1` is not a square in `ZMod 11` (squares: `0, 1, 3, 4, 5, 9`). -/
theorem BSD_zmod11_not_isSquare_neg_one_Q :
    ¬ IsSquare (-1 : ZMod 11) := by decide

/-- Per-prime pinned evaluation at `𝔭₁₁ₐ`: the leg of `P e` is
    `Dot σ₁₁ₐ e + (e 3) · 1`, with `σ₁₁ₐ = ![1, 1, 1, 0, 0, 1, 1]`
    and legw `= 1` (the unit part of `π̂₁₁ₐ = (11 : L)` at `𝔭₁₁ₐ`
    is the nonsquare class `-1`). -/
theorem BSD_legPin_P_11a_Q (e : Fin 7 → ZMod 2) :
    BSD_legPin_Q BSD_place11a_Q BSD_pin11a_Q BSD_pin11a_val_Q
      (BSD_SchaeferP_Q e)
      = BSD_SchaeferDot_Q ![1, 1, 1, 0, 0, 1, 1] e + (e 3) * 1 := by
  have hpr : (Ideal.span {BSD_SchaeferPi11aO_Q}).IsPrime :=
    BSD_place11a_contract_Q ▸ BSD_contractToL_isPrime_Q _
  have hPi11b : BSD_SchaeferPi11b_Q ≠ 0 := by
    have h := BSD_OL_coe_ne_zero_Q BSD_SchaeferPi11bO_ne_zero_Q
    rwa [BSD_SchaeferPi11bO_coe_Q] at h
  have ht : (Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi11aO_Q})
      BSD_SchaeferPi11bO_Q) ≠ 0 := by
    rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact BSD_SchaeferPi11bO_not_mem_pi11aO_Q
  have hu : ((BSD_SchaeferPi11aO_Q : BSD_SchaeferOL_Q)
        : BSD_SchaeferL_Q) / (BSD_pin11a_Q : BSD_SchaeferL_Q)
      = (((-1 : BSD_SchaeferOL_Q)) : BSD_SchaeferL_Q)
        / (((BSD_SchaeferPi11bO_Q ^ 2 : BSD_SchaeferOL_Q))
          : BSD_SchaeferL_Q) := by
    rw [show (BSD_pin11a_Q : BSD_SchaeferL_Q)
        = (11 : BSD_SchaeferL_Q) from rfl,
      show ((BSD_SchaeferPi11aO_Q : BSD_SchaeferOL_Q)
          : BSD_SchaeferL_Q) = BSD_SchaeferPi11a_Q from
        BSD_SchaeferPi11aO_coe_Q,
      show (((-1 : BSD_SchaeferOL_Q)) : BSD_SchaeferL_Q)
        = (-1 : BSD_SchaeferL_Q) from by simp,
      show (((BSD_SchaeferPi11bO_Q ^ 2 : BSD_SchaeferOL_Q))
          : BSD_SchaeferL_Q) = BSD_SchaeferPi11b_Q ^ 2 from by
        simp only [← BSD_algebraMap_coe_Q, map_pow,
          BSD_SchaeferPi11bO_coe_Q],
      div_eq_div_iff (by norm_num) (pow_ne_zero 2 hPi11b)]
    linear_combination BSD_pi11a_mul_pi11b_sq_Q
  have hUP : BSD_SchaeferUPart_Q 3 ![1, 0, 0, 0, 0, 0, 0]
      = -1 := by
    have h1 : BSD_SchaeferW0_Q ![1, 0, 0, 0, 0, 0, 0]
        = BSD_SchaeferUPart_Q 3 ![1, 0, 0, 0, 0, 0, 0] := by
      rw [BSD_SchaeferW0_eq_mul_UPart_Q 3,
        show ((![1, 0, 0, 0, 0, 0, 0] : Fin 7 → ZMod 2) 3).val = 0
          from by decide, pow_zero, one_mul]
    rw [← h1, BSD_SchaeferW0_Q, Fin.prod_univ_seven]
    rw [show ((![1, 0, 0, 0, 0, 0, 0] : Fin 7 → ZMod 2) 0).val = 1
          from by decide,
      show ((![1, 0, 0, 0, 0, 0, 0] : Fin 7 → ZMod 2) 1).val = 0
          from by decide,
      show ((![1, 0, 0, 0, 0, 0, 0] : Fin 7 → ZMod 2) 2).val = 0
          from by decide,
      show ((![1, 0, 0, 0, 0, 0, 0] : Fin 7 → ZMod 2) 3).val = 0
          from by decide,
      show ((![1, 0, 0, 0, 0, 0, 0] : Fin 7 → ZMod 2) 4).val = 0
          from by decide,
      show ((![1, 0, 0, 0, 0, 0, 0] : Fin 7 → ZMod 2) 5).val = 0
          from by decide,
      show ((![1, 0, 0, 0, 0, 0, 0] : Fin 7 → ZMod 2) 6).val = 0
          from by decide]
    simp only [pow_zero, pow_one, mul_one, one_mul]
    rw [show BSD_SchaeferUO_Q 0 = -1 from rfl]
  have hnsq : ¬ IsSquare (Ideal.Quotient.mk
      (Ideal.span {BSD_SchaeferPi11aO_Q})
      ((-1) * BSD_SchaeferPi11bO_Q ^ 2)) := by
    haveI : Finite
        (BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi11aO_Q}) :=
      (Nat.card_pos_iff.mp (by
        rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
          BSD_SchaeferPi11aO_absNorm_Q]; norm_num)).2
    haveI : Fintype
        (BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi11aO_Q}) :=
      Fintype.ofFinite _
    have hcard : Fintype.card
        (BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi11aO_Q})
        = 11 := by
      rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply,
        ← Ideal.absNorm_apply, BSD_SchaeferPi11aO_absNorm_Q]
    haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    haveI : CharP (BSD_SchaeferOL_Q ⧸ Ideal.span
        {BSD_SchaeferPi11aO_Q}) 11 := charP_of_card_eq_prime hcard
    let e11 : ZMod 11 ≃+*
        (BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi11aO_Q}) :=
      ZMod.ringEquiv _ hcard
    intro hsq
    rw [BSD_isSquare_ringEquiv_symm_mk e11] at hsq
    simp only [map_mul, map_pow, map_neg, map_one] at hsq
    have hu0 : e11.symm (Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi11aO_Q})
        BSD_SchaeferPi11bO_Q) ≠ 0 := by
      intro h
      have h0 : (Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi11aO_Q})
          BSD_SchaeferPi11bO_Q) = 0 := by
        have h1 := congrArg e11 h
        rwa [map_zero, RingEquiv.apply_symm_apply] at h1
      rw [Ideal.Quotient.eq_zero_iff_mem] at h0
      exact BSD_SchaeferPi11bO_not_mem_pi11aO_Q h0
    have h2 : IsSquare (-1 : ZMod 11) := by
      rw [pow_two] at hsq
      exact (BSD_isSquare_mul_sq_iff_Q hu0).mp hsq
    exact BSD_zmod11_not_isSquare_neg_one_Q h2
  have hnsq' : ¬ IsSquare (Ideal.Quotient.mk
      (BSD_contractToL_Q BSD_place11a_Q)
      ((-1) * BSD_SchaeferPi11bO_Q ^ 2)) := by
    rwa [BSD_place11a_contract_Q]
  have htab : ∀ j, (factorization
        (Ideal.span {BSD_SchaeferUO_Q j}))
        (BSD_contractToL_Q BSD_place11a_Q)
      = if j = 3 then 1 else 0 := fun j => by
    rw [BSD_place11a_contract_Q]
    exact BSD_SchaeferFactorization_at_pi11aO_Q j
  have hfactself : factorization
        (BSD_contractToL_Q BSD_place11a_Q)
      = Finsupp.single (BSD_contractToL_Q BSD_place11a_Q) 1 := by
    rw [BSD_place11a_contract_Q]
    exact BSD_SchaeferFactorization_pi11aO_Q
  have hres : ∀ e, IsSquare (Ideal.Quotient.mk
        (BSD_contractToL_Q BSD_place11a_Q)
        (BSD_SchaeferUPart_Q 3 e))
      ↔ BSD_SchaeferDot_Q ![1, 1, 1, 0, 0, 1, 1] e = 0 :=
    fun e => by
      rw [BSD_place11a_contract_Q]
      exact BSD_SchaeferResidue_pi11aO_Q e
  have hz𝔭' : (-1 : BSD_SchaeferOL_Q)
      ∉ BSD_contractToL_Q BSD_place11a_Q := by
    rw [BSD_place11a_contract_Q]
    exact BSD_neg_one_notMem_of_isPrime_Q hpr
  have hb𝔭' : BSD_SchaeferPi11bO_Q ^ 2
      ∉ BSD_contractToL_Q BSD_place11a_Q := by
    rw [BSD_place11a_contract_Q]
    intro h
    rw [pow_two] at h
    exact BSD_SchaeferPi11bO_not_mem_pi11aO_Q
      ((hpr.mem_or_mem h).elim id id)
  exact BSD_legPin_P_Q (z := (-1 : BSD_SchaeferOL_Q))
    (b := BSD_SchaeferPi11bO_Q ^ 2)
    BSD_place11a_contract_Q rfl htab hfactself
    BSD_pin11a_val_Q (by simp) (pow_ne_zero 2
      BSD_SchaeferPi11bO_ne_zero_Q)
    hz𝔭' hb𝔭' hu hres (if_neg hnsq') e

/-- Per-prime pinned evaluation at `𝔭₁₁ᵦ`: `σ₁₁ᵦ = ![1, 0, 0, 0,
    0, 1, 1]`, legw `= 1` (the unit part of `π̂₁₁ᵦ = (-π₁₁ᵦ : L)`
    at `𝔭₁₁ᵦ` is the nonsquare class `-1`). -/
theorem BSD_legPin_P_11b_Q (e : Fin 7 → ZMod 2) :
    BSD_legPin_Q BSD_place11b_Q BSD_pin11b_Q BSD_pin11b_val_Q
      (BSD_SchaeferP_Q e)
      = BSD_SchaeferDot_Q ![1, 0, 0, 0, 0, 1, 1] e + (e 4) * 1 := by
  have hpr : (Ideal.span {BSD_SchaeferPi11bO_Q}).IsPrime :=
    BSD_place11b_contract_Q ▸ BSD_contractToL_isPrime_Q _
  have hPi11b : BSD_SchaeferPi11b_Q ≠ 0 := by
    have h := BSD_OL_coe_ne_zero_Q BSD_SchaeferPi11bO_ne_zero_Q
    rwa [BSD_SchaeferPi11bO_coe_Q] at h
  have hu : ((BSD_SchaeferPi11bO_Q : BSD_SchaeferOL_Q)
        : BSD_SchaeferL_Q) / (BSD_pin11b_Q : BSD_SchaeferL_Q)
      = (((-1 : BSD_SchaeferOL_Q)) : BSD_SchaeferL_Q)
        / (((1 : BSD_SchaeferOL_Q)) : BSD_SchaeferL_Q) := by
    rw [show (BSD_pin11b_Q : BSD_SchaeferL_Q)
        = -BSD_SchaeferPi11b_Q from rfl,
      show ((BSD_SchaeferPi11bO_Q : BSD_SchaeferOL_Q)
          : BSD_SchaeferL_Q) = BSD_SchaeferPi11b_Q from
        BSD_SchaeferPi11bO_coe_Q,
      show (((-1 : BSD_SchaeferOL_Q)) : BSD_SchaeferL_Q)
        = (-1 : BSD_SchaeferL_Q) from by simp,
      show (((1 : BSD_SchaeferOL_Q)) : BSD_SchaeferL_Q)
        = (1 : BSD_SchaeferL_Q) from by simp,
      div_one, div_eq_iff (neg_ne_zero.mpr hPi11b)]
    ring
  have hUP : BSD_SchaeferUPart_Q 4 ![1, 0, 0, 0, 0, 0, 0]
      = -1 := by
    have h1 : BSD_SchaeferW0_Q ![1, 0, 0, 0, 0, 0, 0]
        = BSD_SchaeferUPart_Q 4 ![1, 0, 0, 0, 0, 0, 0] := by
      rw [BSD_SchaeferW0_eq_mul_UPart_Q 4,
        show ((![1, 0, 0, 0, 0, 0, 0] : Fin 7 → ZMod 2) 4).val = 0
          from by decide, pow_zero, one_mul]
    rw [← h1, BSD_SchaeferW0_Q, Fin.prod_univ_seven]
    rw [show ((![1, 0, 0, 0, 0, 0, 0] : Fin 7 → ZMod 2) 0).val = 1
          from by decide,
      show ((![1, 0, 0, 0, 0, 0, 0] : Fin 7 → ZMod 2) 1).val = 0
          from by decide,
      show ((![1, 0, 0, 0, 0, 0, 0] : Fin 7 → ZMod 2) 2).val = 0
          from by decide,
      show ((![1, 0, 0, 0, 0, 0, 0] : Fin 7 → ZMod 2) 3).val = 0
          from by decide,
      show ((![1, 0, 0, 0, 0, 0, 0] : Fin 7 → ZMod 2) 4).val = 0
          from by decide,
      show ((![1, 0, 0, 0, 0, 0, 0] : Fin 7 → ZMod 2) 5).val = 0
          from by decide,
      show ((![1, 0, 0, 0, 0, 0, 0] : Fin 7 → ZMod 2) 6).val = 0
          from by decide]
    simp only [pow_zero, pow_one, mul_one, one_mul]
    rw [show BSD_SchaeferUO_Q 0 = -1 from rfl]
  have hnsq : ¬ IsSquare (Ideal.Quotient.mk
      (Ideal.span {BSD_SchaeferPi11bO_Q}) (-1)) := by
    intro hsq
    rw [← hUP] at hsq
    have hD := (BSD_SchaeferResidue_pi11bO_Q
      ![1, 0, 0, 0, 0, 0, 0]).mp hsq
    have hD1 : BSD_SchaeferDot_Q ![1, 0, 0, 0, 0, 1, 1]
        ![1, 0, 0, 0, 0, 0, 0] = 1 := by
      rw [BSD_SchaeferDot_Q, Fin.sum_univ_seven]; decide
    rw [hD1] at hD
    exact (by decide : (1 : ZMod 2) ≠ 0) hD
  have hnsq' : ¬ IsSquare (Ideal.Quotient.mk
      (BSD_contractToL_Q BSD_place11b_Q)
      ((-1) * (1 : BSD_SchaeferOL_Q))) := by
    rw [BSD_place11b_contract_Q, mul_one]
    exact hnsq
  have htab : ∀ j, (factorization
        (Ideal.span {BSD_SchaeferUO_Q j}))
        (BSD_contractToL_Q BSD_place11b_Q)
      = if j = 4 then 1 else 0 := fun j => by
    rw [BSD_place11b_contract_Q]
    exact BSD_SchaeferFactorization_at_pi11bO_Q j
  have hfactself : factorization
        (BSD_contractToL_Q BSD_place11b_Q)
      = Finsupp.single (BSD_contractToL_Q BSD_place11b_Q) 1 := by
    rw [BSD_place11b_contract_Q]
    exact BSD_SchaeferFactorization_pi11bO_Q
  have hres : ∀ e, IsSquare (Ideal.Quotient.mk
        (BSD_contractToL_Q BSD_place11b_Q)
        (BSD_SchaeferUPart_Q 4 e))
      ↔ BSD_SchaeferDot_Q ![1, 0, 0, 0, 0, 1, 1] e = 0 :=
    fun e => by
      rw [BSD_place11b_contract_Q]
      exact BSD_SchaeferResidue_pi11bO_Q e
  have hz𝔭' : (-1 : BSD_SchaeferOL_Q)
      ∉ BSD_contractToL_Q BSD_place11b_Q := by
    rw [BSD_place11b_contract_Q]
    exact BSD_neg_one_notMem_of_isPrime_Q hpr
  have hb𝔭' : (1 : BSD_SchaeferOL_Q)
      ∉ BSD_contractToL_Q BSD_place11b_Q := by
    rw [BSD_place11b_contract_Q]
    exact hpr.one_notMem
  exact BSD_legPin_P_Q (z := (-1 : BSD_SchaeferOL_Q))
    (b := (1 : BSD_SchaeferOL_Q))
    BSD_place11b_contract_Q rfl htab hfactself
    BSD_pin11b_val_Q (by simp) one_ne_zero
    hz𝔭' hb𝔭' hu hres (if_neg hnsq') e

/-- Per-prime pinned evaluation at `𝔭₁₃ₐ`: `σ₁₃ₐ = ![0, 1, 0, 1,
    1, 0, 1]`, legw `= 1` (the unit part of `π̂₁₃ₐ = (13 : L)` at
    `𝔭₁₃ₐ` is the nonsquare class `(-1) · π₁₃ᵦ`). -/
theorem BSD_legPin_P_13a_Q (e : Fin 7 → ZMod 2) :
    BSD_legPin_Q BSD_place13a_Q BSD_pin13a_Q BSD_pin13a_val_Q
      (BSD_SchaeferP_Q e)
      = BSD_SchaeferDot_Q ![0, 1, 0, 1, 1, 0, 1] e + (e 5) * 1 := by
  have hpr : (Ideal.span {BSD_SchaeferPi13aO_Q}).IsPrime :=
    BSD_place13a_contract_Q ▸ BSD_contractToL_isPrime_Q _
  have hPi13b : BSD_SchaeferPi13b_Q ≠ 0 := by
    have h := BSD_OL_coe_ne_zero_Q BSD_SchaeferPi13bO_ne_zero_Q
    rwa [BSD_SchaeferPi13bO_coe_Q] at h
  have hu : ((BSD_SchaeferPi13aO_Q : BSD_SchaeferOL_Q)
        : BSD_SchaeferL_Q) / (BSD_pin13a_Q : BSD_SchaeferL_Q)
      = (((-1 : BSD_SchaeferOL_Q)) : BSD_SchaeferL_Q)
        / (((BSD_SchaeferPi13bO_Q : BSD_SchaeferOL_Q))
          : BSD_SchaeferL_Q) := by
    rw [show (BSD_pin13a_Q : BSD_SchaeferL_Q)
        = (13 : BSD_SchaeferL_Q) from rfl,
      show ((BSD_SchaeferPi13aO_Q : BSD_SchaeferOL_Q)
          : BSD_SchaeferL_Q) = BSD_SchaeferPi13a_Q from
        BSD_SchaeferPi13aO_coe_Q,
      show (((-1 : BSD_SchaeferOL_Q)) : BSD_SchaeferL_Q)
        = (-1 : BSD_SchaeferL_Q) from by simp,
      show (((BSD_SchaeferPi13bO_Q : BSD_SchaeferOL_Q))
          : BSD_SchaeferL_Q) = BSD_SchaeferPi13b_Q from
        BSD_SchaeferPi13bO_coe_Q,
      div_eq_div_iff (by norm_num) hPi13b]
    linear_combination BSD_pi13a_mul_pi13b_Q
  have hUP : BSD_SchaeferUPart_Q 5 ![1, 0, 0, 0, 0, 0, 1]
      = (-1) * BSD_SchaeferPi13bO_Q := by
    have h1 : BSD_SchaeferW0_Q ![1, 0, 0, 0, 0, 0, 1]
        = BSD_SchaeferUPart_Q 5 ![1, 0, 0, 0, 0, 0, 1] := by
      rw [BSD_SchaeferW0_eq_mul_UPart_Q 5,
        show ((![1, 0, 0, 0, 0, 0, 1] : Fin 7 → ZMod 2) 5).val = 0
          from by decide, pow_zero, one_mul]
    rw [← h1, BSD_SchaeferW0_Q, Fin.prod_univ_seven]
    rw [show ((![1, 0, 0, 0, 0, 0, 1] : Fin 7 → ZMod 2) 0).val = 1
          from by decide,
      show ((![1, 0, 0, 0, 0, 0, 1] : Fin 7 → ZMod 2) 1).val = 0
          from by decide,
      show ((![1, 0, 0, 0, 0, 0, 1] : Fin 7 → ZMod 2) 2).val = 0
          from by decide,
      show ((![1, 0, 0, 0, 0, 0, 1] : Fin 7 → ZMod 2) 3).val = 0
          from by decide,
      show ((![1, 0, 0, 0, 0, 0, 1] : Fin 7 → ZMod 2) 4).val = 0
          from by decide,
      show ((![1, 0, 0, 0, 0, 0, 1] : Fin 7 → ZMod 2) 5).val = 0
          from by decide,
      show ((![1, 0, 0, 0, 0, 0, 1] : Fin 7 → ZMod 2) 6).val = 1
          from by decide]
    simp only [pow_zero, pow_one, mul_one, one_mul]
    rw [show BSD_SchaeferUO_Q 0 = -1 from rfl,
      show BSD_SchaeferUO_Q 6 = BSD_SchaeferPi13bO_Q from rfl]
  have hnsq : ¬ IsSquare (Ideal.Quotient.mk
      (Ideal.span {BSD_SchaeferPi13aO_Q})
      ((-1) * BSD_SchaeferPi13bO_Q)) := by
    intro hsq
    rw [← hUP] at hsq
    have hD := (BSD_SchaeferResidue_pi13aO_Q
      ![1, 0, 0, 0, 0, 0, 1]).mp hsq
    have hD1 : BSD_SchaeferDot_Q ![0, 1, 0, 1, 1, 0, 1]
        ![1, 0, 0, 0, 0, 0, 1] = 1 := by
      rw [BSD_SchaeferDot_Q, Fin.sum_univ_seven]; decide
    rw [hD1] at hD
    exact (by decide : (1 : ZMod 2) ≠ 0) hD
  have hnsq' : ¬ IsSquare (Ideal.Quotient.mk
      (BSD_contractToL_Q BSD_place13a_Q)
      ((-1) * BSD_SchaeferPi13bO_Q)) := by
    rwa [BSD_place13a_contract_Q]
  have htab : ∀ j, (factorization
        (Ideal.span {BSD_SchaeferUO_Q j}))
        (BSD_contractToL_Q BSD_place13a_Q)
      = if j = 5 then 1 else 0 := fun j => by
    rw [BSD_place13a_contract_Q]
    exact BSD_SchaeferFactorization_at_pi13aO_Q j
  have hfactself : factorization
        (BSD_contractToL_Q BSD_place13a_Q)
      = Finsupp.single (BSD_contractToL_Q BSD_place13a_Q) 1 := by
    rw [BSD_place13a_contract_Q]
    exact BSD_SchaeferFactorization_pi13aO_Q
  have hres : ∀ e, IsSquare (Ideal.Quotient.mk
        (BSD_contractToL_Q BSD_place13a_Q)
        (BSD_SchaeferUPart_Q 5 e))
      ↔ BSD_SchaeferDot_Q ![0, 1, 0, 1, 1, 0, 1] e = 0 :=
    fun e => by
      rw [BSD_place13a_contract_Q]
      exact BSD_SchaeferResidue_pi13aO_Q e
  have hz𝔭' : (-1 : BSD_SchaeferOL_Q)
      ∉ BSD_contractToL_Q BSD_place13a_Q := by
    rw [BSD_place13a_contract_Q]
    exact BSD_neg_one_notMem_of_isPrime_Q hpr
  have hb𝔭' : BSD_SchaeferPi13bO_Q
      ∉ BSD_contractToL_Q BSD_place13a_Q := by
    rw [BSD_place13a_contract_Q]
    exact BSD_SchaeferPi13bO_not_mem_pi13aO_Q
  exact BSD_legPin_P_Q (z := (-1 : BSD_SchaeferOL_Q))
    (b := BSD_SchaeferPi13bO_Q)
    BSD_place13a_contract_Q rfl htab hfactself
    BSD_pin13a_val_Q (by simp) BSD_SchaeferPi13bO_ne_zero_Q
    hz𝔭' hb𝔭' hu hres (if_neg hnsq') e

/-- Per-prime pinned evaluation at `𝔭₁₃ᵦ`: `σ₁₃ᵦ = ![0, 1, 1, 0,
    0, 1, 0]`, legw `= 1` (the unit part of `π̂₁₃ᵦ = (13 : L)` at
    `𝔭₁₃ᵦ` is the nonsquare class `(-1) · π₁₃ₐ`). -/
theorem BSD_legPin_P_13b_Q (e : Fin 7 → ZMod 2) :
    BSD_legPin_Q BSD_place13b_Q BSD_pin13b_Q BSD_pin13b_val_Q
      (BSD_SchaeferP_Q e)
      = BSD_SchaeferDot_Q ![0, 1, 1, 0, 0, 1, 0] e + (e 6) * 1 := by
  have hpr : (Ideal.span {BSD_SchaeferPi13bO_Q}).IsPrime :=
    BSD_place13b_contract_Q ▸ BSD_contractToL_isPrime_Q _
  have hPi13a : BSD_SchaeferPi13a_Q ≠ 0 := by
    have h := BSD_OL_coe_ne_zero_Q BSD_SchaeferPi13aO_ne_zero_Q
    rwa [BSD_SchaeferPi13aO_coe_Q] at h
  have hu : ((BSD_SchaeferPi13bO_Q : BSD_SchaeferOL_Q)
        : BSD_SchaeferL_Q) / (BSD_pin13b_Q : BSD_SchaeferL_Q)
      = (((-1 : BSD_SchaeferOL_Q)) : BSD_SchaeferL_Q)
        / (((BSD_SchaeferPi13aO_Q : BSD_SchaeferOL_Q))
          : BSD_SchaeferL_Q) := by
    rw [show (BSD_pin13b_Q : BSD_SchaeferL_Q)
        = (13 : BSD_SchaeferL_Q) from rfl,
      show ((BSD_SchaeferPi13bO_Q : BSD_SchaeferOL_Q)
          : BSD_SchaeferL_Q) = BSD_SchaeferPi13b_Q from
        BSD_SchaeferPi13bO_coe_Q,
      show (((-1 : BSD_SchaeferOL_Q)) : BSD_SchaeferL_Q)
        = (-1 : BSD_SchaeferL_Q) from by simp,
      show (((BSD_SchaeferPi13aO_Q : BSD_SchaeferOL_Q))
          : BSD_SchaeferL_Q) = BSD_SchaeferPi13a_Q from
        BSD_SchaeferPi13aO_coe_Q,
      div_eq_div_iff (by norm_num) hPi13a]
    linear_combination BSD_pi13a_mul_pi13b_Q
  have hUP : BSD_SchaeferUPart_Q 6 ![1, 0, 0, 0, 0, 1, 0]
      = (-1) * BSD_SchaeferPi13aO_Q := by
    have h1 : BSD_SchaeferW0_Q ![1, 0, 0, 0, 0, 1, 0]
        = BSD_SchaeferUPart_Q 6 ![1, 0, 0, 0, 0, 1, 0] := by
      rw [BSD_SchaeferW0_eq_mul_UPart_Q 6,
        show ((![1, 0, 0, 0, 0, 1, 0] : Fin 7 → ZMod 2) 6).val = 0
          from by decide, pow_zero, one_mul]
    rw [← h1, BSD_SchaeferW0_Q, Fin.prod_univ_seven]
    rw [show ((![1, 0, 0, 0, 0, 1, 0] : Fin 7 → ZMod 2) 0).val = 1
          from by decide,
      show ((![1, 0, 0, 0, 0, 1, 0] : Fin 7 → ZMod 2) 1).val = 0
          from by decide,
      show ((![1, 0, 0, 0, 0, 1, 0] : Fin 7 → ZMod 2) 2).val = 0
          from by decide,
      show ((![1, 0, 0, 0, 0, 1, 0] : Fin 7 → ZMod 2) 3).val = 0
          from by decide,
      show ((![1, 0, 0, 0, 0, 1, 0] : Fin 7 → ZMod 2) 4).val = 0
          from by decide,
      show ((![1, 0, 0, 0, 0, 1, 0] : Fin 7 → ZMod 2) 5).val = 1
          from by decide,
      show ((![1, 0, 0, 0, 0, 1, 0] : Fin 7 → ZMod 2) 6).val = 0
          from by decide]
    simp only [pow_zero, pow_one, mul_one, one_mul]
    rw [show BSD_SchaeferUO_Q 0 = -1 from rfl,
      show BSD_SchaeferUO_Q 5 = BSD_SchaeferPi13aO_Q from rfl]
  have hnsq : ¬ IsSquare (Ideal.Quotient.mk
      (Ideal.span {BSD_SchaeferPi13bO_Q})
      ((-1) * BSD_SchaeferPi13aO_Q)) := by
    intro hsq
    rw [← hUP] at hsq
    have hD := (BSD_SchaeferResidue_pi13bO_Q
      ![1, 0, 0, 0, 0, 1, 0]).mp hsq
    have hD1 : BSD_SchaeferDot_Q ![0, 1, 1, 0, 0, 1, 0]
        ![1, 0, 0, 0, 0, 1, 0] = 1 := by
      rw [BSD_SchaeferDot_Q, Fin.sum_univ_seven]; decide
    rw [hD1] at hD
    exact (by decide : (1 : ZMod 2) ≠ 0) hD
  have hnsq' : ¬ IsSquare (Ideal.Quotient.mk
      (BSD_contractToL_Q BSD_place13b_Q)
      ((-1) * BSD_SchaeferPi13aO_Q)) := by
    rwa [BSD_place13b_contract_Q]
  have htab : ∀ j, (factorization
        (Ideal.span {BSD_SchaeferUO_Q j}))
        (BSD_contractToL_Q BSD_place13b_Q)
      = if j = 6 then 1 else 0 := fun j => by
    rw [BSD_place13b_contract_Q]
    exact BSD_SchaeferFactorization_at_pi13bO_Q j
  have hfactself : factorization
        (BSD_contractToL_Q BSD_place13b_Q)
      = Finsupp.single (BSD_contractToL_Q BSD_place13b_Q) 1 := by
    rw [BSD_place13b_contract_Q]
    exact BSD_SchaeferFactorization_pi13bO_Q
  have hres : ∀ e, IsSquare (Ideal.Quotient.mk
        (BSD_contractToL_Q BSD_place13b_Q)
        (BSD_SchaeferUPart_Q 6 e))
      ↔ BSD_SchaeferDot_Q ![0, 1, 1, 0, 0, 1, 0] e = 0 :=
    fun e => by
      rw [BSD_place13b_contract_Q]
      exact BSD_SchaeferResidue_pi13bO_Q e
  have hz𝔭' : (-1 : BSD_SchaeferOL_Q)
      ∉ BSD_contractToL_Q BSD_place13b_Q := by
    rw [BSD_place13b_contract_Q]
    exact BSD_neg_one_notMem_of_isPrime_Q hpr
  have hb𝔭' : BSD_SchaeferPi13aO_Q
      ∉ BSD_contractToL_Q BSD_place13b_Q := by
    rw [BSD_place13b_contract_Q]
    exact BSD_SchaeferPi13aO_not_mem_pi13bO_Q
  exact BSD_legPin_P_Q (z := (-1 : BSD_SchaeferOL_Q))
    (b := BSD_SchaeferPi13aO_Q)
    BSD_place13b_contract_Q rfl htab hfactself
    BSD_pin13b_val_Q (by simp) BSD_SchaeferPi13aO_ne_zero_Q
    hz𝔭' hb𝔭' hu hres (if_neg hnsq') e

/-- **Assembly (G1 closed).** The pinned `Λ\*` agrees with
    the coordinate `e 1` on the span: summing the four
    per-prime evaluations, the row sum is
    `![0, 1, 0, 1, 1, 1, 1]` and the legw corrections are
    `e 3 + e 4 + e 5 + e 6 = ![0, 0, 0, 1, 1, 1, 1]`,
    totalling `e 1` over `ZMod 2`. -/
theorem BSD_LambdaStarPin_eq_coord_one_Q
    (e : Fin 7 → ZMod 2) :
    BSD_LambdaStarPin_Q (BSD_SchaeferP_Q e) = e 1 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [BSD_LambdaStarPin_Q, BSD_legPin_P_11a_Q e,
    BSD_legPin_P_11b_Q e, BSD_legPin_P_13a_Q e,
    BSD_legPin_P_13b_Q e,
    BSD_SchaeferDot_Q, BSD_SchaeferDot_Q, BSD_SchaeferDot_Q,
    BSD_SchaeferDot_Q, Fin.sum_univ_seven, Fin.sum_univ_seven,
    Fin.sum_univ_seven, Fin.sum_univ_seven]
  rw [      show (![1, 1, 1, 0, 0, 1, 1] : Fin 7 → ZMod 2) 0 = 1
          from by decide,
      show (![1, 1, 1, 0, 0, 1, 1] : Fin 7 → ZMod 2) 1 = 1
          from by decide,
      show (![1, 1, 1, 0, 0, 1, 1] : Fin 7 → ZMod 2) 2 = 1
          from by decide,
      show (![1, 1, 1, 0, 0, 1, 1] : Fin 7 → ZMod 2) 3 = 0
          from by decide,
      show (![1, 1, 1, 0, 0, 1, 1] : Fin 7 → ZMod 2) 4 = 0
          from by decide,
      show (![1, 1, 1, 0, 0, 1, 1] : Fin 7 → ZMod 2) 5 = 1
          from by decide,
      show (![1, 1, 1, 0, 0, 1, 1] : Fin 7 → ZMod 2) 6 = 1
          from by decide,
      show (![1, 0, 0, 0, 0, 1, 1] : Fin 7 → ZMod 2) 0 = 1
          from by decide,
      show (![1, 0, 0, 0, 0, 1, 1] : Fin 7 → ZMod 2) 1 = 0
          from by decide,
      show (![1, 0, 0, 0, 0, 1, 1] : Fin 7 → ZMod 2) 2 = 0
          from by decide,
      show (![1, 0, 0, 0, 0, 1, 1] : Fin 7 → ZMod 2) 3 = 0
          from by decide,
      show (![1, 0, 0, 0, 0, 1, 1] : Fin 7 → ZMod 2) 4 = 0
          from by decide,
      show (![1, 0, 0, 0, 0, 1, 1] : Fin 7 → ZMod 2) 5 = 1
          from by decide,
      show (![1, 0, 0, 0, 0, 1, 1] : Fin 7 → ZMod 2) 6 = 1
          from by decide,
      show (![0, 1, 0, 1, 1, 0, 1] : Fin 7 → ZMod 2) 0 = 0
          from by decide,
      show (![0, 1, 0, 1, 1, 0, 1] : Fin 7 → ZMod 2) 1 = 1
          from by decide,
      show (![0, 1, 0, 1, 1, 0, 1] : Fin 7 → ZMod 2) 2 = 0
          from by decide,
      show (![0, 1, 0, 1, 1, 0, 1] : Fin 7 → ZMod 2) 3 = 1
          from by decide,
      show (![0, 1, 0, 1, 1, 0, 1] : Fin 7 → ZMod 2) 4 = 1
          from by decide,
      show (![0, 1, 0, 1, 1, 0, 1] : Fin 7 → ZMod 2) 5 = 0
          from by decide,
      show (![0, 1, 0, 1, 1, 0, 1] : Fin 7 → ZMod 2) 6 = 1
          from by decide,
      show (![0, 1, 1, 0, 0, 1, 0] : Fin 7 → ZMod 2) 0 = 0
          from by decide,
      show (![0, 1, 1, 0, 0, 1, 0] : Fin 7 → ZMod 2) 1 = 1
          from by decide,
      show (![0, 1, 1, 0, 0, 1, 0] : Fin 7 → ZMod 2) 2 = 1
          from by decide,
      show (![0, 1, 1, 0, 0, 1, 0] : Fin 7 → ZMod 2) 3 = 0
          from by decide,
      show (![0, 1, 1, 0, 0, 1, 0] : Fin 7 → ZMod 2) 4 = 0
          from by decide,
      show (![0, 1, 1, 0, 0, 1, 0] : Fin 7 → ZMod 2) 5 = 1
          from by decide,
      show (![0, 1, 1, 0, 0, 1, 0] : Fin 7 → ZMod 2) 6 = 0
          from by decide]
  simp only [zero_mul, one_mul, zero_add, mul_one]
  linear_combination
    (e 0 + e 1 + e 2 + e 3 + e 4 + 2 * e 5 + 2 * e 6) * h2

end Towers.BSD
