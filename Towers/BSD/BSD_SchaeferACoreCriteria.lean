import Towers.BSD.BSD_SchaeferACoreRows
import Towers.BSD.BSD_SchaeferKStepEtaBridge
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace Towers.BSD

/-! # (A)-core ROW COMPLETION — the criteria at
    general `(δ, NormSq)` (§FIRE2 (D), first half)

The even-parity bridge (pinned unit part vs tree
unit part at even valuation parity), `resSq` in
pinned form (even parity + vanishing pinned leg),
parity additivity mod `2`, and the comparison
criterion: two classes with the same `δ`-class at
`Fix ⊓ D(𝔮)` and the same `NormSq` have the same
parity at `𝔮`, and at even parity the same pinned
leg at `𝔮` — `(K)` applied to the quotient, with
the pinned rows additive on classes. The defect
transport (D1) and the ν-leg forms are the second
half of (D), in the companion module. -/

/-! ## Part 1: the even-parity bridge

At even valuation parity, the pinned unit part and
the tree unit part differ by a square in `κ(𝔮)`:
the two adjusts differ by `(uniformizer/pin)^par`,
and at even parity that factor is a square unit. -/

/-- The pinned adjust is the tree adjust times a
    power of the ratio of the two uniformizers. -/
theorem BSD_unitAdjustPinA_eq_unitAdjust_mul_Q
    (𝔮 : BSD_PlaceQ) (π : BSD_SchaeferL_Qˣ)
    (a : BSD_SchaeferSqClasses_Q) :
    BSD_unitAdjustPinA_Q 𝔮 π a
      = BSD_unitAdjust_Q 𝔮 a
        * (BSD_uniformizerUnit_Q 𝔮 * π⁻¹)
          ^ (BSD_valuationParity_Q
            (BSD_contractToL_Q 𝔮) a) := by
  rw [BSD_unitAdjustPinA_Q, BSD_unitAdjust_Q,
    zpow_neg, zpow_neg, mul_zpow, inv_zpow]
  group

/-- At even parity, the pinned unit part is the tree
    unit part times a square in `κ(𝔮)`. -/
theorem BSD_unitPartPinA_eq_unitPart_mul_sq_Q
    (𝔮 : BSD_PlaceQ) (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q
      (BSD_contractToL_Q 𝔮) π = 1)
    (a : BSD_SchaeferSqClasses_Q)
    (hpar : Even (BSD_valuationParity_Q
      (BSD_contractToL_Q 𝔮) a)) :
    ∃ w : BSD_SchaeferOL_Q ⧸ BSD_contractToL_Q 𝔮,
      w ≠ 0
      ∧ BSD_unitPartPinA_Q 𝔮 π hπ a
        = BSD_unitPart_Q 𝔮 a * (w * w) := by
  obtain ⟨k, hk⟩ := hpar
  have hprime : (BSD_contractToL_Q 𝔮).IsPrime :=
    BSD_contractToL_isMaximal_Q 𝔮 |>.isPrime
  -- the ratio unit and its valuation
  set u : BSD_SchaeferL_Qˣ :=
    BSD_uniformizerUnit_Q 𝔮 * π⁻¹ with hu
  have huval : BSD_valuationFrac_Q
      (BSD_contractToL_Q 𝔮) u = 0 := by
    rw [hu, BSD_valuationFrac_mul_Q,
      BSD_valuationFrac_inv_Q,
      BSD_valuationFrac_uniformizer_Q, hπ]
    norm_num
  have hupow : u ^ (BSD_valuationParity_Q
        (BSD_contractToL_Q 𝔮) a)
      = (u ^ k) * (u ^ k) := by
    rw [hk, zpow_add]
  -- a unitRep for `u ^ k`
  obtain ⟨zs, bs, hzs0, hbs0, hzsm, hbsm, hpres⟩ :=
    BSD_exists_unitRep_Q 𝔮 (u ^ k) (by
      rw [BSD_valuationFrac_zpow_Q, huval]
      simp)
  -- the tree presentation
  obtain ⟨hZ0, hB0, hZm, hBm, hZB⟩ :=
    BSD_unitPart_spec_Q 𝔮 a
  -- the pinned adjust in presentation form
  have hpresPin : (BSD_unitAdjustPinA_Q 𝔮 π a
        : BSD_SchaeferL_Q)
      = ((BSD_unitPartZ_Q 𝔮 a * zs * zs
          : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q)
        / ((BSD_unitPartB_Q 𝔮 a * bs * bs
          : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q) := by
    have hBaL : (BSD_unitPartB_Q 𝔮 a
        : BSD_SchaeferL_Q) ≠ 0 :=
      BSD_OL_coe_ne_zero_Q hB0
    have hbsL : (bs : BSD_SchaeferL_Q) ≠ 0 :=
      BSD_OL_coe_ne_zero_Q hbs0
    have h1 : (BSD_unitAdjustPinA_Q 𝔮 π a
          : BSD_SchaeferL_Q)
        = (BSD_unitAdjust_Q 𝔮 a : BSD_SchaeferL_Q)
          * (((u ^ k : BSD_SchaeferL_Qˣ)
              : BSD_SchaeferL_Q)
            * ((u ^ k : BSD_SchaeferL_Qˣ)
              : BSD_SchaeferL_Q)) := by
      have h0 :=
        BSD_unitAdjustPinA_eq_unitAdjust_mul_Q 𝔮 π a
      rw [← hu, hupow] at h0
      have h0' := congrArg
        (fun v : BSD_SchaeferL_Qˣ =>
          (v : BSD_SchaeferL_Q)) h0
      rwa [Units.val_mul, Units.val_mul] at h0'
    have heq : (BSD_unitAdjustPinA_Q 𝔮 π a
          : BSD_SchaeferL_Q)
        = (BSD_unitAdjust_Q 𝔮 a : BSD_SchaeferL_Q)
          * (((zs : BSD_SchaeferL_Q)
              / (bs : BSD_SchaeferL_Q))
            * ((zs : BSD_SchaeferL_Q)
              / (bs : BSD_SchaeferL_Q))) := by
      rw [h1, hpres]
    rw [heq, hZB]
    push_cast
    field_simp
  have hnum0 : BSD_unitPartZ_Q 𝔮 a * zs * zs ≠ 0 :=
    mul_ne_zero (mul_ne_zero hZ0 hzs0) hzs0
  have hden0 : BSD_unitPartB_Q 𝔮 a * bs * bs ≠ 0 :=
    mul_ne_zero (mul_ne_zero hB0 hbs0) hbs0
  have hnumm : BSD_unitPartZ_Q 𝔮 a * zs * zs
      ∉ BSD_contractToL_Q 𝔮 := by
    intro hmem
    rw [hprime.mul_mem_iff_mem_or_mem] at hmem
    rcases hmem with h | h
    · rw [hprime.mul_mem_iff_mem_or_mem] at h
      rcases h with h | h
      · exact hZm h
      · exact hzsm h
    · exact hzsm h
  have hdenm : BSD_unitPartB_Q 𝔮 a * bs * bs
      ∉ BSD_contractToL_Q 𝔮 := by
    intro hmem
    rw [hprime.mul_mem_iff_mem_or_mem] at hmem
    rcases hmem with h | h
    · rw [hprime.mul_mem_iff_mem_or_mem] at h
      rcases h with h | h
      · exact hBm h
      · exact hbsm h
    · exact hbsm h
  refine ⟨Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) zs
    / Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) bs,
    div_ne_zero
      (fun h => hzsm
        (Ideal.Quotient.eq_zero_iff_mem.mp h))
      (fun h => hbsm
        (Ideal.Quotient.eq_zero_iff_mem.mp h)), ?_⟩
  have hmkB : Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
      (BSD_unitPartB_Q 𝔮 a) ≠ 0 :=
    fun h => hBm (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hmkbs : Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
      bs ≠ 0 :=
    fun h => hbsm (Ideal.Quotient.eq_zero_iff_mem.mp h)
  rw [BSD_unitPartPinA_eq_of_presentation_Q 𝔮 π hπ a
    hnum0 hden0 hnumm hdenm hpresPin, BSD_unitPart_eq_Q]
  simp only [map_mul]
  field_simp

/-- **The even-parity bridge**: at even valuation
    parity, squareness of the pinned unit part is
    squareness of the tree unit part. -/
theorem BSD_isSquare_unitPartPinA_iff_Q
    (𝔮 : BSD_PlaceQ) (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q
      (BSD_contractToL_Q 𝔮) π = 1)
    (a : BSD_SchaeferSqClasses_Q)
    (hpar : Even (BSD_valuationParity_Q
      (BSD_contractToL_Q 𝔮) a)) :
    IsSquare (BSD_unitPartPinA_Q 𝔮 π hπ a)
      ↔ IsSquare (BSD_unitPart_Q 𝔮 a) := by
  haveI : NeZero (BSD_contractToL_Q 𝔮) :=
    ⟨BSD_contractToL_ne_bot_Q 𝔮⟩
  haveI : Fintype (BSD_SchaeferOL_Q
      ⧸ BSD_contractToL_Q 𝔮) := Fintype.ofFinite _
  obtain ⟨w, hw0, hw⟩ :=
    BSD_unitPartPinA_eq_unitPart_mul_sq_Q 𝔮 π hπ a
      hpar
  have hpa : BSD_unitPart_Q 𝔮 a ≠ 0 := by
    rw [BSD_unitPart_eq_Q]
    obtain ⟨hZ0, hB0, hZm, hBm, -⟩ :=
      BSD_unitPart_spec_Q 𝔮 a
    exact div_ne_zero
      (fun h => hZm
        (Ideal.Quotient.eq_zero_iff_mem.mp h))
      (fun h => hBm
        (Ideal.Quotient.eq_zero_iff_mem.mp h))
  have hww : w * w ≠ 0 := mul_ne_zero hw0 hw0
  have hsq : IsSquare (w * w) := ⟨w, by ring⟩
  rw [hw, BSD_isSquare_mul_iff_finA_Q hpa hww]
  constructor
  · intro h
    exact h.mpr hsq
  · intro h
    exact ⟨fun _ => hsq, fun _ => h⟩

/-- The pinned leg vanishes iff the pinned unit part
    is a square. -/
theorem BSD_legPinA_eq_zero_iff_Q
    (𝔮 : BSD_PlaceQ) (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q
      (BSD_contractToL_Q 𝔮) π = 1)
    (a : BSD_SchaeferSqClasses_Q) :
    BSD_legPinA_Q 𝔮 π hπ a = 0
      ↔ IsSquare (BSD_unitPartPinA_Q 𝔮 π hπ a) := by
  rw [BSD_legPinA_Q]
  by_cases h : IsSquare (BSD_unitPartPinA_Q 𝔮 π hπ a)
  · rw [if_pos h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg h]
    constructor
    · intro h1
      exact absurd h1 (by decide)
    · intro h1
      exact absurd h1 h

/-! ## Part 2: the comparison criteria

Rows of two classes with the same `δ`-class at
`Fix ⊓ D` and the same `NormSq` agree: `(K)` applied
to the quotient gives `resSq (x / y)`, and the
pinned rows are additive, so the rows of `x` and
`y` coincide (the leg comparison at even parity). -/

/-- Parity of a product, cast to `ZMod 2`, is
    additive: the representative correction is a
    square, contributing `2 • v(t)`. -/
theorem BSD_valuationParity_mul_zmod2_Q
    (𝔭 : Ideal BSD_SchaeferOL_Q)
    (a b : BSD_SchaeferSqClasses_Q) :
    ((BSD_valuationParity_Q 𝔭 (a * b) : ℤ) : ZMod 2)
      = ((BSD_valuationParity_Q 𝔭 a : ℤ) : ZMod 2)
        + ((BSD_valuationParity_Q 𝔭 b : ℤ) : ZMod 2) := by
  obtain ⟨t, ht⟩ := BSD_classRep_mulA_Q a b
  have h1 : BSD_valuationParity_Q 𝔭 (a * b)
      = BSD_valuationParity_Q 𝔭 a
        + BSD_valuationParity_Q 𝔭 b
        + 2 * BSD_valuationFrac_Q 𝔭 t := by
    show BSD_valuationFrac_Q 𝔭 (BSD_classRep_Q (a * b))
      = BSD_valuationFrac_Q 𝔭 (BSD_classRep_Q a)
        + BSD_valuationFrac_Q 𝔭 (BSD_classRep_Q b)
        + 2 * BSD_valuationFrac_Q 𝔭 t
    rw [ht, BSD_valuationFrac_mul_Q,
      BSD_valuationFrac_mul_Q,
      BSD_valuationFrac_mul_Q]
    ring
  have h2z : ((2 : ℤ) : ZMod 2) = 0 := by decide
  rw [h1, Int.cast_add, Int.cast_add, Int.cast_mul,
    h2z, zero_mul, add_zero]

/-- Evenness of a parity is vanishing of its cast
    to `ZMod 2`. -/
theorem BSD_even_valuationParity_iff_zmod2_Q
    (𝔭 : Ideal BSD_SchaeferOL_Q)
    (a : BSD_SchaeferSqClasses_Q) :
    Even (BSD_valuationParity_Q 𝔭 a)
      ↔ ((BSD_valuationParity_Q 𝔭 a : ℤ) : ZMod 2)
        = 0 := by
  rw [even_iff_two_dvd]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd
    (BSD_valuationParity_Q 𝔭 a) 2).symm

/-- Evenness of a product parity is the equivalence
    of the factors' evenness. -/
theorem BSD_even_valuationParity_mul_iff_Q
    (𝔭 : Ideal BSD_SchaeferOL_Q)
    (a b : BSD_SchaeferSqClasses_Q) :
    Even (BSD_valuationParity_Q 𝔭 (a * b))
      ↔ (Even (BSD_valuationParity_Q 𝔭 a)
        ↔ Even (BSD_valuationParity_Q 𝔭 b)) := by
  rw [BSD_even_valuationParity_iff_zmod2_Q,
    BSD_even_valuationParity_iff_zmod2_Q,
    BSD_even_valuationParity_iff_zmod2_Q,
    BSD_valuationParity_mul_zmod2_Q]
  have h01 : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by
    decide
  constructor
  · intro h
    constructor
    · intro hx
      rw [hx, zero_add] at h
      exact h
    · intro hy
      rw [hy, add_zero] at h
      exact h
  · intro h
    rcases h01 ((BSD_valuationParity_Q 𝔭 a : ℤ)
      : ZMod 2) with hx | hx
    · rw [hx, zero_add]
      exact h.mp hx
    · have hy : ((BSD_valuationParity_Q 𝔭 b : ℤ)
          : ZMod 2) = 1 := by
        rcases h01 ((BSD_valuationParity_Q 𝔭 b : ℤ)
          : ZMod 2) with hb | hb
        · exact absurd (h.mpr hb) (by rw [hx]; decide)
        · exact hb
      rw [hx, hy]
      decide

/-- **resSq in pinned form**: the residue-square
    condition at `𝔮` is even parity plus vanishing
    pinned leg (any pin of valuation `1`). -/
theorem BSD_resSq_iff_even_and_legPinA_Q
    (𝔮 : BSD_PlaceQ) (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q
      (BSD_contractToL_Q 𝔮) π = 1)
    (a : BSD_SchaeferSqClasses_Q) :
    BSD_resSq_Q 𝔮 a
      ↔ Even (BSD_valuationParity_Q
          (BSD_contractToL_Q 𝔮) a)
        ∧ BSD_legPinA_Q 𝔮 π hπ a = 0 := by
  rw [BSD_resSq_Q]
  constructor
  · rintro ⟨hpar, hsq⟩
    refine ⟨hpar, ?_⟩
    rw [BSD_legPinA_eq_zero_iff_Q]
    exact (BSD_isSquare_unitPartPinA_iff_Q 𝔮 π hπ a
      hpar).mpr hsq
  · rintro ⟨hpar, hleg⟩
    refine ⟨hpar, ?_⟩
    rw [BSD_legPinA_eq_zero_iff_Q] at hleg
    exact (BSD_isSquare_unitPartPinA_iff_Q 𝔮 π hπ a
      hpar).mp hleg

/-- **The comparison criterion**: two classes with
    the same `δ`-class at `Fix ⊓ D(𝔮)` and the same
    `NormSq` have the same parity at `𝔮`, and at even
    parity the same pinned leg at `𝔮`. -/
theorem BSD_rows_compare_Q
    (𝔮 : BSD_PlaceQ) (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q
      (BSD_contractToL_Q 𝔮) π = 1)
    (h2 : (2 : BSD_SchaeferOL_Q)
      ∉ BSD_contractToL_Q 𝔮)
    (x y : BSD_SchaeferSqClasses_Q)
    (hδ : BSD_kummerDeltaOf_Q
        (BSD_FixSubgroup_Q
          ⊓ BSD_decompGroup_Q 𝔮.1) x
      = BSD_kummerDeltaOf_Q
        (BSD_FixSubgroup_Q
          ⊓ BSD_decompGroup_Q 𝔮.1) y)
    (hN : BSD_SchaeferNormSq_Q x
      = BSD_SchaeferNormSq_Q y) :
    (Even (BSD_valuationParity_Q
        (BSD_contractToL_Q 𝔮) x)
      ↔ Even (BSD_valuationParity_Q
        (BSD_contractToL_Q 𝔮) y))
    ∧ (Even (BSD_valuationParity_Q
        (BSD_contractToL_Q 𝔮) x)
      → BSD_legPinA_Q 𝔮 π hπ x
        = BSD_legPinA_Q 𝔮 π hπ y) := by
  have hδ1 : BSD_kummerDeltaOf_Q
        (BSD_FixSubgroup_Q
          ⊓ BSD_decompGroup_Q 𝔮.1) (x / y)
      = 1 := by
    rw [map_div, hδ, div_eq_mul_inv, mul_inv_cancel]
  have hN1 : BSD_SchaeferNormSq_Q (x / y) = 1 := by
    rw [map_div, hN, div_eq_mul_inv, mul_inv_cancel]
  obtain ⟨hparxy, hlegxy⟩ :=
    (BSD_resSq_iff_even_and_legPinA_Q 𝔮 π hπ
      (x / y)).mp
      (BSD_resSq_of_delta_eq_one_of_normSq_eq_one_Q
        𝔮 (x / y) hN1 hδ1 h2)
  have hiff : (Even (BSD_valuationParity_Q
        (BSD_contractToL_Q 𝔮) x)
      ↔ Even (BSD_valuationParity_Q
        (BSD_contractToL_Q 𝔮) y)) := by
    have hx_eq : x = (x / y) * y :=
      (div_mul_cancel x y).symm
    rw [hx_eq]
    have hm := BSD_even_valuationParity_mul_iff_Q
      (BSD_contractToL_Q 𝔮) (x / y) y
    constructor
    · intro h
      exact (hm.mp h).mp hparxy
    · intro hb
      exact hm.mpr ⟨fun _ => hb, fun _ => hparxy⟩
  refine ⟨hiff, fun _ => ?_⟩
  have hx_eq : x = (x / y) * y :=
    (div_mul_cancel x y).symm
  have hleg : BSD_legPinA_Q 𝔮 π hπ x
      = BSD_legPinA_Q 𝔮 π hπ (x / y)
        + BSD_legPinA_Q 𝔮 π hπ y := by
    conv_lhs => rw [hx_eq]
    exact BSD_legPinA_add_Q 𝔮 π hπ (x / y) y
  rw [hleg, hlegxy, zero_add]


end Towers.BSD
