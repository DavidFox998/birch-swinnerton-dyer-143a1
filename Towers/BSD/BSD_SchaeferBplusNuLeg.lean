import Towers.BSD.BSD_SchaeferBplusBetaCriteria

/-!
# (d) BUILD, (A1) — `BSD_SchaeferBplusNuLeg`

The L/ℚ residue-norm character formula (BUILD-D-RECORD-2026-12-26
§3, the (A1) piece): the ν-leg forms as class statements at 11
and 13, generalizing ACoreRows' landed ν-par statements
(DESIGN-D3-RECORD-2026-12-26 §3–§4).

* ν-leg-11: `legPinA_11a (ratClassOf (NormSq x)) = legPinA_11a x`
  (the `𝔭₁₁ᵦ` contribution vanishes: its ramification index
  is `2`);
* ν-leg-13: `legPinA_13a (ratClassOf (NormSq x))
    = legPinA_13a x + legPinA_13b x`
  (both ramification indices are `1`; the `𝔭₁₃ᵦ` character is
  read back through the `𝔽₁₆₉/𝔽₁₃` residue-norm identity).

Hypothesis-free machinery: none of the four named B-L5
hypotheses is used.
-/

namespace Towers.BSD

/-! ## Part 1: the computation lemma (C1)

The pinned leg of `classOf u` is the quadratic character of
the residue quotient of ANY presentation of the pinned
adjust of `u` itself (not just of the chosen class
representative): the two adjusts differ by the square of a
contract-unit. -/

open Classical in
/-- **(A1) computation lemma (C1)**: the pinned leg of a
    class `classOf u` is read off any presentation of the
    pinned adjust of `u`. -/
theorem BSD_legPinA_classOf_of_presentation_Q
    (𝔮 : BSD_PlaceQ) (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮) π = 1)
    (u : BSD_SchaeferL_Qˣ) {z b : BSD_SchaeferOL_Q}
    (hz : z ≠ 0) (hb : b ≠ 0)
    (hzm : z ∉ BSD_contractToL_Q 𝔮)
    (hbm : b ∉ BSD_contractToL_Q 𝔮)
    (hpres : ((u * π ^ (-(BSD_valuationFrac_Q
        (BSD_contractToL_Q 𝔮) u)) : BSD_SchaeferL_Qˣ)
        : BSD_SchaeferL_Q)
      = (z : BSD_SchaeferL_Q) / (b : BSD_SchaeferL_Q)) :
    BSD_legPinA_Q 𝔮 π hπ (BSD_SchaeferClassOf_Q u)
      = if IsSquare (Ideal.Quotient.mk
            (BSD_contractToL_Q 𝔮) z
          / Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) b)
        then 0 else 1 := by
  classical
  haveI : NeZero (BSD_contractToL_Q 𝔮) :=
    ⟨BSD_contractToL_ne_bot_Q 𝔮⟩
  haveI : (BSD_contractToL_Q 𝔮).IsMaximal :=
    BSD_contractToL_isMaximal_Q 𝔮
  haveI : Fintype (BSD_SchaeferOL_Q
      ⧸ BSD_contractToL_Q 𝔮) := Fintype.ofFinite _
  set 𝔓 := BSD_contractToL_Q 𝔮 with h𝔓
  -- the chosen representative differs from `u` by a square
  set rep := BSD_classRep_Q (BSD_SchaeferClassOf_Q u) with hrep
  have hclass : BSD_SchaeferClassOf_Q rep
      = BSD_SchaeferClassOf_Q u := BSD_classOf_classRep_Q _
  have hmem : rep⁻¹ * u ∈ BSD_SchaeferSqSub_Q :=
    (QuotientGroup.eq).mp hclass
  obtain ⟨s, hs⟩ := (BSD_SchaeferSqSub_mem_Q _).mp hmem
  have hu_eq : u = rep * (s * s) := by
    rw [hs]; exact (mul_inv_cancel_left rep u).symm
  -- valuations
  have hpar : BSD_valuationParity_Q 𝔓
        (BSD_SchaeferClassOf_Q u)
      = BSD_valuationFrac_Q 𝔓 rep := rfl
  have hval : BSD_valuationFrac_Q 𝔓 u
      = BSD_valuationFrac_Q 𝔓 rep
        + 2 * BSD_valuationFrac_Q 𝔓 s := by
    conv_lhs => rw [hu_eq]
    rw [BSD_valuationFrac_mul_Q, BSD_valuationFrac_mul_Q]
    ring
  -- the adjust of `u` is the adjust of `rep` times a square
  set t : BSD_SchaeferL_Qˣ :=
    s * π ^ (-(BSD_valuationFrac_Q 𝔓 s)) with ht
  have htval : BSD_valuationFrac_Q 𝔓 t = 0 := by
    rw [ht, BSD_valuationFrac_mul_Q,
      BSD_valuationFrac_zpow_Q, hπ]
    simp
  have hval' : BSD_valuationFrac_Q 𝔓 (rep * (s * s))
      = BSD_valuationFrac_Q 𝔓 rep
        + 2 * BSD_valuationFrac_Q 𝔓 s := by
    rw [BSD_valuationFrac_mul_Q, BSD_valuationFrac_mul_Q]
    ring
  have hadj : (u * π ^ (-(BSD_valuationFrac_Q 𝔓 u))
        : BSD_SchaeferL_Qˣ)
      = (rep * π ^ (-(BSD_valuationFrac_Q 𝔓 rep)))
        * (t * t) := by
    have e1 : π ^ (-(BSD_valuationFrac_Q 𝔓 rep
          + 2 * BSD_valuationFrac_Q 𝔓 s))
        = π ^ (-(BSD_valuationFrac_Q 𝔓 rep))
          * (π ^ (-(BSD_valuationFrac_Q 𝔓 s))
            * π ^ (-(BSD_valuationFrac_Q 𝔓 s))) := by
      rw [← zpow_add, ← zpow_add]; congr 1; ring
    have e2 : (rep * (s * s))
          * π ^ (-(BSD_valuationFrac_Q 𝔓 rep
            + 2 * BSD_valuationFrac_Q 𝔓 s))
        = (rep * π ^ (-(BSD_valuationFrac_Q 𝔓 rep)))
          * ((s * π ^ (-(BSD_valuationFrac_Q 𝔓 s)))
            * (s * π ^ (-(BSD_valuationFrac_Q 𝔓 s)))) := by
      rw [e1]; ac_rfl
    rw [← hval', ← hu_eq, ← ht] at e2
    exact e2
  -- a unit presentation of `t`
  obtain ⟨zt, bt, hzt0, hbt0, hztm, hbtm, htpres⟩ :=
    BSD_exists_unitRep_Q 𝔮 t htval
  -- hence a presentation of the adjust of `rep`
  have hrepPres : ((rep * π ^ (-(BSD_valuationFrac_Q 𝔓 rep))
        : BSD_SchaeferL_Qˣ) : BSD_SchaeferL_Q)
      = ((z * bt * bt : BSD_SchaeferOL_Q)
          : BSD_SchaeferL_Q)
        / ((b * zt * zt : BSD_SchaeferOL_Q)
          : BSD_SchaeferL_Q) := by
    have htL : ((t : BSD_SchaeferL_Qˣ) : BSD_SchaeferL_Q)
        = (zt : BSD_SchaeferL_Q) / (bt : BSD_SchaeferL_Q) :=
      htpres
    have hztL : (zt : BSD_SchaeferL_Q) ≠ 0 :=
      BSD_OL_coe_ne_zero_Q hzt0
    have hbtL : (bt : BSD_SchaeferL_Q) ≠ 0 :=
      BSD_OL_coe_ne_zero_Q hbt0
    have hbL : (b : BSD_SchaeferL_Q) ≠ 0 :=
      BSD_OL_coe_ne_zero_Q hb
    have hzL : (z : BSD_SchaeferL_Q) ≠ 0 :=
      BSD_OL_coe_ne_zero_Q hz
    have h1b := congrArg
      (fun v : BSD_SchaeferL_Qˣ => (v : BSD_SchaeferL_Q)) hadj
    simp only [Units.val_mul, htL] at h1b
    have h1 : ((rep * π ^ (-(BSD_valuationFrac_Q 𝔓 rep))
          : BSD_SchaeferL_Qˣ) : BSD_SchaeferL_Q)
        * (((zt : BSD_SchaeferL_Q) / (bt : BSD_SchaeferL_Q))
          * ((zt : BSD_SchaeferL_Q)
            / (bt : BSD_SchaeferL_Q)))
        = (z : BSD_SchaeferL_Q) / (b : BSD_SchaeferL_Q) :=
      h1b.symm.trans hpres
    have hX : ((rep * π ^ (-(BSD_valuationFrac_Q 𝔓 rep))
          : BSD_SchaeferL_Qˣ) : BSD_SchaeferL_Q)
        = ((z : BSD_SchaeferL_Q) / (b : BSD_SchaeferL_Q))
          / (((zt : BSD_SchaeferL_Q) / (bt : BSD_SchaeferL_Q))
            * ((zt : BSD_SchaeferL_Q)
              / (bt : BSD_SchaeferL_Q))) := by
      rw [eq_div_iff (mul_ne_zero (div_ne_zero hztL hbtL)
        (div_ne_zero hztL hbtL))]
      exact h1
    rw [hX]; push_cast; field_simp
  -- the unit part of the class, via this presentation
  have hup : BSD_unitPartPinA_Q 𝔮 π hπ
        (BSD_SchaeferClassOf_Q u)
      = Ideal.Quotient.mk 𝔓 (z * bt * bt)
        / Ideal.Quotient.mk 𝔓 (b * zt * zt) := by
    have hpres' : (BSD_unitAdjustPinA_Q 𝔮 π
          (BSD_SchaeferClassOf_Q u) : BSD_SchaeferL_Q)
        = ((z * bt * bt : BSD_SchaeferOL_Q)
            : BSD_SchaeferL_Q)
          / ((b * zt * zt : BSD_SchaeferOL_Q)
            : BSD_SchaeferL_Q) := by
      rw [BSD_unitAdjustPinA_Q, hpar]; exact hrepPres
    have hprime : 𝔓.IsPrime :=
      BSD_contractToL_isMaximal_Q 𝔮 |>.isPrime
    have hnum0 : z * bt * bt ≠ 0 :=
      mul_ne_zero (mul_ne_zero hz hbt0) hbt0
    have hden0 : b * zt * zt ≠ 0 :=
      mul_ne_zero (mul_ne_zero hb hzt0) hzt0
    have hnumm : z * bt * bt ∉ 𝔓 := by
      intro hmem
      rw [hprime.mul_mem_iff_mem_or_mem] at hmem
      rcases hmem with h | h
      · rw [hprime.mul_mem_iff_mem_or_mem] at h
        exact h.elim hzm hbtm
      · exact hbtm h
    have hdenm : b * zt * zt ∉ 𝔓 := by
      intro hmem
      rw [hprime.mul_mem_iff_mem_or_mem] at hmem
      rcases hmem with h | h
      · rw [hprime.mul_mem_iff_mem_or_mem] at h
        exact h.elim hbm hztm
      · exact hztm h
    exact BSD_unitPartPinA_eq_of_presentation_Q 𝔮 π hπ _
      hnum0 hden0 hnumm hdenm hpres'
  -- the two residue quotients differ by a square
  have hmkz : Ideal.Quotient.mk 𝔓 z ≠ 0 :=
    fun h => hzm (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hmkb : Ideal.Quotient.mk 𝔓 b ≠ 0 :=
    fun h => hbm (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hmkzt : Ideal.Quotient.mk 𝔓 zt ≠ 0 :=
    fun h => hztm (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hmkbt : Ideal.Quotient.mk 𝔓 bt ≠ 0 :=
    fun h => hbtm (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hquot : Ideal.Quotient.mk 𝔓 (z * bt * bt)
        / Ideal.Quotient.mk 𝔓 (b * zt * zt)
      = (Ideal.Quotient.mk 𝔓 z / Ideal.Quotient.mk 𝔓 b)
        * ((Ideal.Quotient.mk 𝔓 bt
            / Ideal.Quotient.mk 𝔓 zt)
          * (Ideal.Quotient.mk 𝔓 bt
            / Ideal.Quotient.mk 𝔓 zt)) := by
    simp only [map_mul]
    field_simp
  have hsq : IsSquare ((Ideal.Quotient.mk 𝔓 bt
        / Ideal.Quotient.mk 𝔓 zt)
      * (Ideal.Quotient.mk 𝔓 bt
        / Ideal.Quotient.mk 𝔓 zt)) :=
    ⟨Ideal.Quotient.mk 𝔓 bt / Ideal.Quotient.mk 𝔓 zt,
      by ring⟩
  have hww : (Ideal.Quotient.mk 𝔓 bt
        / Ideal.Quotient.mk 𝔓 zt)
      * (Ideal.Quotient.mk 𝔓 bt
        / Ideal.Quotient.mk 𝔓 zt) ≠ 0 :=
    mul_ne_zero (div_ne_zero hmkbt hmkzt)
      (div_ne_zero hmkbt hmkzt)
  have hpa : Ideal.Quotient.mk 𝔓 z
      / Ideal.Quotient.mk 𝔓 b ≠ 0 := div_ne_zero hmkz hmkb
  have hiff : IsSquare (Ideal.Quotient.mk 𝔓 (z * bt * bt)
        / Ideal.Quotient.mk 𝔓 (b * zt * zt))
      ↔ IsSquare (Ideal.Quotient.mk 𝔓 z
        / Ideal.Quotient.mk 𝔓 b) := by
    rw [hquot, BSD_isSquare_mul_iff_finA_Q hpa hww]
    constructor
    · intro h; exact h.mpr hsq
    · intro h; exact ⟨fun _ => hsq, fun _ => h⟩
  unfold BSD_legPinA_Q
  rw [hup]
  by_cases h : IsSquare (Ideal.Quotient.mk 𝔓 z
      / Ideal.Quotient.mk 𝔓 b)
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun hh => h (hiff.mp hh)), if_neg h]

end Towers.BSD
