/-
# B-C1d — F2 assembly: the assembled local-condition matrix has
  kernel `{0, 65}`, and `65 = δ(4,6)`

Banked: `referee-audit-2026-12-19/landing-B-C1d/`.  Base head:
B-C1c3 (`9da47c8…`).  Scoped by `SCOPING-B-ANTECEDENT-2026-12-20.md`
§B-C1d and `SCOPING-B-III-2026-12-20.md` §2.5: the F2 assembly —
Descent2Cert's decide-core is the precedent and its data the
input, re-proved here in the form B-C1a–c output.

Content:
* The kernel computation: the ten local-condition rows of
  `BSD_SchaeferLocalRows_Q` kill exactly two coordinate vectors,
  `0` and `![1, 0, 0, 0, 0, 0, 1]` (mask `65`), by kernel
  `decide` (never `native_decide`).
* Hence `LC-I = {0, CoordHom(65)}` as an exact membership
  characterization, and the algebra Selmer at `LC-I` is cut to
  the same two elements.  This is the computation that closes
  A3a (B-L4 consumes it with B-C1b + B-C1c).
* The point `P46 = (4, 6) ∈ E(ℚ̄)`, built over `ℚ`, shown
  Galois-fixed and halvable (B-L1), packaged as an element of
  the Kummer domain `BSD_kummerDomain_Q ⊤`.
* The identity `δ_alg(P46) = CoordHom(65)`: at the element
  level `16 − θ = (θ − 3) · w²` with
  `w = Elt(2/13, −4/13, 3/52)`, so the class of `16 − θ` is
  `ClassOf(−1) · ClassOf(π₁₃ᵦ)`, the coordinates `65`.
* Corollary: the `65` class lies in `LC-T`, by the landed
  `BSD_deltaAlg_mem_localCondT_Q` at `P46`.

Honesty lines:
- Model-internal, continuous part, global classes.  B-I1 OPEN
  including `(γ)`: `LC-T = LC-I` is NOT claimed here.  What is
  proved is the `(γ)(⊇)` element fact: the unique nonzero
  element of `LC-I` lies in `LC-T`.  `(γ)(⊆)` remains owed at
  B-I1(γ), after B-L3's transport layer exists.
- `(KLG)`/`(GEN₂)` OPEN both directions; bypassed.
- No finiteness / `Sel² = 0` / `Ш[2] = 0` claim.  End state
  only at B-L5.
-/

import Towers.BSD.BSD_SchaeferSUnitGen
import Towers.BSD.BSD_SchaeferHalving

namespace Towers.BSD

open WeierstrassCurve

/-! ## The kernel computation -/

set_option maxRecDepth 8192 in
/-- **The F2 kernel computation.**  The ten local-condition
    rows kill exactly `0` and the `65` vector.  Kernel `decide`
    on concrete `Fin 7 → ZMod 2` data (the Descent2Cert
    decide-core shape; `native_decide` is gate-forbidden and
    is not used). -/
theorem BSD_localRows_kernel_Q :
    ∀ e : Fin 7 → ZMod 2,
      (∀ r ∈ BSD_SchaeferLocalRows_Q, BSD_SchaeferDot_Q r e = 0)
      → e = 0 ∨ e = ![1, 0, 0, 0, 0, 0, 1] := by
  decide

set_option maxRecDepth 8192 in
/-- The `65` vector is killed by all ten rows. -/
theorem BSD_localRows_65_Q :
    ∀ r ∈ BSD_SchaeferLocalRows_Q,
      BSD_SchaeferDot_Q r ![1, 0, 0, 0, 0, 0, 1] = 0 := by
  decide

/-- **`LC-I` has exactly two elements**: `0` and the `65`
    class. -/
theorem BSD_mem_localCondAlg_iff_Q
    (x : Additive BSD_SchaeferSqClasses_Q) :
    x ∈ BSD_localCondAlg_Q ↔ x = 0
      ∨ x = BSD_SchaeferCoordHom_Q ![1, 0, 0, 0, 0, 0, 1] := by
  constructor
  · intro hx
    obtain ⟨e, hrows, rfl⟩ := (BSD_mem_localCondAlg_Q x).mp hx
    rcases BSD_localRows_kernel_Q e hrows with rfl | rfl
    · left
      exact map_zero _
    · right
      rfl
  · rintro (rfl | rfl)
    · exact AddSubgroup.zero_mem _
    · exact (BSD_mem_localCondAlg_Q _).mpr
        ⟨![1, 0, 0, 0, 0, 0, 1], BSD_localRows_65_Q, rfl⟩

/-- The algebra Selmer at `LC-I` is cut to the same two
    elements. -/
theorem BSD_algSelmerOf_localCondAlg_le_Q
    (x : Additive BSD_SchaeferSqClasses_Q)
    (hx : x ∈ BSD_algSelmerOf_Q BSD_localCondAlg_Q) :
    x = 0 ∨ x = BSD_SchaeferCoordHom_Q ![1, 0, 0, 0, 0, 0, 1] :=
  (BSD_mem_localCondAlg_iff_Q x).mp
    (AddSubgroup.mem_inf.mp hx).2

/-! ## The point `P46 = (4, 6)` -/

/-- `(4, 6)` is a nonsingular point of `143a1` over `ℚ`:
    `6² + 6 = 42 = 4³ − 4² − 4 − 2`, and `2·6 + 1 = 13 ≠ 0`. -/
theorem BSD_P46_nonsingular_Q :
    WeierstrassCurve.Affine.Nonsingular (BSD_E143.baseChange ℚ)
      4 6 := by
  rw [Affine.nonsingular_iff']
  simp only [WeierstrassCurve.baseChange,
    WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
    WeierstrassCurve.map_a₆, BSD_E143, Algebra.algebraMap_self,
    RingHom.id_apply]
  constructor
  · rw [Affine.equation_iff']
    simp only [WeierstrassCurve.baseChange,
      WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
      WeierstrassCurve.map_a₆, BSD_E143, Algebra.algebraMap_self,
      RingHom.id_apply]
    norm_num
  · right
    norm_num

/-- The rational point `(4, 6)`. -/
noncomputable def BSD_P46rat_Q : BSD_E143Points ℚ :=
  Affine.Point.some 4 6 BSD_P46_nonsingular_Q

open Classical in
/-- The point `(4, 6)` over `ℚ̄`, base-changed from `ℚ`. -/
noncomputable def BSD_P46pt_Q : BSD_E143Points BSD_KbarQ :=
  (WeierstrassCurve.Affine.Point.map (Algebra.ofId ℚ BSD_KbarQ)
    : BSD_E143Points ℚ →+ BSD_E143Points BSD_KbarQ)
    BSD_P46rat_Q

open Classical in
/-- The `x`-coordinate of `P46` over `ℚ̄` is `4`. -/
theorem BSD_P46pt_pointX_Q :
    BSD_pointX_Q BSD_P46pt_Q = algebraMap ℚ BSD_KbarQ 4 := by
  rw [BSD_P46pt_Q, BSD_P46rat_Q, Affine.Point.map_some]
  exact BSD_pointX_some_Q _

open Classical in
/-- `P46` over `ℚ̄` is Galois-fixed: it is a rational point. -/
theorem BSD_P46pt_fixed_Q (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ) :
    BSD_galoisAction_Q σ BSD_P46pt_Q = BSD_P46pt_Q := by
  have hhom : σ.toAlgHom.comp (Algebra.ofId ℚ BSD_KbarQ)
      = Algebra.ofId ℚ BSD_KbarQ :=
    AlgHom.ext fun q => σ.commutes q
  show Affine.Point.map σ.toAlgHom BSD_P46pt_Q = BSD_P46pt_Q
  rw [BSD_P46pt_Q, Affine.Point.map_map, hhom]

open Classical in
/-- **`P46`**: the point `(4, 6)` as an element of the Kummer
    domain — Galois-fixed (rational) and halvable (B-L1). -/
noncomputable def BSD_P46_Q : BSD_kummerDomain_Q ⊤ :=
  ⟨BSD_P46pt_Q, by
    rw [BSD_mem_kummerDomain_Q]
    exact ⟨fun σ => BSD_P46pt_fixed_Q σ.1,
      BSD_exists_two_nsmul_Q BSD_P46pt_Q⟩⟩

open Classical in
/-- `P46 ≠ 0`: its `x`-coordinate is `4 ≠ 0`. -/
theorem BSD_P46_ne_zero_Q : BSD_P46_Q ≠ 0 := by
  intro h
  have h2 : BSD_P46pt_Q = (0 : BSD_E143Points BSD_KbarQ) :=
    congrArg Subtype.val h
  have hX := BSD_P46pt_pointX_Q
  rw [h2, BSD_pointX_zero_Q] at hX
  have hinj := FaithfulSMul.algebraMap_injective ℚ BSD_KbarQ
  have h4 : (algebraMap ℚ BSD_KbarQ) 4
      = (algebraMap ℚ BSD_KbarQ) 0 := by
    rw [← hX]
    exact (map_zero _).symm
  exact (by norm_num : (4 : ℚ) ≠ 0) (hinj h4)

/-- The rational `x`-coordinate of `P46` is `4`. -/
theorem BSD_pointXrat_P46_Q : BSD_pointXrat_Q BSD_P46_Q = 4 := by
  apply FaithfulSMul.algebraMap_injective ℚ BSD_KbarQ
  rw [BSD_pointXrat_spec_Q]
  exact BSD_P46pt_pointX_Q

/-! ## The identity `δ_alg(P46) = CoordHom(65)` -/

/-- `δ_alg(P46)` is the unit of the descent element at `16`. -/
theorem BSD_deltaAlgUnit_P46_Q :
    BSD_deltaAlgUnit_Q BSD_P46_Q
      = Units.mk0 (BSD_SchaeferDescentElt_Q 16)
          (BSD_descentElt_ne_zero_Q _) := by
  have h16 : (4 : ℚ) * BSD_pointXrat_Q BSD_P46_Q = 16 := by
    rw [BSD_pointXrat_P46_Q]
    norm_num
  have hstep : BSD_deltaAlgUnit_Q BSD_P46_Q
      = Units.mk0
          (BSD_SchaeferDescentElt_Q
            (4 * BSD_pointXrat_Q BSD_P46_Q))
          (BSD_descentElt_ne_zero_Q _) := by
    unfold BSD_deltaAlgUnit_Q
    rw [if_neg BSD_P46_ne_zero_Q]
  rw [hstep]
  apply Units.ext
  simp only [Units.val_mk0]
  rw [h16]

/-- The element identity: `16 − θ = (θ − 3) · w²` in `L`,
    with `w = Elt(2/13, −4/13, 3/52)`.  Certificate quotient
    against `BSD_SchaeferTheta_rel_Q` computed by exact
    rational arithmetic (sympy division by `θ³ − 4θ² − 16θ
    − 112`, remainder `0`). -/
theorem BSD_descentElt16_eq_Q :
    BSD_SchaeferDescentElt_Q 16
      = (BSD_SchaeferTheta_Q - 3)
        * (BSD_SchaeferElt_Q (2/13) (-4/13) (3/52)) ^ 2 := by
  have h1 : BSD_SchaeferDescentElt_Q 16
      = BSD_SchaeferElt_Q 16 (-1) 0 := by
    simp only [BSD_SchaeferDescentElt_Q, BSD_SchaeferElt_Q]
    push_cast
    ring
  rw [h1]
  simp only [BSD_SchaeferElt_Q, eq_ratCast]
  push_cast
  linear_combination (-(9/2704 : BSD_SchaeferL_Q)
    * BSD_SchaeferTheta_Q ^ 2
    + (87/2704 : BSD_SchaeferL_Q) * BSD_SchaeferTheta_Q
    - (97/676 : BSD_SchaeferL_Q)) * BSD_SchaeferTheta_rel_Q

/-- The square root `w` is nonzero: its norm is `4`. -/
theorem BSD_elt_w_ne_zero_Q :
    BSD_SchaeferElt_Q (2/13) (-4/13) (3/52)
      ≠ (0 : BSD_SchaeferL_Q) := by
  apply BSD_SchaeferNeZeroOfNorm_Q
    (x := BSD_SchaeferElt_Q (2/13) (-4/13) (3/52)) (q := 4)
  · simp only [BSD_SchaeferNorm_formula_Q]
    norm_num
  · norm_num

/-- `θ − 3 ≠ 0`: else `θ = 3` contradicts the cubic relation
    (`27 − 36 − 48 − 112 = −169 ≠ 0`). -/
theorem BSD_theta_sub_three_ne_zero_Q :
    (BSD_SchaeferTheta_Q - 3 : BSD_SchaeferL_Q) ≠ 0 := by
  intro h
  have h3 : BSD_SchaeferTheta_Q = 3 := sub_eq_zero.mp h
  have hrel := BSD_SchaeferTheta_rel_Q
  rw [h3] at hrel
  norm_num at hrel

/-- **The `δ(4,6)` identity**: the class of `δ_alg(P46)` is
    the `65` coordinate class. -/
theorem BSD_classOf_deltaAlg_P46_Q :
    BSD_SchaeferClassOf_Q (BSD_deltaAlgUnit_Q BSD_P46_Q)
      = BSD_SchaeferP_Q ![1, 0, 0, 0, 0, 0, 1] := by
  have hU6 : BSD_SchaeferU_Q 6 = BSD_SchaeferPi13bUnit_Q := by
    simp [BSD_SchaeferU_Q]
  have hmk : Units.mk0 (BSD_SchaeferDescentElt_Q 16)
        (BSD_descentElt_ne_zero_Q _)
      = Units.mk0 (BSD_SchaeferTheta_Q - 3)
          BSD_theta_sub_three_ne_zero_Q
        * (Units.mk0
            (BSD_SchaeferElt_Q (2/13) (-4/13) (3/52))
            BSD_elt_w_ne_zero_Q) ^ 2 := by
    apply Units.ext
    simp only [Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_mk0]
    exact BSD_descentElt16_eq_Q
  have hsq1 : BSD_SchaeferClassOf_Q
      ((Units.mk0 (BSD_SchaeferElt_Q (2/13) (-4/13) (3/52))
        BSD_elt_w_ne_zero_Q) ^ 2) = 1 := by
    rw [pow_two]
    exact (BSD_SchaeferClassOf_eq_one_Q _).mpr
      ⟨Units.mk0 (BSD_SchaeferElt_Q (2/13) (-4/13) (3/52))
        BSD_elt_w_ne_zero_Q, rfl⟩
  have hmk2 : Units.mk0 (BSD_SchaeferTheta_Q - 3)
        BSD_theta_sub_three_ne_zero_Q
      = BSD_SchaeferU_Q 0 * BSD_SchaeferU_Q 6 := by
    rw [BSD_SchaeferU_zero_Q, hU6]
    apply Units.ext
    simp only [Units.val_mul, Units.val_neg, Units.val_one,
      BSD_SchaeferPi13bUnit_Q, BSD_SchaeferUnitOf_Q,
      Units.val_mk0]
    simp only [BSD_SchaeferPi13b_Q, BSD_SchaeferElt_Q,
      eq_ratCast]
    push_cast
    ring
  have hvec : (![1, 0, 0, 0, 0, 0, 1] : Fin 7 → ZMod 2)
      = Pi.single 0 1 + Pi.single 6 1 := by
    ext i
    fin_cases i <;> simp
  have hmul1 : BSD_SchaeferClassOf_Q
      (Units.mk0 (BSD_SchaeferTheta_Q - 3)
          BSD_theta_sub_three_ne_zero_Q
        * (Units.mk0
            (BSD_SchaeferElt_Q (2/13) (-4/13) (3/52))
            BSD_elt_w_ne_zero_Q) ^ 2)
      = BSD_SchaeferClassOf_Q
          (Units.mk0 (BSD_SchaeferTheta_Q - 3)
            BSD_theta_sub_three_ne_zero_Q)
        * BSD_SchaeferClassOf_Q
          ((Units.mk0
            (BSD_SchaeferElt_Q (2/13) (-4/13) (3/52))
            BSD_elt_w_ne_zero_Q) ^ 2) :=
    map_mul (QuotientGroup.mk' _) _ _
  have hmul2 : BSD_SchaeferClassOf_Q
      (BSD_SchaeferU_Q 0 * BSD_SchaeferU_Q 6)
      = BSD_SchaeferClassOf_Q (BSD_SchaeferU_Q 0)
        * BSD_SchaeferClassOf_Q (BSD_SchaeferU_Q 6) :=
    map_mul (QuotientGroup.mk' _) _ _
  rw [BSD_deltaAlgUnit_P46_Q, hmk, hmul1, hsq1, mul_one,
    hmk2, hmul2, hvec, BSD_SchaeferP_add_Q,
    BSD_SchaeferP_single_Q, BSD_SchaeferP_single_Q]

/-- `δ_alg(P46)`, in wrapped form, is the `65` coordinate
    class. -/
theorem BSD_deltaAlg_P46_Q :
    BSD_deltaAlg_Q BSD_P46_Q
      = BSD_SchaeferCoordHom_Q ![1, 0, 0, 0, 0, 0, 1] := by
  show Additive.ofMul (BSD_SchaeferClassOf_Q
    (BSD_deltaAlgUnit_Q BSD_P46_Q)) = _
  rw [BSD_classOf_deltaAlg_P46_Q]
  rfl

/-- **The `(γ)(⊇)` element fact**: the unique nonzero element
    of `LC-I` lies in `LC-T` — it is `δ_alg(P46)`, and point
    classes lie in `LC-T` by the landed transport theorem.
    `(γ)` itself (`LC-T = LC-I`) is NOT claimed; it remains
    owed at B-I1(γ). -/
theorem BSD_coordHom_65_mem_localCondT_Q :
    BSD_SchaeferCoordHom_Q ![1, 0, 0, 0, 0, 0, 1]
      ∈ BSD_localCondT_Q := by
  have h := BSD_deltaAlg_mem_localCondT_Q BSD_P46_Q
  rwa [BSD_deltaAlg_P46_Q] at h

end Towers.BSD
