import Towers.BSD.BSD_SchaeferTensor
import Towers.BSD.BSD_SchaeferSelmer

/-!
# μ₂-Kummer theory for the Schaefer tensor algebra (AT-5P)

The Kummer apparatus for `BSD_SchaeferTensor_Q = L ⊗[ℚ] KbarQ`
(attachment brick AT-5, partial landing): the model's
hand-rolled H¹ with coefficients in μ₂(L ⊗[ℚ] KbarQ) —
cocycle subgroup, coboundaries, quotient — patterned on
`BSD_cocycleSubgroupE2_Q`; squaring surjective on
`(L ⊗[ℚ] KbarQ)ˣ`; the fixed-field lemma (a tensor fixed
by every Galois action lies in `L ⊗ 1`, by power-basis
coefficients and AT-1's rationality); the Kummer
connecting hom `BSD_kummerDelta_Q : BSD_SchaeferSqClasses_Q
→* BSD_H1Mu2_Q`, built from a chosen square root in the
tensor algebra, independent of the choice; its
**injectivity** (the B-L4 input); and the Fix package:
`BSD_kummerDeltaFix_Q`, restriction
`BSD_restrictionMu2_Q : BSD_H1Mu2_Q →* BSD_H1Mu2Fix_Q`,
and the compatibility restriction ∘ δ = δ_Fix.

`BSD_kummerDelta_Q` is injective; it is **not** claimed
surjective. The connecting isomorphism of the attachment
scope (T2) does not exist in the model's cocycle
language: Hilbert 90 for the bare abstract group fails
in-model, because the diagonal class of an abstract
character χ : Gal →* ℚˣ with χ² = 1 is trivial only if
χ is a rational Kummer character, and abstract
characters that are not rational Kummer characters
exist. The obstruction package is not in this file; it
is banked, proved, at
`landing-AT-5/measure/probes/probe_h.lean` in the
referee-audit bank (sha256
12b33d23c22904abce088f9813bd750bc6994bcd7f078996bd5520829738f0c3;
record MEASURE-AT-5-RECORD-2026-12-21.md).

## Honesty lines

Model-internal. Identification OPEN, B-I1 owed.
(KLG)/(GEN₂) OPEN both directions; bypassed, not
decided. δ injective landed; δ surjective is FALSE
in-model, obstruction banked; the (T2) isomorphism is
dead, stated. Old abstract Selmer stands. Φ, δ_alg,
closed algSelmer owed pending the downstream-use
audit. Missing arrows: 1, the Φ-kernel inclusion at
B-L4 — its injectivity input is landed here, the arrow
is not claimed. No Sel² = 0 / Ш[2] = 0 claim. No
finiteness claim.
-/

namespace Towers.BSD

open Polynomial TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The model's absolute group. -/
abbrev BSD_galoisGroup_Q : Type := BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ

/-- The Galois action on the units of the tensor algebra. -/
noncomputable def BSD_tensorActUnits_Q (σ : BSD_galoisGroup_Q) :
    BSD_SchaeferTensor_Qˣ →* BSD_SchaeferTensor_Qˣ :=
  Units.map (BSD_tensorAct_Q σ).toMonoidHom

theorem BSD_tensorActUnits_apply_Q (σ : BSD_galoisGroup_Q) (u : BSD_SchaeferTensor_Qˣ) :
    (BSD_tensorActUnits_Q σ u : BSD_SchaeferTensor_Q)
      = BSD_tensorAct_Q σ (u : BSD_SchaeferTensor_Q) :=
  Units.coe_map _ _

theorem BSD_tensorActUnits_one_Q (σ : BSD_galoisGroup_Q) : BSD_tensorActUnits_Q σ 1 = 1 := map_one _

theorem BSD_tensorActUnits_mul_Q (σ : BSD_galoisGroup_Q) (u v : BSD_SchaeferTensor_Qˣ) :
    BSD_tensorActUnits_Q σ (u * v) = BSD_tensorActUnits_Q σ u * BSD_tensorActUnits_Q σ v := map_mul _ _ _

/-- The tensor action is a group action: act (σ * τ) = act σ ∘ act τ. -/
theorem BSD_tensorAct_comp_Q (σ τ : BSD_galoisGroup_Q) :
    BSD_tensorAct_Q (σ * τ)
      = (BSD_tensorAct_Q σ).comp (BSD_tensorAct_Q τ) := by
  apply AlgHom.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul l c =>
    simp only [AlgHom.comp_apply, BSD_tensorAct_tmul_Q,
      AlgEquiv.mul_apply]
  | add x y hx hy =>
    simp only [map_add, AlgHom.comp_apply, hx, hy]

theorem BSD_tensorActUnits_comp_Q (σ τ : BSD_galoisGroup_Q) (u : BSD_SchaeferTensor_Qˣ) :
    BSD_tensorActUnits_Q (σ * τ) u = BSD_tensorActUnits_Q σ (BSD_tensorActUnits_Q τ u) := by
  apply Units.ext
  rw [BSD_tensorActUnits_apply_Q, BSD_tensorActUnits_apply_Q, BSD_tensorActUnits_apply_Q,
    BSD_tensorAct_comp_Q]
  rfl

/-- The diagonal unit of a ∈ Lˣ: a ⊗ₜ 1 as a unit. -/
noncomputable def BSD_diagUnit_Q (a : BSD_SchaeferL_Qˣ) :
    BSD_SchaeferTensor_Qˣ :=
  Units.map (Algebra.TensorProduct.includeLeft :
    BSD_SchaeferL_Q →ₐ[ℚ] BSD_SchaeferTensor_Q).toMonoidHom a

theorem BSD_diagUnit_val_Q (a : BSD_SchaeferL_Qˣ) :
    (BSD_diagUnit_Q a : BSD_SchaeferTensor_Q)
      = (a : BSD_SchaeferL_Q) ⊗ₜ[ℚ] 1 := by
  show (Algebra.TensorProduct.includeLeft :
      BSD_SchaeferL_Q →ₐ[ℚ] BSD_SchaeferTensor_Q)
      (a : BSD_SchaeferL_Q) = _
  rw [Algebra.TensorProduct.includeLeft_apply]

/-- The action fixes diagonal units. -/
theorem BSD_tensorActUnits_diagUnit_Q (σ : BSD_galoisGroup_Q) (a : BSD_SchaeferL_Qˣ) :
    BSD_tensorActUnits_Q σ (BSD_diagUnit_Q a) = BSD_diagUnit_Q a := by
  apply Units.ext
  rw [BSD_tensorActUnits_apply_Q, BSD_diagUnit_val_Q, BSD_tensorAct_tmul_Q]
  simp

/-- The action on μ₂ of the tensor algebra. -/
noncomputable def BSD_mu2Act_Q (σ : BSD_galoisGroup_Q) :
    BSD_mu2Tensor_Q →* BSD_mu2Tensor_Q where
  toFun := fun u => ⟨BSD_tensorActUnits_Q σ u.1, by
    have h : (u.1 : BSD_SchaeferTensor_Qˣ) ^ 2 = 1 := u.2
    show (BSD_tensorActUnits_Q σ u.1) ^ 2 = 1
    rw [← map_pow, h, map_one]⟩
  map_one' := by
    apply Subtype.ext
    show BSD_tensorActUnits_Q σ 1 = 1
    exact map_one _
  map_mul' := by
    intro u v
    apply Subtype.ext
    show BSD_tensorActUnits_Q σ (u.1 * v.1) = BSD_tensorActUnits_Q σ u.1 * BSD_tensorActUnits_Q σ v.1
    exact map_mul _ _ _

theorem BSD_mu2Act_apply_Q (σ : BSD_galoisGroup_Q) (u : BSD_mu2Tensor_Q) :
    (BSD_mu2Act_Q σ u : BSD_SchaeferTensor_Qˣ) = BSD_tensorActUnits_Q σ u.1 := rfl

theorem BSD_mu2Act_comp_Q (σ τ : BSD_galoisGroup_Q) (u : BSD_mu2Tensor_Q) :
    BSD_mu2Act_Q (σ * τ) u = BSD_mu2Act_Q σ (BSD_mu2Act_Q τ u) := by
  apply Subtype.ext
  show BSD_tensorActUnits_Q (σ * τ) u.1 = BSD_tensorActUnits_Q σ (BSD_tensorActUnits_Q τ u.1)
  exact BSD_tensorActUnits_comp_Q σ τ u.1

/-- The μ₂-valued 1-cocycles of the absolute group, in the
    model's hand-rolled style (patterned on
    BSD_cocycleSubgroupE2_Q, multiplicative form). -/
def BSD_cocycleSubgroupMu2_Q : Subgroup (BSD_galoisGroup_Q → BSD_mu2Tensor_Q) where
  carrier := { f | ∀ σ τ, f (σ * τ) = f σ * BSD_mu2Act_Q σ (f τ) }
  one_mem' := by
    intro σ τ
    simp
  mul_mem' := by
    intro f g hf hg σ τ
    simp only [Set.mem_setOf_eq] at hf hg
    simp only [Pi.mul_apply, hf σ τ, hg σ τ, map_mul]
    rw [mul_mul_mul_comm]
  inv_mem' := by
    intro f hf σ τ
    simp only [Set.mem_setOf_eq] at hf
    simp only [Pi.inv_apply]
    rw [hf σ τ, mul_inv_rev, map_inv, mul_comm]



/-- The 1-coboundary hom B¹ for μ₂ coefficients:
    u ↦ (σ ↦ σu * u⁻¹), the multiplicative form of
    BSD_coboundaryE2_Q. -/
noncomputable def BSD_coboundaryMu2_Q :
    BSD_mu2Tensor_Q →* BSD_cocycleSubgroupMu2_Q where
  toFun := fun u => ⟨fun σ => BSD_mu2Act_Q σ u * u⁻¹, by
    intro σ τ
    have key : (BSD_mu2Act_Q σ u * u⁻¹) * (BSD_mu2Act_Q σ (BSD_mu2Act_Q τ u)
        * (BSD_mu2Act_Q σ u)⁻¹) = BSD_mu2Act_Q σ (BSD_mu2Act_Q τ u) * u⁻¹ := by
      calc (BSD_mu2Act_Q σ u * u⁻¹) * (BSD_mu2Act_Q σ (BSD_mu2Act_Q τ u)
            * (BSD_mu2Act_Q σ u)⁻¹)
          = (BSD_mu2Act_Q σ u * BSD_mu2Act_Q σ (BSD_mu2Act_Q τ u))
            * (u⁻¹ * (BSD_mu2Act_Q σ u)⁻¹) := mul_mul_mul_comm _ _ _ _
        _ = BSD_mu2Act_Q σ (BSD_mu2Act_Q τ u)
            * (BSD_mu2Act_Q σ u * (u⁻¹ * (BSD_mu2Act_Q σ u)⁻¹)) := by
            rw [mul_comm (BSD_mu2Act_Q σ u)
              (BSD_mu2Act_Q σ (BSD_mu2Act_Q τ u)), mul_assoc]
        _ = BSD_mu2Act_Q σ (BSD_mu2Act_Q τ u) * u⁻¹ := by
            rw [mul_comm u⁻¹ (BSD_mu2Act_Q σ u)⁻¹,
              ← mul_assoc (BSD_mu2Act_Q σ u) (BSD_mu2Act_Q σ u)⁻¹ u⁻¹,
              mul_inv_cancel, one_mul]
    show BSD_mu2Act_Q (σ * τ) u * u⁻¹
      = (BSD_mu2Act_Q σ u * u⁻¹) * BSD_mu2Act_Q σ (BSD_mu2Act_Q τ u * u⁻¹)
    rw [BSD_mu2Act_comp_Q, map_mul, map_inv]
    exact key.symm⟩
  map_one' := by
    ext σ
    show ((BSD_mu2Act_Q σ 1 * (1 : BSD_mu2Tensor_Q)⁻¹).1
        : BSD_SchaeferTensor_Q)
      = ((1 : BSD_mu2Tensor_Q).1 : BSD_SchaeferTensor_Q)
    simp
  map_mul' := by
    intro u v
    have keyμ : ∀ σ : BSD_galoisGroup_Q, BSD_mu2Act_Q σ (u * v) * (u * v)⁻¹
        = (BSD_mu2Act_Q σ u * u⁻¹) * (BSD_mu2Act_Q σ v * v⁻¹) := by
      intro σ
      rw [map_mul, mul_inv_rev, mul_comm v⁻¹ u⁻¹,
        mul_mul_mul_comm]
    ext σ
    show ((BSD_mu2Act_Q σ (u * v) * (u * v)⁻¹).1
        : BSD_SchaeferTensor_Q)
      = (((BSD_mu2Act_Q σ u * u⁻¹) * (BSD_mu2Act_Q σ v * v⁻¹)).1
        : BSD_SchaeferTensor_Q)
    exact congrArg (fun w : BSD_mu2Tensor_Q =>
      (w.1 : BSD_SchaeferTensor_Q)) (keyμ σ)

/-- H¹ of the absolute group with μ₂(L ⊗ KbarQ)
    coefficients: Z¹ ⧸ B¹, the model's hand-rolled style. -/
noncomputable def BSD_H1Mu2_Q : Type :=
  BSD_cocycleSubgroupMu2_Q ⧸ MonoidHom.range BSD_coboundaryMu2_Q

noncomputable instance : CommGroup BSD_H1Mu2_Q :=
  inferInstanceAs (CommGroup
    (BSD_cocycleSubgroupMu2_Q ⧸ MonoidHom.range BSD_coboundaryMu2_Q))

/-- The class map Z¹ →* H¹. -/
noncomputable def BSD_H1Mu2_mk'_Q : BSD_cocycleSubgroupMu2_Q →* BSD_H1Mu2_Q :=
  QuotientGroup.mk' _



/-- Squaring is surjective on the units of the tensor
    algebra, factorwise through AT-4's splitting and
    algebraic closedness of BSD_KbarQ. -/
theorem BSD_sqSurjUnits_Q (u : BSD_SchaeferTensor_Qˣ) :
    ∃ β : BSD_SchaeferTensor_Qˣ, β ^ 2 = u := by
  classical
  set v : BSD_SchaeferRootSet_Q → BSD_KbarQ :=
    BSD_tensorSplit_Q (u : BSD_SchaeferTensor_Q) with hv
  have hvne : ∀ r, v r ≠ 0 := by
    intro r
    have h : v * BSD_tensorSplit_Q
        ((u⁻¹ : BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
        = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, map_one]
    have h2 := congrFun h r
    simp only [Pi.mul_apply, Pi.one_apply] at h2
    exact fun hh => one_ne_zero (by rw [hh, zero_mul] at h2; exact h2.symm)
  choose w hw using fun r =>
    IsAlgClosed.exists_pow_nat_eq (v r) (n := 2) (by norm_num)
  have hwne : ∀ r, w r ≠ 0 := by
    intro r hr
    apply hvne r
    rw [← hw r, hr]
    norm_num
  refine ⟨Units.mkOfMulEqOne (BSD_tensorSplit_Q.symm w)
    (BSD_tensorSplit_Q.symm (fun r => (w r)⁻¹)) ?_, ?_⟩
  · rw [← map_mul]
    have hpi : w * (fun r => (w r)⁻¹) = 1 := by
      funext r
      simp only [Pi.mul_apply, Pi.one_apply]
      exact mul_inv_cancel₀ (hwne r)
    rw [hpi, map_one]
  · apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_mkOfMulEqOne,
      ← map_pow]
    have hpi : w ^ 2 = v := by
      funext r
      simp only [Pi.pow_apply]
      exact hw r
    rw [hpi]
    exact AlgEquiv.symm_apply_apply _ _



/-- The power basis of L over ℚ (B3-1/B3-2's stem field). -/
noncomputable def BSD_SchaeferPowerBasis_Q : PowerBasis ℚ BSD_SchaeferL_Q :=
  AdjoinRoot.powerBasis BSD_SchaeferCubic_monic_Q.ne_zero

/-- Coefficients of KbarQ ⊗[ℚ] L over the power basis:
    the ℚ-linear equiv to finitely supported coefficient
    functions (Mathlib's equivFinsuppOfBasisRight). -/
noncomputable def BSD_tensorCoeff_Q :
    (BSD_KbarQ ⊗[ℚ] BSD_SchaeferL_Q) ≃ₗ[ℚ]
      (Fin BSD_SchaeferPowerBasis_Q.dim →₀ BSD_KbarQ) :=
  TensorProduct.equivFinsuppOfBasisRight BSD_SchaeferPowerBasis_Q.basis

theorem BSD_tensorCoeff_tmul_Q (m : BSD_KbarQ) (l : BSD_SchaeferL_Q)
    (i : Fin BSD_SchaeferPowerBasis_Q.dim) :
    BSD_tensorCoeff_Q (m ⊗ₜ[ℚ] l) i = (BSD_SchaeferPowerBasis_Q.basis.repr l i) • m := by
  show (TensorProduct.equivFinsuppOfBasisRight BSD_SchaeferPowerBasis_Q.basis
    (m ⊗ₜ[ℚ] l)) i = _
  rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul,
    Finsupp.mapRange_apply]

theorem BSD_tensorCommK_tmul_Q (l : BSD_SchaeferL_Q) (c : BSD_KbarQ) :
    BSD_tensorCommK_Q (l ⊗ₜ[ℚ] c) = c ⊗ₜ[ℚ] l := by
  show (Algebra.TensorProduct.comm ℚ BSD_SchaeferL_Q
    BSD_KbarQ) (l ⊗ₜ[ℚ] c) = c ⊗ₜ[ℚ] l
  rw [Algebra.TensorProduct.comm_tmul]

/-- The coefficient functionals are Galois-equivariant:
    extracting coefficients commutes with σ on the
    KbarQ factor. -/
theorem BSD_tensorCoeff_map_Q (σ : BSD_galoisGroup_Q)
    (y : BSD_KbarQ ⊗[ℚ] BSD_SchaeferL_Q) (i : Fin BSD_SchaeferPowerBasis_Q.dim) :
    BSD_tensorCoeff_Q (Algebra.TensorProduct.map σ.toAlgHom
      (AlgHom.id ℚ BSD_SchaeferL_Q) y) i = σ (BSD_tensorCoeff_Q y i) := by
  induction y using TensorProduct.inductionOn with
  | tmul m l =>
    have hσ : σ ((algebraMap ℚ BSD_KbarQ)
        ((BSD_SchaeferPowerBasis_Q.basis.repr l) i))
        = (algebraMap ℚ BSD_KbarQ) ((BSD_SchaeferPowerBasis_Q.basis.repr l) i) :=
      AlgEquiv.commutes σ _
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      BSD_tensorCoeff_tmul_Q, BSD_tensorCoeff_tmul_Q, Algebra.smul_def,
      Algebra.smul_def, map_mul, hσ,
      AlgEquiv.coe_toAlgHom]
  | add y₁ y₂ h₁ h₂ =>
    simp only [map_add, Finsupp.add_apply, h₁, h₂]

/-- commK intertwines the tensor action with the
    coefficient-side action. -/
theorem BSD_tensorCommK_act_Q (σ : BSD_galoisGroup_Q) (x : BSD_SchaeferTensor_Q) :
    BSD_tensorCommK_Q (BSD_tensorAct_Q σ x)
      = Algebra.TensorProduct.map σ.toAlgHom
        (AlgHom.id ℚ BSD_SchaeferL_Q) (BSD_tensorCommK_Q x) := by
  induction x using TensorProduct.inductionOn with
  | tmul l c =>
    rw [BSD_tensorAct_tmul_Q, BSD_tensorCommK_tmul_Q, BSD_tensorCommK_tmul_Q,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      AlgEquiv.coe_toAlgHom]
  | add x₁ x₂ h₁ h₂ => simp [map_add, h₁, h₂]

/-- An element of the tensor algebra fixed by every
    tensor action lies in L ⊗ 1: its power-basis
    coefficients are Galois-fixed, hence rational
    (AT-1's rationality lemma). -/
theorem BSD_tensorFixed_Q (x : BSD_SchaeferTensor_Q)
    (hx : ∀ σ : BSD_galoisGroup_Q, BSD_tensorAct_Q σ x = x) :
    ∃ d : BSD_SchaeferL_Q, x = d ⊗ₜ[ℚ] 1 := by
  classical
  set y := BSD_tensorCommK_Q x with hy
  have hcoeff : ∀ (i : Fin BSD_SchaeferPowerBasis_Q.dim) (σ : BSD_galoisGroup_Q),
      σ (BSD_tensorCoeff_Q y i) = BSD_tensorCoeff_Q y i := by
    intro i σ
    have h1 := BSD_tensorCoeff_map_Q σ y i
    have h2 : Algebra.TensorProduct.map σ.toAlgHom
        (AlgHom.id ℚ BSD_SchaeferL_Q) y = y := by
      rw [← BSD_tensorCommK_act_Q, hx σ]
    rw [h2] at h1
    exact h1.symm
  choose q hq using fun i =>
    BSD_fixed_mem_range_algebraMap_Q (BSD_tensorCoeff_Q y i) (hcoeff i)
  have hreprj : ∀ j : Fin BSD_SchaeferPowerBasis_Q.dim,
      BSD_SchaeferPowerBasis_Q.basis.repr (∑ i, q i • BSD_SchaeferPowerBasis_Q.basis i) j = q j := by
    intro j
    rw [map_sum, Finset.sum_apply']
    rw [Finset.sum_eq_single j]
    · rw [map_smul, Module.Basis.repr_self,
        Finsupp.smul_apply, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
    · intro i _ hij
      rw [map_smul, Module.Basis.repr_self,
        Finsupp.smul_apply, Finsupp.single_eq_of_ne hij.symm,
        smul_zero]
    · intro hj
      exact absurd (Finset.mem_univ _) hj
  refine ⟨∑ i, q i • BSD_SchaeferPowerBasis_Q.basis i, ?_⟩
  apply BSD_tensorCommK_Q.injective
  show y = BSD_tensorCommK_Q
    ((∑ i, q i • BSD_SchaeferPowerBasis_Q.basis i) ⊗ₜ[ℚ] (1 : BSD_KbarQ))
  apply BSD_tensorCoeff_Q.injective
  ext j
  rw [BSD_tensorCommK_tmul_Q, BSD_tensorCoeff_tmul_Q, hreprj j,
    Algebra.smul_def, mul_one]
  exact (hq j).symm



theorem BSD_diagUnit_one_Q : BSD_diagUnit_Q 1 = 1 := map_one _

theorem BSD_diagUnit_mul_Q (a b : BSD_SchaeferL_Qˣ) :
    BSD_diagUnit_Q (a * b) = BSD_diagUnit_Q a * BSD_diagUnit_Q b :=
  map_mul _ _ _

/-- The coboundary identity for a unit of the tensor
    algebra, at the level of TAˣ. -/
theorem BSD_unitsCocycle_id_Q (β : BSD_SchaeferTensor_Qˣ)
    (σ τ : BSD_galoisGroup_Q) :
    BSD_tensorActUnits_Q (σ * τ) β * β⁻¹
      = (BSD_tensorActUnits_Q σ β * β⁻¹)
        * BSD_tensorActUnits_Q σ (BSD_tensorActUnits_Q τ β * β⁻¹) := by
  have key : (BSD_tensorActUnits_Q σ β * β⁻¹)
      * (BSD_tensorActUnits_Q σ (BSD_tensorActUnits_Q τ β) * (BSD_tensorActUnits_Q σ β)⁻¹)
      = BSD_tensorActUnits_Q σ (BSD_tensorActUnits_Q τ β) * β⁻¹ := by
    calc (BSD_tensorActUnits_Q σ β * β⁻¹)
          * (BSD_tensorActUnits_Q σ (BSD_tensorActUnits_Q τ β) * (BSD_tensorActUnits_Q σ β)⁻¹)
        = (BSD_tensorActUnits_Q σ β * BSD_tensorActUnits_Q σ (BSD_tensorActUnits_Q τ β))
          * (β⁻¹ * (BSD_tensorActUnits_Q σ β)⁻¹) :=
          mul_mul_mul_comm _ _ _ _
      _ = BSD_tensorActUnits_Q σ (BSD_tensorActUnits_Q τ β)
          * (BSD_tensorActUnits_Q σ β * (β⁻¹ * (BSD_tensorActUnits_Q σ β)⁻¹)) := by
          rw [mul_comm (BSD_tensorActUnits_Q σ β)
            (BSD_tensorActUnits_Q σ (BSD_tensorActUnits_Q τ β)), mul_assoc]
      _ = BSD_tensorActUnits_Q σ (BSD_tensorActUnits_Q τ β) * β⁻¹ := by
          rw [mul_comm β⁻¹ (BSD_tensorActUnits_Q σ β)⁻¹,
            ← mul_assoc (BSD_tensorActUnits_Q σ β) (BSD_tensorActUnits_Q σ β)⁻¹ β⁻¹,
            mul_inv_cancel, one_mul]
  rw [BSD_tensorActUnits_comp_Q, map_mul, map_inv]
  exact key.symm

/-- A square root in TAˣ of the diagonal unit exists,
    by squaring surjectivity. -/
theorem BSD_kummerSqrt_Q (a : BSD_SchaeferL_Qˣ) :
    ∃ β : BSD_SchaeferTensor_Qˣ, β ^ 2 = BSD_diagUnit_Q a :=
  BSD_sqSurjUnits_Q (BSD_diagUnit_Q a)

noncomputable def BSD_kummerRoot_Q (a : BSD_SchaeferL_Qˣ) :
    BSD_SchaeferTensor_Qˣ :=
  Classical.choose (BSD_kummerSqrt_Q a)

theorem BSD_kummerRoot_sq_Q (a : BSD_SchaeferL_Qˣ) :
    (BSD_kummerRoot_Q a) ^ 2 = BSD_diagUnit_Q a :=
  Classical.choose_spec (BSD_kummerSqrt_Q a)

/-- The Kummer cocycle of a diagonal unit, from an
    explicit square root β with β² = a ⊗ 1. -/
noncomputable def BSD_tensorKummerCocycleOf_Q (a : BSD_SchaeferL_Qˣ)
    (β : BSD_SchaeferTensor_Qˣ)
    (hβ : β ^ 2 = BSD_diagUnit_Q a) : BSD_cocycleSubgroupMu2_Q :=
  ⟨fun σ => ⟨BSD_tensorActUnits_Q σ β * β⁻¹, by
    have h1 : (BSD_tensorActUnits_Q σ β) ^ 2 = BSD_diagUnit_Q a := by
      rw [← map_pow, hβ, BSD_tensorActUnits_diagUnit_Q]
    have h2 : (β⁻¹) ^ 2 = (BSD_diagUnit_Q a)⁻¹ := by
      rw [inv_pow, hβ]
    show (BSD_tensorActUnits_Q σ β * β⁻¹) ^ 2 = 1
    rw [mul_pow, h1, h2, mul_inv_cancel]⟩, by
    intro σ τ
    apply Subtype.ext
    show BSD_tensorActUnits_Q (σ * τ) β * β⁻¹
      = (BSD_tensorActUnits_Q σ β * β⁻¹)
        * BSD_tensorActUnits_Q σ (BSD_tensorActUnits_Q τ β * β⁻¹)
    exact BSD_unitsCocycle_id_Q β σ τ⟩

/-- The Kummer cocycle of a, from the chosen root. -/
noncomputable def BSD_tensorKummerCocycle_Q (a : BSD_SchaeferL_Qˣ) :
    BSD_cocycleSubgroupMu2_Q :=
  BSD_tensorKummerCocycleOf_Q a (BSD_kummerRoot_Q a) (BSD_kummerRoot_sq_Q a)

/-- The Kummer class of a in H¹(BSD_galoisGroup_Q, μ₂(TA)). -/
noncomputable def BSD_kummerClassMu2_Q (a : BSD_SchaeferL_Qˣ) :
    BSD_H1Mu2_Q :=
  BSD_H1Mu2_mk'_Q (BSD_tensorKummerCocycle_Q a)

/-- The Kummer class does not depend on the chosen
    square root: two roots differ by a μ₂ element, and
    the cocycles differ by its coboundary. -/
theorem BSD_kummerClassMu2_indep_Q (a : BSD_SchaeferL_Qˣ)
    (β β' : BSD_SchaeferTensor_Qˣ)
    (hβ : β ^ 2 = BSD_diagUnit_Q a) (hβ' : β' ^ 2 = BSD_diagUnit_Q a) :
    BSD_H1Mu2_mk'_Q (BSD_tensorKummerCocycleOf_Q a β hβ)
      = BSD_H1Mu2_mk'_Q (BSD_tensorKummerCocycleOf_Q a β' hβ') := by
  classical
  set w : BSD_SchaeferTensor_Qˣ := β⁻¹ * β' with hw
  have hw2 : w ^ 2 = 1 := by
    rw [hw, mul_pow, inv_pow, hβ, hβ', inv_mul_cancel]
  have hβ'w : β * w = β' := by
    rw [hw, mul_inv_cancel_left]
  have hcoc : BSD_tensorKummerCocycleOf_Q a β' hβ'
      = BSD_tensorKummerCocycleOf_Q a β hβ
        * BSD_coboundaryMu2_Q ⟨w, hw2⟩ := by
    ext σ
    show ((BSD_tensorActUnits_Q σ β' * β'⁻¹
        : BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
      = (((BSD_tensorActUnits_Q σ β * β⁻¹) * (BSD_tensorActUnits_Q σ w * w⁻¹)
        : BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
    rw [← hβ'w, map_mul, mul_inv_rev,
      mul_comm (w⁻¹) (β⁻¹), mul_mul_mul_comm]
  rw [hcoc, map_mul]
  have h1 : BSD_H1Mu2_mk'_Q (BSD_coboundaryMu2_Q ⟨w, hw2⟩) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨⟨w, hw2⟩, rfl⟩
  rw [h1, mul_one]

/-- The Kummer connecting hom, before quotienting by
    squares: Lˣ →* H¹(BSD_galoisGroup_Q, μ₂(TA)). -/
noncomputable def BSD_kummerPre_Q :
    BSD_SchaeferL_Qˣ →* BSD_H1Mu2_Q where
  toFun := BSD_kummerClassMu2_Q
  map_one' := by
    have h1 : (1 : BSD_SchaeferTensor_Qˣ) ^ 2
        = BSD_diagUnit_Q 1 := by
      rw [one_pow, BSD_diagUnit_one_Q]
    have hcoc : BSD_tensorKummerCocycleOf_Q 1
        (1 : BSD_SchaeferTensor_Qˣ) h1 = 1 := by
      ext σ
      show ((BSD_tensorActUnits_Q σ 1 * (1 : BSD_SchaeferTensor_Qˣ)⁻¹
          : BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
        = ((1 : BSD_SchaeferTensor_Qˣ)
          : BSD_SchaeferTensor_Q)
      rw [BSD_tensorActUnits_one_Q, inv_one, mul_one]
    show BSD_H1Mu2_mk'_Q (BSD_tensorKummerCocycleOf_Q 1 (BSD_kummerRoot_Q 1) (BSD_kummerRoot_sq_Q 1)) = 1
    rw [BSD_kummerClassMu2_indep_Q 1 (BSD_kummerRoot_Q 1) 1 (BSD_kummerRoot_sq_Q 1) h1, hcoc,
      map_one]
  map_mul' := by
    intro a b
    have hsq : (BSD_kummerRoot_Q a * BSD_kummerRoot_Q b) ^ 2 = BSD_diagUnit_Q (a * b) := by
      rw [mul_pow, BSD_kummerRoot_sq_Q, BSD_kummerRoot_sq_Q, ← BSD_diagUnit_mul_Q]
    have hcoc : BSD_tensorKummerCocycleOf_Q (a * b) (BSD_kummerRoot_Q a * BSD_kummerRoot_Q b) hsq
        = BSD_tensorKummerCocycleOf_Q a (BSD_kummerRoot_Q a) (BSD_kummerRoot_sq_Q a)
          * BSD_tensorKummerCocycleOf_Q b (BSD_kummerRoot_Q b) (BSD_kummerRoot_sq_Q b) := by
      ext σ
      show ((BSD_tensorActUnits_Q σ (BSD_kummerRoot_Q a * BSD_kummerRoot_Q b)
          * (BSD_kummerRoot_Q a * BSD_kummerRoot_Q b)⁻¹
          : BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
        = (((BSD_tensorActUnits_Q σ (BSD_kummerRoot_Q a) * (BSD_kummerRoot_Q a)⁻¹)
          * (BSD_tensorActUnits_Q σ (BSD_kummerRoot_Q b) * (BSD_kummerRoot_Q b)⁻¹)
          : BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
      rw [map_mul, mul_inv_rev,
        mul_comm (BSD_kummerRoot_Q b)⁻¹ (BSD_kummerRoot_Q a)⁻¹, mul_mul_mul_comm]
    show BSD_H1Mu2_mk'_Q (BSD_tensorKummerCocycleOf_Q (a * b) (BSD_kummerRoot_Q (a * b))
        (BSD_kummerRoot_sq_Q (a * b)))
      = BSD_H1Mu2_mk'_Q (BSD_tensorKummerCocycleOf_Q a (BSD_kummerRoot_Q a) (BSD_kummerRoot_sq_Q a))
        * BSD_H1Mu2_mk'_Q (BSD_tensorKummerCocycleOf_Q b (BSD_kummerRoot_Q b) (BSD_kummerRoot_sq_Q b))
    rw [BSD_kummerClassMu2_indep_Q (a * b) (BSD_kummerRoot_Q (a * b))
      (BSD_kummerRoot_Q a * BSD_kummerRoot_Q b) (BSD_kummerRoot_sq_Q (a * b)) hsq, hcoc, map_mul]

/-- The square subgroup lies in the kernel of the
    Kummer hom: the cocycle of a square is trivial,
    via the diagonal root. -/
theorem BSD_sqSub_le_ker_Q : BSD_SchaeferSqSub_Q
    ≤ BSD_kummerPre_Q.ker := by
  rw [BSD_SchaeferSqSub_Q, Subgroup.closure_le]
  intro x hx
  obtain ⟨d, rfl⟩ := hx
  show d * d ∈ BSD_kummerPre_Q.ker
  rw [MonoidHom.mem_ker]
  have hsq : (BSD_diagUnit_Q d) ^ 2 = BSD_diagUnit_Q (d * d) := by
    rw [BSD_diagUnit_mul_Q, pow_two]
  have hcoc : BSD_tensorKummerCocycleOf_Q (d * d) (BSD_diagUnit_Q d) hsq
      = 1 := by
    ext σ
    show ((BSD_tensorActUnits_Q σ (BSD_diagUnit_Q d) * (BSD_diagUnit_Q d)⁻¹
        : BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
      = ((1 : BSD_SchaeferTensor_Qˣ)
        : BSD_SchaeferTensor_Q)
    rw [BSD_tensorActUnits_diagUnit_Q, mul_inv_cancel]
  show BSD_H1Mu2_mk'_Q (BSD_tensorKummerCocycleOf_Q (d * d) (BSD_kummerRoot_Q (d * d))
    (BSD_kummerRoot_sq_Q (d * d))) = 1
  rw [BSD_kummerClassMu2_indep_Q (d * d) (BSD_kummerRoot_Q (d * d)) (BSD_diagUnit_Q d)
    (BSD_kummerRoot_sq_Q (d * d)) hsq, hcoc, map_one]

/-- **The Kummer connecting hom** δ_G :
    Lˣ/Lˣ² →* H¹(BSD_galoisGroup_Q, μ₂(L ⊗ KbarQ)), target the landed
    square classes. -/
noncomputable def BSD_kummerDelta_Q :
    BSD_SchaeferSqClasses_Q →* BSD_H1Mu2_Q :=
  QuotientGroup.lift BSD_SchaeferSqSub_Q BSD_kummerPre_Q
    BSD_sqSub_le_ker_Q

theorem BSD_kummerDelta_apply_Q (a : BSD_SchaeferL_Qˣ) :
    BSD_kummerDelta_Q (BSD_SchaeferClassOf_Q a)
      = BSD_kummerPre_Q a :=
  QuotientGroup.lift_mk BSD_SchaeferSqSub_Q BSD_sqSub_le_ker_Q a



/-- **Injectivity of the Kummer connecting hom**
    (the B-L4 input): if the Kummer class of a is
    trivial, its cocycle is a μ₂-coboundary, the
    corrected root is Galois-fixed, hence diagonal
    by the fixed-field lemma, and a is a square. -/
theorem BSD_kummerDelta_injective_Q :
    Function.Injective BSD_kummerDelta_Q := by
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective BSD_SchaeferSqSub_Q x
  have hx2 : BSD_kummerDelta_Q (BSD_SchaeferClassOf_Q a) = 1 :=
    hx
  rw [BSD_kummerDelta_apply_Q] at hx2
  have hmem1 : BSD_tensorKummerCocycle_Q a
      ∈ MonoidHom.range BSD_coboundaryMu2_Q := by
    apply (QuotientGroup.eq_one_iff (BSD_tensorKummerCocycle_Q a)).mp
    exact hx2
  obtain ⟨u, hu⟩ := hmem1
  have hσ : ∀ σ : BSD_galoisGroup_Q, BSD_tensorActUnits_Q σ (BSD_kummerRoot_Q a) * (BSD_kummerRoot_Q a)⁻¹
      = BSD_tensorActUnits_Q σ u.1 * (u.1)⁻¹ := by
    intro σ
    have h := congrArg (fun f : BSD_cocycleSubgroupMu2_Q =>
      ((f.1 σ).1 : BSD_SchaeferTensor_Q)) hu
    rw [show ((BSD_coboundaryMu2_Q u).1 σ).1
        = ((BSD_tensorActUnits_Q σ u.1 * (u.1)⁻¹
          : BSD_SchaeferTensor_Qˣ)
          : BSD_SchaeferTensor_Q) from rfl] at h
    rw [show ((BSD_tensorKummerCocycle_Q a).1 σ).1
        = ((BSD_tensorActUnits_Q σ (BSD_kummerRoot_Q a) * (BSD_kummerRoot_Q a)⁻¹
          : BSD_SchaeferTensor_Qˣ)
          : BSD_SchaeferTensor_Q) from rfl] at h
    exact Units.ext_iff.mpr h.symm
  set β : BSD_SchaeferTensor_Qˣ := BSD_kummerRoot_Q a * (u.1)⁻¹
    with hβdef
  have hfix : ∀ σ : BSD_galoisGroup_Q, BSD_tensorActUnits_Q σ β = β := by
    intro σ
    have hA : BSD_tensorActUnits_Q σ (BSD_kummerRoot_Q a)
        = (BSD_tensorActUnits_Q σ u.1 * (u.1)⁻¹) * BSD_kummerRoot_Q a := by
      calc BSD_tensorActUnits_Q σ (BSD_kummerRoot_Q a)
          = (BSD_tensorActUnits_Q σ (BSD_kummerRoot_Q a) * (BSD_kummerRoot_Q a)⁻¹) * BSD_kummerRoot_Q a :=
            (inv_mul_cancel_right _ _).symm
        _ = (BSD_tensorActUnits_Q σ u.1 * (u.1)⁻¹) * BSD_kummerRoot_Q a := by
            rw [hσ σ]
    calc BSD_tensorActUnits_Q σ β
        = BSD_tensorActUnits_Q σ (BSD_kummerRoot_Q a) * (BSD_tensorActUnits_Q σ u.1)⁻¹ := by
          rw [hβdef, map_mul, map_inv]
      _ = ((BSD_tensorActUnits_Q σ u.1 * (u.1)⁻¹) * BSD_kummerRoot_Q a)
          * (BSD_tensorActUnits_Q σ u.1)⁻¹ := by rw [hA]
      _ = (u.1)⁻¹ * BSD_kummerRoot_Q a := by
          rw [mul_assoc, mul_comm (BSD_kummerRoot_Q a)
            ((BSD_tensorActUnits_Q σ u.1)⁻¹),
            ← mul_assoc (BSD_tensorActUnits_Q σ u.1 * (u.1)⁻¹)
              ((BSD_tensorActUnits_Q σ u.1)⁻¹) (BSD_kummerRoot_Q a),
            mul_right_comm (BSD_tensorActUnits_Q σ u.1) ((u.1)⁻¹)
              ((BSD_tensorActUnits_Q σ u.1)⁻¹), mul_inv_cancel, one_mul]
      _ = BSD_kummerRoot_Q a * (u.1)⁻¹ := mul_comm _ _
      _ = β := hβdef.symm
  obtain ⟨d, hd⟩ := BSD_tensorFixed_Q (β : BSD_SchaeferTensor_Q)
    (fun σ => by rw [← BSD_tensorActUnits_apply_Q, hfix σ])
  have hβ2 : β ^ 2 = BSD_diagUnit_Q a := by
    rw [hβdef, mul_pow, BSD_kummerRoot_sq_Q]
    have hu2 : ((u.1)⁻¹) ^ 2 = 1 := by
      rw [inv_pow, u.2, inv_one]
    rw [hu2, mul_one]
  have hsq : (d ^ 2) ⊗ₜ[ℚ] (1 : BSD_KbarQ)
      = (a : BSD_SchaeferL_Q) ⊗ₜ[ℚ] 1 := by
    have h1 : (β : BSD_SchaeferTensor_Q) ^ 2
        = (BSD_diagUnit_Q a : BSD_SchaeferTensor_Q) := by
      rw [← Units.val_pow_eq_pow_val, hβ2]
    rw [hd, BSD_diagUnit_val_Q] at h1
    have h2 : (d ⊗ₜ[ℚ] (1 : BSD_KbarQ)) ^ 2
        = (d ^ 2) ⊗ₜ[ℚ] (1 : BSD_KbarQ) := by
      rw [pow_two, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        ← pow_two]
    rw [h2] at h1
    exact h1
  obtain ⟨r₀⟩ : Nonempty BSD_SchaeferRootSet_Q := by
    rw [← Fintype.card_pos_iff, BSD_rootSet_card_Q]
    norm_num
  have hda : d ^ 2 = (a : BSD_SchaeferL_Q) := by
    have h := congrArg BSD_splitHom_Q hsq
    have h' : BSD_splitHom_Q ((d ^ 2) ⊗ₜ[ℚ] (1 : BSD_KbarQ))
          r₀
        = BSD_splitHom_Q
          ((a : BSD_SchaeferL_Q) ⊗ₜ[ℚ] 1) r₀ :=
      congrFun h r₀
    rw [BSD_splitHom_tmul_Q, BSD_splitHom_tmul_Q,
      mul_one, mul_one] at h'
    exact (BSD_embAt_Q r₀).toRingHom.injective h'
  have hd0 : d ≠ 0 := by
    intro hd0
    have h0 : (a : BSD_SchaeferL_Q) = 0 := by
      rw [← hda, hd0]
      simp
    exact Units.ne_zero a h0
  have hunit : (Units.mk0 d hd0) ^ 2 = a := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_mk0]
    exact hda
  have hmem : a ∈ BSD_SchaeferSqSub_Q :=
    Subgroup.subset_closure
      ⟨Units.mk0 d hd0, by rw [← hunit, pow_two]⟩
  show BSD_SchaeferClassOf_Q a = 1
  exact (QuotientGroup.eq_one_iff a).mpr hmem



/-- The μ₂ action restricted to the fixing subgroup
    BSD_FixSubgroup_Q (AT-3/Fire 1's subgroup). -/
noncomputable def BSD_mu2ActFix_Q (σ : ↥BSD_FixSubgroup_Q) :
    BSD_mu2Tensor_Q →* BSD_mu2Tensor_Q :=
  BSD_mu2Act_Q σ.1

theorem BSD_mu2ActFix_apply_Q (σ : ↥BSD_FixSubgroup_Q)
    (u : BSD_mu2Tensor_Q) :
    (BSD_mu2ActFix_Q σ u).1 = BSD_tensorActUnits_Q σ.1 u.1 :=
  BSD_mu2Act_apply_Q σ.1 u

theorem BSD_mu2ActFix_comp_Q (σ τ : ↥BSD_FixSubgroup_Q)
    (u : BSD_mu2Tensor_Q) :
    BSD_mu2ActFix_Q (σ * τ) u = BSD_mu2ActFix_Q σ (BSD_mu2ActFix_Q τ u) :=
  BSD_mu2Act_comp_Q σ.1 τ.1 u

/-- 1-cocycles of the fixing subgroup with values in
    μ₂(L ⊗ KbarQ), same hand-rolled style. -/
noncomputable def BSD_cocycleSubgroupMu2Fix_Q :
    Subgroup (↥BSD_FixSubgroup_Q → BSD_mu2Tensor_Q) where
  carrier := { f | ∀ σ τ, f (σ * τ)
    = f σ * BSD_mu2ActFix_Q σ (f τ) }
  one_mem' := by
    intro σ τ
    simp only [Pi.one_apply, map_one, mul_one]
  mul_mem' := by
    intro f g hf hg σ τ
    simp only [Set.mem_setOf_eq] at hf hg ⊢
    simp only [Pi.mul_apply, hf, hg, map_mul]
    rw [mul_mul_mul_comm]
  inv_mem' := by
    intro f hf σ τ
    simp only [Set.mem_setOf_eq] at hf
    simp only [Pi.inv_apply, hf, map_inv, mul_inv_rev,
      mul_comm]

/-- Coboundaries over the fixing subgroup. -/
noncomputable def BSD_coboundaryMu2Fix_Q :
    BSD_mu2Tensor_Q →* BSD_cocycleSubgroupMu2Fix_Q where
  toFun := fun u => ⟨fun σ => BSD_mu2ActFix_Q σ u * u⁻¹, by
    intro σ τ
    have key : (BSD_mu2ActFix_Q σ u * u⁻¹)
        * (BSD_mu2ActFix_Q σ (BSD_mu2ActFix_Q τ u)
          * (BSD_mu2ActFix_Q σ u)⁻¹)
        = BSD_mu2ActFix_Q σ (BSD_mu2ActFix_Q τ u) * u⁻¹ := by
      calc (BSD_mu2ActFix_Q σ u * u⁻¹)
            * (BSD_mu2ActFix_Q σ (BSD_mu2ActFix_Q τ u)
              * (BSD_mu2ActFix_Q σ u)⁻¹)
          = (BSD_mu2ActFix_Q σ u * BSD_mu2ActFix_Q σ (BSD_mu2ActFix_Q τ u))
            * (u⁻¹ * (BSD_mu2ActFix_Q σ u)⁻¹) :=
            mul_mul_mul_comm _ _ _ _
        _ = BSD_mu2ActFix_Q σ (BSD_mu2ActFix_Q τ u)
            * (BSD_mu2ActFix_Q σ u
              * (u⁻¹ * (BSD_mu2ActFix_Q σ u)⁻¹)) := by
            rw [mul_comm (BSD_mu2ActFix_Q σ u)
              (BSD_mu2ActFix_Q σ (BSD_mu2ActFix_Q τ u)), mul_assoc]
        _ = BSD_mu2ActFix_Q σ (BSD_mu2ActFix_Q τ u) * u⁻¹ := by
            rw [mul_comm u⁻¹ (BSD_mu2ActFix_Q σ u)⁻¹,
              ← mul_assoc (BSD_mu2ActFix_Q σ u)
                (BSD_mu2ActFix_Q σ u)⁻¹ u⁻¹,
              mul_inv_cancel, one_mul]
    show BSD_mu2ActFix_Q (σ * τ) u * u⁻¹
      = (BSD_mu2ActFix_Q σ u * u⁻¹)
        * BSD_mu2ActFix_Q σ (BSD_mu2ActFix_Q τ u * u⁻¹)
    rw [BSD_mu2ActFix_comp_Q, map_mul, map_inv]
    exact key.symm⟩
  map_one' := by
    ext σ
    show ((BSD_mu2ActFix_Q σ 1 * (1 : BSD_mu2Tensor_Q)⁻¹).1
        : BSD_SchaeferTensor_Q)
      = ((1 : BSD_mu2Tensor_Q).1 : BSD_SchaeferTensor_Q)
    simp [BSD_mu2ActFix_Q]
  map_mul' := by
    intro u v
    have keyμ : ∀ σ : ↥BSD_FixSubgroup_Q,
        BSD_mu2ActFix_Q σ (u * v) * (u * v)⁻¹
          = (BSD_mu2ActFix_Q σ u * u⁻¹)
            * (BSD_mu2ActFix_Q σ v * v⁻¹) := by
      intro σ
      rw [map_mul, mul_inv_rev, mul_comm v⁻¹ u⁻¹,
        mul_mul_mul_comm]
    ext σ
    show ((BSD_mu2ActFix_Q σ (u * v) * (u * v)⁻¹).1
        : BSD_SchaeferTensor_Q)
      = (((BSD_mu2ActFix_Q σ u * u⁻¹)
          * (BSD_mu2ActFix_Q σ v * v⁻¹)).1
        : BSD_SchaeferTensor_Q)
    exact congrArg (fun w : BSD_mu2Tensor_Q =>
      (w.1 : BSD_SchaeferTensor_Q)) (keyμ σ)

/-- H¹ of the fixing subgroup with μ₂ coefficients. -/
noncomputable def BSD_H1Mu2Fix_Q : Type :=
  BSD_cocycleSubgroupMu2Fix_Q ⧸ MonoidHom.range BSD_coboundaryMu2Fix_Q

noncomputable instance : CommGroup BSD_H1Mu2Fix_Q :=
  inferInstanceAs (CommGroup
    (BSD_cocycleSubgroupMu2Fix_Q ⧸ MonoidHom.range BSD_coboundaryMu2Fix_Q))

/-- The class map Z¹(Fix) →* H¹(Fix). -/
noncomputable def BSD_H1Mu2Fix_mk'_Q : BSD_cocycleSubgroupMu2Fix_Q →* BSD_H1Mu2Fix_Q :=
  QuotientGroup.mk' _

/-- Restriction of cocycles from BSD_galoisGroup_Q to the fixing
    subgroup. -/
noncomputable def BSD_restrictCocycleMu2_Q : BSD_cocycleSubgroupMu2_Q →* BSD_cocycleSubgroupMu2Fix_Q
    where
  toFun := fun f => ⟨fun σ => f.1 σ.1, by
    intro σ τ
    apply Subtype.ext
    show (f.1 (σ.1 * τ.1)).1
      = (f.1 σ.1).1 * BSD_tensorActUnits_Q σ.1 (f.1 τ.1).1
    exact congrArg Subtype.val (f.2 σ.1 τ.1)⟩
  map_one' := by
    ext σ
    rfl
  map_mul' := by
    intro f g
    ext σ
    rfl

/-- Coboundaries restrict to coboundaries. -/
theorem BSD_restrict_range_le_Mu2_Q : MonoidHom.range BSD_coboundaryMu2_Q
    ≤ (MonoidHom.range BSD_coboundaryMu2Fix_Q).comap
      BSD_restrictCocycleMu2_Q := by
  intro x hx
  obtain ⟨u, rfl⟩ := hx
  rw [Subgroup.mem_comap]
  exact ⟨u, by
    ext σ
    rfl⟩

/-- **Restriction on H¹**: H¹(BSD_galoisGroup_Q, μ₂(TA)) → H¹(Fix, μ₂(TA)),
    induced by cocycle restriction via QuotientGroup.map
    (the model's BSD_restrictionE2_Q pattern). -/
noncomputable def BSD_restrictionMu2_Q : BSD_H1Mu2_Q →* BSD_H1Mu2Fix_Q :=
  QuotientGroup.map (MonoidHom.range BSD_coboundaryMu2_Q)
    (MonoidHom.range BSD_coboundaryMu2Fix_Q) BSD_restrictCocycleMu2_Q
    BSD_restrict_range_le_Mu2_Q

theorem BSD_restrictionMu2_mk'_Q (ξ : BSD_cocycleSubgroupMu2_Q) :
    BSD_restrictionMu2_Q (BSD_H1Mu2_mk'_Q ξ)
      = BSD_H1Mu2Fix_mk'_Q (BSD_restrictCocycleMu2_Q ξ) :=
  QuotientGroup.map_mk' _ _ _ _ _



/-- The Kummer cocycle over the fixing subgroup, from
    an explicit square root. -/
noncomputable def BSD_tensorKummerCocycleOfFix_Q (a : BSD_SchaeferL_Qˣ)
    (β : BSD_SchaeferTensor_Qˣ)
    (hβ : β ^ 2 = BSD_diagUnit_Q a) : BSD_cocycleSubgroupMu2Fix_Q :=
  ⟨fun σ => ⟨BSD_tensorActUnits_Q σ.1 β * β⁻¹, by
    have h1 : (BSD_tensorActUnits_Q σ.1 β) ^ 2 = BSD_diagUnit_Q a := by
      rw [← map_pow, hβ, BSD_tensorActUnits_diagUnit_Q]
    have h2 : (β⁻¹) ^ 2 = (BSD_diagUnit_Q a)⁻¹ := by
      rw [inv_pow, hβ]
    show (BSD_tensorActUnits_Q σ.1 β * β⁻¹) ^ 2 = 1
    rw [mul_pow, h1, h2, mul_inv_cancel]⟩, by
    intro σ τ
    apply Subtype.ext
    show BSD_tensorActUnits_Q (σ.1 * τ.1) β * β⁻¹
      = (BSD_tensorActUnits_Q σ.1 β * β⁻¹)
        * BSD_tensorActUnits_Q σ.1 (BSD_tensorActUnits_Q τ.1 β * β⁻¹)
    exact BSD_unitsCocycle_id_Q β σ.1 τ.1⟩

/-- The Kummer cocycle over Fix, from the chosen root. -/
noncomputable def BSD_tensorKummerCocycleFix_Q (a : BSD_SchaeferL_Qˣ) :
    BSD_cocycleSubgroupMu2Fix_Q :=
  BSD_tensorKummerCocycleOfFix_Q a (BSD_kummerRoot_Q a) (BSD_kummerRoot_sq_Q a)

/-- The Kummer class over Fix. -/
noncomputable def BSD_kummerClassMu2Fix_Q (a : BSD_SchaeferL_Qˣ) :
    BSD_H1Mu2Fix_Q :=
  BSD_H1Mu2Fix_mk'_Q (BSD_tensorKummerCocycleFix_Q a)

/-- Root independence over Fix. -/
theorem BSD_kummerClassMu2Fix_indep_Q (a : BSD_SchaeferL_Qˣ)
    (β β' : BSD_SchaeferTensor_Qˣ)
    (hβ : β ^ 2 = BSD_diagUnit_Q a) (hβ' : β' ^ 2 = BSD_diagUnit_Q a) :
    BSD_H1Mu2Fix_mk'_Q (BSD_tensorKummerCocycleOfFix_Q a β hβ)
      = BSD_H1Mu2Fix_mk'_Q (BSD_tensorKummerCocycleOfFix_Q a β' hβ') := by
  classical
  set w : BSD_SchaeferTensor_Qˣ := β⁻¹ * β' with hw
  have hw2 : w ^ 2 = 1 := by
    rw [hw, mul_pow, inv_pow, hβ, hβ', inv_mul_cancel]
  have hβ'w : β * w = β' := by
    rw [hw, mul_inv_cancel_left]
  have hcoc : BSD_tensorKummerCocycleOfFix_Q a β' hβ'
      = BSD_tensorKummerCocycleOfFix_Q a β hβ
        * BSD_coboundaryMu2Fix_Q ⟨w, hw2⟩ := by
    ext σ
    show ((BSD_tensorActUnits_Q σ.1 β' * β'⁻¹
        : BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
      = (((BSD_tensorActUnits_Q σ.1 β * β⁻¹)
          * (BSD_tensorActUnits_Q σ.1 w * w⁻¹)
        : BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
    rw [← hβ'w, map_mul, mul_inv_rev,
      mul_comm (w⁻¹) (β⁻¹), mul_mul_mul_comm]
  rw [hcoc, map_mul]
  have h1 : BSD_H1Mu2Fix_mk'_Q (BSD_coboundaryMu2Fix_Q ⟨w, hw2⟩) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨⟨w, hw2⟩, rfl⟩
  rw [h1, mul_one]

/-- The Kummer connecting hom over Fix, before
    quotienting: Lˣ →* H¹(Fix, μ₂(TA)). -/
noncomputable def BSD_kummerPreFix_Q :
    BSD_SchaeferL_Qˣ →* BSD_H1Mu2Fix_Q where
  toFun := BSD_kummerClassMu2Fix_Q
  map_one' := by
    have h1 : (1 : BSD_SchaeferTensor_Qˣ) ^ 2
        = BSD_diagUnit_Q 1 := by
      rw [one_pow, BSD_diagUnit_one_Q]
    have hcoc : BSD_tensorKummerCocycleOfFix_Q 1
        (1 : BSD_SchaeferTensor_Qˣ) h1 = 1 := by
      ext σ
      show ((BSD_tensorActUnits_Q σ.1 1
          * (1 : BSD_SchaeferTensor_Qˣ)⁻¹
          : BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
        = ((1 : BSD_SchaeferTensor_Qˣ)
          : BSD_SchaeferTensor_Q)
      rw [BSD_tensorActUnits_one_Q, inv_one, mul_one]
    show BSD_H1Mu2Fix_mk'_Q
      (BSD_tensorKummerCocycleOfFix_Q 1 (BSD_kummerRoot_Q 1) (BSD_kummerRoot_sq_Q 1)) = 1
    rw [BSD_kummerClassMu2Fix_indep_Q 1 (BSD_kummerRoot_Q 1) 1 (BSD_kummerRoot_sq_Q 1) h1, hcoc,
      map_one]
  map_mul' := by
    intro a b
    have hsq : (BSD_kummerRoot_Q a * BSD_kummerRoot_Q b) ^ 2 = BSD_diagUnit_Q (a * b) := by
      rw [mul_pow, BSD_kummerRoot_sq_Q, BSD_kummerRoot_sq_Q, ← BSD_diagUnit_mul_Q]
    have hcoc : BSD_tensorKummerCocycleOfFix_Q (a * b)
        (BSD_kummerRoot_Q a * BSD_kummerRoot_Q b) hsq
        = BSD_tensorKummerCocycleOfFix_Q a (BSD_kummerRoot_Q a) (BSD_kummerRoot_sq_Q a)
          * BSD_tensorKummerCocycleOfFix_Q b (BSD_kummerRoot_Q b) (BSD_kummerRoot_sq_Q b) := by
      ext σ
      show ((BSD_tensorActUnits_Q σ.1 (BSD_kummerRoot_Q a * BSD_kummerRoot_Q b)
          * (BSD_kummerRoot_Q a * BSD_kummerRoot_Q b)⁻¹
          : BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
        = (((BSD_tensorActUnits_Q σ.1 (BSD_kummerRoot_Q a) * (BSD_kummerRoot_Q a)⁻¹)
          * (BSD_tensorActUnits_Q σ.1 (BSD_kummerRoot_Q b) * (BSD_kummerRoot_Q b)⁻¹)
          : BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
      rw [map_mul, mul_inv_rev,
        mul_comm (BSD_kummerRoot_Q b)⁻¹ (BSD_kummerRoot_Q a)⁻¹, mul_mul_mul_comm]
    show BSD_H1Mu2Fix_mk'_Q (BSD_tensorKummerCocycleOfFix_Q (a * b)
        (BSD_kummerRoot_Q (a * b)) (BSD_kummerRoot_sq_Q (a * b)))
      = BSD_H1Mu2Fix_mk'_Q (BSD_tensorKummerCocycleOfFix_Q a (BSD_kummerRoot_Q a)
          (BSD_kummerRoot_sq_Q a))
        * BSD_H1Mu2Fix_mk'_Q (BSD_tensorKummerCocycleOfFix_Q b (BSD_kummerRoot_Q b)
          (BSD_kummerRoot_sq_Q b))
    rw [BSD_kummerClassMu2Fix_indep_Q (a * b) (BSD_kummerRoot_Q (a * b))
      (BSD_kummerRoot_Q a * BSD_kummerRoot_Q b) (BSD_kummerRoot_sq_Q (a * b)) hsq, hcoc, map_mul]

/-- The square subgroup lies in the kernel of the
    Fix Kummer hom. -/
theorem BSD_sqSub_le_kerFix_Q : BSD_SchaeferSqSub_Q
    ≤ BSD_kummerPreFix_Q.ker := by
  rw [BSD_SchaeferSqSub_Q, Subgroup.closure_le]
  intro x hx
  obtain ⟨d, rfl⟩ := hx
  show d * d ∈ BSD_kummerPreFix_Q.ker
  rw [MonoidHom.mem_ker]
  have hsq : (BSD_diagUnit_Q d) ^ 2 = BSD_diagUnit_Q (d * d) := by
    rw [BSD_diagUnit_mul_Q, pow_two]
  have hcoc : BSD_tensorKummerCocycleOfFix_Q (d * d) (BSD_diagUnit_Q d) hsq
      = 1 := by
    ext σ
    show ((BSD_tensorActUnits_Q σ.1 (BSD_diagUnit_Q d) * (BSD_diagUnit_Q d)⁻¹
        : BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
      = ((1 : BSD_SchaeferTensor_Qˣ)
        : BSD_SchaeferTensor_Q)
    rw [BSD_tensorActUnits_diagUnit_Q, mul_inv_cancel]
  show BSD_H1Mu2Fix_mk'_Q (BSD_tensorKummerCocycleOfFix_Q (d * d)
    (BSD_kummerRoot_Q (d * d)) (BSD_kummerRoot_sq_Q (d * d))) = 1
  rw [BSD_kummerClassMu2Fix_indep_Q (d * d) (BSD_kummerRoot_Q (d * d))
    (BSD_diagUnit_Q d) (BSD_kummerRoot_sq_Q (d * d)) hsq, hcoc, map_one]

/-- **The Kummer connecting hom over Fix** δ_Fix :
    Lˣ/Lˣ² →* H¹(Fix, μ₂(L ⊗ KbarQ)). -/
noncomputable def BSD_kummerDeltaFix_Q :
    BSD_SchaeferSqClasses_Q →* BSD_H1Mu2Fix_Q :=
  QuotientGroup.lift BSD_SchaeferSqSub_Q BSD_kummerPreFix_Q
    BSD_sqSub_le_kerFix_Q

theorem BSD_kummerDeltaFix_apply_Q (a : BSD_SchaeferL_Qˣ) :
    BSD_kummerDeltaFix_Q (BSD_SchaeferClassOf_Q a)
      = BSD_kummerPreFix_Q a :=
  QuotientGroup.lift_mk BSD_SchaeferSqSub_Q
    BSD_sqSub_le_kerFix_Q a

/-- **BSD_galoisGroup_Q/Fix compatibility**: restriction of the global
    Kummer class is the Fix Kummer class. This is the
    exact form the AT-6 assembly consumes. -/
theorem BSD_restriction_kummerDelta_Q (a : BSD_SchaeferL_Qˣ) :
    BSD_restrictionMu2_Q (BSD_kummerDelta_Q (BSD_SchaeferClassOf_Q a))
      = BSD_kummerDeltaFix_Q (BSD_SchaeferClassOf_Q a) := by
  have hres : BSD_restrictCocycleMu2_Q (BSD_tensorKummerCocycle_Q a)
      = BSD_tensorKummerCocycleFix_Q a := by
    ext σ
    rfl
  rw [BSD_kummerDelta_apply_Q]
  show BSD_restrictionMu2_Q (BSD_H1Mu2_mk'_Q (BSD_tensorKummerCocycle_Q a))
    = BSD_kummerDeltaFix_Q (BSD_SchaeferClassOf_Q a)
  rw [BSD_restrictionMu2_mk'_Q, BSD_kummerDeltaFix_apply_Q, hres]
  rfl

end Towers.BSD
