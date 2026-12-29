import Towers.BSD.BSD_SchaeferPhiCont
import Towers.BSD.BSD_SchaeferHfunRatio

namespace Towers.BSD

open Polynomial TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-! # C1-3c2: the compatibility `Φ_cont ∘ kummerClassGlobal = δ_alg`

Final brick of the twice-severed C1-3b compatibility
(severance (b) at both cuts, 2026-12-21). Stage 1 is
`BSD_SchaeferHfun` (C1-3b1); the ratio lemma is
`BSD_SchaeferHfunRatio` (C1-3c1). Contents: the β unit
(a square root in TAˣ of the diagonal descent unit,
built from the h-values at the chosen halving), the
sign identity `δ_Fix (classOf (δ_alg-unit P)) =
(T1)(global Kummer cocycle of P)` assembled from the
ratio lemma, continuity of the global Kummer cocycle
via the normal closure of the halving's coordinates,
the packaged continuous class, and the headline
`BSD_PhiCont_kummerClassGlobal_Q`. With this brick the
compatibility OWED since C1-3 is discharged.

Honesty lines. Model-internal, continuous part, global
classes. B-I1 OPEN, standard-form identification owed.
(KLG)/(GEN₂) OPEN both directions; bypassed. ker δ_Fix
contains [−11]; uniqueness inside ker(N) only, R2(i)
form exact. δ_Fix injectivity FALSE, never stated.
Φ_cont surjective onto ker(N): NOT claimed. Missing
arrows: 1, Φ-kernel inclusion at B-L4. No finiteness /
Sel² = 0 / Ш[2] = 0 claim. -/

/-- The β unit: a square root in TAˣ of the diagonal
    unit of `δ_alg`'s descent unit, with both values
    read off explicitly. -/
theorem BSD_exists_beta_Q (P : BSD_kummerDomain_Q ⊤) (hP : P ≠ 0) :
    ∃ β : BSD_SchaeferTensor_Qˣ,
      β ^ 2 = BSD_diagUnit_Q (BSD_deltaAlgUnit_Q P)
      ∧ (β : BSD_SchaeferTensor_Q) = BSD_tensorSplit_Q.symm
          (fun r => BSD_hfun_Q (BSD_kummerHalving_Q ⊤ P) r)
      ∧ ((β⁻¹ : BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
          = BSD_tensorSplit_Q.symm
          (fun r => BSD_hfun_Q (BSD_kummerHalving_Q ⊤ P) r)
          * ((BSD_deltaAlgUnit_Q P : BSD_SchaeferL_Q)⁻¹ ⊗ₜ[ℚ] 1) := by
  classical
  have hP1 : (P : BSD_E143Points BSD_KbarQ) ≠ 0 := fun h =>
    hP (Subtype.ext h)
  have hQ0 : BSD_kummerHalving_Q ⊤ P ≠ 0 := by
    intro hQ
    have h := BSD_two_smul_kummerHalving_Q ⊤ P
    rw [hQ] at h
    simp only [two_nsmul, add_zero] at h
    exact hP1 h.symm
  have hunit : BSD_deltaAlgUnit_Q P = Units.mk0
      (BSD_SchaeferDescentElt_Q (4 * BSD_pointXrat_Q P))
      (BSD_descentElt_ne_zero_Q _) := by
    rw [BSD_deltaAlgUnit_Q, if_neg hP]
  have hval : (BSD_deltaAlgUnit_Q P : BSD_SchaeferL_Q)
      = BSD_SchaeferDescentElt_Q (4 * BSD_pointXrat_Q P) := by
    rw [hunit]; rfl
  have hsq : BSD_tensorSplit_Q.symm
        (fun r => BSD_hfun_Q (BSD_kummerHalving_Q ⊤ P) r)
      * BSD_tensorSplit_Q.symm
        (fun r => BSD_hfun_Q (BSD_kummerHalving_Q ⊤ P) r)
      = (BSD_deltaAlgUnit_Q P : BSD_SchaeferL_Q) ⊗ₜ[ℚ] 1 := by
    apply BSD_tensorSplit_Q.injective
    rw [map_mul]
    funext r
    rw [Pi.mul_apply, AlgEquiv.apply_symm_apply,
      BSD_tensorSplit_apply_Q, BSD_splitHom_tmul_Q, mul_one,
      ← pow_two, hval]
    exact BSD_hfun_sq_Q P hP _ hQ0
      (BSD_two_smul_kummerHalving_Q ⊤ P) r
  have hone : (1 : BSD_SchaeferTensor_Q)
      = (1 : BSD_SchaeferL_Q) ⊗ₜ[ℚ] (1 : BSD_KbarQ) := by
    rw [← map_one (Algebra.TensorProduct.includeLeft :
      BSD_SchaeferL_Q →ₐ[ℚ] BSD_SchaeferTensor_Q),
      Algebra.TensorProduct.includeLeft_apply]
  have h1 : BSD_tensorSplit_Q.symm
        (fun r => BSD_hfun_Q (BSD_kummerHalving_Q ⊤ P) r)
      * (BSD_tensorSplit_Q.symm
          (fun r => BSD_hfun_Q (BSD_kummerHalving_Q ⊤ P) r)
        * ((BSD_deltaAlgUnit_Q P : BSD_SchaeferL_Q)⁻¹ ⊗ₜ[ℚ] 1))
      = 1 := by
    rw [← mul_assoc, hsq, Algebra.TensorProduct.tmul_mul_tmul,
      mul_inv_cancel₀ (Units.ne_zero _), mul_one, hone]
  refine ⟨⟨_, _, h1, by rw [mul_comm]; exact h1⟩, ?_, rfl, rfl⟩
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, pow_two, BSD_diagUnit_val_Q]
  exact hsq

/-- The component computation: at `σ ∈ Fix`, the
    β-cocycle's value is the sign unit of the global
    Kummer cocycle's value. -/
theorem BSD_beta_component_Q (P : BSD_kummerDomain_Q ⊤) (hP : P ≠ 0)
    (βu : BSD_SchaeferTensor_Qˣ)
    (hβval : (βu : BSD_SchaeferTensor_Q) = BSD_tensorSplit_Q.symm
      (fun r => BSD_hfun_Q (BSD_kummerHalving_Q ⊤ P) r))
    (hβinv : ((βu⁻¹ : BSD_SchaeferTensor_Qˣ)
        : BSD_SchaeferTensor_Q) = BSD_tensorSplit_Q.symm
        (fun r => BSD_hfun_Q (BSD_kummerHalving_Q ⊤ P) r)
      * ((BSD_deltaAlgUnit_Q P : BSD_SchaeferL_Q)⁻¹ ⊗ₜ[ℚ] 1))
    (σ : BSD_FixSubgroup_Q) :
    BSD_tensorActUnits_Q σ.1 βu * βu⁻¹
      = BSD_signUnit_Q ((BSD_kummerCocycleGlobal_Q P).1 σ.1) := by
  classical
  have hP1 : (P : BSD_E143Points BSD_KbarQ) ≠ 0 := fun h =>
    hP (Subtype.ext h)
  have hQ0 : BSD_kummerHalving_Q ⊤ P ≠ 0 := by
    intro hQ
    have h := BSD_two_smul_kummerHalving_Q ⊤ P
    rw [hQ] at h
    simp only [two_nsmul, add_zero] at h
    exact hP1 h.symm
  have h2S : 2 • BSD_galoisAction_Q σ.1 (BSD_kummerHalving_Q ⊤ P)
      = (P : BSD_E143Points BSD_KbarQ) := by
    have hfix : BSD_galoisAction_Q σ.1
        (P : BSD_E143Points BSD_KbarQ) = P :=
      (BSD_mem_kummerDomain_Q.mp P.2).1
        ⟨σ.1, Subgroup.mem_top σ.1⟩
    rw [← hfix, ← BSD_two_smul_kummerHalving_Q ⊤ P]
    exact (map_nsmul _ _ _).symm
  have hS0 : BSD_galoisAction_Q σ.1 (BSD_kummerHalving_Q ⊤ P)
      ≠ 0 := by
    intro hS
    rw [hS] at h2S
    simp only [two_nsmul, add_zero] at h2S
    exact hP1 h2S.symm
  have hunit : BSD_deltaAlgUnit_Q P = Units.mk0
      (BSD_SchaeferDescentElt_Q (4 * BSD_pointXrat_Q P))
      (BSD_descentElt_ne_zero_Q _) := by
    rw [BSD_deltaAlgUnit_Q, if_neg hP]
  have hval : (BSD_deltaAlgUnit_Q P : BSD_SchaeferL_Q)
      = BSD_SchaeferDescentElt_Q (4 * BSD_pointXrat_Q P) := by
    rw [hunit]; rfl
  have hsplitβ : BSD_splitHom_Q (BSD_tensorSplit_Q.symm
        (fun r => BSD_hfun_Q (BSD_kummerHalving_Q ⊤ P) r))
      = (fun r => BSD_hfun_Q (BSD_kummerHalving_Q ⊤ P) r) := by
    rw [← BSD_tensorSplit_apply_Q]
    exact AlgEquiv.apply_symm_apply _ _
  apply Units.ext
  show BSD_tensorAct_Q σ.1 (βu : BSD_SchaeferTensor_Q)
      * ((βu⁻¹ : BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
    = BSD_signElem_Q ((BSD_kummerCocycleGlobal_Q P).1 σ.1)
  rw [hβval, hβinv]
  apply BSD_tensorSplit_Q.injective
  funext r
  have hemb : BSD_embAt_Q r (BSD_deltaAlgUnit_Q P : BSD_SchaeferL_Q)
      = BSD_hfun_Q (BSD_kummerHalving_Q ⊤ P) r ^ 2 := by
    rw [hval]
    exact (BSD_hfun_sq_Q P hP _ hQ0
      (BSD_two_smul_kummerHalving_Q ⊤ P) r).symm
  have hbfun0 : BSD_hfun_Q (BSD_kummerHalving_Q ⊤ P) r ≠ 0 := by
    intro h0
    have hemb0 : BSD_embAt_Q r
        (BSD_deltaAlgUnit_Q P : BSD_SchaeferL_Q) = 0 := by
      rw [hemb, h0, pow_two, mul_zero]
    rw [hval] at hemb0
    have h2 : (BSD_schaeferEmbEquivRoots_Q.symm r)
        (BSD_SchaeferDescentElt_Q (4 * BSD_pointXrat_Q P)) = 0 :=
      hemb0
    have h3 : BSD_SchaeferDescentElt_Q (4 * BSD_pointXrat_Q P)
        = 0 :=
      (BSD_schaeferEmbEquivRoots_Q.symm r).injective
        (by rw [map_zero]; exact h2)
    exact BSD_descentElt_ne_zero_Q _ h3
  have hfin : BSD_hfun_Q (BSD_galoisAction_Q σ.1
        (BSD_kummerHalving_Q ⊤ P)) r
      = BSD_signVec_Q ((BSD_kummerCocycleGlobal_Q P).1 σ.1) r
        * BSD_hfun_Q (BSD_kummerHalving_Q ⊤ P) r := by
    have hr := BSD_hfun_ratio_Q P hP _ _ hQ0 hS0
      (BSD_two_smul_kummerHalving_Q ⊤ P) h2S _
      (BSD_kummerCocycleGlobal_Q_apply P σ.1) r
    rwa [div_eq_iff hbfun0] at hr
  have hσhfun : σ.1 (BSD_hfun_Q (BSD_kummerHalving_Q ⊤ P)
        (BSD_rootAct_Q σ.1.symm r))
      = BSD_hfun_Q (BSD_galoisAction_Q σ.1
          (BSD_kummerHalving_Q ⊤ P)) r := by
    simp only [BSD_hfun_Q, BSD_rootAct_val_Q,
      AlgEquiv.apply_symm_apply, map_div₀, map_mul, map_add,
      map_sub, map_pow, map_one, map_neg, map_ofNat,
      ← BSD_pointX_galois_Q, ← BSD_pointY_galois_Q]
  have halg : BSD_hfun_Q (BSD_kummerHalving_Q ⊤ P) r
      * (BSD_hfun_Q (BSD_kummerHalving_Q ⊤ P) r ^ 2)⁻¹
      = (BSD_hfun_Q (BSD_kummerHalving_Q ⊤ P) r)⁻¹ := by
    rw [pow_two, mul_inv_rev, ← mul_assoc,
      mul_inv_cancel₀ hbfun0, one_mul]
  rw [BSD_tensorSplit_signElem_Q, map_mul, Pi.mul_apply,
    map_mul, Pi.mul_apply, BSD_tensorSplit_apply_Q,
    BSD_split_intertwine_Q, BSD_piAct_Q, hsplitβ,
    AlgEquiv.apply_symm_apply, BSD_tensorSplit_apply_Q,
    BSD_splitHom_tmul_Q, map_inv₀, mul_one, hσhfun, hemb,
    halg, hfin, mul_assoc, mul_inv_cancel₀ hbfun0, mul_one]

/-- **The sign identity**: δ_Fix of the descent class of
    P is the (T1)-value of the global Kummer cocycle. -/
theorem BSD_kummerDeltaFix_kummerClassGlobal_Q
    (P : BSD_kummerDomain_Q ⊤) (hP : P ≠ 0) :
    BSD_kummerDeltaFix_Q (BSD_SchaeferClassOf_Q
        (BSD_deltaAlgUnit_Q P))
      = BSD_T1_Q (BSD_kummerCocycleGlobal_Q P) := by
  classical
  obtain ⟨βu, hβ, hβval, hβinv⟩ := BSD_exists_beta_Q P hP
  have hcoc : BSD_tensorKummerCocycleOfFix_Q
        (BSD_deltaAlgUnit_Q P) βu hβ
      = BSD_inclCocycleFix_Q (BSD_extractedHom_Q
          (BSD_kummerCocycleGlobal_Q P)) := by
    apply Subtype.ext
    funext σ
    apply Subtype.ext
    rw [BSD_inclCocycleFix_extracted_apply_Q]
    show BSD_tensorActUnits_Q σ.1 βu * βu⁻¹
      = BSD_signUnit_Q _
    exact BSD_beta_component_Q P hP βu hβval hβinv σ
  rw [BSD_kummerDeltaFix_apply_Q]
  show BSD_H1Mu2Fix_mk'_Q (BSD_tensorKummerCocycleFix_Q
      (BSD_deltaAlgUnit_Q P)) = _
  rw [BSD_tensorKummerCocycleFix_Q,
    ← BSD_kummerClassMu2Fix_indep_Q _ βu _
      hβ (BSD_kummerRoot_sq_Q _)]
  exact congrArg BSD_H1Mu2Fix_mk'_Q hcoc

/-- **Continuity of the global Kummer cocycle**: it is
    inflated from the Galois group of the normal closure
    of the halving's coordinates. -/
theorem BSD_kummerCocycleGlobal_cont_Q (P : BSD_kummerDomain_Q ⊤) :
    BSD_ContCocycle_Q (BSD_kummerCocycleGlobal_Q P) := by
  classical
  have key : ∀ (Q : BSD_E143Points BSD_KbarQ)
      (σ : BSD_galoisGroup_Q),
      σ (BSD_pointX_Q Q) = BSD_pointX_Q Q →
      σ (BSD_pointY_Q Q) = BSD_pointY_Q Q →
      BSD_galoisAction_Q σ Q = Q := by
    intro Q σ hx hy
    cases Q with
    | zero => exact map_zero _
    | some x y h =>
      rw [BSD_pointX_some_Q h] at hx
      rw [BSD_pointY_some_Q h] at hy
      show WeierstrassCurve.Affine.Point.map σ.toAlgHom
          (WeierstrassCurve.Affine.Point.some x y h) = _
      rw [WeierstrassCurve.Affine.Point.map_some,
        WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨hx, hy⟩
  refine ⟨IntermediateField.normalClosure ℚ
      ↥(IntermediateField.adjoin ℚ
        {BSD_pointX_Q (BSD_kummerHalving_Q ⊤ P),
          BSD_pointY_Q (BSD_kummerHalving_Q ⊤ P)}) BSD_KbarQ,
    inferInstance, inferInstance, ?_⟩
  intro σ hσ
  apply Subtype.ext
  show ((BSD_kummerCocycleGlobal_Q P).1 σ).1 = 0
  rw [BSD_kummerCocycleGlobal_Q_apply, sub_eq_zero]
  exact key _ σ
    (hσ _ (IntermediateField.le_normalClosure _
      (IntermediateField.subset_adjoin ℚ _ (by simp))))
    (hσ _ (IntermediateField.le_normalClosure _
      (IntermediateField.subset_adjoin ℚ _ (by simp))))

/-- The global Kummer cocycle, packaged as a continuous
    cocycle. -/
noncomputable def BSD_kummerCocycleGlobalCont_Q
    (P : BSD_kummerDomain_Q ⊤) : BSD_cocycleSubgroupContE2_Q :=
  ⟨BSD_kummerCocycleGlobal_Q P,
    BSD_kummerCocycleGlobal_cont_Q P⟩

/-- The global Kummer class, packaged as a continuous
    class. -/
noncomputable def BSD_kummerClassCont_Q
    (P : BSD_kummerDomain_Q ⊤) : BSD_H1_contQ :=
  ⟨BSD_kummerClassGlobal_Q P, by
    rw [BSD_mem_H1_contQ]
    exact ⟨BSD_kummerCocycleGlobalCont_Q P,
      (BSD_kummerCocycleGlobalCont_Q P).2, rfl⟩⟩

/-- **The compatibility** (headline of the C1 chain):
    `Φ_cont` of the continuous global Kummer class is
    `δ_alg`. -/
theorem BSD_PhiCont_kummerClassGlobal_Q
    (P : BSD_kummerDomain_Q ⊤) :
    BSD_PhiCont_Q (BSD_kummerClassCont_Q P)
      = BSD_deltaAlg_Q P := by
  by_cases hP : P = 0
  · subst hP
    have h0 : BSD_kummerClassCont_Q 0 = 0 :=
      Subtype.ext BSD_kummerClassGlobal_Q_zero
    rw [h0, map_zero, BSD_deltaAlg_zero_Q]
  · apply Additive.toMul.injective
    show BSD_PhiContVal_Q (BSD_kummerClassCont_Q P)
      = BSD_SchaeferClassOf_Q (BSD_deltaAlgUnit_Q P)
    exact BSD_PhiContVal_eq_of_spec_Q
      (f := BSD_kummerCocycleGlobalCont_Q P) _ rfl _
      (BSD_kummerDeltaFix_kummerClassGlobal_Q P hP)
      (BSD_deltaAlg_normSq_Q P)

end Towers.BSD
