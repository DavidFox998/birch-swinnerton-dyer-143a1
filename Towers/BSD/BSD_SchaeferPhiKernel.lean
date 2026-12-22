import Towers.BSD.BSD_SchaeferLocalCondT

namespace Towers.BSD

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-! # B-L4a1: the Φ-kernel reduction to Fix-vanishing

Spec corollary + the Fix-vanishing bridge: if
`Φ_cont c = 0`, every representative cocycle of `c`
vanishes on `BSD_FixSubgroup_Q` pointwise. The
descent to the Kummer range is B-L4a2, NOT here:
the Φ-kernel arrow closes only when B-L4a2 lands.
Model-internal, continuous part, global classes.
B-I1 OPEN. (KLG)/(GEN₂) OPEN both directions;
bypassed. No ker(N) surjectivity. No finiteness. -/

/-- **Spec corollary**: `δ_Fix` of `Φ_cont`'s
    assembly unit is `(T1)` of every representative. -/
theorem BSD_deltaFix_PhiContUnit_Q (c : BSD_H1_contQ)
    (f : BSD_cocycleSubgroupE2_Q) (hf : QuotientAddGroup.mk' (AddMonoidHom.range BSD_coboundaryE2_Q) f = c.1) :
    BSD_kummerDeltaFix_Q (BSD_SchaeferClassOf_Q
        (BSD_PhiContUnit_Q c)) = BSD_T1_Q f :=
  (BSD_PhiContUnit_spec_Q c).1.trans
    (BSD_T1_eq_of_mk_eq_Q _ _ (by
      rw [BSD_PhiContRep_spec_Q]; exact hf.symm))

/-- For `σ ∈ BSD_FixSubgroup_Q` the root action is
    trivial: `σ` fixes every root, the x-coordinates
    of the `E[2]` points it fixes. -/
theorem BSD_rootAct_eq_of_mem_Fix_Q
    (σ : BSD_FixSubgroup_Q) (r : BSD_SchaeferRootSet_Q) :
    BSD_rootAct_Q σ.1 r = r := by
  have ht : Polynomial.aeval r.1 BSD_SchaeferCubic_Q = 0 := (Polynomial.mem_rootSet.mp r.2).2
  set P := BSD_pointOfRoot_Q r.1 ht with hPdef
  have hfix : BSD_galoisActionE2_Q σ.1 P = P := σ.2 P
  have key : σ.1 (BSD_pointX_Q P.1) = BSD_pointX_Q P.1 := by
    have h1 : BSD_pointX_Q (BSD_galoisActionE2_Q σ.1 P).1
        = σ.1 (BSD_pointX_Q P.1) := by
      rw [BSD_galoisActionE2_Q_apply]
      exact BSD_pointX_galois_Q _ _
    rw [hfix] at h1; exact h1.symm
  rw [BSD_pointOfRoot_pointX_Q, map_div₀, map_ofNat] at key
  apply Subtype.ext
  rw [BSD_rootAct_val_Q]
  exact mul_right_cancel₀ (show (4 : BSD_KbarQ) ≠ 0 by norm_num)
    ((div_eq_div_iff (show (4 : BSD_KbarQ) ≠ 0 by norm_num)
      (show (4 : BSD_KbarQ) ≠ 0 by norm_num)).mp key)

/-- **μ₂-unit fixedness**: `BSD_FixSubgroup_Q` acts
    trivially on the μ₂ tensor group — every μ₂ unit
    has ±1 split components; `Fix` fixes roots, ±1. -/
theorem BSD_mu2ActFix_eq_Q (σ : BSD_FixSubgroup_Q)
    (u : BSD_mu2Tensor_Q) : BSD_mu2ActFix_Q σ u = u := by
  have hu2 : u.1 ^ 2 = 1 := u.2
  have hpm : ∀ r : BSD_SchaeferRootSet_Q,
      BSD_splitHom_Q (u.1 : BSD_SchaeferTensor_Q) r = 1 ∨ BSD_splitHom_Q (u.1 : BSD_SchaeferTensor_Q) r = -1 := by
    intro r
    have hsq : (BSD_splitHom_Q (u.1 : BSD_SchaeferTensor_Q) r) ^ 2
        = 1 := by
      rw [pow_two, ← Pi.mul_apply, ← map_mul, ← pow_two,
        ← Units.val_pow_eq_pow_val, hu2]
      simp
    exact sq_eq_one_iff.mp hsq
  apply Subtype.ext
  rw [BSD_mu2ActFix_apply_Q]
  apply Units.ext
  show BSD_tensorAct_Q σ.1 (u.1 : BSD_SchaeferTensor_Q) = (u.1 : BSD_SchaeferTensor_Q)
  apply BSD_split_injective_Q
  rw [BSD_splitAlgHom_apply_Q, BSD_split_intertwine_Q]
  funext r
  show σ.1 (BSD_splitHom_Q (u.1 : BSD_SchaeferTensor_Q) (BSD_rootAct_Q σ.1.symm r)) = BSD_splitHom_Q (u.1 : BSD_SchaeferTensor_Q) r
  have hr : BSD_rootAct_Q σ.1.symm r = r := by
    have h := BSD_rootAct_eq_of_mem_Fix_Q σ⁻¹ r
    rwa [Subgroup.coe_inv] at h
  rw [hr]
  rcases hpm r with h | h <;> rw [h] <;> simp

/-- Every `Fix` μ₂ coboundary is trivial. -/
theorem BSD_coboundaryMu2Fix_eq_one_Q (u : BSD_mu2Tensor_Q) :
    BSD_coboundaryMu2Fix_Q u = 1 := by
  apply Subtype.ext
  funext σ
  show BSD_mu2ActFix_Q σ u * u⁻¹ = 1
  rw [BSD_mu2ActFix_eq_Q, mul_inv_cancel]

/-- **B-L4a1 headline**: if `Φ_cont c = 0`, every
    representative cocycle of `c` vanishes on
    `BSD_FixSubgroup_Q` pointwise. -/
theorem BSD_PhiCont_eq_zero_vanish_Fix_Q
    (c : BSD_H1_contQ) (hc : BSD_comparison_Q c = 0)
    (f : BSD_cocycleSubgroupE2_Q) (hf : QuotientAddGroup.mk' (AddMonoidHom.range BSD_coboundaryE2_Q) f = c.1)
    (σ : BSD_FixSubgroup_Q) : f.1 σ.1 = 0 := by
  have hval : BSD_PhiContVal_Q c = 1 := by
    have h := BSD_comparison_apply_Q c; rw [hc] at h; exact h.symm
  have hcor := BSD_deltaFix_PhiContUnit_Q c f hf
  change BSD_kummerDeltaFix_Q (BSD_PhiContVal_Q c)
    = BSD_T1_Q f at hcor
  rw [hval, map_one] at hcor
  have hmem : BSD_inclCocycleFix_Q (BSD_extractedHom_Q f)
      ∈ MonoidHom.range BSD_coboundaryMu2Fix_Q :=
    (QuotientGroup.eq_one_iff _).mp hcor.symm
  obtain ⟨u, hu⟩ := hmem
  have h1 : (BSD_inclCocycleFix_Q
      (BSD_extractedHom_Q f)).1 σ = 1 := by
    rw [← hu, BSD_coboundaryMu2Fix_eq_one_Q]
    rfl
  rw [BSD_inclCocycleFix_extracted_apply_Q] at h1
  exact BSD_signMu2_eq_one_Q _ h1
end Towers.BSD
