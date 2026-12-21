import Mathlib.FieldTheory.Galois.Infinite
import Towers.BSD.BSD_SchaeferContAssembly
import Towers.BSD.BSD_SchaeferSelmer

open Polynomial TensorProduct

attribute [local instance]
  Algebra.TensorProduct.rightAlgebra

namespace Towers.BSD

/-- The norm class of [-11] is nontrivial in ℚˣ/ℚˣ²:
    the norm is -1331, not a square in ℚ. -/
theorem BSD_normSq_neg11_ne_one_Q :
    BSD_SchaeferNormSq_Q
        (BSD_SchaeferClassOf_Q
          (Units.mk0 (-11 : BSD_SchaeferL_Q) (by norm_num)))
      ≠ 1 := by
  intro h
  rw [BSD_SchaeferNormSq_mk_Q] at h
  have hmem : BSD_SchaeferNormUnit_Q
        (Units.mk0 (-11 : BSD_SchaeferL_Q) (by norm_num))
      ∈ BSD_SchaeferSqSubRat_Q := by
    rw [← QuotientGroup.eq_one_iff]
    exact h
  obtain ⟨v, hv⟩ := (BSD_SchaeferSqSubRat_mem_Q _).mp hmem
  have hval : (BSD_SchaeferNormUnit_Q
      (Units.mk0 (-11 : BSD_SchaeferL_Q) (by norm_num)) : ℚ)
      = -1331 := by
    rw [BSD_SchaeferNormUnit_apply_Q]
    have h11 : (-11 : BSD_SchaeferL_Q)
        = algebraMap ℚ BSD_SchaeferL_Q (-11 : ℚ) := by
      norm_num
    rw [Units.val_mk0, h11, ← BSD_SchaeferNorm_Q,
      BSD_SchaeferNorm_algebraMap_Q]
    norm_num
  have hsq : (v : ℚ) * (v : ℚ) = -1331 := by
    have h2 := congrArg (fun u : ℚˣ => (u : ℚ)) hv
    simpa [Units.val_mul, hval] using h2
  have hnn : (0 : ℚ) ≤ (v : ℚ) * (v : ℚ) := mul_self_nonneg _
  rw [hsq] at hnn
  norm_num at hnn

/-- Fix fixes every root of the Schaefer cubic. -/
theorem BSD_fix_rootAct_Q (σ : BSD_galoisGroup_Q)
    (hσ : σ ∈ BSD_FixSubgroup_Q) (r : BSD_SchaeferRootSet_Q) :
    BSD_rootAct_Q σ r = r := by
  apply Subtype.ext
  have h1 : (BSD_rootAct_Q σ r).1
      = σ (BSD_embAt_Q r BSD_SchaeferTheta_Q) := by
    have h := congrArg (fun f : BSD_SchaeferL_Q →ₐ[ℚ]
      BSD_KbarQ => f BSD_SchaeferTheta_Q)
      (BSD_embAt_rootAct_Q σ r)
    rw [AlgHom.comp_apply] at h
    exact (BSD_embAt_theta_Q _).symm.trans h
  have h2 : σ (r.1) = r.1 := by
    have haeval : Polynomial.aeval r.1
        BSD_SchaeferCubic_Q = 0 :=
      (Polynomial.mem_rootSet_of_ne
        BSD_SchaeferCubic_monic_Q.ne_zero).mp r.2
    have h4 : r.1 = 4 * BSD_pointX_Q
        (BSD_pointOfRoot_Q r.1 haeval).1 :=
      (BSD_pointOfRoot_four_mul_pointX_Q r.1 haeval).symm
    have hfix : BSD_galoisActionE2_Q σ
        (BSD_pointOfRoot_Q r.1 haeval)
        = BSD_pointOfRoot_Q r.1 haeval := hσ _
    have h3 : σ (BSD_pointX_Q
        (BSD_pointOfRoot_Q r.1 haeval).1)
        = BSD_pointX_Q (BSD_pointOfRoot_Q r.1 haeval).1 := by
      rw [← BSD_pointX_galois_Q]
      show BSD_pointX_Q (BSD_galoisAction_Q σ
        (BSD_pointOfRoot_Q r.1 haeval).1)
        = BSD_pointX_Q (BSD_pointOfRoot_Q r.1 haeval).1
      rw [show BSD_galoisAction_Q σ
          (BSD_pointOfRoot_Q r.1 haeval).1
        = (BSD_galoisActionE2_Q σ
            (BSD_pointOfRoot_Q r.1 haeval)).1 from rfl,
        hfix]
    have hσ4 : σ (4 : BSD_KbarQ) = 4 := by
      rw [show (4 : BSD_KbarQ)
        = algebraMap ℚ BSD_KbarQ 4 by norm_num]
      exact AlgEquiv.commutes σ 4
    rw [h4, map_mul, h3, hσ4]
  have h2' : σ (BSD_embAt_Q r BSD_SchaeferTheta_Q)
      = BSD_embAt_Q r BSD_SchaeferTheta_Q := by
    rw [BSD_embAt_theta_Q]
    exact h2
  rw [h1]
  exact h2'.trans (BSD_embAt_theta_Q r)

/-- If δ_Fix kills [a], the stem embedding of a is a
    square in K0 (at every root). -/
theorem BSD_emb_sq_of_deltaFix_eq_one_Q
    (a : BSD_SchaeferL_Qˣ)
    (ha : BSD_kummerDeltaFix_Q (BSD_SchaeferClassOf_Q a) = 1)
    (r : BSD_SchaeferRootSet_Q) :
    ∃ w ∈ BSD_K0_Q, w ^ 2
      = BSD_embAt_Q r (a : BSD_SchaeferL_Q) := by
  rw [BSD_kummerDeltaFix_apply_Q] at ha
  change BSD_kummerClassMu2Fix_Q a = 1 at ha
  change BSD_H1Mu2Fix_mk'_Q
    (BSD_tensorKummerCocycleFix_Q a) = 1 at ha
  have hmem : BSD_tensorKummerCocycleFix_Q a
      ∈ MonoidHom.range BSD_coboundaryMu2Fix_Q :=
    (QuotientGroup.eq_one_iff
      (BSD_tensorKummerCocycleFix_Q a)).mp ha
  obtain ⟨u, hu⟩ := hmem
  have hσeq : ∀ σ : ↥BSD_FixSubgroup_Q,
      BSD_tensorActUnits_Q σ.1 (BSD_kummerRoot_Q a)
        * (BSD_kummerRoot_Q a)⁻¹
      = BSD_tensorActUnits_Q σ.1 u.1 * (u.1)⁻¹ := by
    intro σ
    have h := congrArg (fun f :
      BSD_cocycleSubgroupMu2Fix_Q =>
      ((f.1 σ).1 : BSD_SchaeferTensor_Q)) hu
    rw [show ((BSD_coboundaryMu2Fix_Q u).1 σ).1
        = ((BSD_tensorActUnits_Q σ.1 u.1 * (u.1)⁻¹
          : BSD_SchaeferTensor_Qˣ)
          : BSD_SchaeferTensor_Q) from rfl] at h
    rw [show ((BSD_tensorKummerCocycleFix_Q a).1 σ).1
        = ((BSD_tensorActUnits_Q σ.1 (BSD_kummerRoot_Q a)
            * (BSD_kummerRoot_Q a)⁻¹
          : BSD_SchaeferTensor_Qˣ)
          : BSD_SchaeferTensor_Q) from rfl] at h
    exact Units.ext_iff.mpr h.symm
  set γ : BSD_SchaeferTensor_Qˣ :=
    BSD_kummerRoot_Q a * (u.1)⁻¹ with hγdef
  have hfix : ∀ σ : ↥BSD_FixSubgroup_Q,
      BSD_tensorActUnits_Q σ.1 γ = γ := by
    intro σ
    have hA : BSD_tensorActUnits_Q σ.1 (BSD_kummerRoot_Q a)
        = (BSD_tensorActUnits_Q σ.1 u.1 * (u.1)⁻¹)
          * BSD_kummerRoot_Q a := by
      calc BSD_tensorActUnits_Q σ.1 (BSD_kummerRoot_Q a)
          = (BSD_tensorActUnits_Q σ.1 (BSD_kummerRoot_Q a)
              * (BSD_kummerRoot_Q a)⁻¹)
            * BSD_kummerRoot_Q a :=
            (inv_mul_cancel_right _ _).symm
        _ = (BSD_tensorActUnits_Q σ.1 u.1 * (u.1)⁻¹)
            * BSD_kummerRoot_Q a := by rw [hσeq σ]
    calc BSD_tensorActUnits_Q σ.1 γ
        = BSD_tensorActUnits_Q σ.1 (BSD_kummerRoot_Q a)
          * (BSD_tensorActUnits_Q σ.1 u.1)⁻¹ := by
          rw [hγdef, map_mul, map_inv]
      _ = ((BSD_tensorActUnits_Q σ.1 u.1 * (u.1)⁻¹)
            * BSD_kummerRoot_Q a)
          * (BSD_tensorActUnits_Q σ.1 u.1)⁻¹ := by rw [hA]
      _ = (u.1)⁻¹ * BSD_kummerRoot_Q a := by
          rw [mul_assoc, mul_comm (BSD_kummerRoot_Q a)
            ((BSD_tensorActUnits_Q σ.1 u.1)⁻¹),
            ← mul_assoc (BSD_tensorActUnits_Q σ.1 u.1
              * (u.1)⁻¹) ((BSD_tensorActUnits_Q σ.1 u.1)⁻¹)
              (BSD_kummerRoot_Q a),
            mul_right_comm (BSD_tensorActUnits_Q σ.1 u.1)
              ((u.1)⁻¹) ((BSD_tensorActUnits_Q σ.1 u.1)⁻¹),
            mul_inv_cancel, one_mul]
      _ = BSD_kummerRoot_Q a * (u.1)⁻¹ := mul_comm _ _
      _ = γ := hγdef.symm
  have hγ2 : γ ^ 2 = BSD_diagUnit_Q a := by
    rw [hγdef, mul_pow, BSD_kummerRoot_sq_Q]
    have hu2 : ((u.1)⁻¹) ^ 2 = 1 := by
      rw [inv_pow, u.2, inv_one]
    rw [hu2, mul_one]
  have hw2 : (BSD_tensorSplit_Q
        (γ : BSD_SchaeferTensor_Q) r) ^ 2
      = BSD_embAt_Q r (a : BSD_SchaeferL_Q) := by
    have h1 : (BSD_tensorSplit_Q
          (γ : BSD_SchaeferTensor_Q) r) ^ 2
        = BSD_tensorSplit_Q
          ((γ : BSD_SchaeferTensor_Q) ^ 2) r := by
      rw [map_pow, Pi.pow_apply]
    rw [h1, ← Units.val_pow_eq_pow_val, hγ2,
      BSD_diagUnit_val_Q, BSD_tensorSplit_apply_Q,
      BSD_splitHom_tmul_Q, mul_one]
  have hwK : ∀ σ : BSD_galoisGroup_Q,
      σ ∈ BSD_FixSubgroup_Q →
      σ (BSD_tensorSplit_Q (γ : BSD_SchaeferTensor_Q) r)
        = BSD_tensorSplit_Q (γ : BSD_SchaeferTensor_Q) r := by
    intro σ hσ
    have hγ : BSD_tensorAct_Q σ (γ : BSD_SchaeferTensor_Q)
        = (γ : BSD_SchaeferTensor_Q) := by
      rw [← BSD_tensorActUnits_apply_Q]
      exact congrArg (fun v : BSD_SchaeferTensor_Qˣ =>
        (v : BSD_SchaeferTensor_Q)) (hfix ⟨σ, hσ⟩)
    calc σ (BSD_tensorSplit_Q
          (γ : BSD_SchaeferTensor_Q) r)
        = BSD_piAct_Q σ (BSD_splitHom_Q
            (γ : BSD_SchaeferTensor_Q)) r := by
          rw [BSD_tensorSplit_apply_Q]
          show σ (BSD_splitHom_Q
              (γ : BSD_SchaeferTensor_Q) r)
            = σ (BSD_splitHom_Q
                (γ : BSD_SchaeferTensor_Q)
                (BSD_rootAct_Q σ⁻¹ r))
          rw [BSD_fix_rootAct_Q σ⁻¹
            (inv_mem hσ)]
      _ = BSD_splitHom_Q (BSD_tensorAct_Q σ
            (γ : BSD_SchaeferTensor_Q)) r :=
          (congrFun (BSD_split_intertwine_Q σ
            (γ : BSD_SchaeferTensor_Q)) r).symm
      _ = BSD_tensorSplit_Q (γ : BSD_SchaeferTensor_Q) r := by
          rw [hγ, BSD_tensorSplit_apply_Q]
  refine ⟨BSD_tensorSplit_Q (γ : BSD_SchaeferTensor_Q) r,
    ?_, hw2⟩
  show BSD_tensorSplit_Q (γ : BSD_SchaeferTensor_Q) r
    ∈ IntermediateField.fixedField BSD_FixSubgroup_Q
  rw [IntermediateField.mem_fixedField_iff]
  exact fun σ hσ => hwK σ hσ

/-- The stem field: the range of the chosen embedding. -/
noncomputable def BSD_stem_Q : IntermediateField ℚ BSD_KbarQ :=
  BSD_schaeferEmb0_Q.fieldRange

/-- The root-0 embedding is embAt at the root-0 element. -/
theorem BSD_embAt_root0_eq_emb0_Q :
    BSD_embAt_Q ⟨BSD_schaeferRoot0_Q,
      (Polynomial.mem_rootSet_of_ne
        BSD_SchaeferCubic_monic_Q.ne_zero).mpr
        BSD_schaeferRoot0_spec_Q⟩
      = BSD_schaeferEmb0_Q := by
  have h : BSD_schaeferEmbEquivRoots_Q
      BSD_schaeferEmb0_Q
      = ⟨BSD_schaeferRoot0_Q,
        (Polynomial.mem_rootSet_of_ne
          BSD_SchaeferCubic_monic_Q.ne_zero).mpr
          BSD_schaeferRoot0_spec_Q⟩ :=
    Subtype.ext BSD_schaeferEmb0_theta_Q
  apply BSD_schaeferEmbEquivRoots_Q.injective
  show BSD_schaeferEmbEquivRoots_Q
      (BSD_schaeferEmbEquivRoots_Q.symm _) = _
  rw [Equiv.apply_symm_apply]
  exact h.symm

/-- The stem field lies in K0: Fix fixes ι₀ pointwise. -/
theorem BSD_stem_le_K0_Q : BSD_stem_Q ≤ BSD_K0_Q := by
  intro x hx
  obtain ⟨v, hv⟩ := (AlgHom.mem_fieldRange).mp hx
  show x ∈ IntermediateField.fixedField BSD_FixSubgroup_Q
  rw [IntermediateField.mem_fixedField_iff]
  intro σ hσ
  rw [← hv]
  exact BSD_fix_schaeferEmb0_apply_Q σ hσ v

/-- -11 is not a square in L (norm: a square in ℚ is
    nonnegative, but N(-11) = -1331). -/
theorem BSD_neg11_not_sq_Q (v : BSD_SchaeferL_Q) :
    v ^ 2 ≠ -11 := by
  intro hv
  have hnorm : BSD_SchaeferNorm_Q (v ^ 2)
      = (BSD_SchaeferNorm_Q v) ^ 2 := map_pow _ _ _
  have h2 : BSD_SchaeferNorm_Q (v ^ 2) = -1331 := by
    rw [hv, show (-11 : BSD_SchaeferL_Q)
      = algebraMap ℚ BSD_SchaeferL_Q (-11 : ℚ) by norm_num,
      BSD_SchaeferNorm_algebraMap_Q]
    norm_num
  have hnn : (0 : ℚ) ≤ (BSD_SchaeferNorm_Q v) ^ 2 :=
    sq_nonneg _
  rw [h2] at hnorm
  rw [← hnorm] at hnn
  norm_num at hnn

/-- Fix fixes every root value of the Schaefer cubic. -/
theorem BSD_fix_apply_of_mem_rootSet_Q (σ : BSD_galoisGroup_Q)
    (hσ : σ ∈ BSD_FixSubgroup_Q) (t : BSD_KbarQ)
    (ht : t ∈ BSD_SchaeferCubic_Q.rootSet BSD_KbarQ) :
    σ t = t := by
  have h1 : σ t
      = σ (BSD_embAt_Q ⟨t, ht⟩ BSD_SchaeferTheta_Q) := by
    rw [BSD_embAt_theta_Q]
  have h2 : σ (BSD_embAt_Q ⟨t, ht⟩ BSD_SchaeferTheta_Q)
      = BSD_embAt_Q (BSD_rootAct_Q σ ⟨t, ht⟩)
        BSD_SchaeferTheta_Q := by
    have h := congrArg (fun f : BSD_SchaeferL_Q →ₐ[ℚ]
      BSD_KbarQ => f BSD_SchaeferTheta_Q)
      (BSD_embAt_rootAct_Q σ ⟨t, ht⟩)
    rw [AlgHom.comp_apply] at h
    exact h.symm
  rw [h1, h2, BSD_fix_rootAct_Q σ hσ, BSD_embAt_theta_Q]

/-- Vieta for the Schaefer cubic. -/
theorem BSD_vieta_Q (a b c : BSD_KbarQ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hset : BSD_SchaeferCubic_Q.rootSet BSD_KbarQ
      = {a, b, c}) :
    a + b + c = 4
    ∧ a * b + a * c + b * c = -16
    ∧ a * b * c = 112 := by
  classical
  have hsep : (BSD_SchaeferCubic_Q.map
      (algebraMap ℚ BSD_KbarQ)).Separable :=
    BSD_SchaeferCubic_irreducible_Q.separable.map
  have hnodup := Polynomial.nodup_roots hsep
  have hroots : (BSD_SchaeferCubic_Q.map
      (algebraMap ℚ BSD_KbarQ)).roots
      = ({a, b, c} : Finset BSD_KbarQ).val := by
    have h1 : (BSD_SchaeferCubic_Q.aroots
        BSD_KbarQ).toFinset = {a, b, c} := by
      have h := hset
      rw [Polynomial.rootSet_def] at h
      ext x
      have hx : x ∈ (BSD_SchaeferCubic_Q.aroots
          BSD_KbarQ).toFinset
          ↔ x = a ∨ x = b ∨ x = c := by
        rw [← Finset.mem_coe, h]
        simp [Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [hx]
      simp [Finset.mem_insert, Finset.mem_singleton]
    have h2 : (BSD_SchaeferCubic_Q.aroots
        BSD_KbarQ).toFinset.val
        = BSD_SchaeferCubic_Q.aroots BSD_KbarQ := by
      rw [Multiset.toFinset_val, hnodup.dedup]
    rw [h1] at h2
    exact h2.symm
  have hprod : (X - C a) * (X - C b) * (X - C c)
      = BSD_SchaeferCubic_Q.map
        (algebraMap ℚ BSD_KbarQ) := by
    have h := (IsAlgClosed.splits
      (BSD_SchaeferCubic_Q.map
        (algebraMap ℚ BSD_KbarQ))).eq_prod_roots_of_monic
      (BSD_SchaeferCubic_monic_Q.map _)
    rw [hroots] at h
    rw [h]
    show (X - C a) * (X - C b) * (X - C c)
      = ∏ x ∈ ({a, b, c} : Finset BSD_KbarQ), (X - C x)
    rw [Finset.prod_insert (by simp [hab, hac]),
      Finset.prod_insert (by simp [hbc]),
      Finset.prod_singleton, mul_assoc]
  have hexp : (X - C a) * (X - C b) * (X - C c)
      = X ^ 3 - C (a + b + c) * X ^ 2
        + C (a * b + a * c + b * c) * X
        - C (a * b * c) := by
    simp only [_root_.map_add, _root_.map_mul]
    ring
  have key : ∀ k : ℕ, ∀ v : ℚ,
      BSD_SchaeferCubic_Q.coeff k = v →
      ((X ^ 3 - C (a + b + c) * X ^ 2
        + C (a * b + a * c + b * c) * X
        - C (a * b * c) : BSD_KbarQ[X])).coeff k
        = algebraMap ℚ BSD_KbarQ v := by
    intro k v hk
    have h := congrArg (fun p : BSD_KbarQ[X] =>
      p.coeff k) hprod
    rw [hexp] at h
    rw [h, Polynomial.coeff_map, hk]
  have h2 := key 2 (-4) (by
    simp [BSD_SchaeferCubic_Q, Polynomial.coeff_X_pow,
      Polynomial.coeff_X])
  have hr2 : ((X ^ 3 - C (a + b + c) * X ^ 2
      + C (a * b + a * c + b * c) * X
      - C (a * b * c) : BSD_KbarQ[X])).coeff 2
      = -(a + b + c) := by
    simp [Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_C, Polynomial.coeff_X,
      Polynomial.coeff_mul_X_pow']
  rw [hr2] at h2
  have e1 : a + b + c = 4 := by
    have h2' : (algebraMap ℚ BSD_KbarQ) (-4 : ℚ)
        = -(a + b + c) := h2.symm
    have h3 : (algebraMap ℚ BSD_KbarQ) (-4 : ℚ) = -4 := by
      norm_num
    rw [h3] at h2'
    linear_combination h2'
  have h1 := key 1 (-16) (by
    simp [BSD_SchaeferCubic_Q, Polynomial.coeff_X_pow,
      Polynomial.coeff_X])
  have hr1 : ((X ^ 3 - C (a + b + c) * X ^ 2
      + C (a * b + a * c + b * c) * X
      - C (a * b * c) : BSD_KbarQ[X])).coeff 1
      = a * b + a * c + b * c := by
    simp [Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_C, Polynomial.coeff_X,
      Polynomial.coeff_mul_X_pow']
  rw [hr1] at h1
  have e2 : a * b + a * c + b * c = -16 := by
    have h1' : (algebraMap ℚ BSD_KbarQ) (-16 : ℚ)
        = a * b + a * c + b * c := h1.symm
    have h3 : (algebraMap ℚ BSD_KbarQ) (-16 : ℚ)
        = -16 := by norm_num
    rw [h3] at h1'
    linear_combination -h1'
  have h0 := key 0 (-112) (by
    simp [BSD_SchaeferCubic_Q, Polynomial.coeff_X_pow,
      Polynomial.coeff_X])
  have hr0 : ((X ^ 3 - C (a + b + c) * X ^ 2
      + C (a * b + a * c + b * c) * X
      - C (a * b * c) : BSD_KbarQ[X])).coeff 0
      = -(a * b * c) := by
    simp [Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_C, Polynomial.coeff_X,
      Polynomial.coeff_mul_X_pow']
  rw [hr0] at h0
  have e3 : a * b * c = 112 := by
    have h0' : (algebraMap ℚ BSD_KbarQ) (-112 : ℚ)
        = -(a * b * c) := h0.symm
    have h3 : (algebraMap ℚ BSD_KbarQ) (-112 : ℚ)
        = -112 := by norm_num
    rw [h3] at h0'
    linear_combination h0'
  exact ⟨e1, e2, e3⟩

/-- The Vandermonde square root of -11 in K0: for any
    enumeration of the three roots, z = prod of
    differences / 208 lies in K0, is fixed by Fix, is
    not in the stem field, and squares to -11. -/
theorem BSD_vandermonde_Q (a b c : BSD_KbarQ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hset : BSD_SchaeferCubic_Q.rootSet BSD_KbarQ
      = {a, b, c}) :
    (((a - b) * (a - c) * (b - c)) / 208) ^ 2 = -11
    ∧ ((a - b) * (a - c) * (b - c)) / 208 ∈ BSD_K0_Q
    ∧ ((a - b) * (a - c) * (b - c)) / 208
      ∉ BSD_stem_Q := by
  obtain ⟨e1, e2, e3⟩ := BSD_vieta_Q a b c hab hac hbc hset
  have hmem : ∀ t ∈ ({a, b, c} : Set BSD_KbarQ),
      t ∈ BSD_SchaeferCubic_Q.rootSet BSD_KbarQ := by
    intro t ht
    rw [hset]
    exact ht
  have ha : a ∈ BSD_SchaeferCubic_Q.rootSet
      BSD_KbarQ := hmem a (by simp)
  have hb : b ∈ BSD_SchaeferCubic_Q.rootSet
      BSD_KbarQ := hmem b (by simp)
  have hc : c ∈ BSD_SchaeferCubic_Q.rootSet
      BSD_KbarQ := hmem c (by simp)
  refine ⟨?_, ?_, ?_⟩
  · rw [div_pow]
    have hring : ((a - b) * (a - c) * (b - c)) ^ 2
        = (a + b + c) ^ 2 * (a * b + a * c + b * c) ^ 2
          - 4 * (a * b + a * c + b * c) ^ 3
          - 4 * (a + b + c) ^ 3 * (a * b * c)
          - 27 * (a * b * c) ^ 2
          + 18 * (a + b + c) * (a * b + a * c + b * c)
            * (a * b * c) := by ring
    rw [hring, e1, e2, e3]
    norm_num
  · show ((a - b) * (a - c) * (b - c)) / 208
      ∈ IntermediateField.fixedField BSD_FixSubgroup_Q
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    have hfa := BSD_fix_apply_of_mem_rootSet_Q σ hσ a ha
    have hfb := BSD_fix_apply_of_mem_rootSet_Q σ hσ b hb
    have hfc := BSD_fix_apply_of_mem_rootSet_Q σ hσ c hc
    have h208 : σ (208 : BSD_KbarQ) = 208 := by
      rw [show (208 : BSD_KbarQ)
        = algebraMap ℚ BSD_KbarQ 208 by norm_num]
      exact AlgEquiv.commutes σ 208
    have h208i : σ (208 : BSD_KbarQ)⁻¹
        = (208 : BSD_KbarQ)⁻¹ :=
      (map_inv₀ σ 208).trans (congrArg Inv.inv h208)
    rw [div_eq_mul_inv, map_mul, map_mul, map_mul,
      map_sub, map_sub, map_sub, hfa, hfb, hfc,
      h208i]
  · intro hz
    obtain ⟨v, hv⟩ := (AlgHom.mem_fieldRange).mp hz
    have hz2 : (((a - b) * (a - c) * (b - c)) / 208) ^ 2
        = -11 := by
      rw [div_pow]
      have hring : ((a - b) * (a - c) * (b - c)) ^ 2
          = (a + b + c) ^ 2 * (a * b + a * c + b * c) ^ 2
            - 4 * (a * b + a * c + b * c) ^ 3
            - 4 * (a + b + c) ^ 3 * (a * b * c)
            - 27 * (a * b * c) ^ 2
            + 18 * (a + b + c) * (a * b + a * c + b * c)
              * (a * b * c) := by ring
      rw [hring, e1, e2, e3]
      norm_num
    have h1 : BSD_schaeferEmb0_Q (v ^ 2)
        = algebraMap ℚ BSD_KbarQ (-11 : ℚ) := by
      rw [map_pow, hv]
      exact hz2.trans (by norm_num)
    have h3 : (-11 : BSD_SchaeferL_Q)
        = algebraMap ℚ BSD_SchaeferL_Q (-11 : ℚ) := by
      norm_num
    have h2 : BSD_schaeferEmb0_Q (v ^ 2)
        = BSD_schaeferEmb0_Q (-11) := by
      rw [h3, AlgHom.commutes]
      exact h1
    have hv3 : v ^ 2 = -11 :=
      BSD_schaeferEmb0_Q.injective h2
    exact BSD_neg11_not_sq_Q v hv3


/-- **R2(i) package**: the stem field extended by the
    Vandermonde square root of −11 — an explicit
    intermediate field S with stem ≤ S ≤ K0 whose
    elements decompose over the stem. -/
theorem BSD_stemZ_package_Q :
    ∃ (s t z : BSD_KbarQ)
      (S : IntermediateField ℚ BSD_KbarQ),
      s ≠ t ∧ s ≠ BSD_schaeferRoot0_Q
      ∧ t ≠ BSD_schaeferRoot0_Q
      ∧ BSD_SchaeferCubic_Q.rootSet BSD_KbarQ
        = {BSD_schaeferRoot0_Q, s, t}
      ∧ z ^ 2 = -11 ∧ z ∉ BSD_stem_Q
      ∧ (BSD_schaeferRoot0_Q - s)
          * (BSD_schaeferRoot0_Q - t) * (s - t)
          = 208 * z
      ∧ BSD_stem_Q ≤ S ∧ z ∈ S ∧ S ≤ BSD_K0_Q
      ∧ ∀ x : BSD_KbarQ, x ∈ S →
        ∃ u v : BSD_stem_Q, x = (u : BSD_KbarQ)
          + (v : BSD_KbarQ) * z := by
  classical
  -- === enumeration of the roots, anchored at r₀ ===
  have hr0mem' : BSD_schaeferRoot0_Q
      ∈ BSD_SchaeferCubic_Q.rootSet BSD_KbarQ :=
    (Polynomial.mem_rootSet_of_ne
      BSD_SchaeferCubic_monic_Q.ne_zero).mpr
      BSD_schaeferRoot0_spec_Q
  have hr0aroots : BSD_schaeferRoot0_Q
      ∈ BSD_SchaeferCubic_Q.aroots BSD_KbarQ :=
    (Polynomial.mem_aroots').mpr
      ⟨(BSD_SchaeferCubic_monic_Q.map _).ne_zero,
        BSD_schaeferRoot0_spec_Q⟩
  have hr0mem : BSD_schaeferRoot0_Q
      ∈ (BSD_SchaeferCubic_Q.aroots BSD_KbarQ).toFinset :=
    Multiset.mem_toFinset.mpr hr0aroots
  have hcard : (BSD_SchaeferCubic_Q.aroots
      BSD_KbarQ).toFinset.card = 3 := by
    rw [← Fintype.card_coe]
    exact BSD_rootSet_card_Q
  have herase : ((BSD_SchaeferCubic_Q.aroots
      BSD_KbarQ).toFinset.erase
      BSD_schaeferRoot0_Q).card = 2 := by
    simp [Finset.card_erase_of_mem hr0mem, hcard]
  obtain ⟨s, t, hst, heraseEq⟩ :=
    Finset.card_eq_two.mp herase
  have hs_mem : s ∈ (BSD_SchaeferCubic_Q.aroots
      BSD_KbarQ).toFinset :=
    Finset.mem_of_mem_erase (heraseEq ▸
      (Finset.mem_insert_self s {t}))
  have ht_mem : t ∈ (BSD_SchaeferCubic_Q.aroots
      BSD_KbarQ).toFinset :=
    Finset.mem_of_mem_erase (heraseEq ▸
      (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self t)))
  have hs_ne : s ≠ BSD_schaeferRoot0_Q :=
    (Finset.mem_erase.mp (heraseEq ▸
      (Finset.mem_insert_self s {t}))).1
  have ht_ne : t ≠ BSD_schaeferRoot0_Q :=
    (Finset.mem_erase.mp (heraseEq ▸
      (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self t)))).1
  have hsetF : (BSD_SchaeferCubic_Q.aroots
      BSD_KbarQ).toFinset
      = {BSD_schaeferRoot0_Q, s, t} := by
    rw [← Finset.insert_erase hr0mem, heraseEq]
  have hset : BSD_SchaeferCubic_Q.rootSet BSD_KbarQ
      = {BSD_schaeferRoot0_Q, s, t} := by
    rw [Polynomial.rootSet_def, hsetF]
    simp [Finset.coe_insert, Finset.coe_singleton]
  obtain ⟨e1, e2, e3⟩ := BSD_vieta_Q
    BSD_schaeferRoot0_Q s t (Ne.symm hs_ne)
    (Ne.symm ht_ne) hst hset
  set z : BSD_KbarQ := ((BSD_schaeferRoot0_Q - s)
    * (BSD_schaeferRoot0_Q - t) * (s - t)) / 208 with hzdef
  have hz2 : z ^ 2 = -11 :=
    (BSD_vandermonde_Q BSD_schaeferRoot0_Q s t
      (Ne.symm hs_ne) (Ne.symm ht_ne) hst hset).1
  have hzK0 : z ∈ BSD_K0_Q :=
    (BSD_vandermonde_Q BSD_schaeferRoot0_Q s t
      (Ne.symm hs_ne) (Ne.symm ht_ne) hst hset).2.1
  have hzstem : z ∉ BSD_stem_Q :=
    (BSD_vandermonde_Q BSD_schaeferRoot0_Q s t
      (Ne.symm hs_ne) (Ne.symm ht_ne) hst hset).2.2
  have hz0 : (BSD_schaeferRoot0_Q - s)
      * (BSD_schaeferRoot0_Q - t) * (s - t)
      = 208 * z := by
    rw [hzdef, ← mul_div_assoc]
    exact (mul_div_cancel_left₀ _
      (show (208 : BSD_KbarQ) ≠ 0 by norm_num)).symm
  -- stem-numeral values under emb0
  have e11 : BSD_schaeferEmb0_Q (11 : BSD_SchaeferL_Q)
      = 11 := by
    rw [show (11 : BSD_SchaeferL_Q)
      = algebraMap ℚ BSD_SchaeferL_Q (11 : ℚ) by norm_num,
      AlgHom.commutes]
    norm_num
  have c11 : ((11 : BSD_stem_Q) : BSD_KbarQ) = 11 :=
    map_ofNat (IntermediateField.val BSD_stem_Q) 11
  have cn11 : ((-11 : BSD_stem_Q) : BSD_KbarQ) = -11 := by
    rw [show (-11 : BSD_stem_Q) = -(11 : BSD_stem_Q) by
      norm_num, IntermediateField.coe_neg, c11]
  -- === the explicit field S = stem(z) ===
  set S : IntermediateField ℚ BSD_KbarQ :=
    Subfield.toIntermediateField
    { carrier := {x : BSD_KbarQ | ∃ u v : BSD_stem_Q,
        x = (u : BSD_KbarQ) + (v : BSD_KbarQ) * z}
      zero_mem' := ⟨0, 0, by simp⟩
      one_mem' := ⟨1, 0, by simp⟩
      add_mem' := by
        rintro x y ⟨u₁, v₁, rfl⟩ ⟨u₂, v₂, rfl⟩
        refine ⟨u₁ + u₂, v₁ + v₂, ?_⟩
        rw [IntermediateField.coe_add,
          IntermediateField.coe_add]
        ring
      mul_mem' := by
        rintro x y ⟨u₁, v₁, rfl⟩ ⟨u₂, v₂, rfl⟩
        refine ⟨u₁ * u₂ + v₁ * v₂ * (-11),
          u₁ * v₂ + v₁ * u₂, ?_⟩
        rw [IntermediateField.coe_add,
          IntermediateField.coe_mul,
          IntermediateField.coe_mul,
          IntermediateField.coe_add,
          IntermediateField.coe_mul,
          IntermediateField.coe_mul,
          IntermediateField.coe_mul, cn11]
        linear_combination
          (v₁ : BSD_KbarQ) * (v₂ : BSD_KbarQ) * hz2
      neg_mem' := by
        rintro x ⟨u, v, rfl⟩
        refine ⟨-u, -v, ?_⟩
        rw [IntermediateField.coe_neg,
          IntermediateField.coe_neg]
        ring
      inv_mem' := by
        intro x hx
        obtain ⟨u, v, rfl⟩ := hx
        by_cases hx0 : (u : BSD_KbarQ)
            + (v : BSD_KbarQ) * z = 0
        · have h0 : ((u : BSD_KbarQ)
              + (v : BSD_KbarQ) * z)⁻¹ = 0 := by
            rw [hx0, inv_zero]
          rw [h0]
          exact ⟨0, 0, by simp⟩
        · obtain ⟨U, hU⟩ :=
            AlgHom.mem_fieldRange.mp u.2
          obtain ⟨V, hV⟩ :=
            AlgHom.mem_fieldRange.mp v.2
          have hD0 : U ^ 2 + 11 * V ^ 2 ≠ 0 := by
            intro hD
            by_cases hV0 : V = 0
            · rw [hV0] at hD
              simp only [ne_eq, OfNat.ofNat_ne_zero,
                not_false_eq_true, zero_pow, mul_zero,
                add_zero] at hD
              have hU0 : U = 0 := by
                have h : U ^ 2 = 0 := hD
                exact (pow_eq_zero_iff
                  (show (2 : ℕ) ≠ 0 by norm_num)).mp h
              have hu0 : (u : BSD_KbarQ) = 0 := by
                rw [← hU, hU0, map_zero]
              have hv0 : (v : BSD_KbarQ) = 0 := by
                rw [← hV, hV0, map_zero]
              apply hx0
              rw [hu0, hv0]
              simp
            · have hsq : (U / V) ^ 2 = -11 := by
                rw [div_pow,
                  div_eq_iff (pow_ne_zero 2 hV0)]
                have hUU : U ^ 2 = -11 * V ^ 2 := by
                  linear_combination hD
                rw [hUU]
              exact BSD_neg11_not_sq_Q (U / V) hsq
          set D : BSD_stem_Q := u ^ 2 + 11 * v ^ 2 with hDdef
          have hDc : (D : BSD_KbarQ)
              = (u : BSD_KbarQ) ^ 2
                + 11 * (v : BSD_KbarQ) ^ 2 := by
            rw [hDdef]
            rw [IntermediateField.coe_add,
              IntermediateField.coe_mul,
              IntermediateField.coe_pow,
              IntermediateField.coe_pow, c11]
          have hD : (D : BSD_KbarQ) ≠ 0 := by
            rw [hDc, ← hU, ← hV, ← e11, ← map_pow,
              ← map_pow, ← map_mul, ← map_add]
            intro hcon
            apply hD0
            have h0 : BSD_schaeferEmb0_Q
                (U ^ 2 + 11 * V ^ 2)
                = BSD_schaeferEmb0_Q 0 := by
              rw [hcon, map_zero]
            exact BSD_schaeferEmb0_Q.injective h0
          have hmul : ((u : BSD_KbarQ)
                + (v : BSD_KbarQ) * z)
              * ((u : BSD_KbarQ) - (v : BSD_KbarQ) * z)
              = (D : BSD_KbarQ) := by
            rw [hDc]
            linear_combination
              -(v : BSD_KbarQ) ^ 2 * hz2
          have hxinv : ((u : BSD_KbarQ)
                + (v : BSD_KbarQ) * z)⁻¹
              = ((u : BSD_KbarQ) - (v : BSD_KbarQ) * z)
                * (D : BSD_KbarQ)⁻¹ := by
            have h1 : ((u : BSD_KbarQ)
                  + (v : BSD_KbarQ) * z)
                * (((u : BSD_KbarQ)
                    - (v : BSD_KbarQ) * z)
                  * (D : BSD_KbarQ)⁻¹) = 1 := by
              calc ((u : BSD_KbarQ)
                    + (v : BSD_KbarQ) * z)
                  * (((u : BSD_KbarQ)
                      - (v : BSD_KbarQ) * z)
                    * (D : BSD_KbarQ)⁻¹)
                  = (((u : BSD_KbarQ)
                      + (v : BSD_KbarQ) * z)
                    * ((u : BSD_KbarQ)
                      - (v : BSD_KbarQ) * z))
                    * (D : BSD_KbarQ)⁻¹ := by ring
                _ = (D : BSD_KbarQ)
                    * (D : BSD_KbarQ)⁻¹ := by rw [hmul]
                _ = 1 := mul_inv_cancel₀ hD
            rw [eq_inv_of_mul_eq_one_left h1, inv_inv]
          refine ⟨u * D⁻¹, -v * D⁻¹, ?_⟩
          rw [hxinv, IntermediateField.coe_mul,
            IntermediateField.coe_mul,
            IntermediateField.coe_neg,
            IntermediateField.coe_inv]
          ring }
    (by
      intro q
      refine ⟨⟨algebraMap ℚ BSD_KbarQ q,
        BSD_stem_Q.algebraMap_mem q⟩, 0, ?_⟩
      simp)
    with hSdef
  have hmemS : ∀ x : BSD_KbarQ, x ∈ S ↔
      ∃ u v : BSD_stem_Q, x = (u : BSD_KbarQ)
        + (v : BSD_KbarQ) * z :=
    fun x => Iff.rfl
  have hstemS : BSD_stem_Q ≤ S := by
    intro x hx
    rw [hmemS]
    exact ⟨⟨x, hx⟩, 0, by simp⟩
  have hzS : z ∈ S := by
    rw [hmemS]
    exact ⟨0, 1, by simp⟩
  have hSK0 : S ≤ BSD_K0_Q := by
    intro x hx
    rw [hmemS] at hx
    obtain ⟨u, v, rfl⟩ := hx
    have hu : (u : BSD_KbarQ) ∈ BSD_K0_Q :=
      BSD_stem_le_K0_Q u.2
    have hv : (v : BSD_KbarQ) ∈ BSD_K0_Q :=
      BSD_stem_le_K0_Q v.2
    exact add_mem hu (mul_mem hv hzK0)
  exact ⟨s, t, z, S, hst, hs_ne, ht_ne, hset, hz2,
    hzstem, hz0, hstemS, hzS, hSK0,
    fun x hx => (hmemS x).mp hx⟩

/-- **R2(i) identification**: the package field S is
    K0 — its fixing subgroup is Fix, so the infinite
    Galois correspondence applies. -/
theorem BSD_K0_eq_of_stemZ_package_Q (s t z : BSD_KbarQ)
    (S : IntermediateField ℚ BSD_KbarQ)
    (hst : s ≠ t) (hs_ne : s ≠ BSD_schaeferRoot0_Q)
    (ht_ne : t ≠ BSD_schaeferRoot0_Q)
    (hset : BSD_SchaeferCubic_Q.rootSet BSD_KbarQ
      = {BSD_schaeferRoot0_Q, s, t})
    (hz2 : z ^ 2 = -11)
    (hz0 : (BSD_schaeferRoot0_Q - s)
      * (BSD_schaeferRoot0_Q - t) * (s - t) = 208 * z)
    (hstemS : BSD_stem_Q ≤ S) (hzS : z ∈ S)
    (hSK0 : S ≤ BSD_K0_Q)
    (hdecomp : ∀ x : BSD_KbarQ, x ∈ S →
      ∃ u v : BSD_stem_Q, x = (u : BSD_KbarQ)
        + (v : BSD_KbarQ) * z) :
    BSD_K0_Q = S := by
  classical
  obtain ⟨e1, e2, e3⟩ := BSD_vieta_Q
    BSD_schaeferRoot0_Q s t (Ne.symm hs_ne)
    (Ne.symm ht_ne) hst hset
  have hzK0 : z ∈ BSD_K0_Q := hSK0 hzS
  have hzfix : ∀ σ : BSD_galoisGroup_Q,
      σ ∈ BSD_FixSubgroup_Q → σ z = z :=
    fun σ hσ => (IntermediateField.mem_fixedField_iff BSD_FixSubgroup_Q z).mp
      (show z ∈ IntermediateField.fixedField
        BSD_FixSubgroup_Q from hzK0) σ hσ
  have hr0stem : BSD_schaeferRoot0_Q ∈ BSD_stem_Q := by
    show BSD_schaeferRoot0_Q
      ∈ BSD_schaeferEmb0_Q.fieldRange
    exact (AlgHom.mem_fieldRange).mpr
      ⟨BSD_SchaeferTheta_Q, BSD_schaeferEmb0_theta_Q⟩
  have hr0S : BSD_schaeferRoot0_Q ∈ S := hstemS hr0stem
  -- === roots s, t lie in S ===
  have h4S : (4 : BSD_KbarQ) ∈ S := by
    rw [show (4 : BSD_KbarQ)
      = algebraMap ℚ BSD_KbarQ 4 by norm_num]
    exact S.algebraMap_mem 4
  have h2S : (2 : BSD_KbarQ) ∈ S := by
    rw [show (2 : BSD_KbarQ)
      = algebraMap ℚ BSD_KbarQ 2 by norm_num]
    exact S.algebraMap_mem 2
  have h208S : (208 : BSD_KbarQ) ∈ S := by
    rw [show (208 : BSD_KbarQ)
      = algebraMap ℚ BSD_KbarQ 208 by norm_num]
    exact S.algebraMap_mem 208
  have hsum : s + t ∈ S := by
    have h : s + t
        = 4 - BSD_schaeferRoot0_Q := by
      linear_combination e1
    rw [h]
    exact sub_mem h4S hr0S
  have hdenom : (BSD_schaeferRoot0_Q - s)
      * (BSD_schaeferRoot0_Q - t)
      = 3 * BSD_schaeferRoot0_Q ^ 2
        - 8 * BSD_schaeferRoot0_Q - 16 := by
    linear_combination
      -2 * BSD_schaeferRoot0_Q * e1 + e2
  have hdenomstem : (3 * BSD_schaeferRoot0_Q ^ 2
      - 8 * BSD_schaeferRoot0_Q - 16 : BSD_KbarQ)
      ∈ BSD_stem_Q := by
    have h : (3 * BSD_schaeferRoot0_Q ^ 2
        - 8 * BSD_schaeferRoot0_Q - 16 : BSD_KbarQ)
        = BSD_schaeferEmb0_Q (3 * BSD_SchaeferTheta_Q ^ 2
          - 8 * BSD_SchaeferTheta_Q - 16) := by
      have g3 : BSD_schaeferEmb0_Q (3 : BSD_SchaeferL_Q)
          = 3 := by
        rw [show (3 : BSD_SchaeferL_Q)
          = algebraMap ℚ BSD_SchaeferL_Q (3 : ℚ) by
          norm_num, AlgHom.commutes]
        norm_num
      have g8 : BSD_schaeferEmb0_Q (8 : BSD_SchaeferL_Q)
          = 8 := by
        rw [show (8 : BSD_SchaeferL_Q)
          = algebraMap ℚ BSD_SchaeferL_Q (8 : ℚ) by
          norm_num, AlgHom.commutes]
        norm_num
      have g16 : BSD_schaeferEmb0_Q (16 : BSD_SchaeferL_Q)
          = 16 := by
        rw [show (16 : BSD_SchaeferL_Q)
          = algebraMap ℚ BSD_SchaeferL_Q (16 : ℚ) by
          norm_num, AlgHom.commutes]
        norm_num
      rw [map_sub, map_sub, map_mul, map_mul, map_pow,
        BSD_schaeferEmb0_theta_Q, g3, g8, g16]
    rw [h]
    exact (AlgHom.mem_fieldRange).mpr ⟨_, rfl⟩
  have hdenomS : (BSD_schaeferRoot0_Q - s)
      * (BSD_schaeferRoot0_Q - t) ∈ S :=
    hstemS (by rw [hdenom]; exact hdenomstem)
  have hdiff : s - t ∈ S := by
    have hne : (BSD_schaeferRoot0_Q - s)
        * (BSD_schaeferRoot0_Q - t) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr (Ne.symm hs_ne))
        (sub_ne_zero.mpr (Ne.symm ht_ne))
    have hst_eq : s - t
        = ((BSD_schaeferRoot0_Q - s)
          * (BSD_schaeferRoot0_Q - t) * (s - t))
          / ((BSD_schaeferRoot0_Q - s)
            * (BSD_schaeferRoot0_Q - t)) := by
      rw [eq_div_iff hne]
      ring
    rw [hst_eq, hz0]
    exact div_mem (mul_mem h208S hzS) hdenomS
  have hsS : s ∈ S := by
    have h : s = ((s + t) + (s - t)) / 2 := by ring
    rw [h]
    exact div_mem (add_mem hsum hdiff) h2S
  have htS : t ∈ S := by
    have h : t = ((s + t) - (s - t)) / 2 := by ring
    rw [h]
    exact div_mem (sub_mem hsum hdiff) h2S
  -- === fixingSubgroup S = Fix ===
  have hfixS : S.fixingSubgroup
      = BSD_FixSubgroup_Q := by
    apply Subgroup.ext
    intro σ
    rw [IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro hσ
      show BSD_FixE2_Q σ
      intro P
      apply Subtype.ext
      show BSD_galoisAction_Q σ P.1 = P.1
      by_cases hP : P = 0
      · have hP1 : P.1 = 0 := by
          rw [hP]
          rfl
        rw [hP1]
        exact map_zero _
      · have hroot : 4 * BSD_pointX_Q P.1
            ∈ ({BSD_schaeferRoot0_Q, s, t} :
              Set BSD_KbarQ) := by
          rw [← hset, Polynomial.mem_rootSet_of_ne
            BSD_SchaeferCubic_monic_Q.ne_zero]
          exact (BSD_pointX_mem_E2_iff_Q P).mp hP
        have hxfix : σ (4 * BSD_pointX_Q P.1)
            = 4 * BSD_pointX_Q P.1 := by
          simp only [Set.mem_insert_iff,
            Set.mem_singleton_iff] at hroot
          rcases hroot with h | h | h
          · rw [h]
            exact hσ BSD_schaeferRoot0_Q hr0S
          · rw [h]
            exact hσ s hsS
          · rw [h]
            exact hσ t htS
        have hx : σ (BSD_pointX_Q P.1)
            = BSD_pointX_Q P.1 := by
          have h4 : σ (4 * BSD_pointX_Q P.1)
              = 4 * σ (BSD_pointX_Q P.1) := by
            rw [map_mul]
            congr 1
            rw [show (4 : BSD_KbarQ)
              = algebraMap ℚ BSD_KbarQ 4 by norm_num]
            exact AlgEquiv.commutes σ 4
          rw [h4] at hxfix
          exact mul_left_cancel₀
            (by norm_num : (4 : BSD_KbarQ) ≠ 0) hxfix
        have hy : BSD_pointY_Q P.1 = -1 / 2 :=
          BSD_pointY_of_ne_zero_mem_E2_Q P hP
        cases hPc : P.1 with
        | zero =>
          exact map_zero _
        | some x y h =>
          have hx' : σ.toAlgHom x = x := by
            rw [AlgEquiv.coe_algHom]
            have h := hx
            rw [hPc] at h
            exact h
          have hy' : σ.toAlgHom y = y := by
            rw [AlgEquiv.coe_algHom]
            have hyy : y = -1 / 2 := by
              have h := hy
              rw [hPc] at h
              exact h
            rw [hyy]
            rw [show (-1 / 2 : BSD_KbarQ)
              = algebraMap ℚ BSD_KbarQ (-1 / 2 : ℚ) by
              norm_num]
            exact AlgEquiv.commutes σ _
          show (WeierstrassCurve.Affine.Point.map
              σ.toAlgHom)
            (WeierstrassCurve.Affine.Point.some x y h)
            = WeierstrassCurve.Affine.Point.some x y h
          rw [WeierstrassCurve.Affine.Point.map_some]
          rw [WeierstrassCurve.Affine.Point.some.injEq]
          exact ⟨hx', hy'⟩
    · intro hσ x hx
      obtain ⟨u, v, rfl⟩ := hdecomp x hx
      have hu : σ (u : BSD_KbarQ) = (u : BSD_KbarQ) :=
        (IntermediateField.mem_fixedField_iff
          BSD_FixSubgroup_Q _).mp
          (show (u : BSD_KbarQ)
            ∈ IntermediateField.fixedField
              BSD_FixSubgroup_Q from
            BSD_stem_le_K0_Q u.2) σ hσ
      have hv : σ (v : BSD_KbarQ) = (v : BSD_KbarQ) :=
        (IntermediateField.mem_fixedField_iff
          BSD_FixSubgroup_Q _).mp
          (show (v : BSD_KbarQ)
            ∈ IntermediateField.fixedField
              BSD_FixSubgroup_Q from
            BSD_stem_le_K0_Q v.2) σ hσ
      rw [map_add, map_mul, hu, hv, hzfix σ hσ]
  -- === K0 = S ===
  have hK0S : BSD_K0_Q = S := by
    have h1 : IntermediateField.fixedField
        S.fixingSubgroup = S :=
      InfiniteGalois.fixedField_fixingSubgroup S
    have h2 : IntermediateField.fixedField
        S.fixingSubgroup = BSD_K0_Q := by
      have hr : IntermediateField.fixedField
          BSD_FixSubgroup_Q = BSD_K0_Q := rfl
      rwa [← hfixS] at hr
    exact h2.symm.trans h1
  exact hK0S

/-- **R2(i), element form**: ker δ_Fix ∩ ker(N) = {1}.
    The kernel of δ_Fix is {1, [−11]} (the quadratic
    kernel over the stem field), and [−11] ∉ ker(N). -/
theorem BSD_ker_deltaFix_inter_kerN_Q (a : BSD_SchaeferL_Qˣ)
    (hδ : BSD_kummerDeltaFix_Q (BSD_SchaeferClassOf_Q a) = 1)
    (hN : BSD_SchaeferNormSq_Q (BSD_SchaeferClassOf_Q a) = 1) :
    BSD_SchaeferClassOf_Q a = 1 := by
  classical
  obtain ⟨s, t, z, S, hst, hs_ne, ht_ne, hset, hz2,
    hzstem, hz0, hstemS, hzS, hSK0, hdecomp⟩ :=
    BSD_stemZ_package_Q
  have hK0S : BSD_K0_Q = S :=
    BSD_K0_eq_of_stemZ_package_Q s t z S hst hs_ne
      ht_ne hset hz2 hz0 hstemS hzS hSK0 hdecomp
  have hr0mem' : BSD_schaeferRoot0_Q
      ∈ BSD_SchaeferCubic_Q.rootSet BSD_KbarQ :=
    (Polynomial.mem_rootSet_of_ne
      BSD_SchaeferCubic_monic_Q.ne_zero).mpr
      BSD_schaeferRoot0_spec_Q
  have e2' : BSD_schaeferEmb0_Q (2 : BSD_SchaeferL_Q)
      = 2 := by
    rw [show (2 : BSD_SchaeferL_Q)
      = algebraMap ℚ BSD_SchaeferL_Q (2 : ℚ) by norm_num,
      AlgHom.commutes]
    norm_num
  have e11 : BSD_schaeferEmb0_Q (11 : BSD_SchaeferL_Q)
      = 11 := by
    rw [show (11 : BSD_SchaeferL_Q)
      = algebraMap ℚ BSD_SchaeferL_Q (11 : ℚ) by norm_num,
      AlgHom.commutes]
    norm_num
  have en11 : BSD_schaeferEmb0_Q (-11 : BSD_SchaeferL_Q)
      = -11 := by
    rw [show (-11 : BSD_SchaeferL_Q)
      = algebraMap ℚ BSD_SchaeferL_Q (-11 : ℚ) by norm_num,
      AlgHom.commutes]
    norm_num
  -- === B1 at root0; decomposition; quadratic kernel ===
  obtain ⟨w, hwK0, hw2⟩ :=
    BSD_emb_sq_of_deltaFix_eq_one_Q a hδ
      ⟨BSD_schaeferRoot0_Q, hr0mem'⟩
  have hsub : (⟨BSD_schaeferRoot0_Q, hr0mem'⟩ :
      BSD_SchaeferRootSet_Q)
      = ⟨BSD_schaeferRoot0_Q,
        (Polynomial.mem_rootSet_of_ne
          BSD_SchaeferCubic_monic_Q.ne_zero).mpr
          BSD_schaeferRoot0_spec_Q⟩ :=
    Subtype.ext rfl
  rw [hsub, BSD_embAt_root0_eq_emb0_Q] at hw2
  rw [hK0S] at hwK0
  obtain ⟨u, v, hw⟩ := hdecomp w hwK0
  obtain ⟨U, hU⟩ := AlgHom.mem_fieldRange.mp u.2
  obtain ⟨V, hV⟩ := AlgHom.mem_fieldRange.mp v.2
  have hw' : w = BSD_schaeferEmb0_Q U
      + BSD_schaeferEmb0_Q V * z := by
    rw [hw, ← hU, ← hV]
  have hsq : w ^ 2 = BSD_schaeferEmb0_Q
        (U ^ 2 - 11 * V ^ 2)
        + BSD_schaeferEmb0_Q (2 * U * V) * z := by
    rw [hw']
    rw [map_sub, map_mul, map_pow, map_pow, e11,
      map_mul, map_mul, e2']
    linear_combination
      (BSD_schaeferEmb0_Q V) ^ 2 * hz2
  by_cases hUV : (2 : BSD_SchaeferL_Q) * U * V = 0
  · have hUV' : U = 0 ∨ V = 0 := by
      rcases mul_eq_zero.mp hUV with h | hV
      · rcases mul_eq_zero.mp h with h2 | hU
        · exfalso
          exact (by norm_num :
            (2 : BSD_SchaeferL_Q) ≠ 0) h2
        · exact Or.inl hU
      · exact Or.inr hV
    rcases hUV' with rfl | rfl
    · have hVne : V ≠ 0 := by
        intro hV0
        have hw0 : w = 0 := by
          rw [hw', hV0]
          simp
        have ha0 : (a : BSD_SchaeferL_Q) = 0 := by
          apply BSD_schaeferEmb0_Q.injective
          show BSD_schaeferEmb0_Q (a : BSD_SchaeferL_Q)
            = BSD_schaeferEmb0_Q 0
          rw [← hw2, hw0]
          simp
        exact Units.ne_zero a ha0
      have hE : BSD_schaeferEmb0_Q (a : BSD_SchaeferL_Q)
          = BSD_schaeferEmb0_Q (-11 * V ^ 2) := by
        rw [map_mul, map_pow, en11, ← hw2, hw']
        simp only [map_zero, zero_add]
        rw [mul_pow, hz2]
        ring
      have haL : (a : BSD_SchaeferL_Q)
          = -11 * V ^ 2 :=
        BSD_schaeferEmb0_Q.injective hE
      have hcls : BSD_SchaeferClassOf_Q a
          = BSD_SchaeferClassOf_Q
            (Units.mk0 (-11) (by norm_num :
              (-11 : BSD_SchaeferL_Q) ≠ 0)) := by
        apply QuotientGroup.eq.mpr
        refine (BSD_SchaeferSqSub_mem_Q _).mpr
          ⟨(Units.mk0 V hVne)⁻¹, ?_⟩
        apply Units.ext
        simp only [Units.val_mul,
          Units.val_inv_eq_inv_val, Units.val_mk0]
        rw [haL, mul_inv_rev, mul_assoc,
          inv_mul_cancel₀ (by norm_num :
            (-11 : BSD_SchaeferL_Q) ≠ 0),
          mul_one, ← pow_two, inv_pow]
      rw [hcls] at hN
      exact (BSD_normSq_neg11_ne_one_Q hN).elim
    · have hUne : U ≠ 0 := by
        intro hU0
        have hw0 : w = 0 := by
          rw [hw', hU0]
          simp
        have ha0 : (a : BSD_SchaeferL_Q) = 0 := by
          apply BSD_schaeferEmb0_Q.injective
          show BSD_schaeferEmb0_Q (a : BSD_SchaeferL_Q)
            = BSD_schaeferEmb0_Q 0
          rw [← hw2, hw0]
          simp
        exact Units.ne_zero a ha0
      have hE : BSD_schaeferEmb0_Q (a : BSD_SchaeferL_Q)
          = BSD_schaeferEmb0_Q (U ^ 2) := by
        rw [map_pow, ← hw2, hw']
        simp
      have haL : (a : BSD_SchaeferL_Q) = U ^ 2 :=
        BSD_schaeferEmb0_Q.injective hE
      have haU : a = (Units.mk0 U hUne) ^ 2 := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_mk0]
        exact haL
      rw [haU]
      exact (QuotientGroup.eq_one_iff _).mpr
        ((BSD_SchaeferSqSub_mem_Q _).mpr
          ⟨Units.mk0 U hUne, by rw [pow_two]⟩)
  · exfalso
    apply hzstem
    have hne : BSD_schaeferEmb0_Q (2 * U * V) ≠ 0 := by
      intro hcon
      apply hUV
      have h0 : BSD_schaeferEmb0_Q (2 * U * V)
          = BSD_schaeferEmb0_Q 0 := by
        rw [hcon, map_zero]
      exact BSD_schaeferEmb0_Q.injective h0
    have hzz : z = (BSD_schaeferEmb0_Q
          (a : BSD_SchaeferL_Q)
          - BSD_schaeferEmb0_Q (U ^ 2 - 11 * V ^ 2))
          / BSD_schaeferEmb0_Q (2 * U * V) := by
      rw [eq_div_iff hne]
      have h1 : w ^ 2 = BSD_schaeferEmb0_Q
          (a : BSD_SchaeferL_Q) := hw2
      rw [hsq] at h1
      linear_combination h1
    rw [hzz]
    exact div_mem (sub_mem
      ((AlgHom.mem_fieldRange).mpr
        ⟨(a : BSD_SchaeferL_Q), rfl⟩)
      ((AlgHom.mem_fieldRange).mpr
        ⟨U ^ 2 - 11 * V ^ 2, rfl⟩))
      ((AlgHom.mem_fieldRange).mpr ⟨2 * U * V, rfl⟩)


end Towers.BSD
