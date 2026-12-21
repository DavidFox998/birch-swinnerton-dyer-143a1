import Mathlib.RingTheory.Norm.Transitivity
import Towers.BSD.BSD_SchaeferContAssembly
import Towers.BSD.BSD_SchaeferSelmer

open Polynomial TensorProduct

attribute [local instance]
  Algebra.TensorProduct.rightAlgebra

namespace Towers.BSD

/-- The product of the sign vector over the three roots
    is 1: for T = 0 every value is 1; for T ≠ 0 exactly
    one root is 4x(T), so exactly two values are -1. -/
theorem BSD_signVec_prod_Q (T : BSD_E2_Q) :
    ∏ r : BSD_SchaeferRootSet_Q, BSD_signVec_Q T r
      = 1 := by
  classical
  by_cases hT : T = 0
  · subst hT
    apply Finset.prod_eq_one
    intro r _
    have h := congrFun BSD_signVec_zero_Q r
    simpa using h
  · have hroot : (4 * BSD_pointX_Q T.1) ∈
        BSD_SchaeferCubic_Q.rootSet BSD_KbarQ := by
      rw [Polynomial.mem_rootSet_of_ne
        BSD_SchaeferCubic_monic_Q.ne_zero]
      exact (BSD_pointX_mem_E2_iff_Q T).mp hT
    set rT : BSD_SchaeferRootSet_Q :=
      ⟨4 * BSD_pointX_Q T.1, hroot⟩ with hrT
    have hval : ∀ r : BSD_SchaeferRootSet_Q,
        BSD_signVec_Q T r
          = if r = rT then 1 else -1 := by
      intro r
      show (if T = 0 ∨ r.1 = 4 * BSD_pointX_Q T.1
        then (1 : BSD_KbarQ) else -1) = _
      by_cases hr : r.1 = 4 * BSD_pointX_Q T.1
      · have hrr : r = rT := Subtype.ext hr
        rw [if_pos hrr, if_pos (Or.inr hr)]
      · have hrr : r ≠ rT :=
          fun hh => hr (congrArg Subtype.val hh)
        rw [if_neg hrr,
          if_neg (fun h => h.elim hT hr)]
    have hcard : (Finset.univ.erase rT).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ rT),
        Finset.card_univ, BSD_rootSet_card_Q]
    calc ∏ r : BSD_SchaeferRootSet_Q, BSD_signVec_Q T r
        = ∏ r : BSD_SchaeferRootSet_Q,
            (if r = rT then (1 : BSD_KbarQ) else -1) :=
          Finset.prod_congr rfl (fun r _ => hval r)
      _ = (if rT = rT then (1 : BSD_KbarQ) else -1)
            * ∏ r ∈ Finset.univ.erase rT,
              (if r = rT then (1 : BSD_KbarQ) else -1) :=
          (Finset.mul_prod_erase Finset.univ _
            (Finset.mem_univ rT)).symm
      _ = ∏ r ∈ Finset.univ.erase rT, (-1 : BSD_KbarQ) := by
          rw [if_pos rfl, one_mul]
          apply Finset.prod_congr rfl
          intro r hr
          rw [Finset.mem_erase] at hr
          rw [if_neg hr.1]
      _ = 1 := by
          rw [Finset.prod_const, hcard]
          norm_num

/-- **D1-G, the global-origin assembly**: a global
    continuous class's (T1)-class is Kummer over Fix. -/
theorem BSD_assembly_cont_norm_Q
    (f : BSD_cocycleSubgroupContE2_Q) :
    ∃ a : BSD_SchaeferL_Qˣ, BSD_kummerDeltaFix_Q
      (BSD_SchaeferClassOf_Q a) = BSD_T1_Q f.1
      ∧ BSD_SchaeferNormSq_Q (BSD_SchaeferClassOf_Q a)
        = 1 := by
  set s₀ : BSD_SchaeferRootSet_Q := ⟨BSD_schaeferRoot0_Q,
    (Polynomial.mem_rootSet_of_ne
      BSD_SchaeferCubic_monic_Q.ne_zero).mpr
      BSD_schaeferRoot0_spec_Q⟩ with hs₀def
  obtain ⟨B₀, hB₀, hstab'⟩ := BSD_exists_stab_eigen_Q f s₀
  have htrans : ∀ s : BSD_SchaeferRootSet_Q,
      ∃ τ : BSD_galoisGroup_Q, BSD_rootAct_Q τ s₀ = s := by
    intro s
    have hmin : ∀ r : BSD_SchaeferRootSet_Q,
        minpoly ℚ r.1 = BSD_SchaeferCubic_Q := fun r =>
      (minpoly.eq_of_irreducible_of_monic
        BSD_SchaeferCubic_irreducible_Q ((Polynomial.mem_rootSet_of_ne
          BSD_SchaeferCubic_monic_Q.ne_zero).mp r.2)
        BSD_SchaeferCubic_monic_Q).symm
    have hconj : IsConjRoot ℚ s₀.1 s.1 :=
      (hmin s₀).trans (hmin s).symm
    obtain ⟨τ, hτ⟩ := hconj.exists_algEquiv
    refine ⟨τ.symm, Subtype.ext ?_⟩
    show τ.symm s₀.1 = s.1
    rw [← hτ, AlgEquiv.symm_apply_apply]
  let b : BSD_SchaeferRootSet_Q → BSD_KbarQ := fun s =>
    (Classical.choose (htrans s)) B₀ * (BSD_signVec_Q
      (f.1.1 (Classical.choose (htrans s))) (BSD_rootAct_Q
        (Classical.choose (htrans s)) s₀))⁻¹
  have hb : ∀ s : BSD_SchaeferRootSet_Q, b s
      = (Classical.choose (htrans s)) B₀ * (BSD_signVec_Q
          (f.1.1 (Classical.choose (htrans s))) (BSD_rootAct_Q
            (Classical.choose (htrans s)) s₀))⁻¹ := fun s => rfl
  have hbchoice : ∀ s : BSD_SchaeferRootSet_Q,
      BSD_rootAct_Q (Classical.choose (htrans s)) s₀ = s :=
    fun s => Classical.choose_spec (htrans s)
  have hbne : ∀ s : BSD_SchaeferRootSet_Q, b s ≠ 0 := by
    intro s
    rw [hb]
    apply mul_ne_zero
    · exact fun hh => hB₀ (by
        have h4 := congrArg
          (Classical.choose (htrans s)).symm hh
        rwa [AlgEquiv.symm_apply_apply, map_zero] at h4)
    · exact inv_ne_zero (fun hx => by
        rcases BSD_signVec_eq_one_or_neg_Q _ _ with h1 | h1 <;>
          rw [h1] at hx <;> norm_num at hx)
  have hbindep : ∀ (τ : BSD_galoisGroup_Q)
      (s : BSD_SchaeferRootSet_Q), BSD_rootAct_Q τ s₀ = s →
      τ B₀ * (BSD_signVec_Q (f.1.1 τ)
        (BSD_rootAct_Q τ s₀))⁻¹ = b s := by
    intro τ s hτs
    set τ₀ := Classical.choose (htrans s) with hτ₀def
    set h : BSD_galoisGroup_Q := τ₀⁻¹ * τ with hhdef
    have hhmem : h ∈ BSD_rootStab_Q s₀ := by
      show BSD_rootAct_Q (τ₀⁻¹ * τ) s₀ = s₀
      rw [BSD_rootAct_mul_Q, hτs, ← hbchoice s,
        ← BSD_rootAct_mul_Q, inv_mul_cancel,
        BSD_rootAct_one_Q]
    have hhmem' : BSD_rootAct_Q h s₀ = s₀ := hhmem
    have hτdec : τ = τ₀ * h := by
      rw [hhdef, ← mul_assoc, mul_inv_cancel, one_mul]
    have hcs : BSD_signVec_Q (f.1.1 τ)
          (BSD_rootAct_Q τ s₀)
        = BSD_signVec_Q (f.1.1 τ₀) (BSD_rootAct_Q τ₀ s₀)
          * BSD_signVec_Q (f.1.1 h) s₀ := by
      have hA := BSD_signVec_twist_Q f.1 τ₀ h s₀
      rw [BSD_rootAct_mul_Q, hhmem', ← hτdec] at hA
      rw [hbchoice s] at hA
      rw [hτs, hbchoice s]
      exact hA
    have hτB : τ B₀
        = (BSD_signVec_Q (f.1.1 h) s₀)⁻¹ * τ₀ B₀ := by
      have hh := hstab' h hhmem
      calc τ B₀ = τ₀ (h B₀) := by
            rw [hτdec, AlgEquiv.mul_apply]
        _ = (BSD_signVec_Q (f.1.1 h) s₀)⁻¹ * τ₀ B₀ := by
            rw [hh, map_mul, map_inv₀, BSD_signVec_fixed_Q]
    have hsqh : (BSD_signVec_Q (f.1.1 h) s₀) ^ 2 = 1 :=
      BSD_signVec_sq_apply_Q _ _
    have hι : (BSD_signVec_Q (f.1.1 h) s₀)⁻¹
        = BSD_signVec_Q (f.1.1 h) s₀ :=
      inv_eq_of_mul_eq_one_left (by
        rw [← pow_two]; exact hsqh)
    rw [hcs, hτB, mul_inv, hb, hι]
    linear_combination (τ₀ B₀ * (BSD_signVec_Q (f.1.1 τ₀)
      (BSD_rootAct_Q τ₀ s₀))⁻¹) * hsqh
  have hmain : ∀ (σ : BSD_galoisGroup_Q)
      (r : BSD_SchaeferRootSet_Q),
      σ (b (BSD_rootAct_Q σ.symm r))
        = BSD_signVec_Q (f.1.1 σ) r * b r := by
    intro σ r
    set τ_r := Classical.choose (htrans r) with hτrdef
    set cs : BSD_KbarQ := BSD_signVec_Q (f.1.1 (σ.symm * τ_r))
      (BSD_rootAct_Q (σ.symm * τ_r) s₀) with hcsdef
    have hspec_r : BSD_rootAct_Q τ_r s₀ = r :=
      Classical.choose_spec (htrans r)
    have hστ : σ * (σ.symm * τ_r) = τ_r := by
      show σ * (σ⁻¹ * τ_r) = τ_r; group
    have hA : BSD_signVec_Q (f.1.1 τ_r)
          (BSD_rootAct_Q τ_r s₀)
        = BSD_signVec_Q (f.1.1 σ) (BSD_rootAct_Q τ_r s₀)
          * cs := by
      have h := BSD_signVec_twist_Q f.1 σ (σ.symm * τ_r) s₀
      rwa [hστ] at h
    have hside : BSD_rootAct_Q (σ.symm * τ_r) s₀
        = BSD_rootAct_Q σ.symm r := by
      rw [BSD_rootAct_mul_Q, hspec_r]
    have h2 := hbindep (σ.symm * τ_r)
      (BSD_rootAct_Q σ.symm r) hside
    have hbr : b r = τ_r B₀ * (BSD_signVec_Q (f.1.1 τ_r)
        (BSD_rootAct_Q τ_r s₀))⁻¹ :=
      (hbindep τ_r r hspec_r).symm
    have hsq2 : (BSD_signVec_Q (f.1.1 σ) r) ^ 2 = 1 :=
      BSD_signVec_sq_apply_Q _ _
    have hι : (BSD_signVec_Q (f.1.1 σ) r)⁻¹
        = BSD_signVec_Q (f.1.1 σ) r :=
      inv_eq_of_mul_eq_one_left (by
        rw [← pow_two]; exact hsq2)
    calc σ (b (BSD_rootAct_Q σ.symm r))
        = σ ((σ.symm * τ_r) B₀ * cs⁻¹) := by
          rw [h2]
      _ = τ_r B₀ * cs⁻¹ := by
          rw [map_mul, map_inv₀, BSD_signVec_fixed_Q,
            ← AlgEquiv.mul_apply, hστ]
      _ = BSD_signVec_Q (f.1.1 σ) r * b r := by
          rw [hbr, hA, hspec_r, mul_inv, hι]
          linear_combination (-(τ_r B₀ * cs⁻¹)) * hsq2
  let β : BSD_SchaeferTensor_Q := BSD_tensorSplit_Q.symm b
  have hβdef : β = BSD_tensorSplit_Q.symm b := rfl
  have hβ : ∀ σ : BSD_galoisGroup_Q,
      BSD_tensorAct_Q σ β
        = BSD_signElem_Q (f.1.1 σ) * β := by
    intro σ
    apply BSD_tensorSplit_Q.injective
    rw [BSD_tensorSplit_apply_Q, BSD_split_intertwine_Q,
      ← BSD_tensorSplit_apply_Q, hβdef,
      AlgEquiv.apply_symm_apply, map_mul,
      BSD_tensorSplit_signElem_Q,
      AlgEquiv.apply_symm_apply]
    funext r
    exact hmain σ r
  let β' : BSD_SchaeferTensor_Q :=
    BSD_tensorSplit_Q.symm (fun s => (b s)⁻¹)
  have hβ'def : β' = BSD_tensorSplit_Q.symm
      (fun s => (b s)⁻¹) := rfl
  have hββ' : β * β' = 1 := by
    apply BSD_tensorSplit_Q.injective
    rw [hβdef, hβ'def, map_mul, AlgEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply, map_one]
    funext s
    rw [Pi.mul_apply, Pi.one_apply]
    exact mul_inv_cancel₀ (hbne s)
  let βᵤ : BSD_SchaeferTensor_Qˣ :=
    ⟨β, β', hββ', by rw [mul_comm]; exact hββ'⟩
  have hβᵤval : (βᵤ : BSD_SchaeferTensor_Q) = β := rfl
  have htrivU : ∀ σ : BSD_galoisGroup_Q,
      BSD_tensorActUnits_Q σ βᵤ
        = (BSD_signMu2_Q (f.1.1 σ)).1 * βᵤ := by
    intro σ
    apply Units.ext
    show BSD_tensorAct_Q σ β = BSD_signElem_Q (f.1.1 σ) * β
    exact hβ σ
  have hsign : ∀ T : BSD_E2_Q,
      (BSD_signMu2_Q T).1 ^ 2 = 1 :=
    fun T => BSD_signUnit_sq_Q T
  have hsqinv : ∀ σ : BSD_galoisGroup_Q,
      BSD_tensorAct_Q σ ((βᵤ : BSD_SchaeferTensor_Q) ^ 2)
        = (βᵤ : BSD_SchaeferTensor_Q) ^ 2 := by
    intro σ
    have h2 : BSD_tensorActUnits_Q σ (βᵤ ^ 2) = βᵤ ^ 2 := by
      rw [map_pow, htrivU σ, mul_pow, hsign, one_mul]
    have h3 := congrArg (fun u : BSD_SchaeferTensor_Qˣ =>
      (u : BSD_SchaeferTensor_Q)) h2
    rwa [BSD_tensorActUnits_apply_Q,
      Units.val_pow_eq_pow_val] at h3
  obtain ⟨d, hd⟩ := BSD_tensorFixed_Q
    ((βᵤ : BSD_SchaeferTensor_Q) ^ 2) hsqinv
  have hdne : d ≠ 0 := by
    intro hd0
    have h8 : (BSD_tensorSplit_Q
          ((βᵤ : BSD_SchaeferTensor_Q) ^ 2)) s₀
        = BSD_embAt_Q s₀ d := by
      rw [hd, BSD_tensorSplit_apply_Q,
        BSD_splitHom_tmul_Q, mul_one]
    rw [hd0, map_zero] at h8
    rw [map_pow, hβᵤval, hβdef,
      AlgEquiv.apply_symm_apply, Pi.pow_apply] at h8
    exact pow_ne_zero 2 (hbne s₀) h8
  set a : BSD_SchaeferL_Qˣ := Units.mk0 d hdne with hadef
  have hdiag : BSD_diagUnit_Q a = βᵤ ^ 2 := by
    apply Units.ext
    rw [BSD_diagUnit_val_Q]
    show d ⊗ₜ[ℚ] (1 : BSD_KbarQ)
      = ((βᵤ ^ 2 : BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
    rw [Units.val_pow_eq_pow_val]
    exact hd.symm
  refine ⟨a, ?_, ?_⟩
  rw [BSD_kummerDeltaFix_apply_Q]
  show BSD_H1Mu2Fix_mk'_Q (BSD_tensorKummerCocycleOfFix_Q a
      (BSD_kummerRoot_Q a) (BSD_kummerRoot_sq_Q a)) = BSD_T1_Q f.1
  rw [BSD_kummerClassMu2Fix_indep_Q a (BSD_kummerRoot_Q a)
    βᵤ (BSD_kummerRoot_sq_Q a) hdiag.symm]
  show BSD_H1Mu2Fix_mk'_Q (BSD_tensorKummerCocycleOfFix_Q a
      βᵤ hdiag.symm) = BSD_H1Mu2Fix_mk'_Q (BSD_inclCocycleFix_Q
        (BSD_extractedHom_Q f.1))
  congr 1
  apply Subtype.ext
  funext σ
  rw [BSD_inclCocycleFix_extracted_apply_Q]
  apply Subtype.ext
  show BSD_tensorActUnits_Q σ.1 βᵤ * βᵤ⁻¹
    = (BSD_signMu2_Q (f.1.1 σ.1)).1
  rw [htrivU σ.1, mul_assoc, mul_inv_cancel, mul_one]

  -- The norm conclusion: N(a) is a square in ℚ.
  have hemb : ∀ r : BSD_SchaeferRootSet_Q,
      BSD_embAt_Q r d = (b r) ^ 2 := by
    intro r
    have h2 : BSD_splitHom_Q
          ((βᵤ : BSD_SchaeferTensor_Q) ^ 2) r
        = (b r) ^ 2 := by
      rw [← BSD_tensorSplit_apply_Q, map_pow, hβᵤval,
        hβdef, AlgEquiv.apply_symm_apply, Pi.pow_apply]
    have h3 : BSD_splitHom_Q (d ⊗ₜ[ℚ] (1 : BSD_KbarQ)) r
        = (b r) ^ 2 := by
      rw [← hd]
      exact h2
    rwa [BSD_splitHom_tmul_Q, mul_one] at h3
  have hprod : ∀ σ : BSD_galoisGroup_Q,
      σ (∏ r, b r) = ∏ r, b r := by
    intro σ
    calc σ (∏ r, b r) = ∏ r, σ (b r) :=
          map_prod σ b Finset.univ
      _ = ∏ r, σ (b (BSD_rootAct_Q σ.symm r)) :=
          (Equiv.prod_comp
            ⟨BSD_rootAct_Q σ.symm, BSD_rootAct_Q σ,
              fun r => by
                show BSD_rootAct_Q σ
                  (BSD_rootAct_Q σ.symm r) = r
                rw [← BSD_rootAct_mul_Q]
                show BSD_rootAct_Q (σ * σ⁻¹) r = r
                rw [mul_inv_cancel, BSD_rootAct_one_Q],
              fun r => by
                show BSD_rootAct_Q σ.symm
                  (BSD_rootAct_Q σ r) = r
                rw [← BSD_rootAct_mul_Q]
                show BSD_rootAct_Q (σ⁻¹ * σ) r = r
                rw [inv_mul_cancel, BSD_rootAct_one_Q]⟩
            (fun r => σ (b r))).symm
      _ = ∏ r, (BSD_signVec_Q (f.1.1 σ) r * b r) :=
          Finset.prod_congr rfl (fun r _ => hmain σ r)
      _ = (∏ r, BSD_signVec_Q (f.1.1 σ) r) * ∏ r, b r :=
          Finset.prod_mul_distrib
      _ = ∏ r, b r := by rw [BSD_signVec_prod_Q, one_mul]
  obtain ⟨q, hq, hq0⟩ : ∃ q : ℚ,
      algebraMap ℚ BSD_KbarQ q = ∏ r, b r ∧ q ≠ 0 := by
    have hmem : (∏ r, b r) ∈ IntermediateField.fixedField
        (⊤ : Subgroup BSD_galoisGroup_Q) := by
      rw [IntermediateField.mem_fixedField_iff]
      exact fun σ _ => hprod σ
    have htop : IntermediateField.fixedField
        (⊤ : Subgroup BSD_galoisGroup_Q) = ⊥ := by
      apply le_antisymm _ bot_le
      intro x hx
      rw [IntermediateField.mem_fixedField_iff] at hx
      by_contra hxq
      have hint : IsIntegral ℚ x :=
        (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
      have hcard : Fintype.card
            ↥((minpoly ℚ x).rootSet BSD_KbarQ)
          = (minpoly ℚ x).natDegree :=
        Polynomial.card_rootSet_eq_natDegree
          (minpoly.irreducible hint).separable
          (IsAlgClosed.splits _)
      have hxroot : x ∈ (minpoly ℚ x).rootSet
          BSD_KbarQ := by
        rw [Polynomial.mem_rootSet_of_ne
          (minpoly.ne_zero hint)]
        exact minpoly.aeval ℚ x
      by_cases hdeg : (minpoly ℚ x).natDegree = 1
      · have hform : (minpoly ℚ x).map
              (algebraMap ℚ BSD_KbarQ)
            = Polynomial.X - Polynomial.C x := by
          apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
            (Polynomial.monic_X_sub_C x)
            ((minpoly.monic hint).map _) _ _
          · rw [Polynomial.dvd_iff_isRoot]
            show Polynomial.IsRoot
              ((minpoly ℚ x).map (algebraMap ℚ BSD_KbarQ)) x
            rw [Polynomial.IsRoot.def, Polynomial.eval_map,
              ← Polynomial.aeval_def]
            exact minpoly.aeval ℚ x
          · rw [Polynomial.natDegree_map, hdeg,
              Polynomial.natDegree_X_sub_C]
        have hc0 : algebraMap ℚ BSD_KbarQ
            ((minpoly ℚ x).coeff 0) = -x := by
          have h := congrArg (fun p : Polynomial
            BSD_KbarQ => p.coeff 0) hform
          rw [Polynomial.coeff_map] at h
          exact h.trans (by
            simp [Polynomial.coeff_sub, Polynomial.coeff_X,
              Polynomial.coeff_C])
        apply hxq
        rw [IntermediateField.mem_bot]
        refine ⟨-(minpoly ℚ x).coeff 0, ?_⟩
        rw [map_neg, hc0, neg_neg]
      · have hdeg2 : 2 ≤ (minpoly ℚ x).natDegree := by
          have hpos : 0 < Fintype.card
              ↥((minpoly ℚ x).rootSet BSD_KbarQ) :=
            Fintype.card_pos_iff.mpr ⟨⟨x, hxroot⟩⟩
          omega
        obtain ⟨y, hy, hyx⟩ : ∃ y ∈ (minpoly ℚ x).rootSet
            BSD_KbarQ, y ≠ x := by
          by_contra hcon
          push_neg at hcon
          have hle : Fintype.card
              ↥((minpoly ℚ x).rootSet BSD_KbarQ) ≤ 1 :=
            Fintype.card_le_one_iff.mpr (fun y z =>
              Subtype.ext (by
                have hy1 := hcon y.1 y.2
                have hz1 := hcon z.1 z.2
                rw [hy1, hz1]))
          omega
        have hconj : IsConjRoot ℚ x y := by
          show minpoly ℚ x = minpoly ℚ y
          have hyint : IsIntegral ℚ y :=
            (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
          have hyeval : Polynomial.aeval y
              (minpoly ℚ x) = 0 := by
            rwa [Polynomial.mem_rootSet_of_ne
              (minpoly.ne_zero hint)] at hy
          exact minpoly.eq_of_irreducible_of_monic
            (minpoly.irreducible hint) hyeval
            (minpoly.monic hint)
        obtain ⟨σ, hσ⟩ := hconj.exists_algEquiv
        have hfix := hx σ (Subgroup.mem_top σ)
        exact hyx (σ.injective (by rw [hσ, hfix]))
    rw [htop, IntermediateField.mem_bot] at hmem
    obtain ⟨q, hq⟩ := hmem
    refine ⟨q, hq, fun hq0 => ?_⟩
    rw [hq0, map_zero] at hq
    exact (Finset.prod_ne_zero_iff.mpr
      (fun r _ => hbne r)) hq.symm
  have hnorm : BSD_SchaeferNormUnit_Q a
      = Units.mk0 q hq0 * Units.mk0 q hq0 := by
    apply Units.ext
    show (BSD_SchaeferNormUnit_Q a : ℚ) = q * q
    apply (algebraMap ℚ BSD_KbarQ).injective
    show algebraMap ℚ BSD_KbarQ
        (BSD_SchaeferNormUnit_Q a : ℚ)
      = algebraMap ℚ BSD_KbarQ (q * q)
    rw [BSD_SchaeferNormUnit_apply_Q, map_mul, hq]
    have h2 : algebraMap ℚ BSD_KbarQ
        (Algebra.norm ℚ (a : BSD_SchaeferL_Q))
        = ∏ r, BSD_embAt_Q r (a : BSD_SchaeferL_Q) := by
      letI := minpoly.AlgHom.fintype ℚ BSD_SchaeferL_Q
        BSD_KbarQ
      have hpoint : ∀ σ : BSD_SchaeferL_Q →ₐ[ℚ]
          BSD_KbarQ, σ (a : BSD_SchaeferL_Q)
            = BSD_embAt_Q (BSD_schaeferEmbEquivRoots_Q σ)
              (a : BSD_SchaeferL_Q) := fun σ => by
        show σ (a : BSD_SchaeferL_Q)
          = (BSD_schaeferEmbEquivRoots_Q.symm
              (BSD_schaeferEmbEquivRoots_Q σ))
            (a : BSD_SchaeferL_Q)
        rw [Equiv.symm_apply_apply]
      rw [Algebra.norm_eq_prod_embeddings,
        Finset.prod_congr rfl (fun σ _ => hpoint σ)]
      exact Equiv.prod_comp BSD_schaeferEmbEquivRoots_Q
        (fun r => BSD_embAt_Q r (a : BSD_SchaeferL_Q))
    rw [h2]
    have had : (a : BSD_SchaeferL_Q) = d := rfl
    rw [had]
    simp only [hemb]
    rw [Finset.prod_pow, pow_two]
  rw [BSD_SchaeferNormSq_mk_Q,
    QuotientGroup.eq_one_iff,
    BSD_SchaeferSqSubRat_mem_Q]
  exact ⟨Units.mk0 q hq0, hnorm.symm⟩

end Towers.BSD
