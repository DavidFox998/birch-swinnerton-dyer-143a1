import Towers.BSD.BSD_SchaeferEmbedding
import Mathlib.RingTheory.Norm.Basic

/-!
# AT-4: tensor splitting + T1 module identification

Attachment brick AT-4 of 6, SCOPING-ATTACHMENT-2026-12-20.md
§2 T1 + §3 AT-4 (route A), re-fired at a ~1,050 ceiling after
the 450-ceiling stop (measured content 1,043 probe lines).
L ⊗[ℚ] BSD_KbarQ splits over AT-3's three embeddings as
(roots → BSD_KbarQ), factors labelled by the root set; μ₂ of the
tensor algebra; the sign-vector hom E[2] → μ₂, −1 exactly at
embeddings whose root ≠ 4x(T) (AT-1/AT-2), bundled,
G-equivariant and injective, with image exactly ker(N),
N = Algebra.norm on the tensor algebra, both inclusions.
The root-labelling choice (AT-3 bijection) is used throughout
and disclosed; Φ choice-independence is AT-6's statement.

Devices: one `attribute [local instance]` line
(Algebra.TensorProduct.rightAlgebra, a local instance in
Mathlib; the KbarQ-algebra structure on the tensor algebra
does not synthesize without it), three `open Classical in`
lines and four `classical` tactic lines, all instance-supply
(DecidableEq for the Point group law, the sign condition,
Finset literals over the root type, determinant computations).

Honesty lines: model-internal; identification OPEN, B-I1
owed; (KLG)/(GEN₂) OPEN both directions; old abstract Selmer
stands; Φ, δ_alg, closed algSelmer owed; missing arrows 1
(Φ-kernel at B-L4, 80–150; injectivity here is its named
input, the arrow is not claimed); no Sel² = 0 / Ш[2] = 0 claim.
-/

open Polynomial TensorProduct

namespace Towers.BSD

attribute [local instance] Algebra.TensorProduct.rightAlgebra

noncomputable abbrev BSD_SchaeferTensor_Q : Type :=
  TensorProduct ℚ BSD_SchaeferL_Q BSD_KbarQ

noncomputable abbrev BSD_SchaeferRootSet_Q : Type :=
  ↥(BSD_SchaeferCubic_Q.rootSet BSD_KbarQ)

noncomputable def BSD_tensorCommK_Q :
    BSD_SchaeferTensor_Q ≃ₗ[BSD_KbarQ] (TensorProduct ℚ BSD_KbarQ BSD_SchaeferL_Q) where
  toFun := Algebra.TensorProduct.comm ℚ _ _
  map_add' := map_add _
  map_smul' := by
    intro d x
    have e1 : (algebraMap BSD_KbarQ BSD_SchaeferTensor_Q) d = 1 ⊗ₜ[ℚ] d := rfl
    have e2 : (algebraMap BSD_KbarQ
      (TensorProduct ℚ BSD_KbarQ BSD_SchaeferL_Q))
        (RingHom.id BSD_KbarQ d)
        = d ⊗ₜ[ℚ] (1 : BSD_SchaeferL_Q) := rfl
    rw [Algebra.smul_def, Algebra.smul_def, e1, e2, map_mul]
    congr 1
  invFun := (Algebra.TensorProduct.comm ℚ _ _).symm
  left_inv := (Algebra.TensorProduct.comm ℚ _ _).left_inv
  right_inv := (Algebra.TensorProduct.comm ℚ _ _).right_inv

noncomputable instance : Module.Finite BSD_KbarQ BSD_SchaeferTensor_Q :=
  Module.Finite.of_surjective BSD_tensorCommK_Q.symm.toLinearMap
    BSD_tensorCommK_Q.symm.surjective

theorem BSD_tensor_finrank_Q : Module.finrank BSD_KbarQ BSD_SchaeferTensor_Q = 3 := by
  rw [BSD_tensorCommK_Q.finrank_eq]
  have hb := (AdjoinRoot.powerBasis
    BSD_SchaeferCubic_monic_Q.ne_zero).basis.baseChange BSD_KbarQ
  rw [Module.finrank_eq_card_basis hb]
  simp [BSD_SchaeferCubic_natDegree_Q]

noncomputable def BSD_embAt_Q (r : BSD_SchaeferRootSet_Q) :
    BSD_SchaeferL_Q →ₐ[ℚ] BSD_KbarQ :=
  BSD_schaeferEmbEquivRoots_Q.symm r

theorem BSD_embAt_theta_Q (r : BSD_SchaeferRootSet_Q) : BSD_embAt_Q r BSD_SchaeferTheta_Q = r.1 := by
  have h := Equiv.apply_symm_apply BSD_schaeferEmbEquivRoots_Q r
  exact congrArg Subtype.val h

noncomputable def BSD_splitHom_Q : BSD_SchaeferTensor_Q →ₐ[ℚ] (BSD_SchaeferRootSet_Q → BSD_KbarQ) :=
  Algebra.TensorProduct.lift (AlgHom.pi (fun r => BSD_embAt_Q r))
    (AlgHom.pi (fun _ => AlgHom.id ℚ BSD_KbarQ))
    (fun _l _c => mul_comm _ _)

theorem BSD_splitHom_tmul_Q (l : BSD_SchaeferL_Q) (c : BSD_KbarQ)
    (r : BSD_SchaeferRootSet_Q) : BSD_splitHom_Q (l ⊗ₜ[ℚ] c) r = BSD_embAt_Q r l * c := by
  have h : BSD_splitHom_Q (l ⊗ₜ[ℚ] c)
      = (AlgHom.pi (fun r => BSD_embAt_Q r)) l
        * (AlgHom.pi (fun _ => AlgHom.id ℚ BSD_KbarQ)) c :=
    Algebra.TensorProduct.lift_tmul _ _ _ _ _
  rw [h]
  simp [Pi.mul_apply, AlgHom.pi_apply]

theorem BSD_splitHom_algebraMap_Q (c : BSD_KbarQ) :
    BSD_splitHom_Q (algebraMap BSD_KbarQ BSD_SchaeferTensor_Q c)
      = algebraMap BSD_KbarQ (BSD_SchaeferRootSet_Q → BSD_KbarQ) c := by
  show BSD_splitHom_Q (1 ⊗ₜ[ℚ] c) = algebraMap BSD_KbarQ (BSD_SchaeferRootSet_Q → BSD_KbarQ) c
  funext r
  rw [BSD_splitHom_tmul_Q]
  simp [Pi.algebraMap_apply]

noncomputable def BSD_splitAlgHom_Q : BSD_SchaeferTensor_Q →ₐ[BSD_KbarQ] (BSD_SchaeferRootSet_Q → BSD_KbarQ) :=
  { BSD_splitHom_Q.toRingHom with
    commutes' := fun c => BSD_splitHom_algebraMap_Q c }

theorem BSD_splitAlgHom_apply_Q (a : BSD_SchaeferTensor_Q) : BSD_splitAlgHom_Q a = BSD_splitHom_Q a := rfl

theorem BSD_rootPow_indep_Q : LinearIndependent BSD_KbarQ
    (fun i : Fin 3 => fun r : BSD_SchaeferRootSet_Q => r.1 ^ (i : ℕ)) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  classical
  set c : Fin 3 → BSD_KbarQ := fun j => if j ∈ s then g j else 0 with hc
  have hsum : ∑ j, c j • (fun r : BSD_SchaeferRootSet_Q => r.1 ^ (j : ℕ)) = 0 := by
    have h1 : (∑ j, c j • (fun r : BSD_SchaeferRootSet_Q => r.1 ^ (j : ℕ)))
        = ∑ j ∈ s, c j • (fun r : BSD_SchaeferRootSet_Q => r.1 ^ (j : ℕ)) := by
      apply (Finset.sum_subset (Finset.subset_univ s) _).symm
      intro j _ hj
      simp [hc, hj]
    have h2 : (∑ j ∈ s, c j • (fun r : BSD_SchaeferRootSet_Q => r.1 ^ (j : ℕ)))
        = ∑ j ∈ s, g j • (fun r : BSD_SchaeferRootSet_Q => r.1 ^ (j : ℕ)) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [hc, hj]
    rw [h1, h2, hg]
  set p : BSD_KbarQ[X] := ∑ j, C (c j) * X ^ (j : ℕ) with hp
  have heval : ∀ r : BSD_SchaeferRootSet_Q, p.eval r.1 = 0 := by
    intro r
    have h := congrFun hsum r
    rw [hp, Fin.sum_univ_three] at ⊢
    rw [Fin.sum_univ_three] at h
    simp only [Pi.zero_apply, eval_add, eval_mul, eval_C,
      eval_pow, eval_X] at h ⊢
    exact h
  have hdeg : p.natDegree ≤ 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [hp, Fin.sum_univ_three]
    show (C (c 0) * X ^ 0 + C (c 1) * X ^ 1 + C (c 2) * X ^ 2).coeff m = 0
    simp only [coeff_add, coeff_C_mul_X_pow]
    by_cases h0 : m = 0
    · omega
    by_cases h1 : m = 1
    · omega
    by_cases h2 : m = 2
    · omega
    simp [h0, h1, h2]
  have hcard : Fintype.card BSD_SchaeferRootSet_Q = 3 := BSD_rootSet_card_Q
  have hp0 : p = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
      Subtype.val_injective heval (by
        have h2 : p.natDegree < Fintype.card BSD_SchaeferRootSet_Q := by omega
        exact h2)
  have hci : c i = 0 := by
    have h0 : p.coeff 0 = 0 := by rw [hp0]; simp
    have h1 : p.coeff 1 = 0 := by rw [hp0]; simp
    have h2 : p.coeff 2 = 0 := by rw [hp0]; simp
    rw [hp, Fin.sum_univ_three] at h0 h1 h2
    norm_num [coeff_add, coeff_C_mul_X_pow] at h0 h1 h2
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  rw [hc] at hci
  simpa [hi] using hci

/-- BSD_splitAlgHom_Q of the i-th power of θ ⊗ 1 is the root-power function. -/
theorem BSD_split_apply_pow_Q (i : Fin 3) :
    BSD_splitAlgHom_Q ((BSD_SchaeferTheta_Q ⊗ₜ[ℚ] 1) ^ (i : ℕ))
      = fun r : BSD_SchaeferRootSet_Q => r.1 ^ (i : ℕ) := by
  funext r
  rw [map_pow]
  simp [Pi.pow_apply, BSD_splitAlgHom_apply_Q, BSD_splitHom_tmul_Q, BSD_embAt_theta_Q]

theorem BSD_split_surjective_Q : Function.Surjective BSD_splitAlgHom_Q := by
  have hfin : Module.finrank BSD_KbarQ (BSD_SchaeferRootSet_Q → BSD_KbarQ) = 3 := by
    rw [Module.finrank_pi]
    exact BSD_rootSet_card_Q
  have hspan := BSD_rootPow_indep_Q.span_eq_top_of_card_eq_finrank
    (by rw [Fintype.card_fin, hfin])
  have hmem : ∀ i : Fin 3, (fun r : BSD_SchaeferRootSet_Q => r.1 ^ (i : ℕ)) ∈
      LinearMap.range BSD_splitAlgHom_Q.toLinearMap := by
    intro i
    exact ⟨(BSD_SchaeferTheta_Q ⊗ₜ[ℚ] 1) ^ (i : ℕ),
      BSD_split_apply_pow_Q i⟩
  have hrange : LinearMap.range BSD_splitAlgHom_Q.toLinearMap = ⊤ := by
    apply eq_top_iff.mpr
    rw [← hspan]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem)
  have hsurj := LinearMap.range_eq_top.mp hrange
  intro v
  obtain ⟨a, ha⟩ := hsurj v
  exact ⟨a, ha⟩

theorem BSD_split_injective_Q : Function.Injective BSD_splitAlgHom_Q := by
  have hfin : Module.finrank BSD_KbarQ BSD_SchaeferTensor_Q
      = Module.finrank BSD_KbarQ (BSD_SchaeferRootSet_Q → BSD_KbarQ) := by
    rw [BSD_tensor_finrank_Q, Module.finrank_pi]
    exact BSD_rootSet_card_Q.symm
  have hker : LinearMap.ker BSD_splitAlgHom_Q.toLinearMap = ⊥ :=
    (LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank
      hfin).mpr (LinearMap.range_eq_top.mpr BSD_split_surjective_Q)
  have hinj := LinearMap.ker_eq_bot.mp hker
  intro a b hab
  apply hinj
  exact hab

/-- The product splitting: L ⊗[ℚ] KbarQ ≃ₐ[KbarQ] (roots → KbarQ). -/
noncomputable def BSD_tensorSplit_Q :
    BSD_SchaeferTensor_Q ≃ₐ[BSD_KbarQ] (BSD_SchaeferRootSet_Q → BSD_KbarQ) :=
  AlgEquiv.ofBijective BSD_splitAlgHom_Q ⟨BSD_split_injective_Q, BSD_split_surjective_Q⟩

theorem BSD_tensorSplit_apply_Q (a : BSD_SchaeferTensor_Q) :
    BSD_tensorSplit_Q a = BSD_splitHom_Q a := rfl

/-- The norm on the Pi algebra is the product of components. -/
theorem BSD_norm_pi_Q (v : BSD_SchaeferRootSet_Q → BSD_KbarQ) :
    Algebra.norm BSD_KbarQ v = ∏ r, v r := by
  classical
  rw [Algebra.norm_eq_matrix_det (Pi.basisFun BSD_KbarQ BSD_SchaeferRootSet_Q)]
  have hmat : Algebra.leftMulMatrix (Pi.basisFun BSD_KbarQ BSD_SchaeferRootSet_Q) v
      = Matrix.diagonal v := by
    ext i j
    rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
    simp only [Pi.basisFun_repr, Pi.basisFun_apply]
    by_cases hij : i = j
    · subst hij
      simp [Matrix.diagonal]
    · simp [Matrix.diagonal, hij]
  rw [hmat, Matrix.det_diagonal]

/-- The norm on the tensor algebra is the product of the split components. -/
theorem BSD_norm_tensor_Q (a : BSD_SchaeferTensor_Q) :
    Algebra.norm BSD_KbarQ a = ∏ r, BSD_splitAlgHom_Q a r := by
  have hcomp : (algebraMap BSD_KbarQ (BSD_SchaeferRootSet_Q → BSD_KbarQ)).comp
        (RingEquiv.refl BSD_KbarQ : BSD_KbarQ →+* BSD_KbarQ)
      = (BSD_tensorSplit_Q.toRingEquiv : BSD_SchaeferTensor_Q →+* (BSD_SchaeferRootSet_Q → BSD_KbarQ)).comp
        (algebraMap BSD_KbarQ BSD_SchaeferTensor_Q) := by
    apply RingHom.ext
    intro c
    simp [RingHom.comp_apply]
  have e := Algebra.norm_eq_of_equiv_equiv
    (RingEquiv.refl BSD_KbarQ) BSD_tensorSplit_Q.toRingEquiv hcomp a
  rw [BSD_norm_pi_Q] at e
  simpa [BSD_tensorSplit_apply_Q, BSD_splitAlgHom_apply_Q] using e

/-- μ₂ of the tensor algebra: units of square 1. -/
def BSD_mu2Tensor_Q : Subgroup BSD_SchaeferTensor_Qˣ where
  carrier := {u | u ^ 2 = 1}
  one_mem' := one_pow 2
  mul_mem' := fun {a b} ha hb => by
    have ha' : a ^ 2 = 1 := ha
    have hb' : b ^ 2 = 1 := hb
    show (a * b) ^ 2 = 1
    rw [mul_pow, ha', hb', mul_one]
  inv_mem' := fun {a} ha => by
    have ha' : a ^ 2 = 1 := ha
    show (a⁻¹) ^ 2 = 1
    rw [inv_pow, ha', inv_one]

open Classical in
/-- The sign vector of T: 1 at the root 4x(T) (and for T = 0), −1 elsewhere. -/
noncomputable def BSD_signVec_Q (T : BSD_E2_Q) : BSD_SchaeferRootSet_Q → BSD_KbarQ :=
  fun r => if T = 0 ∨ r.1 = 4 * BSD_pointX_Q T.1 then 1 else -1

theorem BSD_signVec_sq_Q (T : BSD_E2_Q) : (BSD_signVec_Q T) ^ 2 = 1 := by
  funext r
  simp only [Pi.pow_apply, Pi.one_apply]
  by_cases h : T = 0 ∨ r.1 = 4 * BSD_pointX_Q T.1 <;>
    simp [BSD_signVec_Q, h]

/-- The sign element of T in the tensor algebra. -/
noncomputable def BSD_signElem_Q (T : BSD_E2_Q) : BSD_SchaeferTensor_Q :=
  BSD_tensorSplit_Q.symm (BSD_signVec_Q T)

theorem BSD_tensorSplit_signElem_Q (T : BSD_E2_Q) :
    BSD_tensorSplit_Q (BSD_signElem_Q T) = BSD_signVec_Q T :=
  AlgEquiv.apply_symm_apply _ _

theorem BSD_signElem_sq_Q (T : BSD_E2_Q) : (BSD_signElem_Q T) ^ 2 = 1 := by
  apply BSD_tensorSplit_Q.injective
  rw [map_pow, BSD_tensorSplit_signElem_Q, map_one]
  exact BSD_signVec_sq_Q T

/-- The sign element as a unit (its own inverse). -/
noncomputable def BSD_signUnit_Q (T : BSD_E2_Q) : BSD_SchaeferTensor_Qˣ :=
  ⟨BSD_signElem_Q T, BSD_signElem_Q T, by rw [← pow_two]; exact BSD_signElem_sq_Q T,
    by rw [← pow_two]; exact BSD_signElem_sq_Q T⟩

theorem BSD_signUnit_sq_Q (T : BSD_E2_Q) : (BSD_signUnit_Q T) ^ 2 = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  exact BSD_signElem_sq_Q T

/-- The sign element as an element of μ₂. -/
noncomputable def BSD_signMu2_Q (T : BSD_E2_Q) : BSD_mu2Tensor_Q :=
  ⟨BSD_signUnit_Q T, BSD_signUnit_sq_Q T⟩

theorem BSD_signVec_zero_Q : BSD_signVec_Q (0 : BSD_E2_Q) = 1 := by
  funext r
  simp [BSD_signVec_Q]

/-- Distinct nonzero 2-torsion points have distinct roots 4x(P), via AT-2's pointOfRoot. -/
theorem BSD_root_ne_of_point_ne_Q (P Q : BSD_E2_Q) (hP : P ≠ 0)
    (hQ : Q ≠ 0) (hPQ : P ≠ Q) :
    4 * BSD_pointX_Q P.1 ≠ 4 * BSD_pointX_Q Q.1 := by
  intro h
  apply hPQ
  apply Subtype.ext
  have ha : Polynomial.aeval (4 * BSD_pointX_Q P.1)
      BSD_SchaeferCubic_Q = 0 :=
    (BSD_pointX_mem_E2_iff_Q P).mp hP
  have e1 := BSD_pointOfRoot_val_eq_Q _ ha P.1 P.2
    (fun hh => hP (Subtype.ext hh)) rfl
  have e2 := BSD_pointOfRoot_val_eq_Q _ ha Q.1 Q.2
    (fun hh => hQ (Subtype.ext hh)) h
  exact e1.symm.trans e2

open Classical in
/-- The three roots labelled by T, U, T + U exhaust the roots of f. -/
theorem BSD_roots_univ_Q (T U : BSD_E2_Q) (hT : T ≠ 0)
    (hU : U ≠ 0) (hTU : T ≠ U) (hsum0 : T + U ≠ 0)
    (a b c : BSD_SchaeferRootSet_Q) (ha : a.1 = 4 * BSD_pointX_Q T.1)
    (hb : b.1 = 4 * BSD_pointX_Q U.1)
    (hc : c.1 = 4 * BSD_pointX_Q (T + U).1) :
    ({a, b, c} : Finset BSD_SchaeferRootSet_Q) = Finset.univ := by
  have hTne : T ≠ T + U := by
    intro h
    apply hU
    have h2 : T + (0 : BSD_E2_Q) = T + U := by
      rw [add_zero]
      exact h
    exact (add_left_cancel_iff.mp h2).symm
  have hUne : U ≠ T + U := by
    intro h
    apply hT
    have h2 : T + U = (0 : BSD_E2_Q) + U := by
      rw [zero_add]
      exact h.symm
    exact add_right_cancel_iff.mp h2
  have hab := BSD_root_ne_of_point_ne_Q T U hT hU hTU
  have hac := BSD_root_ne_of_point_ne_Q T (T + U) hT hsum0 hTne
  have hbc := BSD_root_ne_of_point_ne_Q U (T + U) hU hsum0 hUne
  have hne1 : a ≠ b := fun h =>
    hab (by rw [← ha, ← hb]; exact congrArg Subtype.val h)
  have hne2 : a ≠ c := fun h =>
    hac (by rw [← ha, ← hc]; exact congrArg Subtype.val h)
  have hne3 : b ≠ c := fun h =>
    hbc (by rw [← hb, ← hc]; exact congrArg Subtype.val h)
  apply Finset.eq_univ_of_card
  have hcard3 : Fintype.card BSD_SchaeferRootSet_Q = 3 := BSD_rootSet_card_Q
  rw [hcard3]
  rw [Finset.card_insert_of_notMem
      (by simp [Finset.mem_insert, Finset.mem_singleton,
        hne1, hne2]),
    Finset.card_insert_of_notMem
      (by simp [Finset.mem_singleton, hne3]),
    Finset.card_singleton]

open Classical in
/-- The sign-vector homomorphism law, by finite case analysis at each root. -/
theorem BSD_signVec_add_Q (T U : BSD_E2_Q) :
    BSD_signVec_Q (T + U) = BSD_signVec_Q T * BSD_signVec_Q U := by
  by_cases hT : T = 0
  · subst hT
    funext r
    simp [BSD_signVec_Q, Pi.mul_apply]
  by_cases hU : U = 0
  · subst hU
    funext r
    simp [BSD_signVec_Q, Pi.mul_apply]
  have h2T : (2 : ℕ) • T = 0 := by
    apply Subtype.ext
    simpa using BSD_mem_E2_Q.mp T.2
  have h2U : (2 : ℕ) • U = 0 := by
    apply Subtype.ext
    simpa using BSD_mem_E2_Q.mp U.2
  by_cases hTU : T = U
  · subst hTU
    have hsum : T + T = 0 := by
      rw [← two_nsmul]
      exact h2T
    funext r
    rw [hsum]
    simp only [BSD_signVec_zero_Q, Pi.mul_apply, Pi.one_apply]
    by_cases h : T = 0 ∨ r.1 = 4 * BSD_pointX_Q T.1 <;>
      simp [BSD_signVec_Q, h]
  have hsum0 : T + U ≠ 0 := by
    intro h
    apply hTU
    have hUT : U = -T := eq_neg_of_add_eq_zero_right h
    have hneg : -T = T := by
      have h2 : T + T = 0 := by rw [← two_nsmul]; exact h2T
      exact neg_eq_iff_add_eq_zero.mpr h2
    rw [hUT, hneg]
  have hT1 : T.1 ≠ 0 := fun hh => hT (Subtype.ext hh)
  have hU1 : U.1 ≠ 0 := fun hh => hU (Subtype.ext hh)
  have ha : Polynomial.aeval (4 * BSD_pointX_Q T.1)
      BSD_SchaeferCubic_Q = 0 :=
    (BSD_pointX_mem_E2_iff_Q T).mp hT
  have hb : Polynomial.aeval (4 * BSD_pointX_Q U.1)
      BSD_SchaeferCubic_Q = 0 :=
    (BSD_pointX_mem_E2_iff_Q U).mp hU
  have hc : Polynomial.aeval (4 * BSD_pointX_Q (T + U).1)
      BSD_SchaeferCubic_Q = 0 :=
    (BSD_pointX_mem_E2_iff_Q (T + U)).mp hsum0
  have hab := BSD_root_ne_of_point_ne_Q T U hT hU hTU
  have hTne : T ≠ T + U := by
    intro h
    apply hU
    have h2 : T + (0 : BSD_E2_Q) = T + U := by
      rw [add_zero]
      exact h
    exact (add_left_cancel_iff.mp h2).symm
  have hUne : U ≠ T + U := by
    intro h
    apply hT
    have h2 : T + U = (0 : BSD_E2_Q) + U := by
      rw [zero_add]
      exact h.symm
    exact add_right_cancel_iff.mp h2
  have hac := BSD_root_ne_of_point_ne_Q T (T + U) hT hsum0 hTne
  have hbc := BSD_root_ne_of_point_ne_Q U (T + U) hU hsum0 hUne
  have haS : 4 * BSD_pointX_Q T.1
      ∈ BSD_SchaeferCubic_Q.rootSet BSD_KbarQ :=
    Polynomial.mem_rootSet.mpr
      ⟨BSD_SchaeferCubic_monic_Q.ne_zero, ha⟩
  have hbS : 4 * BSD_pointX_Q U.1
      ∈ BSD_SchaeferCubic_Q.rootSet BSD_KbarQ :=
    Polynomial.mem_rootSet.mpr
      ⟨BSD_SchaeferCubic_monic_Q.ne_zero, hb⟩
  have hcS : 4 * BSD_pointX_Q (T + U).1
      ∈ BSD_SchaeferCubic_Q.rootSet BSD_KbarQ :=
    Polynomial.mem_rootSet.mpr
      ⟨BSD_SchaeferCubic_monic_Q.ne_zero, hc⟩
  have hr : ∀ r : BSD_SchaeferRootSet_Q, r.1 = 4 * BSD_pointX_Q T.1
      ∨ r.1 = 4 * BSD_pointX_Q U.1
      ∨ r.1 = 4 * BSD_pointX_Q (T + U).1 := by
    intro r
    have huniv := BSD_roots_univ_Q T U hT hU hTU hsum0
      ⟨4 * BSD_pointX_Q T.1, haS⟩ ⟨4 * BSD_pointX_Q U.1, hbS⟩
      ⟨4 * BSD_pointX_Q (T + U).1, hcS⟩ rfl rfl rfl
    have hmem : r ∈ ({⟨4 * BSD_pointX_Q T.1, haS⟩,
        ⟨4 * BSD_pointX_Q U.1, hbS⟩,
        ⟨4 * BSD_pointX_Q (T + U).1, hcS⟩} : Finset BSD_SchaeferRootSet_Q) := by
      rw [huniv]
      exact Finset.mem_univ r
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (Or.inl (congrArg Subtype.val h))
    · exact Or.inr (Or.inr (congrArg Subtype.val h))
  funext r
  rcases hr r with h | h | h
  · have c1 : ¬ (T + U = 0 ∨ r.1 = 4 * BSD_pointX_Q (T.1 + U.1)) :=
      fun hh => hh.elim hsum0 (fun hh2 => hac (h.symm.trans (by
        rwa [← AddSubgroup.coe_add BSD_E2_Q T U] at hh2)))
    have c2 : T = 0 ∨ r.1 = 4 * BSD_pointX_Q T.1 := Or.inr h
    have c3 : ¬ (U = 0 ∨ r.1 = 4 * BSD_pointX_Q U.1) :=
      fun hh => hh.elim hU
        (fun hh2 => hab (h.symm.trans hh2))
    simp [BSD_signVec_Q, Pi.mul_apply, c1, c2, c3]
  · have c1 : ¬ (T + U = 0 ∨ r.1 = 4 * BSD_pointX_Q (T.1 + U.1)) :=
      fun hh => hh.elim hsum0 (fun hh2 => hbc (h.symm.trans (by
        rwa [← AddSubgroup.coe_add BSD_E2_Q T U] at hh2)))
    have c2 : ¬ (T = 0 ∨ r.1 = 4 * BSD_pointX_Q T.1) :=
      fun hh => hh.elim hT
        (fun hh2 => (Ne.symm hab) (h.symm.trans hh2))
    have c3 : U = 0 ∨ r.1 = 4 * BSD_pointX_Q U.1 := Or.inr h
    simp [BSD_signVec_Q, Pi.mul_apply, c1, c2, c3]
  · have c1 : T + U = 0 ∨ r.1 = 4 * BSD_pointX_Q (T.1 + U.1) :=
      Or.inr (by
        rwa [← AddSubgroup.coe_add BSD_E2_Q T U])
    have c2 : ¬ (T = 0 ∨ r.1 = 4 * BSD_pointX_Q T.1) :=
      fun hh => hh.elim hT
        (fun hh2 => (Ne.symm hac) (h.symm.trans hh2))
    have c3 : ¬ (U = 0 ∨ r.1 = 4 * BSD_pointX_Q U.1) :=
      fun hh => hh.elim hU
        (fun hh2 => (Ne.symm hbc) (h.symm.trans hh2))
    simp [BSD_signVec_Q, Pi.mul_apply, c1, c2, c3]

/-- The Galois action on the root labels. -/
def BSD_rootAct_Q (τ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ) (r : BSD_SchaeferRootSet_Q) : BSD_SchaeferRootSet_Q :=
  ⟨τ r.1, by
    have h := (Polynomial.mem_rootSet.mp r.2).2
    have h2 : Polynomial.aeval (τ r.1) BSD_SchaeferCubic_Q
        = τ (Polynomial.aeval r.1 BSD_SchaeferCubic_Q) :=
      Polynomial.aeval_algHom_apply τ r.1 BSD_SchaeferCubic_Q
    exact Polynomial.mem_rootSet.mpr
      ⟨BSD_SchaeferCubic_monic_Q.ne_zero, by
        rw [h2, h, map_zero]⟩⟩

theorem BSD_rootAct_val_Q (τ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ) (r : BSD_SchaeferRootSet_Q) :
    (BSD_rootAct_Q τ r).1 = τ r.1 := rfl

/-- The Galois action on the tensor algebra: identity on L, σ on KbarQ. -/
noncomputable def BSD_tensorAct_Q (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ) :
    BSD_SchaeferTensor_Q →ₐ[ℚ] BSD_SchaeferTensor_Q :=
  Algebra.TensorProduct.map (AlgHom.id ℚ BSD_SchaeferL_Q)
    σ.toAlgHom

theorem BSD_tensorAct_tmul_Q (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)
    (l : BSD_SchaeferL_Q) (c : BSD_KbarQ) :
    BSD_tensorAct_Q σ (l ⊗ₜ[ℚ] c) = l ⊗ₜ[ℚ] σ c :=
  Algebra.TensorProduct.map_tmul _ _ _ _

/-- The Galois action on the Pi algebra: permute factors, apply σ componentwise. -/
noncomputable def BSD_piAct_Q (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ) :
    (BSD_SchaeferRootSet_Q → BSD_KbarQ) → (BSD_SchaeferRootSet_Q → BSD_KbarQ) :=
  fun v r => σ (v (BSD_rootAct_Q σ.symm r))

theorem BSD_embAt_rootAct_Q (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)
    (r : BSD_SchaeferRootSet_Q) :
    BSD_embAt_Q (BSD_rootAct_Q σ r)
      = σ.toAlgHom.comp (BSD_embAt_Q r) := by
  have hinj : Function.Injective BSD_schaeferEmbEquivRoots_Q :=
    BSD_schaeferEmbEquivRoots_Q.injective
  apply hinj
  apply Subtype.ext
  show BSD_embAt_Q (BSD_rootAct_Q σ r) BSD_SchaeferTheta_Q
      = σ (BSD_embAt_Q r BSD_SchaeferTheta_Q)
  rw [BSD_embAt_theta_Q, BSD_embAt_theta_Q, BSD_rootAct_val_Q]

/-- The splitting intertwines the two Galois actions. -/
theorem BSD_split_intertwine_Q (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)
    (a : BSD_SchaeferTensor_Q) :
    BSD_splitHom_Q (BSD_tensorAct_Q σ a) = BSD_piAct_Q σ (BSD_splitHom_Q a) := by
  induction a using TensorProduct.inductionOn with
  | tmul l c =>
    funext r
    rw [BSD_tensorAct_tmul_Q]
    show BSD_splitHom_Q (l ⊗ₜ[ℚ] σ c) r
        = σ (BSD_splitHom_Q (l ⊗ₜ[ℚ] c) (BSD_rootAct_Q σ.symm r))
    rw [BSD_splitHom_tmul_Q, BSD_splitHom_tmul_Q, BSD_embAt_rootAct_Q σ.symm r]
    simp [AlgHom.comp_apply, map_mul]
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    funext r
    simp [BSD_piAct_Q, Pi.add_apply, map_add]

/-- The sign vector is Galois-equivariant. -/
theorem BSD_signVec_galois_Q (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)
    (T : BSD_E2_Q) :
    BSD_signVec_Q (BSD_galoisActionE2_Q σ T)
      = BSD_piAct_Q σ (BSD_signVec_Q T) := by
  have hcomp : BSD_galoisActionE2_Q σ.symm
      (BSD_galoisActionE2_Q σ T) = T := by
    rw [BSD_galoisActionE2_Q_mul]
    have h1 : σ.symm * σ = 1 := by
      apply AlgEquiv.ext
      intro x
      simp [AlgEquiv.mul_apply]
    rw [h1, BSD_galoisActionE2_Q_one]
  have hT0 : (BSD_galoisActionE2_Q σ T = 0) ↔ T = 0 := by
    constructor
    · intro h
      have h2 := congrArg (BSD_galoisActionE2_Q σ.symm) h
      rw [map_zero, hcomp] at h2
      exact h2
    · intro h
      rw [h, map_zero]
  have hx : BSD_pointX_Q (BSD_galoisActionE2_Q σ T).1
      = σ (BSD_pointX_Q T.1) :=
    BSD_pointX_galois_Q σ T.1
  have hr : ∀ r : BSD_SchaeferRootSet_Q,
      (r.1 = 4 * BSD_pointX_Q (BSD_galoisActionE2_Q σ T).1)
      ↔ ((BSD_rootAct_Q σ.symm r).1 = 4 * BSD_pointX_Q T.1) := by
    intro r
    rw [hx, BSD_rootAct_val_Q]
    constructor
    · intro h
      have h2 := congrArg σ.symm h
      rw [map_mul] at h2
      have h4 : σ.symm (4 : BSD_KbarQ) = 4 := map_ofNat _ _
      rw [h4, AlgEquiv.symm_apply_apply] at h2
      exact h2
    · intro h
      have h2 := congrArg σ h
      rw [map_mul] at h2
      have h4 : σ (4 : BSD_KbarQ) = 4 := map_ofNat _ _
      rw [h4, AlgEquiv.apply_symm_apply] at h2
      exact h2
  funext r
  simp only [BSD_signVec_Q, BSD_piAct_Q]
  by_cases h : T = 0 ∨ (BSD_rootAct_Q σ.symm r).1
      = 4 * BSD_pointX_Q T.1
  · have h' : BSD_galoisActionE2_Q σ T = 0
        ∨ r.1 = 4 * BSD_pointX_Q (BSD_galoisActionE2_Q σ T).1 :=
      h.elim (fun hT => Or.inl (hT0.mpr hT))
        (fun hr' => Or.inr ((hr r).mpr hr'))
    simp [h', h]
  · have h' : ¬ (BSD_galoisActionE2_Q σ T = 0
        ∨ r.1 = 4 * BSD_pointX_Q (BSD_galoisActionE2_Q σ T).1) :=
      fun hh => h (hh.elim (fun hT => Or.inl (hT0.mp hT))
        (fun hr' => Or.inr ((hr r).mp hr')))
    simp [h', h]

theorem BSD_splitAlgHom_eq_tensorSplit_Q (a : BSD_SchaeferTensor_Q) :
    BSD_splitAlgHom_Q a = BSD_tensorSplit_Q a :=
  (BSD_splitAlgHom_apply_Q a).trans (BSD_tensorSplit_apply_Q a).symm

theorem BSD_signMu2_one_Q : BSD_signMu2_Q (0 : BSD_E2_Q) = 1 := by
  apply Subtype.ext
  apply Units.ext
  show BSD_signElem_Q (0 : BSD_E2_Q) = 1
  apply BSD_tensorSplit_Q.injective
  rw [BSD_tensorSplit_signElem_Q, BSD_signVec_zero_Q, map_one]

theorem BSD_signMu2_mul_Q (T U : BSD_E2_Q) :
    BSD_signMu2_Q (T + U) = BSD_signMu2_Q T * BSD_signMu2_Q U := by
  apply Subtype.ext
  apply Units.ext
  show BSD_signElem_Q (T + U) = BSD_signElem_Q T * BSD_signElem_Q U
  apply BSD_tensorSplit_Q.injective
  rw [BSD_tensorSplit_signElem_Q, map_mul, BSD_tensorSplit_signElem_Q, BSD_tensorSplit_signElem_Q]
  exact BSD_signVec_add_Q T U

/-- The sign homomorphism E[2] →+ μ₂ in the house Additive form. -/
noncomputable def BSD_signHom_Q : BSD_E2_Q →+ Additive BSD_mu2Tensor_Q where
  toFun := fun T => Additive.ofMul (BSD_signMu2_Q T)
  map_zero' := by
    show Additive.ofMul (BSD_signMu2_Q (0 : BSD_E2_Q))
      = Additive.ofMul 1
    rw [BSD_signMu2_one_Q]
  map_add' := by
    intro T U
    show Additive.ofMul (BSD_signMu2_Q (T + U))
      = Additive.ofMul (BSD_signMu2_Q T * BSD_signMu2_Q U)
    rw [BSD_signMu2_mul_Q]

theorem BSD_signMu2_sq_Q (T : BSD_E2_Q) : (BSD_signMu2_Q T) ^ 2 = 1 := by
  apply Subtype.ext
  show ((BSD_signMu2_Q T).1) ^ 2 = 1
  exact (BSD_signMu2_Q T).2

/-- The norm on μ₂: the restriction of the tensor algebra norm. -/
noncomputable def BSD_normMu2_Q : BSD_mu2Tensor_Q →* BSD_KbarQ where
  toFun := fun u => Algebra.norm BSD_KbarQ ((u : BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
  map_one' := by simp
  map_mul' := by
    intro a b
    simp [map_mul]

theorem BSD_normMu2_signMu2_Q (T : BSD_E2_Q) :
    BSD_normMu2_Q (BSD_signMu2_Q T) = Algebra.norm BSD_KbarQ (BSD_signElem_Q T) :=
  rfl

/-- The sign vector of a nonzero point takes the value −1 at some root. -/
theorem BSD_signMu2_eq_one_Q (T : BSD_E2_Q) (hT : BSD_signMu2_Q T = 1) :
    T = 0 := by
  by_contra hT0
  have hval : BSD_signElem_Q T = 1 := by
    have h1 : BSD_signUnit_Q T = 1 := by
      have h2 := congrArg Subtype.val hT
      exact h2
    have h3 := congrArg Units.val h1
    exact h3
  have hvec : BSD_signVec_Q T = 1 := by
    have h4 : BSD_tensorSplit_Q (BSD_signElem_Q T) = BSD_tensorSplit_Q 1 := by
      rw [hval]
    rw [BSD_tensorSplit_signElem_Q, map_one] at h4
    exact h4
  have ha : Polynomial.aeval (4 * BSD_pointX_Q T.1)
      BSD_SchaeferCubic_Q = 0 :=
    (BSD_pointX_mem_E2_iff_Q T).mp hT0
  have haS : 4 * BSD_pointX_Q T.1
      ∈ BSD_SchaeferCubic_Q.rootSet BSD_KbarQ :=
    Polynomial.mem_rootSet.mpr
      ⟨BSD_SchaeferCubic_monic_Q.ne_zero, ha⟩
  obtain ⟨r, hr⟩ := Fintype.exists_ne_of_one_lt_card
    (α := BSD_SchaeferRootSet_Q) (by
      have hcard : Fintype.card BSD_SchaeferRootSet_Q = 3 := BSD_rootSet_card_Q
      omega)
    ⟨4 * BSD_pointX_Q T.1, haS⟩
  have hr1 : r.1 ≠ 4 * BSD_pointX_Q T.1 :=
    fun hh => hr (Subtype.ext hh)
  have hcomp : BSD_signVec_Q T r = -1 := by
    simp [BSD_signVec_Q, hT0, hr1]
  have h1 : BSD_signVec_Q T r = 1 := by
    rw [hvec]
    rfl
  rw [hcomp] at h1
  have h4 := congrArg (· + 1) h1
  rw [neg_add_cancel] at h4
  have h5 : (2 : BSD_KbarQ) = 0 := by
    rw [show (2 : BSD_KbarQ) = 1 + 1 from one_add_one_eq_two.symm]
    exact h4.symm
  exact two_ne_zero h5

theorem BSD_signHom_injective_Q : Function.Injective BSD_signHom_Q := by
  intro T U h
  have h1 : BSD_signMu2_Q T = BSD_signMu2_Q U :=
    EquivLike.injective Additive.ofMul h
  have hneg : -U = U := by
    have h2U : (2 : ℕ) • U = 0 := by
      apply Subtype.ext
      simpa using BSD_mem_E2_Q.mp U.2
    have h2 : U + U = 0 := by
      rw [← two_nsmul]
      exact h2U
    exact neg_eq_iff_add_eq_zero.mpr h2
  have hTU : T + U = 0 := by
    apply BSD_signMu2_eq_one_Q
    rw [BSD_signMu2_mul_Q, h1, ← pow_two]
    exact BSD_signMu2_sq_Q U
  have hT : T = -U := eq_neg_of_add_eq_zero_left hTU
  rw [hT, hneg]

/-- The sign element lies in ker(N): its component product is (+1)(−1)(−1). -/
theorem BSD_signMu2_mem_ker_Q (T : BSD_E2_Q) :
    BSD_signMu2_Q T ∈ MonoidHom.ker BSD_normMu2_Q := by
  classical
  rw [MonoidHom.mem_ker, BSD_normMu2_signMu2_Q, BSD_norm_tensor_Q]
  have hsplit : BSD_splitAlgHom_Q (BSD_signElem_Q T) = BSD_signVec_Q T :=
    (BSD_splitAlgHom_eq_tensorSplit_Q _).trans (BSD_tensorSplit_signElem_Q T)
  rw [hsplit]
  by_cases hT : T = 0
  · rw [hT, BSD_signVec_zero_Q]
    simp
  · obtain ⟨U, hU, hTU⟩ : ∃ U : BSD_E2_Q, U ≠ 0 ∧ U ≠ T := by
      by_contra hcon
      push Not at hcon
      have hle : Fintype.card BSD_E2_Q ≤ 2 := by
        have hsub : (Finset.univ : Finset BSD_E2_Q)
            ⊆ {0, T} := by
          intro x _
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases eq_or_ne x 0 with h | h
          · exact Or.inl h
          · exact Or.inr (hcon x h)
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_univ] at h1
        have h2 : ({0, T} : Finset BSD_E2_Q).card = 2 := by
          rw [Finset.card_insert_of_notMem
            (by simp [Finset.mem_singleton, Ne.symm hT]),
            Finset.card_singleton]
        rw [h2] at h1
        exact h1
      rw [BSD_E2_card_Q] at hle
      norm_num at hle
    have hsum0 : T + U ≠ 0 := by
      intro h
      apply hTU
      have hUT : U = -T := eq_neg_of_add_eq_zero_right h
      have h2T : (2 : ℕ) • T = 0 := by
        apply Subtype.ext
        simpa using BSD_mem_E2_Q.mp T.2
      have hneg : -T = T :=
        neg_eq_iff_add_eq_zero.mpr (by
          rw [← two_nsmul]; exact h2T)
      rw [hUT, hneg]
    have ha : Polynomial.aeval (4 * BSD_pointX_Q T.1)
        BSD_SchaeferCubic_Q = 0 :=
      (BSD_pointX_mem_E2_iff_Q T).mp hT
    have hb : Polynomial.aeval (4 * BSD_pointX_Q U.1)
        BSD_SchaeferCubic_Q = 0 :=
      (BSD_pointX_mem_E2_iff_Q U).mp hU
    have hc : Polynomial.aeval (4 * BSD_pointX_Q (T + U).1)
        BSD_SchaeferCubic_Q = 0 :=
      (BSD_pointX_mem_E2_iff_Q (T + U)).mp hsum0
    have haS : 4 * BSD_pointX_Q T.1
        ∈ BSD_SchaeferCubic_Q.rootSet BSD_KbarQ :=
      Polynomial.mem_rootSet.mpr
        ⟨BSD_SchaeferCubic_monic_Q.ne_zero, ha⟩
    have hbS : 4 * BSD_pointX_Q U.1
        ∈ BSD_SchaeferCubic_Q.rootSet BSD_KbarQ :=
      Polynomial.mem_rootSet.mpr
        ⟨BSD_SchaeferCubic_monic_Q.ne_zero, hb⟩
    have hcS : 4 * BSD_pointX_Q (T + U).1
        ∈ BSD_SchaeferCubic_Q.rootSet BSD_KbarQ :=
      Polynomial.mem_rootSet.mpr
        ⟨BSD_SchaeferCubic_monic_Q.ne_zero, hc⟩
    have huniv := BSD_roots_univ_Q T U hT hU (Ne.symm hTU) hsum0
      ⟨4 * BSD_pointX_Q T.1, haS⟩ ⟨4 * BSD_pointX_Q U.1, hbS⟩
      ⟨4 * BSD_pointX_Q (T + U).1, hcS⟩ rfl rfl rfl
    rw [← huniv]
    have hab := BSD_root_ne_of_point_ne_Q T U hT hU (Ne.symm hTU)
    have hTne : T ≠ T + U := by
      intro h
      apply hU
      have h2 : T + (0 : BSD_E2_Q) = T + U := by
        rw [add_zero]
        exact h
      exact (add_left_cancel_iff.mp h2).symm
    have hUne : U ≠ T + U := by
      intro h
      apply hT
      have h2 : T + U = (0 : BSD_E2_Q) + U := by
        rw [zero_add]
        exact h.symm
      exact add_right_cancel_iff.mp h2
    have hac := BSD_root_ne_of_point_ne_Q T (T + U) hT hsum0 hTne
    have hbc := BSD_root_ne_of_point_ne_Q U (T + U) hU hsum0 hUne
    have hne1 : (⟨4 * BSD_pointX_Q T.1, haS⟩ : BSD_SchaeferRootSet_Q)
        ≠ ⟨4 * BSD_pointX_Q U.1, hbS⟩ :=
      fun h => hab (congrArg Subtype.val h)
    have hne2 : (⟨4 * BSD_pointX_Q T.1, haS⟩ : BSD_SchaeferRootSet_Q)
        ≠ ⟨4 * BSD_pointX_Q (T + U).1, hcS⟩ :=
      fun h => hac (congrArg Subtype.val h)
    have hne3 : (⟨4 * BSD_pointX_Q U.1, hbS⟩ : BSD_SchaeferRootSet_Q)
        ≠ ⟨4 * BSD_pointX_Q (T + U).1, hcS⟩ :=
      fun h => hbc (congrArg Subtype.val h)
    have hne2' : BSD_pointX_Q T.1 ≠ BSD_pointX_Q (T.1 + U.1) := by
      intro hh
      apply hac
      have hcc : (T + U).1 = T.1 + U.1 :=
        AddSubgroup.coe_add BSD_E2_Q T U
      rw [hcc, hh]
    have hne3' : BSD_pointX_Q U.1 ≠ BSD_pointX_Q (T.1 + U.1) := by
      intro hh
      apply hbc
      have hcc : (T + U).1 = T.1 + U.1 :=
        AddSubgroup.coe_add BSD_E2_Q T U
      rw [hcc, hh]
    have hne3'' : BSD_pointX_Q (T.1 + U.1)
        ≠ BSD_pointX_Q T.1 := by
      intro hh
      apply Ne.symm hac
      have hcc : (T + U).1 = T.1 + U.1 :=
        AddSubgroup.coe_add BSD_E2_Q T U
      rw [hcc, hh]
    rw [Finset.prod_insert
        (by simp [Finset.mem_insert, Finset.mem_singleton,
          hne1, hne2']),
      Finset.prod_insert
        (by simp [Finset.mem_singleton, hne3']),
      Finset.prod_singleton]
    have v1 : BSD_signVec_Q T ⟨4 * BSD_pointX_Q T.1, haS⟩ = 1 := by
      simp [BSD_signVec_Q]
    have v2 : BSD_signVec_Q T ⟨4 * BSD_pointX_Q U.1, hbS⟩ = -1 := by
      simp [BSD_signVec_Q, hT, Ne.symm hab]
    have v3 : BSD_signVec_Q T ⟨4 * BSD_pointX_Q (T + U).1, hcS⟩
        = -1 := by
      simp [BSD_signVec_Q, hT, hne3'']
    rw [v1, v2, v3]
    norm_num

/-- Every norm-one element of μ₂ is a sign element: the component case analysis. -/
theorem BSD_exists_signMu2_of_mem_ker_Q (u : BSD_mu2Tensor_Q)
    (hu : u ∈ MonoidHom.ker BSD_normMu2_Q) :
    ∃ T : BSD_E2_Q, BSD_signMu2_Q T = u := by
  classical
  have hnorm : Algebra.norm BSD_KbarQ ((u : BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q) = 1 :=
    MonoidHom.mem_ker.mp hu
  have hsq1 : ((u : BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q) ^ 2 = 1 := by
    have h1 : (u.1 : BSD_SchaeferTensor_Qˣ) ^ 2 = 1 := u.2
    have h2 := congrArg Units.val h1
    rwa [Units.val_pow_eq_pow_val, Units.val_one] at h2
  set v : BSD_SchaeferRootSet_Q → BSD_KbarQ := BSD_tensorSplit_Q ((u : BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
    with hv
  have hv2 : v ^ 2 = 1 := by
    rw [hv, ← map_pow, hsq1, map_one]
  have hcomp : ∀ r : BSD_SchaeferRootSet_Q, v r = 1 ∨ v r = -1 := by
    intro r
    apply sq_eq_one_iff.mp
    have h := congrFun hv2 r
    simpa [Pi.pow_apply] using h
  have hprod : ∏ r, v r = 1 := by
    have e : ∏ r, v r
        = ∏ r, BSD_splitAlgHom_Q ((u : BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q) r :=
      Finset.prod_congr rfl
        (fun r _ => congrFun
          (BSD_splitAlgHom_eq_tensorSplit_Q _).symm r)
    rw [e, ← BSD_norm_tensor_Q, hnorm]
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : BSD_E2_Q, T₀ ≠ 0 := by
    obtain ⟨x, hx⟩ := Fintype.exists_ne_of_one_lt_card
      (α := BSD_E2_Q) (by
        have hcard : Fintype.card BSD_E2_Q = 4 := BSD_E2_card_Q
        omega) (0 : BSD_E2_Q)
    exact ⟨x, hx⟩
  obtain ⟨U₀, hU₀, hUT⟩ :
      ∃ U₀ : BSD_E2_Q, U₀ ≠ 0 ∧ U₀ ≠ T₀ := by
    by_contra hcon
    push Not at hcon
    have hle : Fintype.card BSD_E2_Q ≤ 2 := by
      have hsub : (Finset.univ : Finset BSD_E2_Q)
          ⊆ {0, T₀} := by
        intro x _
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases eq_or_ne x 0 with h | h
        · exact Or.inl h
        · exact Or.inr (hcon x h)
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_univ] at h1
      have h2 : ({0, T₀} : Finset BSD_E2_Q).card = 2 := by
        rw [Finset.card_insert_of_notMem
          (by simp [Finset.mem_singleton, Ne.symm hT₀]),
          Finset.card_singleton]
      rw [h2] at h1
      exact h1
    rw [BSD_E2_card_Q] at hle
    norm_num at hle
  have hsum0 : T₀ + U₀ ≠ 0 := by
    intro h
    apply hUT
    have hUT' : U₀ = -T₀ := eq_neg_of_add_eq_zero_right h
    have h2T₀ : (2 : ℕ) • T₀ = 0 := by
      apply Subtype.ext
      simpa using BSD_mem_E2_Q.mp T₀.2
    have hneg : -T₀ = T₀ :=
      neg_eq_iff_add_eq_zero.mpr (by
        rw [← two_nsmul]; exact h2T₀)
    rw [hUT', hneg]
  have ha₀ : Polynomial.aeval (4 * BSD_pointX_Q T₀.1)
      BSD_SchaeferCubic_Q = 0 :=
    (BSD_pointX_mem_E2_iff_Q T₀).mp hT₀
  have hb₀ : Polynomial.aeval (4 * BSD_pointX_Q U₀.1)
      BSD_SchaeferCubic_Q = 0 :=
    (BSD_pointX_mem_E2_iff_Q U₀).mp hU₀
  have hc₀ : Polynomial.aeval (4 * BSD_pointX_Q (T₀ + U₀).1)
      BSD_SchaeferCubic_Q = 0 :=
    (BSD_pointX_mem_E2_iff_Q (T₀ + U₀)).mp hsum0
  have haS₀ : 4 * BSD_pointX_Q T₀.1
      ∈ BSD_SchaeferCubic_Q.rootSet BSD_KbarQ :=
    Polynomial.mem_rootSet.mpr
      ⟨BSD_SchaeferCubic_monic_Q.ne_zero, ha₀⟩
  have hbS₀ : 4 * BSD_pointX_Q U₀.1
      ∈ BSD_SchaeferCubic_Q.rootSet BSD_KbarQ :=
    Polynomial.mem_rootSet.mpr
      ⟨BSD_SchaeferCubic_monic_Q.ne_zero, hb₀⟩
  have hcS₀ : 4 * BSD_pointX_Q (T₀ + U₀).1
      ∈ BSD_SchaeferCubic_Q.rootSet BSD_KbarQ :=
    Polynomial.mem_rootSet.mpr
      ⟨BSD_SchaeferCubic_monic_Q.ne_zero, hc₀⟩
  set r₁ : BSD_SchaeferRootSet_Q := ⟨4 * BSD_pointX_Q T₀.1, haS₀⟩ with hr₁def
  set r₂ : BSD_SchaeferRootSet_Q := ⟨4 * BSD_pointX_Q U₀.1, hbS₀⟩ with hr₂def
  set r₃ : BSD_SchaeferRootSet_Q := ⟨4 * BSD_pointX_Q (T₀ + U₀).1, hcS₀⟩
    with hr₃def
  have hr₁ : r₁.1 = 4 * BSD_pointX_Q T₀.1 := rfl
  have hr₂ : r₂.1 = 4 * BSD_pointX_Q U₀.1 := rfl
  have hr₃ : r₃.1 = 4 * BSD_pointX_Q (T₀ + U₀).1 := rfl
  have huniv := BSD_roots_univ_Q T₀ U₀ hT₀ hU₀ (Ne.symm hUT) hsum0
    r₁ r₂ r₃ hr₁ hr₂ hr₃
  have hab₀ := BSD_root_ne_of_point_ne_Q T₀ U₀ hT₀ hU₀ (Ne.symm hUT)
  have hTne₀ : T₀ ≠ T₀ + U₀ := by
    intro h
    apply hU₀
    have h2 : T₀ + (0 : BSD_E2_Q) = T₀ + U₀ := by
      rw [add_zero]
      exact h
    exact (add_left_cancel_iff.mp h2).symm
  have hUne₀ : U₀ ≠ T₀ + U₀ := by
    intro h
    apply hT₀
    have h2 : T₀ + U₀ = (0 : BSD_E2_Q) + U₀ := by
      rw [zero_add]
      exact h.symm
    exact add_right_cancel_iff.mp h2
  have hac₀ := BSD_root_ne_of_point_ne_Q T₀ (T₀ + U₀) hT₀ hsum0
    hTne₀
  have hbc₀ := BSD_root_ne_of_point_ne_Q U₀ (T₀ + U₀) hU₀ hsum0
    hUne₀
  have hxac1 : BSD_pointX_Q (T₀.1 + U₀.1)
      ≠ BSD_pointX_Q T₀.1 := by
    intro hh
    apply Ne.symm hac₀
    have hcc : (T₀ + U₀).1 = T₀.1 + U₀.1 :=
      AddSubgroup.coe_add BSD_E2_Q T₀ U₀
    rw [hcc, hh]
  have hxbc1 : BSD_pointX_Q (T₀.1 + U₀.1)
      ≠ BSD_pointX_Q U₀.1 := by
    intro hh
    apply Ne.symm hbc₀
    have hcc : (T₀ + U₀).1 = T₀.1 + U₀.1 :=
      AddSubgroup.coe_add BSD_E2_Q T₀ U₀
    rw [hcc, hh]
  have hne1 : r₁ ≠ r₂ :=
    fun h => hab₀ (congrArg Subtype.val h)
  have hne2 : r₁ ≠ r₃ :=
    fun h => hac₀ (congrArg Subtype.val h)
  have hne3 : r₂ ≠ r₃ :=
    fun h => hbc₀ (congrArg Subtype.val h)
  have hprod3 : v r₁ * (v r₂ * v r₃) = 1 := by
    have h := hprod
    rw [← huniv] at h
    rwa [Finset.prod_insert
        (by simp [Finset.mem_insert, Finset.mem_singleton,
          hne1, hne2]),
      Finset.prod_insert
        (by simp [Finset.mem_singleton, hne3]),
      Finset.prod_singleton] at h
  have key : ∀ (T : BSD_E2_Q) (w₁ w₂ w₃ : BSD_KbarQ),
      BSD_signVec_Q T r₁ = w₁ → BSD_signVec_Q T r₂ = w₂ →
      BSD_signVec_Q T r₃ = w₃ → v r₁ = w₁ → v r₂ = w₂ →
      v r₃ = w₃ → BSD_signMu2_Q T = u := by
    intro T w₁ w₂ w₃ h₁ h₂ h₃ e₁ e₂ e₃
    apply Subtype.ext
    apply Units.ext
    show BSD_signElem_Q T = ((u : BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
    apply BSD_tensorSplit_Q.injective
    rw [BSD_tensorSplit_signElem_Q]
    funext r
    have hmem : r ∈ ({r₁, r₂, r₃} : Finset BSD_SchaeferRootSet_Q) := by
      rw [huniv]
      exact Finset.mem_univ r
    simp only [Finset.mem_insert, Finset.mem_singleton]
      at hmem
    rcases hmem with h | h | h
    · rw [h]
      show BSD_signVec_Q T r₁ = v r₁
      rw [h₁, e₁]
    · rw [h]
      show BSD_signVec_Q T r₂ = v r₂
      rw [h₂, e₂]
    · rw [h]
      show BSD_signVec_Q T r₃ = v r₃
      rw [h₃, e₃]
  rcases hcomp r₁ with e1 | e1 <;>
    rcases hcomp r₂ with e2 | e2 <;>
    rcases hcomp r₃ with e3 | e3 <;>
    rw [e1, e2, e3] at hprod3
  · exact ⟨0, key 0 1 1 1 (by simp [BSD_signVec_zero_Q])
      (by simp [BSD_signVec_zero_Q]) (by simp [BSD_signVec_zero_Q])
      e1 e2 e3⟩
  · exfalso
    norm_num at hprod3
  · exfalso
    norm_num at hprod3
  · exact ⟨T₀, key T₀ 1 (-1) (-1) (by simp [BSD_signVec_Q, hr₁])
      (by simp [BSD_signVec_Q, hr₂, hT₀, Ne.symm hab₀])
      (by simp [BSD_signVec_Q, hr₃, hT₀, hxac1])
      e1 e2 e3⟩
  · exfalso
    norm_num at hprod3
  · exact ⟨U₀, key U₀ (-1) 1 (-1)
      (by simp [BSD_signVec_Q, hr₁, hU₀, hab₀])
      (by simp [BSD_signVec_Q, hr₂])
      (by simp [BSD_signVec_Q, hr₃, hU₀, hxbc1])
      e1 e2 e3⟩
  · exact ⟨T₀ + U₀, key (T₀ + U₀) (-1) (-1) 1
      (by simp [BSD_signVec_Q, hr₁, hsum0, Ne.symm hxac1])
      (by simp [BSD_signVec_Q, hr₂, hsum0, Ne.symm hxbc1])
      (by simp [BSD_signVec_Q, hr₃])
      e1 e2 e3⟩
  · exfalso
    norm_num at hprod3

/-- The image of the sign homomorphism is exactly ker(N) on μ₂. -/
theorem BSD_signMu2_range_eq_ker_Q (u : BSD_mu2Tensor_Q) :
    (∃ T : BSD_E2_Q, BSD_signMu2_Q T = u)
      ↔ u ∈ MonoidHom.ker BSD_normMu2_Q :=
  ⟨fun ⟨T, hT⟩ => hT ▸ BSD_signMu2_mem_ker_Q T,
    fun hu => BSD_exists_signMu2_of_mem_ker_Q u hu⟩

end Towers.BSD
