import Towers.BSD.BSD_SchaeferKStepEta
import Towers.BSD.BSD_SchaeferKStepDelta
import Towers.BSD.BSD_SchaeferLiftQuad
import Towers.BSD.BSD_SchaeferPhiKernelData
import Towers.BSD.BSD_SchaeferKummerEval

namespace Towers.BSD

open Polynomial TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-! # (K), η-half bridge + (K) assembly

The η-half of (K) (READOUT-RECORD-2026-12-24 §R1-η.5
step (2), resume point §R1-η.6 (i)–(iv)): for a square
class `x` with `N x = 1` and `δ_{Fix⊓D} x = 1` at a
place `𝔮`, conclude `BSD_resSq_Q 𝔮 x`.

Route (in-model form of the §R1-η computation, whose
banked verdict is η = 0 at both primes): the input
package (a6421e2) gives an invariant square root `γ`
of `a₀ ⊗ₜ 1` with components `w r`, `(w r)² = ι_r a₀`.
For `σ` in the relative decomposition group at `L`:

* `σ` fixes `r₀` (it fixes `L ∋ ι₀θ` pointwise);
* if `σ` fixes `r₁` too, its root action is trivial,
  so `σ ∈ Fix ⊓ D` and equivariance fixes `w r₀`;
* if `σ` swaps `r₁, r₂`, then `σ² ∈ Fix ⊓ D`, so
  `σ²` fixes `w r₁`, forcing the two sibling signs of
  `σ` to agree; the product `w r₀ · w r₁ · w r₂` has
  square `N(a₀) ∈ ℚˣ²` (the `N x = 1` hypothesis), so
  it lies in `ℚ`, is fixed by `σ`, and the sign of `σ`
  at `r₀` is `+1`.

Hence every `σ ∈ RelD` fixes `w r₀`, representative
alignment (iv) transports this to the chosen root of
`ι₀ (classRep x)`, i.e. `BSD_splitsAt_Q 𝔮 x`, and
`BSD_resSq_of_splitsAt_Q` (ec5fa0a) closes. The four
banked pieces map: (i) = RelD/`Fix` root-fixing
(landed: KummerEval, `BSD_fix_rootAct_Q`); (ii) = the
root-action dichotomy + `BSD_mem_Fix_of_rootAct_eq_Q`
(landed) — no `S₃`-image computation is needed, since
no swap element has to be produced: the sign argument
runs on the given `σ` itself; (iii) = the sign
exclusion above (the model transport of §R1-η.4: the
norm relation kills the bad sign); (iv) =
representative alignment into `splitsAt`.

## Honesty lines

Model-internal. (A-gen)'s bare form is FALSE in
general and is not used. No finiteness / Sel² = 0 /
Ш[2] = 0 claim. (BRIDGE) never consumed. -/

/-- Evaluation at the chosen root `r₀` is the chosen
    embedding `ι₀`. -/
theorem BSD_embAt_root0OfEmb_Q :
    BSD_embAt_Q BSD_root0OfEmb_Q = BSD_schaeferEmb0_Q := by
  show BSD_schaeferEmbEquivRoots_Q.symm
      (BSD_schaeferEmbEquivRoots_Q BSD_schaeferEmb0_Q)
    = BSD_schaeferEmb0_Q
  exact Equiv.symm_apply_apply _ _

set_option linter.style.haveILetI false in
/-- The product of the three embeddings of `a` is the
    norm, mapped into `ℚ̄`. -/
theorem BSD_prod_embAt_Q (a : BSD_SchaeferL_Q) :
    ∏ r : BSD_SchaeferRootSet_Q, BSD_embAt_Q r a
      = algebraMap ℚ BSD_KbarQ (Algebra.norm ℚ a) := by
  letI := minpoly.AlgHom.fintype ℚ BSD_SchaeferL_Q
    BSD_KbarQ
  rw [Algebra.norm_eq_prod_embeddings ℚ BSD_KbarQ]
  exact Fintype.prod_equiv BSD_schaeferEmbEquivRoots_Q.symm
    (fun r => BSD_embAt_Q r a) (fun φ => φ a) (fun r => rfl)

/-- A global automorphism whose root action is the
    identity function lies in `Fix`. -/
theorem BSD_mem_Fix_of_rootAct_eq_id_Q
    (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)
    (h : BSD_rootAct_Q σ = BSD_rootAct_Q 1) :
    σ ∈ BSD_FixSubgroup_Q := by
  have h2 := BSD_mem_Fix_of_rootAct_eq_Q h
  simpa using h2

/-- An element of the relative decomposition group at
    `L` fixes the chosen root `r₀ = ι₀ θ`. -/
theorem BSD_rootAct_root0OfEmb_of_mem_decompGroupRel_Q
    (𝔮 : BSD_PlaceQ) (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)
    (hσ : σ ∈ BSD_decompGroupRel_Q 𝔮 BSD_Lfield_Q) :
    BSD_rootAct_Q σ BSD_root0OfEmb_Q
      = BSD_root0OfEmb_Q := by
  obtain ⟨-, hfix⟩ :=
    (BSD_mem_decompGroupRel_Q 𝔮 BSD_Lfield_Q σ).mp hσ
  apply Subtype.ext
  rw [BSD_rootAct_val_Q, BSD_root0OfEmb_val_Q]
  apply hfix
  rw [BSD_Lfield_Q]
  exact AlgHom.mem_fieldRange.mpr ⟨BSD_SchaeferTheta_Q, rfl⟩

/-- An element of the relative decomposition group at
    `L` fixes every `ι₀`-value. -/
theorem BSD_apply_emb0_of_mem_decompGroupRel_Q
    (𝔮 : BSD_PlaceQ) (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)
    (hσ : σ ∈ BSD_decompGroupRel_Q 𝔮 BSD_Lfield_Q)
    (y : BSD_SchaeferL_Q) :
    σ (BSD_schaeferEmb0_Q y) = BSD_schaeferEmb0_Q y := by
  obtain ⟨-, hfix⟩ :=
    (BSD_mem_decompGroupRel_Q 𝔮 BSD_Lfield_Q σ).mp hσ
  apply hfix
  rw [BSD_Lfield_Q]
  exact AlgHom.mem_fieldRange.mpr ⟨y, rfl⟩

/-- **The product step**: if the sibling signs of `σ`
    agree (their product is `+1`), then `σ` fixes
    `w r₀`: the product `w r₀ · w r₁ · w r₂` lies in
    `ℚ` (its square is the norm of `a₀`, a rational
    square since `N[a₀] = 1`), hence is fixed by `σ`,
    and the sign at `r₀` is read off. -/
theorem BSD_splitHom_root0_of_product_Q
    (a₀ : BSD_SchaeferL_Qˣ)
    (hN : BSD_SchaeferNormSq_Q (BSD_SchaeferClassOf_Q a₀)
      = 1)
    (γ : BSD_SchaeferTensor_Qˣ)
    (hγ2 : γ ^ 2 = BSD_diagUnit_Q a₀)
    (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)
    {r₁ r₂ : BSD_SchaeferRootSet_Q}
    (h01 : BSD_root0OfEmb_Q ≠ r₁)
    (h02 : BSD_root0OfEmb_Q ≠ r₂)
    (h12 : r₁ ≠ r₂)
    (hmem : ∀ r : BSD_SchaeferRootSet_Q,
      r = BSD_root0OfEmb_Q ∨ r = r₁ ∨ r = r₂)
    (hsq0 : σ (BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
          BSD_root0OfEmb_Q)
        = BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
            BSD_root0OfEmb_Q
      ∨ σ (BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
            BSD_root0OfEmb_Q)
          = - BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
              BSD_root0OfEmb_Q)
    (hprod : σ (BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
          r₁)
        * σ (BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
            r₂)
        = BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q) r₁
          * BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q) r₂)
    (hwne : ∀ r : BSD_SchaeferRootSet_Q,
      BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q) r ≠ 0) :
    σ (BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
        BSD_root0OfEmb_Q)
      = BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
          BSD_root0OfEmb_Q := by
  classical
  have hw2 : ∀ r : BSD_SchaeferRootSet_Q,
      (BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q) r) ^ 2
        = BSD_embAt_Q r (a₀ : BSD_SchaeferL_Q) :=
    fun r => BSD_splitHom_invariant_sqrt_sq_Q a₀ γ hγ2 r
  obtain ⟨q, -, hq⟩ : ∃ q : ℚ, q ≠ 0
      ∧ Algebra.norm ℚ (a₀ : BSD_SchaeferL_Q) = q ^ 2 := by
    have hN' := hN
    rw [BSD_SchaeferNormSq_mk_Q, QuotientGroup.eq_one_iff,
      BSD_SchaeferSqSubRat_mem_Q] at hN'
    obtain ⟨v, hv⟩ := hN'
    refine ⟨(v : ℚ), Units.ne_zero v, ?_⟩
    have h1 : (BSD_SchaeferNormUnit_Q a₀ : ℚ)
        = (v : ℚ) * (v : ℚ) := by
      rw [← hv]
      rfl
    rw [BSD_SchaeferNormUnit_apply_Q] at h1
    rw [h1, pow_two]
  have hprod3 : ∀ g : BSD_SchaeferRootSet_Q → BSD_KbarQ,
      ∏ r, g r = g BSD_root0OfEmb_Q * g r₁ * g r₂ := by
    intro g
    have huniv : ({BSD_root0OfEmb_Q, r₁, r₂} :
        Finset BSD_SchaeferRootSet_Q) = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro r
      rcases hmem r with h | h | h <;> simp [h]
    rw [← huniv,
      Finset.prod_insert (by
        simp [Finset.mem_insert, Finset.mem_singleton,
          h01, h02]),
      Finset.prod_insert (by
        simp [Finset.mem_singleton, h12]),
      Finset.prod_singleton, mul_assoc]
  -- the product of the three components, squared
  have hP2 : (BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
        BSD_root0OfEmb_Q
      * BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q) r₁
      * BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q) r₂) ^ 2
      = (algebraMap ℚ BSD_KbarQ q) ^ 2 := by
    have e1 : (BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
          BSD_root0OfEmb_Q
        * BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q) r₁
        * BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q) r₂) ^ 2
        = ∏ r, BSD_embAt_Q r (a₀ : BSD_SchaeferL_Q) := by
      rw [hprod3 (fun r => BSD_embAt_Q r
        (a₀ : BSD_SchaeferL_Q)), ← hw2 BSD_root0OfEmb_Q,
        ← hw2 r₁, ← hw2 r₂]
      ring
    rw [e1, BSD_prod_embAt_Q, hq, map_pow]
  have hP : BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
        BSD_root0OfEmb_Q
      * BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q) r₁
      * BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q) r₂
      = algebraMap ℚ BSD_KbarQ q
    ∨ BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
        BSD_root0OfEmb_Q
      * BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q) r₁
      * BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q) r₂
      = - algebraMap ℚ BSD_KbarQ q :=
    sq_eq_sq_iff_eq_or_eq_neg.mp hP2
  have hσP : σ (BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
        BSD_root0OfEmb_Q
      * BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q) r₁
      * BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q) r₂)
      = BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
          BSD_root0OfEmb_Q
        * BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q) r₁
        * BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q) r₂ := by
    rcases hP with hP | hP
    · rw [hP]
      exact AlgEquiv.commutes σ q
    · rw [hP, map_neg]
      congr 1
      exact AlgEquiv.commutes σ q
  have hσP2 : σ (BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
        BSD_root0OfEmb_Q
      * BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q) r₁
      * BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q) r₂)
      = σ (BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
          BSD_root0OfEmb_Q)
        * (BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q) r₁
          * BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
            r₂) := by
    calc σ (BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
          BSD_root0OfEmb_Q
        * BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q) r₁
        * BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q) r₂)
        = σ (BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
            BSD_root0OfEmb_Q)
          * (σ (BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
              r₁)
            * σ (BSD_splitHom_Q
                (γ : BSD_SchaeferTensor_Q) r₂)) := by
          rw [map_mul, map_mul, mul_assoc]
      _ = σ (BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
            BSD_root0OfEmb_Q)
          * (BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q) r₁
            * BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
              r₂) := by
          rw [hprod]
  rcases hsq0 with h0 | h0
  · exact h0
  · exfalso
    rw [hσP2, h0] at hσP
    have e2 : (2 : BSD_KbarQ)
        * (BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
            BSD_root0OfEmb_Q
          * BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q) r₁
          * BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
            r₂) = 0 := by
      linear_combination -hσP
    rcases mul_eq_zero.mp e2 with h | h
    · norm_num at h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact hwne BSD_root0OfEmb_Q h
        · exact hwne r₁ h
      · exact hwne r₂ h

theorem BSD_decompGroupRel_splitHom_root0_Q (𝔮 : BSD_PlaceQ)
    (a₀ : BSD_SchaeferL_Qˣ)
    (hN : BSD_SchaeferNormSq_Q (BSD_SchaeferClassOf_Q a₀)
      = 1)
    (γ : BSD_SchaeferTensor_Qˣ)
    (hγinv : ∀ σ : ↥(BSD_FixSubgroup_Q
        ⊓ BSD_decompGroup_Q 𝔮.1),
      BSD_tensorActUnits_Q σ.1 γ = γ)
    (hγ2 : γ ^ 2 = BSD_diagUnit_Q a₀)
    (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)
    (hσ : σ ∈ BSD_decompGroupRel_Q 𝔮 BSD_Lfield_Q) :
    σ (BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
        BSD_root0OfEmb_Q)
      = BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
          BSD_root0OfEmb_Q := by
  classical
  -- components and their squares
  have hw2 : ∀ r : BSD_SchaeferRootSet_Q,
      (BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q) r) ^ 2
        = BSD_embAt_Q r (a₀ : BSD_SchaeferL_Q) :=
    fun r => BSD_splitHom_invariant_sqrt_sq_Q a₀ γ hγ2 r
  have hwne : ∀ r : BSD_SchaeferRootSet_Q,
      BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q) r ≠ 0 := by
    intro r hr
    have h1 : BSD_embAt_Q r (a₀ : BSD_SchaeferL_Q)
        = 0 := by
      rw [← hw2 r, hr]; ring
    have h2 : (a₀ : BSD_SchaeferL_Q) = 0 := by
      have h3 : BSD_embAt_Q r (a₀ : BSD_SchaeferL_Q)
          = BSD_embAt_Q r 0 := by
        rw [h1, map_zero]
      exact (BSD_embAt_Q r).injective h3
    exact Units.ne_zero a₀ h2
  have hσD : σ ∈ BSD_decompGroup_Q 𝔮.1 :=
    (BSD_mem_decompGroupRel_Q 𝔮 BSD_Lfield_Q σ).mp hσ |>.1
  have hr0 : BSD_rootAct_Q σ BSD_root0OfEmb_Q
      = BSD_root0OfEmb_Q :=
    BSD_rootAct_root0OfEmb_of_mem_decompGroupRel_Q 𝔮 σ hσ
  have hfix : ∀ y : BSD_SchaeferL_Q,
      σ (BSD_schaeferEmb0_Q y) = BSD_schaeferEmb0_Q y :=
    fun y => BSD_apply_emb0_of_mem_decompGroupRel_Q 𝔮 σ hσ y
  -- the sign of σ at r₀
  have hsq0 : σ (BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
        BSD_root0OfEmb_Q)
      = BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
          BSD_root0OfEmb_Q
      ∨ σ (BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
          BSD_root0OfEmb_Q)
        = - BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
            BSD_root0OfEmb_Q := by
    have e1 : (σ (BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
          BSD_root0OfEmb_Q)) ^ 2
        = (BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
            BSD_root0OfEmb_Q) ^ 2 := by
      have e2 : σ ((BSD_splitHom_Q
            (γ : BSD_SchaeferTensor_Q)
            BSD_root0OfEmb_Q) ^ 2)
          = (BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
              BSD_root0OfEmb_Q) ^ 2 := by
        rw [hw2, BSD_embAt_root0OfEmb_Q]
        exact hfix _
      rwa [map_pow] at e2
    exact sq_eq_sq_iff_eq_or_eq_neg.mp e1
  -- the other two roots
  obtain ⟨r₁, hr₁⟩ : ∃ r : BSD_SchaeferRootSet_Q,
      r ≠ BSD_root0OfEmb_Q := by
    have h13 : 1 < Fintype.card BSD_SchaeferRootSet_Q := by
      rw [BSD_rootSet_card_Q]; norm_num
    exact Fintype.exists_ne_of_one_lt_card h13 _
  obtain ⟨r₂, hr₂⟩ : ∃ r : BSD_SchaeferRootSet_Q,
      r ≠ BSD_root0OfEmb_Q ∧ r ≠ r₁ := by
    by_contra hcon
    push Not at hcon
    have huniv : ∀ r : BSD_SchaeferRootSet_Q,
        r = BSD_root0OfEmb_Q ∨ r = r₁ := by
      intro r
      by_cases h0 : r = BSD_root0OfEmb_Q
      · exact Or.inl h0
      · exact Or.inr (hcon r h0)
    have hfin : ({BSD_root0OfEmb_Q, r₁} :
        Finset BSD_SchaeferRootSet_Q) = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro r
      rcases huniv r with h | h <;> simp [h]
    have hcard : Fintype.card BSD_SchaeferRootSet_Q
        ≤ 2 := by
      have e1 : Fintype.card BSD_SchaeferRootSet_Q
          = Finset.card ({BSD_root0OfEmb_Q, r₁} :
              Finset BSD_SchaeferRootSet_Q) := by
        rw [hfin, Finset.card_univ]
      rw [e1]
      exact Finset.card_insert_le _ _
    rw [BSD_rootSet_card_Q] at hcard
    norm_num at hcard
  have hmem : ∀ r : BSD_SchaeferRootSet_Q,
      r = BSD_root0OfEmb_Q ∨ r = r₁ ∨ r = r₂ :=
    BSD_mem_three_roots_Q (Ne.symm hr₁) (Ne.symm hr₂.2)
      (Ne.symm hr₂.1)
  have hinj := (BSD_rootAct_bijective_Q σ).1
  by_cases hA : BSD_rootAct_Q σ r₁ = r₁
  · -- Case A: σ has trivial root action, so σ ∈ Fix ⊓ D
    have hact2A : BSD_rootAct_Q σ r₂ = r₂ := by
      rcases hmem (BSD_rootAct_Q σ r₂) with h | h | h
      · exfalso
        exact hr₂.1 (hinj (h.trans hr0.symm))
      · exfalso
        exact hr₂.2 (hinj (h.trans hA.symm))
      · exact h
    have hrootid : ∀ r : BSD_SchaeferRootSet_Q,
        BSD_rootAct_Q σ r = r := by
      intro r
      rcases hmem r with h | h | h
      · rw [h]; exact hr0
      · rw [h]; exact hA
      · rw [h]; exact hact2A
    have hFix : σ ∈ BSD_FixSubgroup_Q := by
      apply BSD_mem_Fix_of_rootAct_eq_id_Q
      funext r
      rw [hrootid r, BSD_rootAct_one_Q]
    have hfixw := BSD_splitHom_invariant_sqrt_root0_Q
      (BSD_root0OfEmb_Q := BSD_root0OfEmb_Q)
      (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1) γ hγinv
      ⟨σ, Subgroup.mem_inf.mpr ⟨hFix, hσD⟩⟩
    rwa [hr0] at hfixw
  · -- Case B: σ swaps r₁, r₂; the sign argument
    have hact0 : BSD_rootAct_Q σ r₁ = r₁
        ∨ BSD_rootAct_Q σ r₁ = r₂ := by
      rcases hmem (BSD_rootAct_Q σ r₁) with h | h | h
      · exfalso
        exact hr₁ (hinj (h.trans hr0.symm))
      · exact Or.inl h
      · exact Or.inr h
    have hact12 : BSD_rootAct_Q σ r₁ = r₂ :=
      hact0.elim (fun h => absurd h hA) id
    have hact21 : BSD_rootAct_Q σ r₂ = r₁ := by
      rcases hmem (BSD_rootAct_Q σ r₂) with h | h | h
      · exfalso
        exact hr₂.1 (hinj (h.trans hr0.symm))
      · exact h
      · exfalso
        exact hr₂.2 (hinj (h.trans hact12.symm))
    have hrootid2 : ∀ r : BSD_SchaeferRootSet_Q,
        BSD_rootAct_Q (σ ^ 2) r = r := by
      intro r
      have e1 : BSD_rootAct_Q (σ ^ 2) r
          = BSD_rootAct_Q σ (BSD_rootAct_Q σ r) := by
        apply Subtype.ext
        rw [BSD_rootAct_val_Q, BSD_rootAct_val_Q,
          BSD_rootAct_val_Q, pow_two, AlgEquiv.mul_apply]
      rw [e1]
      rcases hmem r with h | h | h
      · rw [h, hr0, hr0]
      · rw [h, hact12, hact21]
      · rw [h, hact21, hact12]
    have hσ2Fix : σ ^ 2 ∈ BSD_FixSubgroup_Q := by
      apply BSD_mem_Fix_of_rootAct_eq_id_Q
      funext r
      rw [hrootid2 r, BSD_rootAct_one_Q]
    -- σ² fixes w r₁, by equivariance
    have hσ2w1 : σ (σ (BSD_splitHom_Q
          (γ : BSD_SchaeferTensor_Q) r₁))
        = BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q) r₁ := by
      have hmem2 : σ ^ 2 ∈ BSD_FixSubgroup_Q
          ⊓ BSD_decompGroup_Q 𝔮.1 :=
        Subgroup.mem_inf.mpr ⟨hσ2Fix, pow_mem hσD 2⟩
      have heq := BSD_splitHom_invariant_sqrt_equivariant_Q
        (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1) γ
        hγinv ⟨σ ^ 2, hmem2⟩ r₁
      have hroot : BSD_rootAct_Q (σ ^ 2).symm r₁
          = r₁ := by
        apply Subtype.ext
        rw [BSD_rootAct_val_Q, AlgEquiv.symm_apply_eq]
        have h2 := congrArg Subtype.val (hrootid2 r₁)
        rw [BSD_rootAct_val_Q] at h2
        exact h2.symm
      rw [hroot] at heq
      have hpow : (σ ^ 2) (BSD_splitHom_Q
            (γ : BSD_SchaeferTensor_Q) r₁)
          = σ (σ (BSD_splitHom_Q
              (γ : BSD_SchaeferTensor_Q) r₁)) := by
        rw [pow_two, AlgEquiv.mul_apply]
      rwa [hpow] at heq
    -- the sibling signs
    have hsgn : ∀ r s : BSD_SchaeferRootSet_Q,
        BSD_rootAct_Q σ r = s →
        σ (BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q) r)
          = BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q) s
        ∨ σ (BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q) r)
          = - BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
              s := by
      intro r s hrs
      have e1 : (σ (BSD_splitHom_Q
            (γ : BSD_SchaeferTensor_Q) r)) ^ 2
          = (BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
              s) ^ 2 := by
        have e2 : σ ((BSD_splitHom_Q
              (γ : BSD_SchaeferTensor_Q) r) ^ 2)
            = (BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
                s) ^ 2 := by
          rw [hw2, hw2, ← hrs, BSD_embAt_rootAct_Q]
          rfl
        rwa [map_pow] at e2
      exact sq_eq_sq_iff_eq_or_eq_neg.mp e1
    have hprod : σ (BSD_splitHom_Q
          (γ : BSD_SchaeferTensor_Q) r₁)
        * σ (BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
            r₂)
        = BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q) r₁
          * BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
            r₂ := by
      obtain h1 | h1 := hsgn r₁ r₂ hact12
      · obtain h2 | h2 := hsgn r₂ r₁ hact21
        · rw [h1, h2, mul_comm]
        · exfalso
          have e1 : σ (σ (BSD_splitHom_Q
                (γ : BSD_SchaeferTensor_Q) r₁))
              = - BSD_splitHom_Q
                  (γ : BSD_SchaeferTensor_Q) r₁ := by
            rw [h1, h2]
          rw [hσ2w1] at e1
          have e2 : (2 : BSD_KbarQ)
              * BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
                r₁ = 0 := by
            linear_combination e1
          rcases mul_eq_zero.mp e2 with h | h
          · norm_num at h
          · exact hwne r₁ h
      · obtain h2 | h2 := hsgn r₂ r₁ hact21
        · exfalso
          have e1 : σ (σ (BSD_splitHom_Q
                (γ : BSD_SchaeferTensor_Q) r₁))
              = - BSD_splitHom_Q
                  (γ : BSD_SchaeferTensor_Q) r₁ := by
            rw [h1, map_neg, h2]
          rw [hσ2w1] at e1
          have e2 : (2 : BSD_KbarQ)
              * BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
                r₁ = 0 := by
            linear_combination e1
          rcases mul_eq_zero.mp e2 with h | h
          · norm_num at h
          · exact hwne r₁ h
        · rw [h1, h2]
          ring
    exact BSD_splitHom_root0_of_product_Q a₀ hN γ hγ2
      σ (Ne.symm hr₁) (Ne.symm hr₂.1) (Ne.symm hr₂.2)
      hmem hsq0 hprod hwne

/-- **(K), η-half**: a square class with descended
    norm `1` whose `δ_{Fix⊓D}`-class vanishes splits
    at `𝔮` — every relative-decomposition element
    fixes the chosen square root of `ι₀` of the class
    representative. -/
theorem BSD_splitsAt_of_delta_eq_one_of_normSq_eq_one_Q
    (𝔮 : BSD_PlaceQ) (x : BSD_SchaeferSqClasses_Q)
    (hN : BSD_SchaeferNormSq_Q x = 1)
    (hδ : BSD_kummerDeltaOf_Q
      (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1) x
      = 1) :
    BSD_splitsAt_Q 𝔮 x := by
  classical
  obtain ⟨a₀, γ, hclass, hγinv, hγ2⟩ :=
    BSD_kummerDeltaOf_eq_one_exists_invariant_sqrt_Q
      (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1) x hδ
  obtain ⟨u, hu⟩ : ∃ u : BSD_SchaeferL_Qˣ,
      BSD_classRep_Q x = a₀ * (u * u) := by
    have hmem : a₀⁻¹ * BSD_classRep_Q x
        ∈ BSD_SchaeferSqSub_Q := by
      apply QuotientGroup.eq.mp
      show BSD_SchaeferClassOf_Q a₀
        = BSD_SchaeferClassOf_Q (BSD_classRep_Q x)
      rw [hclass, BSD_classOf_classRep_Q]
    rw [BSD_SchaeferSqSub_mem_Q] at hmem
    obtain ⟨u, hu⟩ := hmem
    refine ⟨u, ?_⟩
    have h3 : a₀⁻¹ * BSD_classRep_Q x = u * u := hu.symm
    calc BSD_classRep_Q x
        = a₀ * (a₀⁻¹ * BSD_classRep_Q x) := by group
      _ = a₀ * (u * u) := by rw [h3]
  intro σ hσ
  have hw0 := BSD_decompGroupRel_splitHom_root0_Q 𝔮 a₀
    (by rw [hclass]; exact hN) γ hγinv hγ2 σ hσ
  have hfixu : σ (BSD_schaeferEmb0_Q
        (u : BSD_SchaeferL_Q))
      = BSD_schaeferEmb0_Q (u : BSD_SchaeferL_Q) :=
    BSD_apply_emb0_of_mem_decompGroupRel_Q 𝔮 σ hσ _
  have hsq : (BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
        BSD_root0OfEmb_Q
      * BSD_schaeferEmb0_Q (u : BSD_SchaeferL_Q)) ^ 2
      = BSD_schaeferEmb0_Q (BSD_classRep_Q x :
          BSD_SchaeferL_Q) := by
    have e1 : (BSD_classRep_Q x : BSD_SchaeferL_Q)
        = (a₀ : BSD_SchaeferL_Q)
          * ((u : BSD_SchaeferL_Q)
            * (u : BSD_SchaeferL_Q)) := by
      have h5 : ((BSD_classRep_Q x :
            BSD_SchaeferL_Qˣ) : BSD_SchaeferL_Q)
          = ((a₀ * (u * u) : BSD_SchaeferL_Qˣ) :
              BSD_SchaeferL_Q) :=
        congrArg (fun v : BSD_SchaeferL_Qˣ =>
          (v : BSD_SchaeferL_Q)) hu
      rwa [Units.val_mul, Units.val_mul] at h5
    calc (BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
          BSD_root0OfEmb_Q
        * BSD_schaeferEmb0_Q (u : BSD_SchaeferL_Q)) ^ 2
        = (BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
            BSD_root0OfEmb_Q) ^ 2
          * (BSD_schaeferEmb0_Q
              (u : BSD_SchaeferL_Q)) ^ 2 := by ring
      _ = BSD_embAt_Q BSD_root0OfEmb_Q
            (a₀ : BSD_SchaeferL_Q)
          * (BSD_schaeferEmb0_Q
              (u : BSD_SchaeferL_Q)) ^ 2 := by
          rw [BSD_splitHom_invariant_sqrt_sq_Q a₀ γ hγ2]
      _ = BSD_schaeferEmb0_Q (a₀ : BSD_SchaeferL_Q)
          * BSD_schaeferEmb0_Q
              ((u : BSD_SchaeferL_Q)
                * (u : BSD_SchaeferL_Q)) := by
          rw [BSD_embAt_root0OfEmb_Q, map_mul, pow_two]
      _ = BSD_schaeferEmb0_Q ((a₀ : BSD_SchaeferL_Q)
          * ((u : BSD_SchaeferL_Q)
            * (u : BSD_SchaeferL_Q))) := by
          rw [← map_mul]
      _ = BSD_schaeferEmb0_Q (BSD_classRep_Q x :
            BSD_SchaeferL_Q) := by
          rw [e1]
  have hs : BSD_sqrt_Q (BSD_schaeferEmb0_Q
        (BSD_classRep_Q x : BSD_SchaeferL_Q))
      = BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
          BSD_root0OfEmb_Q
        * BSD_schaeferEmb0_Q (u : BSD_SchaeferL_Q)
    ∨ BSD_sqrt_Q (BSD_schaeferEmb0_Q
        (BSD_classRep_Q x : BSD_SchaeferL_Q))
      = - (BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
          BSD_root0OfEmb_Q
        * BSD_schaeferEmb0_Q
            (u : BSD_SchaeferL_Q)) := by
    have e1 : (BSD_sqrt_Q (BSD_schaeferEmb0_Q
          (BSD_classRep_Q x : BSD_SchaeferL_Q))) ^ 2
        = (BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
            BSD_root0OfEmb_Q
          * BSD_schaeferEmb0_Q
              (u : BSD_SchaeferL_Q)) ^ 2 := by
      rw [BSD_sqrt_sq_Q, hsq]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp e1
  rcases hs with hs | hs
  · rw [hs, map_mul, hw0, hfixu]
  · rw [hs, map_neg, map_mul, hw0, hfixu]

/-- **(K), η-half, resSq form**: a square class with
    descended norm `1` and vanishing `δ_{Fix⊓D}`-class
    satisfies the residue-square condition at `𝔮`
    (away from the prime `2`). -/
theorem BSD_resSq_of_delta_eq_one_of_normSq_eq_one_Q
    (𝔮 : BSD_PlaceQ) (x : BSD_SchaeferSqClasses_Q)
    (hN : BSD_SchaeferNormSq_Q x = 1)
    (hδ : BSD_kummerDeltaOf_Q
      (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1) x
      = 1)
    (h2 : (2 : BSD_SchaeferOL_Q)
      ∉ BSD_contractToL_Q 𝔮) :
    BSD_resSq_Q 𝔮 x :=
  BSD_resSq_of_splitsAt_Q 𝔮 x h2
    (BSD_splitsAt_of_delta_eq_one_of_normSq_eq_one_Q 𝔮 x
      hN hδ)

/-- **(K) COMPLETE — the kernel step**: a continuous
    class whose restriction to the decomposition group
    at `𝔮` vanishes has comparison value satisfying
    the residue-square condition at `𝔮`. Assembled
    from the δ-half (e6bc2dd: the restriction kills
    `δ_{Fix⊓D}` of the comparison value) and the
    η-half above (the norm relation kills the sign;
    §R1-η: η = 0 at both primes, computed). -/
theorem BSD_resSq_of_restriction_eq_zero_Q
    (𝔮 : BSD_PlaceQ) (c : BSD_H1_contQ)
    (hc : BSD_restrictionE2_Q (BSD_decompGroup_Q 𝔮.1)
      c.1 = 0)
    (h2 : (2 : BSD_SchaeferOL_Q)
      ∉ BSD_contractToL_Q 𝔮) :
    BSD_resSq_Q 𝔮 (Additive.toMul
      (BSD_comparison_Q c)) := by
  apply BSD_resSq_of_delta_eq_one_of_normSq_eq_one_Q
    𝔮 _ _ _ h2
  · exact (BSD_SchaeferMemKerN_Q _).mp
      (BSD_comparison_mem_kerN_Q c)
  · exact
      BSD_kummerDeltaOf_comparison_eq_one_of_restriction_eq_zero_Q
        𝔮 c hc

/-- The side condition at `𝔭₁₁ₐ`: `2 ∉ span{π₁₁ₐ}`,
    since `11 = |N π₁₁ₐ|` divides `N(2) = 8` would
    follow. -/
theorem BSD_two_notMem_span_pi11aO_Q :
    (2 : BSD_SchaeferOL_Q)
      ∉ Ideal.span {BSD_SchaeferPi11aO_Q} := by
  intro hmem
  have hdvd := Ideal.absNorm_dvd_norm_of_mem hmem
  rw [Ideal.absNorm_span_singleton,
    BSD_SchaeferPi11aO_norm_Q] at hdvd
  have hn2 : Algebra.norm ℤ (2 : BSD_SchaeferOL_Q)
      = 8 := by
    have hfr : Module.finrank ℤ BSD_SchaeferOL_Q
        = 3 := by
      rw [NumberField.RingOfIntegers.rank]
      exact BSD_SchaeferL_finrank_Q
    rw [show (2 : BSD_SchaeferOL_Q)
        = algebraMap ℤ BSD_SchaeferOL_Q 2 from by
        simp [algebraMap_int_eq],
      Algebra.norm_algebraMap, hfr]
    norm_num
  rw [hn2] at hdvd
  norm_num at hdvd

/-- The side condition at `𝔭₁₃ₐ`: `2 ∉ span{π₁₃ₐ}`,
    since `13 = |N π₁₃ₐ|` divides `N(2) = 8` would
    follow. -/
theorem BSD_two_notMem_span_pi13aO_Q :
    (2 : BSD_SchaeferOL_Q)
      ∉ Ideal.span {BSD_SchaeferPi13aO_Q} := by
  intro hmem
  have hdvd := Ideal.absNorm_dvd_norm_of_mem hmem
  rw [Ideal.absNorm_span_singleton,
    BSD_SchaeferPi13aO_norm_Q] at hdvd
  have hn2 : Algebra.norm ℤ (2 : BSD_SchaeferOL_Q)
      = 8 := by
    have hfr : Module.finrank ℤ BSD_SchaeferOL_Q
        = 3 := by
      rw [NumberField.RingOfIntegers.rank]
      exact BSD_SchaeferL_finrank_Q
    rw [show (2 : BSD_SchaeferOL_Q)
        = algebraMap ℤ BSD_SchaeferOL_Q 2 from by
        simp [algebraMap_int_eq],
      Algebra.norm_algebraMap, hfr]
    norm_num
  rw [hn2] at hdvd
  norm_num at hdvd

end Towers.BSD
