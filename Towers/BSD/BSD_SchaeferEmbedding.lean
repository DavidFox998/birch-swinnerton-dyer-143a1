import Towers.BSD.BSD_SchaeferRoots
import Towers.BSD.BSD_KLGDecision

/-!
# AT-3: embeddings of L into BSD_KbarQ

Attachment programme (route A), brick AT-3 of 6, after
SCOPING-ATTACHMENT-2026-12-20.md §3 AT-3. The stem field
L = BSD_SchaeferL_Q (B3-1) is embedded into the model's
algebraic closure: a chosen root r₀ of the Schaefer
cubic, the embedding ι₀ := AdjoinRoot.liftAlgHom at r₀
(the grounding's BSD_conjHom at X² + 43 is the in-tree
precedent), the bijection between ℚ-algebra homs
L →ₐ[ℚ] BSD_KbarQ and the roots of f (exactly three,
counted against AT-2's BSD_rootSet_card_Q), and the
fixing statement: BSD_FixSubgroup_Q fixes ι₀(L)
pointwise — at θ because σ ∈ Fix fixes the 2-torsion
point over r₀/4 (AT-2), hence fixes r₀ = 4 · x of that
point by AT-1 equivariance, and homs out of L are
determined at θ. The scope's name for the landing
place, the fixed field K₀ of Fix, has no object in this
tree; the pointwise statement below is the scoped
content, no stronger claim.

The root r₀ is a choice (Classical.choose on the
existence statement); canonicity is not claimed. The
scope's choice-dependence measurement stands: Φ
downstream is independent of the choice, by the
equivariance this brick and AT-4 carry.

Devices: none. No `open Classical in`, no
`by classical`, no budget lines.

Honesty lines: model-internal embeddings only, NOT
genuine-object identification B-I1; identification
OPEN; (KLG)/(GEN₂) OPEN both directions, bypassed not
decided; old abstract Selmer stands; Φ, δ_alg, closed
algSelmer owed; missing arrows 1 (Φ-kernel inclusion
at B-L4 — the Fix-fixes-ι₀(L) statement here is an
equivariance input, the arrow is not claimed);
no Sel² = 0 / Ш[2] = 0 claim.
-/

open Polynomial

namespace Towers.BSD

/-- The Schaefer cubic has a root in BSD_KbarQ. -/
theorem BSD_schaeferRootExists_Q : ∃ r : BSD_KbarQ,
    Polynomial.aeval r BSD_SchaeferCubic_Q = 0 := by
  apply IsAlgClosed.exists_aeval_eq_zero BSD_KbarQ
    BSD_SchaeferCubic_Q
  rw [Polynomial.degree_eq_natDegree
    BSD_SchaeferCubic_monic_Q.ne_zero,
    BSD_SchaeferCubic_natDegree_Q]
  norm_num

/-- The chosen root r₀ of the Schaefer cubic in
    BSD_KbarQ. A choice; canonicity not claimed. -/
noncomputable def BSD_schaeferRoot0_Q : BSD_KbarQ :=
  Classical.choose BSD_schaeferRootExists_Q

/-- r₀ is a root of the Schaefer cubic. -/
theorem BSD_schaeferRoot0_spec_Q :
    Polynomial.aeval BSD_schaeferRoot0_Q
      BSD_SchaeferCubic_Q = 0 :=
  Classical.choose_spec BSD_schaeferRootExists_Q

/-- The chosen embedding ι₀ of L into BSD_KbarQ,
    by AdjoinRoot.liftAlgHom at r₀. -/
noncomputable def BSD_schaeferEmb0_Q :
    BSD_SchaeferL_Q →ₐ[ℚ] BSD_KbarQ :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ BSD_KbarQ)
    BSD_schaeferRoot0_Q BSD_schaeferRoot0_spec_Q

/-- ι₀ sends θ to r₀. -/
theorem BSD_schaeferEmb0_theta_Q :
    BSD_schaeferEmb0_Q BSD_SchaeferTheta_Q
      = BSD_schaeferRoot0_Q :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- A root in the root set, in aeval form (named, so
    the proof term stays clean for liftAlgHom). -/
theorem BSD_schaeferRoot_aeval_of_mem_Q (r : BSD_KbarQ)
    (hr : r ∈ BSD_SchaeferCubic_Q.rootSet BSD_KbarQ) :
    Polynomial.aeval r BSD_SchaeferCubic_Q = 0 :=
  (Polynomial.mem_rootSet.mp hr).2

/-- The bijection between ℚ-algebra homs L →ₐ[ℚ]
    BSD_KbarQ and the roots of f in BSD_KbarQ: a hom
    is determined by θ's image, a root; every root
    occurs, by liftAlgHom. -/
noncomputable def BSD_schaeferEmbEquivRoots_Q :
    (BSD_SchaeferL_Q →ₐ[ℚ] BSD_KbarQ)
      ≃ ↥(BSD_SchaeferCubic_Q.rootSet BSD_KbarQ) where
  toFun ι := ⟨ι BSD_SchaeferTheta_Q, by
    rw [Polynomial.mem_rootSet]
    refine ⟨BSD_SchaeferCubic_monic_Q.ne_zero, ?_⟩
    rw [Polynomial.aeval_algHom_apply,
      BSD_SchaeferTheta_aeval_Q, map_zero]⟩
  invFun r := AdjoinRoot.liftAlgHom _
    (Algebra.ofId ℚ BSD_KbarQ) r.1
    (BSD_schaeferRoot_aeval_of_mem_Q r.1 r.2)
  left_inv ι := by
    apply AdjoinRoot.algHom_ext
    exact AdjoinRoot.liftAlgHom_root _ _ _ _
  right_inv r := by
    apply Subtype.ext
    exact AdjoinRoot.liftAlgHom_root _ _ _ _

/-- The Fintype structure on the embedding type,
    transported along the root bijection. -/
noncomputable instance :
    Fintype (BSD_SchaeferL_Q →ₐ[ℚ] BSD_KbarQ) :=
  Fintype.ofEquiv _ BSD_schaeferEmbEquivRoots_Q.symm

/-- There are exactly three embeddings of L into
    BSD_KbarQ, counted against AT-2's root count. -/
theorem BSD_schaeferEmb_card_Q :
    Fintype.card (BSD_SchaeferL_Q →ₐ[ℚ] BSD_KbarQ) = 3 := by
  rw [Fintype.card_congr BSD_schaeferEmbEquivRoots_Q,
    BSD_rootSet_card_Q]

/-- Every σ in the fixing subgroup fixes r₀: σ fixes
    the 2-torsion point over r₀/4 (AT-2), hence fixes
    its x-coordinate (AT-1 equivariance), and
    r₀ = 4 · x of that point (AT-2). -/
theorem BSD_fix_schaeferRoot0_Q
    (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)
    (hσ : σ ∈ BSD_FixSubgroup_Q) :
    σ BSD_schaeferRoot0_Q = BSD_schaeferRoot0_Q := by
  have hfix : BSD_FixE2_Q σ := hσ
  set P₀ := BSD_pointOfRoot_Q BSD_schaeferRoot0_Q
    BSD_schaeferRoot0_spec_Q with hP₀
  have hact : BSD_galoisActionE2_Q σ P₀ = P₀ := hfix P₀
  have hval : BSD_galoisAction_Q σ P₀.1 = P₀.1 := by
    have h := congrArg Subtype.val hact
    rwa [BSD_galoisActionE2_Q_apply] at h
  have hx : σ (BSD_pointX_Q P₀.1) = BSD_pointX_Q P₀.1 := by
    have h := BSD_pointX_galois_Q σ P₀.1
    rw [hval] at h
    exact h.symm
  have h4 : BSD_schaeferRoot0_Q = 4 * BSD_pointX_Q P₀.1 :=
    (BSD_pointOfRoot_four_mul_pointX_Q
      BSD_schaeferRoot0_Q BSD_schaeferRoot0_spec_Q).symm
  calc σ BSD_schaeferRoot0_Q
      = σ (4 * BSD_pointX_Q P₀.1) := by rw [h4]
    _ = 4 * σ (BSD_pointX_Q P₀.1) := by
        rw [map_mul, map_ofNat]
    _ = BSD_schaeferRoot0_Q := by rw [hx, ← h4]

/-- Every σ in the fixing subgroup commutes with ι₀
    as algebra homs: the two homs agree at θ. -/
theorem BSD_fix_comp_schaeferEmb0_Q
    (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)
    (hσ : σ ∈ BSD_FixSubgroup_Q) :
    σ.toAlgHom.comp BSD_schaeferEmb0_Q
      = BSD_schaeferEmb0_Q := by
  apply AdjoinRoot.algHom_ext
  show σ (BSD_schaeferEmb0_Q BSD_SchaeferTheta_Q)
    = BSD_schaeferEmb0_Q BSD_SchaeferTheta_Q
  rw [BSD_schaeferEmb0_theta_Q]
  exact BSD_fix_schaeferRoot0_Q σ hσ

/-- Fix fixes ι₀(L) pointwise. -/
theorem BSD_fix_schaeferEmb0_apply_Q
    (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)
    (hσ : σ ∈ BSD_FixSubgroup_Q) (x : BSD_SchaeferL_Q) :
    σ (BSD_schaeferEmb0_Q x) = BSD_schaeferEmb0_Q x := by
  have h := BSD_fix_comp_schaeferEmb0_Q σ hσ
  have h2 := AlgHom.ext_iff.mp h x
  simpa using h2

end Towers.BSD
