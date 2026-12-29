import Towers.BSD.BSD_SchaeferKummerInv
import Towers.BSD.BSD_SchaeferTensor

namespace Towers.BSD

open Polynomial TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-! # (K), η-half input package: the kernel of `δ_H`
    as invariant square roots, and their components

The η-half of (K) (§R1-η.5, step (2)) consumes the
vanishing `δ_{Fix⊓D}[a] = 1` through its concrete
content. That content, at any subgroup `H`, is landed
here:

* `δ_H[a] = 1` iff the diagonal unit `a ⊗ₜ 1` has a
  square root in `TAˣ` invariant under `H` — the
  transport of the invariant kernel characterization
  (D5) `BSD_kummerDeltaInv_eq_one_iff_Q` along the
  diagonal agreement (D4)
  `BSD_kummerDeltaInv_diagUnit_Q`.
* The components of such a root under the product
  splitting `BSD_splitHom_Q`: at root `r` the
  component squares to `BSD_embAt_Q r a`, and the
  component tuple is Galois-equivariant
  (`BSD_piAct_Q`-invariant), in particular at the
  chosen root `r₀`.

## Honesty lines

Model-internal. This is the input package of the
η-half only: the remaining bridge — the local
criteria of §R1-η.2 (δ in par/leg bits at `𝔭ₐ` and
the sibling `𝔭ᵦ`) and the norm relations ν₁₁/ν₁₃ of
§R1-η.3/η.4 as class statements, giving
`BSD_resSq_Q 𝔮 [a]` — is NOT in this file and is
banked as the exact resume point in
READOUT-RECORD-2026-12-24 §R1-η.6. No resSq
conclusion is claimed here. (A-gen)'s bare form is
FALSE in general and is not used. No finiteness /
Sel² = 0 / Ш[2] = 0 claim. (KLG)/(GEN₂) OPEN both
directions; bypassed. -/

/-- **Kernel of `δ_H`, invariant-root form**: the
    Kummer class of `a` at `H` vanishes iff `a ⊗ₜ 1`
    has a square root in `TAˣ` fixed by every element
    of `H`. Transport of (D5) along (D4). -/
theorem BSD_kummerDeltaOf_eq_one_iff_exists_invariant_sqrt_Q
    (H : Subgroup BSD_galoisGroup_Q) (a : BSD_SchaeferL_Qˣ) :
    BSD_kummerDeltaOf_Q H (BSD_SchaeferClassOf_Q a) = 1 ↔
      ∃ γ : BSD_SchaeferTensor_Qˣ,
        (∀ σ : H, BSD_tensorActUnits_Q σ.1 γ = γ)
        ∧ γ ^ 2 = BSD_diagUnit_Q a := by
  have hD4 : BSD_kummerDeltaInv_Q (le_refl H)
        (BSD_classOfInv_Q H (BSD_diagUnitInv_Q H a))
      = BSD_kummerDeltaOf_Q H
          (BSD_SchaeferClassOf_Q a) :=
    BSD_kummerDeltaInv_diagUnit_Q (le_refl H) a
  rw [← hD4]
  constructor
  · intro h
    obtain ⟨γ, hγ, hγ2⟩ :=
      (BSD_kummerDeltaInv_eq_one_iff_Q (le_refl H)
        (BSD_diagUnitInv_Q H a)).mp h
    refine ⟨γ, hγ, ?_⟩
    rwa [BSD_tensorInvIncl_diagUnitInv_Q] at hγ2
  · intro h
    obtain ⟨γ, hγ, hγ2⟩ := h
    apply (BSD_kummerDeltaInv_eq_one_iff_Q (le_refl H)
      (BSD_diagUnitInv_Q H a)).mpr
    refine ⟨γ, hγ, ?_⟩
    rwa [BSD_tensorInvIncl_diagUnitInv_Q]

/-- **Kernel of `δ_H`, class form**: a square class
    killed by `δ_H` has a representative unit whose
    diagonal has an `H`-invariant square root in
    `TAˣ`. -/
theorem BSD_kummerDeltaOf_eq_one_exists_invariant_sqrt_Q
    (H : Subgroup BSD_galoisGroup_Q)
    (x : BSD_SchaeferSqClasses_Q)
    (hx : BSD_kummerDeltaOf_Q H x = 1) :
    ∃ (a : BSD_SchaeferL_Qˣ) (γ : BSD_SchaeferTensor_Qˣ),
      BSD_SchaeferClassOf_Q a = x
      ∧ (∀ σ : H, BSD_tensorActUnits_Q σ.1 γ = γ)
      ∧ γ ^ 2 = BSD_diagUnit_Q a := by
  obtain ⟨a, rfl⟩ :=
    QuotientGroup.mk'_surjective BSD_SchaeferSqSub_Q x
  obtain ⟨γ, hγ, hγ2⟩ :=
    (BSD_kummerDeltaOf_eq_one_iff_exists_invariant_sqrt_Q
      H a).mp hx
  exact ⟨a, γ, rfl, hγ, hγ2⟩

/-- **Components of an invariant root**: at every
    root `r`, the `r`-component of an invariant square
    root of `a ⊗ₜ 1` squares to the `r`-embedding of
    `a`. -/
theorem BSD_splitHom_invariant_sqrt_sq_Q
    (a : BSD_SchaeferL_Qˣ) (γ : BSD_SchaeferTensor_Qˣ)
    (hγ2 : γ ^ 2 = BSD_diagUnit_Q a)
    (r : BSD_SchaeferRootSet_Q) :
    (BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q) r) ^ 2
      = BSD_embAt_Q r (a : BSD_SchaeferL_Q) := by
  have h1 : (BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q) r)
        ^ 2
      = BSD_splitHom_Q ((γ : BSD_SchaeferTensor_Q) ^ 2)
          r := by
    rw [map_pow, Pi.pow_apply]
  rw [h1, ← Units.val_pow_eq_pow_val, hγ2,
    BSD_diagUnit_val_Q, BSD_splitHom_tmul_Q, mul_one]

/-- **Equivariance of the components**: for
    `σ ∈ H`, the components of an `H`-invariant root
    satisfy `σ (w (rootAct σ⁻¹ r)) = w r` — the tuple
    is `BSD_piAct_Q`-invariant. -/
theorem BSD_splitHom_invariant_sqrt_equivariant_Q
    (H : Subgroup BSD_galoisGroup_Q)
    (γ : BSD_SchaeferTensor_Qˣ)
    (hγ : ∀ σ : H, BSD_tensorActUnits_Q σ.1 γ = γ)
    (σ : H) (r : BSD_SchaeferRootSet_Q) :
    σ.1 (BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
        (BSD_rootAct_Q σ.1.symm r))
      = BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q) r := by
  have hact : BSD_tensorAct_Q σ.1
        (γ : BSD_SchaeferTensor_Q)
      = (γ : BSD_SchaeferTensor_Q) := by
    have h := congrArg (fun u : BSD_SchaeferTensor_Qˣ =>
      (u : BSD_SchaeferTensor_Q)) (hγ σ)
    rwa [BSD_tensorActUnits_apply_Q] at h
  have h2 : BSD_piAct_Q σ.1
        (BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q))
      = BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q) := by
    rw [← BSD_split_intertwine_Q, hact]
  have h3 := congrFun h2 r
  rwa [BSD_piAct_Q] at h3

/-- **Equivariance at the chosen root `r₀`**: for
    `σ ∈ H`, `σ (w r₀) = w (rootAct σ r₀)`. At the
    consumer places the decomposition part fixes
    `r₀` (root-residue separation, the η-half's
    remaining bridge), which turns this into
    `w r₀ ∈ fixedField H`. -/
theorem BSD_splitHom_invariant_sqrt_root0_Q
    (H : Subgroup BSD_galoisGroup_Q)
    (γ : BSD_SchaeferTensor_Qˣ)
    (hγ : ∀ σ : H, BSD_tensorActUnits_Q σ.1 γ = γ)
    (σ : H) :
    σ.1 (BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
        BSD_root0OfEmb_Q)
      = BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
          (BSD_rootAct_Q σ.1 BSD_root0OfEmb_Q) := by
  have h := BSD_splitHom_invariant_sqrt_equivariant_Q
    H γ hγ σ (BSD_rootAct_Q σ.1 BSD_root0OfEmb_Q)
  rwa [show BSD_rootAct_Q σ.1.symm
        (BSD_rootAct_Q σ.1 BSD_root0OfEmb_Q)
      = BSD_root0OfEmb_Q from
    Subtype.ext (by
      rw [BSD_rootAct_val_Q, BSD_rootAct_val_Q,
        AlgEquiv.symm_apply_apply])] at h

end Towers.BSD
