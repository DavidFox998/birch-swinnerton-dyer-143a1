import Towers.BSD.BSD_SchaeferKummer
import Towers.BSD.BSD_SchaeferKummerComp
import Towers.BSD.BSD_SchaeferKStepEtaBridge

/-!
# β sign transport at general `(δ, NormSq)` (A2)

The cocycle-sign package for the signed criteria of
DESIGN-D3 §3/§4 at general `(δ, NormSq)`, with no
invariance hypothesis on the square root.

For a unit `a` of `L` and an arbitrary square root `β`
of the diagonal unit `diag(a)` in the Schaefer tensor
algebra, the cocycle unit `σβ · β⁻¹` is a μ₂-unit; its
components under the splitting are the **cocycle signs**
`csign σ r ∈ {±1}`. The master identity reads the Galois
action on the components of `β` through them; the
product of the signs over all roots reads the action on
the chosen square root of the norm (the ν-product
identity); the composition law merges sibling signs
into the sign of `σ²` (swap transport); and at the class
level `x` splits at `𝔮` iff every relative
decomposition element has sign `1` at `r₀`, with the
resSq corollary and the `(1,1)`-fiber recovery of (K)
through the criterion.
-/

namespace Towers.BSD

open Polynomial TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra
/-- **The cocycle sign** of a square root `β` of a diagonal
    unit at `σ`, read at the root `r`: the `r`-component of
    the cocycle unit `σβ · β⁻¹` under the splitting. For
    `β² = a ⊗ₜ 1` the cocycle unit is a μ₂-unit, so the
    sign squares to `1` (proved below); the master identity
    of Part 2 reads the Galois action on the components of
    `β` through it. This is the sign bookkeeping of the
    signed criteria at general `(δ, NormSq)` (A2): no
    invariance of `β` is assumed anywhere. -/
noncomputable def BSD_cocycleSign_Q (β : BSD_SchaeferTensor_Qˣ)
    (σ : BSD_galoisGroup_Q) (r : BSD_SchaeferRootSet_Q) :
    BSD_KbarQ :=
  BSD_splitHom_Q
    ((BSD_tensorActUnits_Q σ β * β⁻¹ :
      BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q) r

/-- The cocycle unit of a square root of a diagonal unit
    is a μ₂-unit: `(σβ · β⁻¹)² = 1`, since `σ` fixes the
    diagonal and both factors square to it. -/
theorem BSD_cocycleUnit_sq_Q (a : BSD_SchaeferL_Qˣ)
    (β : BSD_SchaeferTensor_Qˣ)
    (hβ : β ^ 2 = BSD_diagUnit_Q a) (σ : BSD_galoisGroup_Q) :
    (BSD_tensorActUnits_Q σ β * β⁻¹) ^ 2 = 1 := by
  have hβv : (β : BSD_SchaeferTensor_Q) ^ 2
      = (BSD_diagUnit_Q a : BSD_SchaeferTensor_Q) := by
    rw [← Units.val_pow_eq_pow_val, hβ]
  have hact : BSD_tensorAct_Q σ
        ((β : BSD_SchaeferTensor_Q) ^ 2)
      = (BSD_diagUnit_Q a : BSD_SchaeferTensor_Q) := by
    rw [hβv, BSD_diagUnit_val_Q, BSD_tensorAct_tmul_Q,
      map_one, ← BSD_diagUnit_val_Q]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_mul,
    BSD_tensorActUnits_apply_Q, mul_pow, ← map_pow, hact,
    ← hβv, ← Units.val_pow_eq_pow_val,
    ← Units.val_pow_eq_pow_val, inv_pow,
    ← Units.val_mul, mul_inv_cancel]

/-- The cocycle sign squares to `1`. -/
theorem BSD_cocycleSign_sq_Q (a : BSD_SchaeferL_Qˣ)
    (β : BSD_SchaeferTensor_Qˣ)
    (hβ : β ^ 2 = BSD_diagUnit_Q a) (σ : BSD_galoisGroup_Q)
    (r : BSD_SchaeferRootSet_Q) :
    (BSD_cocycleSign_Q β σ r) ^ 2 = 1 := by
  have h2 : (BSD_cocycleSign_Q β σ r) ^ 2
      = BSD_splitHom_Q
          (((BSD_tensorActUnits_Q σ β * β⁻¹) ^ 2 :
            BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
          r := by
    show (BSD_splitHom_Q
        ((BSD_tensorActUnits_Q σ β * β⁻¹ :
          BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
        r) ^ 2 = _
    rw [← Pi.pow_apply, ← map_pow,
      ← Units.val_pow_eq_pow_val]
  rw [h2, BSD_cocycleUnit_sq_Q a β hβ σ]
  show BSD_splitHom_Q ((1 : BSD_SchaeferTensor_Qˣ) :
      BSD_SchaeferTensor_Q) r = 1
  rw [Units.val_one, map_one, Pi.one_apply]

/-- The cocycle sign is nonzero. -/
theorem BSD_cocycleSign_ne_zero_Q (a : BSD_SchaeferL_Qˣ)
    (β : BSD_SchaeferTensor_Qˣ)
    (hβ : β ^ 2 = BSD_diagUnit_Q a) (σ : BSD_galoisGroup_Q)
    (r : BSD_SchaeferRootSet_Q) :
    BSD_cocycleSign_Q β σ r ≠ 0 := by
  intro h
  have hsq := BSD_cocycleSign_sq_Q a β hβ σ r
  rw [h] at hsq
  norm_num at hsq

/-- The cocycle sign is `±1`. -/
theorem BSD_cocycleSign_eq_one_or_neg_one_Q
    (a : BSD_SchaeferL_Qˣ) (β : BSD_SchaeferTensor_Qˣ)
    (hβ : β ^ 2 = BSD_diagUnit_Q a) (σ : BSD_galoisGroup_Q)
    (r : BSD_SchaeferRootSet_Q) :
    BSD_cocycleSign_Q β σ r = 1
      ∨ BSD_cocycleSign_Q β σ r = -1 :=
  sq_eq_one_iff.mp (BSD_cocycleSign_sq_Q a β hβ σ r)

/-- The components of any square root of a diagonal unit
    are nonzero: at `r` the component squares to the
    `r`-embedding of the unit `a`. -/
theorem BSD_splitHom_root_ne_zero_Q (a : BSD_SchaeferL_Qˣ)
    (β : BSD_SchaeferTensor_Qˣ)
    (hβ : β ^ 2 = BSD_diagUnit_Q a)
    (r : BSD_SchaeferRootSet_Q) :
    BSD_splitHom_Q (β : BSD_SchaeferTensor_Q) r ≠ 0 := by
  intro hr
  have hw2 := BSD_splitHom_invariant_sqrt_sq_Q a β hβ r
  have h1 : BSD_embAt_Q r (a : BSD_SchaeferL_Q) = 0 := by
    rw [← hw2, hr]; ring
  have h2 : (a : BSD_SchaeferL_Q) = 0 := by
    have h3 : BSD_embAt_Q r (a : BSD_SchaeferL_Q)
        = BSD_embAt_Q r 0 := by
      rw [h1, map_zero]
    exact (BSD_embAt_Q r).injective h3
  exact Units.ne_zero a h2

/-- **The master identity**: the Galois action on the
    components of a square root `β` of a diagonal unit is
    the cocycle sign times the component, at the
    root-transported index. From `BSD_split_intertwine_Q`
    and `σβ = (σβ · β⁻¹) · β`. No invariance of `β` is
    assumed: the sign carries exactly the failure of `β`
    to be invariant. -/
theorem BSD_cocycleSign_master_Q (a : BSD_SchaeferL_Qˣ)
    (β : BSD_SchaeferTensor_Qˣ)
    (hβ : β ^ 2 = BSD_diagUnit_Q a) (σ : BSD_galoisGroup_Q)
    (r : BSD_SchaeferRootSet_Q) :
    σ (BSD_splitHom_Q (β : BSD_SchaeferTensor_Q)
        (BSD_rootAct_Q σ.symm r))
      = BSD_cocycleSign_Q β σ r
        * BSD_splitHom_Q (β : BSD_SchaeferTensor_Q) r := by
  have hsplit : BSD_splitHom_Q
        (BSD_tensorAct_Q σ (β : BSD_SchaeferTensor_Q)) r
      = σ (BSD_splitHom_Q (β : BSD_SchaeferTensor_Q)
          (BSD_rootAct_Q σ.symm r)) := by
    have h := congrFun (BSD_split_intertwine_Q σ
      (β : BSD_SchaeferTensor_Q)) r
    rwa [BSD_piAct_Q] at h
  have hmul : BSD_splitHom_Q
        (BSD_tensorAct_Q σ (β : BSD_SchaeferTensor_Q)) r
      = BSD_cocycleSign_Q β σ r
        * BSD_splitHom_Q (β : BSD_SchaeferTensor_Q) r := by
    have hunit : BSD_tensorActUnits_Q σ β
        = (BSD_tensorActUnits_Q σ β * β⁻¹) * β := by
      rw [mul_assoc, inv_mul_cancel, mul_one]
    have hval : BSD_tensorAct_Q σ
          (β : BSD_SchaeferTensor_Q)
        = ((BSD_tensorActUnits_Q σ β * β⁻¹) * β :
            BSD_SchaeferTensor_Qˣ) := by
      rw [← hunit, BSD_tensorActUnits_apply_Q]
    rw [hval, Units.val_mul, map_mul, Pi.mul_apply]
    rfl
  rw [← hsplit, hmul]

/-- **The master identity at `r₀`**, for `σ` in the
    relative decomposition group at `𝔮` (which fixes
    `r₀`): `σ (w r₀) = csign σ r₀ · w r₀`. -/
theorem BSD_cocycleSign_master_root0_Q (𝔮 : BSD_PlaceQ)
    (a : BSD_SchaeferL_Qˣ) (β : BSD_SchaeferTensor_Qˣ)
    (hβ : β ^ 2 = BSD_diagUnit_Q a) (σ : BSD_galoisGroup_Q)
    (hσ : σ ∈ BSD_decompGroupRel_Q 𝔮 BSD_Lfield_Q) :
    σ (BSD_splitHom_Q (β : BSD_SchaeferTensor_Q)
        BSD_root0OfEmb_Q)
      = BSD_cocycleSign_Q β σ BSD_root0OfEmb_Q
        * BSD_splitHom_Q (β : BSD_SchaeferTensor_Q)
          BSD_root0OfEmb_Q := by
  have hσfix : BSD_rootAct_Q σ BSD_root0OfEmb_Q
      = BSD_root0OfEmb_Q :=
    BSD_rootAct_root0OfEmb_of_mem_decompGroupRel_Q 𝔮 σ hσ
  have hfix : BSD_rootAct_Q σ.symm BSD_root0OfEmb_Q
      = BSD_root0OfEmb_Q := by
    have h := BSD_rootAct_symm_rootAct_Q σ
      BSD_root0OfEmb_Q
    rw [hσfix] at h
    exact h
  have h := BSD_cocycleSign_master_Q a β hβ σ
    BSD_root0OfEmb_Q
  rwa [hfix] at h

/-- **Cocycle composition**: the sign at a product `σ * τ`
    is the sign at `σ` times the `σ`-translate of the sign
    at `τ`, at the root-transported index. Pure unit
    algebra: `c_{στ} = σ(c_τ) · c_σ`. -/
theorem BSD_cocycleSign_comp_Q (β : BSD_SchaeferTensor_Qˣ)
    (σ τ : BSD_galoisGroup_Q) (r : BSD_SchaeferRootSet_Q) :
    BSD_cocycleSign_Q β (σ * τ) r
      = BSD_cocycleSign_Q β σ r
        * σ (BSD_cocycleSign_Q β τ
            (BSD_rootAct_Q σ.symm r)) := by
  have h1 : BSD_tensorActUnits_Q τ β
      = (BSD_tensorActUnits_Q τ β * β⁻¹) * β := by
    rw [mul_assoc, inv_mul_cancel, mul_one]
  have hunit : BSD_tensorActUnits_Q (σ * τ) β * β⁻¹
      = BSD_tensorActUnits_Q σ
          (BSD_tensorActUnits_Q τ β * β⁻¹)
        * (BSD_tensorActUnits_Q σ β * β⁻¹) := by
    calc BSD_tensorActUnits_Q (σ * τ) β * β⁻¹
        = BSD_tensorActUnits_Q σ
            (BSD_tensorActUnits_Q τ β) * β⁻¹ := by
          rw [BSD_tensorActUnits_comp_Q]
      _ = BSD_tensorActUnits_Q σ
            ((BSD_tensorActUnits_Q τ β * β⁻¹) * β)
            * β⁻¹ := by
          rw [← h1]
      _ = (BSD_tensorActUnits_Q σ
            (BSD_tensorActUnits_Q τ β * β⁻¹)
          * BSD_tensorActUnits_Q σ β) * β⁻¹ := by
          rw [map_mul]
      _ = BSD_tensorActUnits_Q σ
            (BSD_tensorActUnits_Q τ β * β⁻¹)
          * (BSD_tensorActUnits_Q σ β * β⁻¹) := by
          rw [mul_assoc]
  have hsplit : ∀ x : BSD_SchaeferTensor_Q,
      BSD_splitHom_Q (BSD_tensorAct_Q σ x) r
        = σ (BSD_splitHom_Q x
            (BSD_rootAct_Q σ.symm r)) := by
    intro x
    have h := congrFun (BSD_split_intertwine_Q σ x) r
    rwa [BSD_piAct_Q] at h
  show BSD_splitHom_Q
      ((BSD_tensorActUnits_Q (σ * τ) β * β⁻¹ :
        BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q) r
    = BSD_splitHom_Q
        ((BSD_tensorActUnits_Q σ β * β⁻¹ :
          BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q) r
      * σ (BSD_splitHom_Q
          ((BSD_tensorActUnits_Q τ β * β⁻¹ :
            BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
          (BSD_rootAct_Q σ.symm r))
  rw [hunit, Units.val_mul, map_mul, Pi.mul_apply,
    BSD_tensorActUnits_apply_Q, hsplit, mul_comm]

/-- **The ν-product identity**: at general `NormSq`, the
    Galois action on the chosen square root of the norm
    is the product of the cocycle signs over all roots,
    times the root itself. The product of the components
    of `β` is a square root of `algebraMap (N a)`
    (`BSD_prod_embAt_Q`), and the master identity
    transports it. -/
theorem BSD_cocycleSign_sqrt_norm_Q (a : BSD_SchaeferL_Qˣ)
    (β : BSD_SchaeferTensor_Qˣ)
    (hβ : β ^ 2 = BSD_diagUnit_Q a) (σ : BSD_galoisGroup_Q) :
    σ (BSD_sqrt_Q (algebraMap ℚ BSD_KbarQ
        (Algebra.norm ℚ (a : BSD_SchaeferL_Q))))
      = (∏ r, BSD_cocycleSign_Q β σ r)
        * BSD_sqrt_Q (algebraMap ℚ BSD_KbarQ
            (Algebra.norm ℚ (a : BSD_SchaeferL_Q))) := by
  classical
  have hW2 : (∏ r, BSD_splitHom_Q
        (β : BSD_SchaeferTensor_Q) r) ^ 2
      = algebraMap ℚ BSD_KbarQ
          (Algebra.norm ℚ (a : BSD_SchaeferL_Q)) := by
    calc (∏ r, BSD_splitHom_Q
          (β : BSD_SchaeferTensor_Q) r) ^ 2
        = ∏ r, (BSD_splitHom_Q
            (β : BSD_SchaeferTensor_Q) r) ^ 2 := by
          rw [pow_two, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl (fun r _ => by
            rw [pow_two])
      _ = ∏ r, BSD_embAt_Q r (a : BSD_SchaeferL_Q) :=
          Finset.prod_congr rfl (fun r _ =>
            BSD_splitHom_invariant_sqrt_sq_Q a β hβ r)
      _ = algebraMap ℚ BSD_KbarQ
            (Algebra.norm ℚ (a : BSD_SchaeferL_Q)) :=
          BSD_prod_embAt_Q (a : BSD_SchaeferL_Q)
  have hσW : σ (∏ r, BSD_splitHom_Q
        (β : BSD_SchaeferTensor_Q) r)
      = (∏ r, BSD_cocycleSign_Q β σ r)
        * ∏ r, BSD_splitHom_Q
            (β : BSD_SchaeferTensor_Q) r := by
    have h1 : σ (∏ r, BSD_splitHom_Q
          (β : BSD_SchaeferTensor_Q) r)
        = ∏ r, σ (BSD_splitHom_Q
            (β : BSD_SchaeferTensor_Q) r) :=
      map_prod σ _ _
    have h2 : (∏ r, σ (BSD_splitHom_Q
          (β : BSD_SchaeferTensor_Q) r))
        = ∏ r, σ (BSD_splitHom_Q
            (β : BSD_SchaeferTensor_Q)
            (BSD_rootAct_Q σ.symm r)) := by
      let e : BSD_SchaeferRootSet_Q ≃ BSD_SchaeferRootSet_Q :=
        ⟨fun r => BSD_rootAct_Q σ.symm r,
         fun r => BSD_rootAct_Q σ r,
         fun r => BSD_rootAct_rootAct_symm_Q σ r,
         fun r => BSD_rootAct_symm_rootAct_Q σ r⟩
      exact (Equiv.prod_comp e
        (fun s => σ (BSD_splitHom_Q
          (β : BSD_SchaeferTensor_Q) s))).symm
    have h3 : (∏ r, σ (BSD_splitHom_Q
          (β : BSD_SchaeferTensor_Q)
          (BSD_rootAct_Q σ.symm r)))
        = ∏ r, (BSD_cocycleSign_Q β σ r
            * BSD_splitHom_Q
              (β : BSD_SchaeferTensor_Q) r) :=
      Finset.prod_congr rfl (fun r _ =>
        BSD_cocycleSign_master_Q a β hβ σ r)
    rw [h1, h2, h3, Finset.prod_mul_distrib]
  have hs2 : (BSD_sqrt_Q (algebraMap ℚ BSD_KbarQ
        (Algebra.norm ℚ (a : BSD_SchaeferL_Q)))) ^ 2
      = algebraMap ℚ BSD_KbarQ
          (Algebra.norm ℚ (a : BSD_SchaeferL_Q)) :=
    BSD_sqrt_sq_Q _
  have hsw : BSD_sqrt_Q (algebraMap ℚ BSD_KbarQ
        (Algebra.norm ℚ (a : BSD_SchaeferL_Q)))
      = ∏ r, BSD_splitHom_Q (β : BSD_SchaeferTensor_Q) r
    ∨ BSD_sqrt_Q (algebraMap ℚ BSD_KbarQ
        (Algebra.norm ℚ (a : BSD_SchaeferL_Q)))
      = - ∏ r, BSD_splitHom_Q
          (β : BSD_SchaeferTensor_Q) r :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hs2, hW2])
  rcases hsw with h | h
  · rw [h, hσW]
  · rw [h, map_neg, hσW]; ring

/-- **Swap transport**: when `σ` fixes `r₀` and swaps the
    sibling roots `r₁, r₂`, the ν-product identity at `σ`
    collapses to the sign at `r₀` times the sign of `σ²`
    at `r₁`: the two sibling signs merge into the `σ²`
    sign by the composition law (each sign is `±1`, hence
    fixed by `σ`). -/
theorem BSD_cocycleSign_swap_transport_Q
    (a : BSD_SchaeferL_Qˣ) (β : BSD_SchaeferTensor_Qˣ)
    (hβ : β ^ 2 = BSD_diagUnit_Q a) (σ : BSD_galoisGroup_Q)
    {r₁ r₂ : BSD_SchaeferRootSet_Q}
    (h01 : BSD_root0OfEmb_Q ≠ r₁)
    (h02 : BSD_root0OfEmb_Q ≠ r₂) (h12 : r₁ ≠ r₂)
    (hmem : ∀ r : BSD_SchaeferRootSet_Q,
      r = BSD_root0OfEmb_Q ∨ r = r₁ ∨ r = r₂)
    (h12' : BSD_rootAct_Q σ r₁ = r₂)
    (h21' : BSD_rootAct_Q σ r₂ = r₁) :
    BSD_cocycleSign_Q β σ BSD_root0OfEmb_Q
        * BSD_cocycleSign_Q β (σ * σ) r₁
        * BSD_sqrt_Q (algebraMap ℚ BSD_KbarQ
            (Algebra.norm ℚ (a : BSD_SchaeferL_Q)))
      = σ (BSD_sqrt_Q (algebraMap ℚ BSD_KbarQ
            (Algebra.norm ℚ (a : BSD_SchaeferL_Q)))) := by
  classical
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
  have hsymm : BSD_rootAct_Q σ.symm r₁ = r₂ := by
    have h := BSD_rootAct_symm_rootAct_Q σ r₂
    rw [h21'] at h
    exact h
  have hcomp : BSD_cocycleSign_Q β (σ * σ) r₁
      = BSD_cocycleSign_Q β σ r₁
        * BSD_cocycleSign_Q β σ r₂ := by
    rw [BSD_cocycleSign_comp_Q, hsymm]
    congr 1
    rcases BSD_cocycleSign_eq_one_or_neg_one_Q a β hβ σ r₂
      with h | h
    · rw [h, map_one]
    · rw [h, map_neg, map_one]
  have hP : (∏ r, BSD_cocycleSign_Q β σ r)
      = BSD_cocycleSign_Q β σ BSD_root0OfEmb_Q
        * BSD_cocycleSign_Q β (σ * σ) r₁ := by
    have h3 := hprod3 (fun r => BSD_cocycleSign_Q β σ r)
    rw [mul_assoc] at h3
    rw [h3, ← hcomp]
  rw [← hP]
  exact (BSD_cocycleSign_sqrt_norm_Q a β hβ σ).symm

/-- **The class-level criterion**: for any square root
    `β` of the diagonal of the class representative,
    `x` splits at `𝔮` iff every element of the relative
    decomposition group has cocycle sign `1` at `r₀`.
    The chosen square root of `ι₀ ã` is `±` the `r₀`
    component of `β`, and the master identity at `r₀`
    reads its Galois action through the sign. -/
theorem BSD_splitsAt_iff_cocycleSign_Q (𝔮 : BSD_PlaceQ)
    (x : BSD_SchaeferSqClasses_Q) (β : BSD_SchaeferTensor_Qˣ)
    (hβ : β ^ 2 = BSD_diagUnit_Q (BSD_classRep_Q x)) :
    BSD_splitsAt_Q 𝔮 x ↔
      ∀ σ ∈ BSD_decompGroupRel_Q 𝔮 BSD_Lfield_Q,
        BSD_cocycleSign_Q β σ BSD_root0OfEmb_Q = 1 := by
  classical
  have hw2 : (BSD_splitHom_Q (β : BSD_SchaeferTensor_Q)
        BSD_root0OfEmb_Q) ^ 2
      = BSD_schaeferEmb0_Q
          (BSD_classRep_Q x : BSD_SchaeferL_Q) := by
    rw [BSD_splitHom_invariant_sqrt_sq_Q
      (BSD_classRep_Q x) β hβ BSD_root0OfEmb_Q,
      BSD_embAt_root0OfEmb_Q]
  have hs2 : (BSD_sqrt_Q (BSD_schaeferEmb0_Q
        (BSD_classRep_Q x : BSD_SchaeferL_Q))) ^ 2
      = BSD_schaeferEmb0_Q
          (BSD_classRep_Q x : BSD_SchaeferL_Q) :=
    BSD_sqrt_sq_Q _
  have hsw : BSD_sqrt_Q (BSD_schaeferEmb0_Q
        (BSD_classRep_Q x : BSD_SchaeferL_Q))
      = BSD_splitHom_Q (β : BSD_SchaeferTensor_Q)
          BSD_root0OfEmb_Q
    ∨ BSD_sqrt_Q (BSD_schaeferEmb0_Q
        (BSD_classRep_Q x : BSD_SchaeferL_Q))
      = - BSD_splitHom_Q (β : BSD_SchaeferTensor_Q)
          BSD_root0OfEmb_Q :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hs2, hw2])
  have hsne : BSD_sqrt_Q (BSD_schaeferEmb0_Q
        (BSD_classRep_Q x : BSD_SchaeferL_Q)) ≠ 0 := by
    have hne : BSD_schaeferEmb0_Q
        (BSD_classRep_Q x : BSD_SchaeferL_Q) ≠ 0 := by
      intro h0
      have h3 : (BSD_classRep_Q x : BSD_SchaeferL_Q)
          = 0 := by
        have h4 : BSD_schaeferEmb0_Q
            (BSD_classRep_Q x : BSD_SchaeferL_Q)
            = BSD_schaeferEmb0_Q 0 := by
          rw [h0, map_zero]
        exact (BSD_schaeferEmb0_Q).injective h4
      exact Units.ne_zero (BSD_classRep_Q x) h3
    intro h0
    apply hne
    rw [← hs2, h0]
    simp
  constructor
  · intro hsplit σ hσ
    have hmaster := BSD_cocycleSign_master_root0_Q 𝔮
      (BSD_classRep_Q x) β hβ σ hσ
    have hσs : σ (BSD_sqrt_Q (BSD_schaeferEmb0_Q
          (BSD_classRep_Q x : BSD_SchaeferL_Q)))
        = BSD_sqrt_Q (BSD_schaeferEmb0_Q
            (BSD_classRep_Q x : BSD_SchaeferL_Q)) :=
      hsplit σ hσ
    have hkey : BSD_cocycleSign_Q β σ BSD_root0OfEmb_Q
        * BSD_sqrt_Q (BSD_schaeferEmb0_Q
            (BSD_classRep_Q x : BSD_SchaeferL_Q))
        = σ (BSD_sqrt_Q (BSD_schaeferEmb0_Q
            (BSD_classRep_Q x : BSD_SchaeferL_Q))) := by
      rcases hsw with h | h
      · rw [h]; exact hmaster.symm
      · rw [h, map_neg, hmaster, mul_neg]
    have hfin : BSD_cocycleSign_Q β σ BSD_root0OfEmb_Q
        * BSD_sqrt_Q (BSD_schaeferEmb0_Q
            (BSD_classRep_Q x : BSD_SchaeferL_Q))
        = 1 * BSD_sqrt_Q (BSD_schaeferEmb0_Q
            (BSD_classRep_Q x : BSD_SchaeferL_Q)) := by
      rw [one_mul, hkey, hσs]
    exact mul_right_cancel₀ hsne hfin
  · intro hsign σ hσ
    have hmaster := BSD_cocycleSign_master_root0_Q 𝔮
      (BSD_classRep_Q x) β hβ σ hσ
    have h1 : BSD_cocycleSign_Q β σ BSD_root0OfEmb_Q
        = 1 := hsign σ hσ
    have hσw : σ (BSD_splitHom_Q
          (β : BSD_SchaeferTensor_Q) BSD_root0OfEmb_Q)
        = BSD_splitHom_Q (β : BSD_SchaeferTensor_Q)
            BSD_root0OfEmb_Q := by
      rw [hmaster, h1, one_mul]
    rcases hsw with h | h
    · rw [h]; exact hσw
    · rw [h, map_neg, hσw]

/-- **The criterion, resSq form**: cocycle signs `1` at
    `r₀` throughout the relative decomposition group give
    the residue-square condition at `𝔮` (away from the
    prime `2`), through `BSD_resSq_of_splitsAt_Q`. -/
theorem BSD_resSq_of_cocycleSign_Q (𝔮 : BSD_PlaceQ)
    (x : BSD_SchaeferSqClasses_Q) (β : BSD_SchaeferTensor_Qˣ)
    (hβ : β ^ 2 = BSD_diagUnit_Q (BSD_classRep_Q x))
    (h2 : (2 : BSD_SchaeferOL_Q) ∉ BSD_contractToL_Q 𝔮)
    (hsign : ∀ σ ∈ BSD_decompGroupRel_Q 𝔮 BSD_Lfield_Q,
      BSD_cocycleSign_Q β σ BSD_root0OfEmb_Q = 1) :
    BSD_resSq_Q 𝔮 x :=
  BSD_resSq_of_splitsAt_Q 𝔮 x h2
    ((BSD_splitsAt_iff_cocycleSign_Q 𝔮 x β hβ).mpr hsign)

/-- Multiplying a root by a diagonal unit does not
    change its cocycle signs: the diagonal factor is
    fixed by every `σ` and cancels against its own
    inverse. -/
theorem BSD_cocycleSign_mul_diagUnit_Q
    (β : BSD_SchaeferTensor_Qˣ) (u : BSD_SchaeferL_Qˣ)
    (σ : BSD_galoisGroup_Q) (r : BSD_SchaeferRootSet_Q) :
    BSD_cocycleSign_Q (β * BSD_diagUnit_Q u) σ r
      = BSD_cocycleSign_Q β σ r := by
  have hunit : BSD_tensorActUnits_Q σ
        (β * BSD_diagUnit_Q u) * (β * BSD_diagUnit_Q u)⁻¹
      = BSD_tensorActUnits_Q σ β * β⁻¹ := by
    rw [map_mul, BSD_tensorActUnits_diagUnit_Q,
      mul_inv_rev, mul_assoc,
      ← mul_assoc (BSD_diagUnit_Q u) (BSD_diagUnit_Q u)⁻¹
        β⁻¹, mul_inv_cancel, one_mul]
  unfold BSD_cocycleSign_Q
  rw [hunit]

/-- **The `(1,1)`-fiber recovery**: at `δ = 1` and
    `NormSq = 1` the criterion's sign condition is
    discharged by the invariant root of (K), transported
    to a root of the diagonal of the class representative
    (`β := γ * diagUnit u`, with `classRep x = a₀ · u²`
    the representative alignment of (K)); the conclusion
    is (K)'s `BSD_splitsAt_Q`, proved here through the
    criterion — the sign transport generalizes (K)'s
    η-half, it does not re-assume it. -/
theorem BSD_splitsAt_of_delta_eq_one_of_normSq_eq_one_sign_Q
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
  have hβ : (γ * BSD_diagUnit_Q u) ^ 2
      = BSD_diagUnit_Q (BSD_classRep_Q x) := by
    rw [mul_pow, hγ2, pow_two,
      ← BSD_diagUnit_mul_Q, ← BSD_diagUnit_mul_Q, ← hu]
  apply (BSD_splitsAt_iff_cocycleSign_Q 𝔮 x
    (γ * BSD_diagUnit_Q u) hβ).mpr
  intro σ hσ
  rw [BSD_cocycleSign_mul_diagUnit_Q]
  have hmaster := BSD_cocycleSign_master_root0_Q 𝔮 a₀ γ
    hγ2 σ hσ
  have hfix := BSD_decompGroupRel_splitHom_root0_Q 𝔮 a₀
    (by rw [hclass]; exact hN) γ hγinv hγ2 σ hσ
  have hwne := BSD_splitHom_root_ne_zero_Q a₀ γ hγ2
    BSD_root0OfEmb_Q
  rw [hfix] at hmaster
  have hfin : BSD_cocycleSign_Q γ σ BSD_root0OfEmb_Q
      * BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
          BSD_root0OfEmb_Q
      = 1 * BSD_splitHom_Q (γ : BSD_SchaeferTensor_Q)
          BSD_root0OfEmb_Q := by
    rw [one_mul]; exact hmaster.symm
  exact mul_right_cancel₀ hwne hfin
