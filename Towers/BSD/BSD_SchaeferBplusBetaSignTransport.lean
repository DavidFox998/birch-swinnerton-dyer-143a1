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
