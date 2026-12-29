import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Towers.BSD.BSD_SchaeferJNormPresent

namespace Towers.BSD

/-! # J component (b), sub-packages 1–2: the norm–quotient
    compatibility via localization

The quotient compatibility
`mk 𝔭T (intNorm x) = Algebra.norm (𝓞_L ⧸ 𝔭T) (mk (𝔭T.map) x)`
is not a lemma at the integral level (`𝓞_{Mˢ}` is not
free over `𝓞_L`).  The route is localization at `𝔭T`:
the integer norm localizes
(`Algebra.intNorm_eq_of_isLocalization`), the localized
ring of integers is finite free over the DVR
`Localization.AtPrime 𝔭T` (finite torsion-free over a
PID), so there the integer norm is the algebra norm
(`Algebra.intNorm_eq_norm`), and the algebra norm base
changes to the residue field through the determinant
(`LinearMap.det_baseChange`) and the tensor quotient
identification.  This module lands the first two
sub-packages and the residue-field base change; the
quotient-of-localization identification and the
assembled compatibility are in
`BSD_SchaeferJNormQuotLoc`.

Model-internal.  No finiteness / Sel² = 0 /
Ш[2] = 0 claim. -/

open scoped Classical
open scoped nonZeroDivisors
open TensorProduct

attribute [local instance] FractionRing.liftAlgebra

set_option maxHeartbeats 3200000

section JNormLoc

variable {M : IntermediateField ↥BSD_Lfield_Q BSD_KbarQ}
  [FiniteDimensional ↥BSD_Lfield_Q ↥M]
  [FiniteDimensional ℚ ↥BSD_Lfield_Q]
  [FiniteDimensional ℚ ↥(M.restrictScalars ℚ)]
variable (𝔭T : Ideal (BSD_OLOf_Q BSD_Lfield_Q)) [𝔭T.IsPrime]
  (h𝔭T0 : 𝔭T ≠ ⊥)

/-- The localizing submonoid of `𝓞_{Mˢ}` lies in the
    non-zero-divisors: it is the image of the prime
    complement, and the algebra map of rings of
    integers is injective. -/
theorem BSD_algebraMapSubmonoid_le_nonZeroDivisors_Q :
    Algebra.algebraMapSubmonoid
        (BSD_OLOf_Q (M.restrictScalars ℚ)) 𝔭T.primeCompl
      ≤ (BSD_OLOf_Q (M.restrictScalars ℚ))⁰ := by
  rw [Algebra.algebraMapSubmonoid,
    Submonoid.map_le_iff_le_comap]
  intro r hr
  rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
  intro h
  have hr0 : r = 0 :=
    FaithfulSMul.algebraMap_injective _ _ (by rw [h, map_zero])
  exact hr (hr0 ▸ Ideal.zero_mem 𝔭T)

/-- The localized ring of integers is a Dedekind
    domain (a localization of the Dedekind domain
    `𝓞_{Mˢ}`), hence integrally closed.  An instance,
    since `Algebra.intNorm` at the localized pair
    needs it during statement elaboration. -/
instance BSD_isIntegrallyClosed_localization_Q :
    IsIntegrallyClosed (Localization
      (Algebra.algebraMapSubmonoid
        (BSD_OLOf_Q (M.restrictScalars ℚ)) 𝔭T.primeCompl)) := by
  haveI : IsDedekindDomain (Localization
      (Algebra.algebraMapSubmonoid
        (BSD_OLOf_Q (M.restrictScalars ℚ)) 𝔭T.primeCompl)) :=
    IsLocalization.isDedekindDomain
      (BSD_OLOf_Q (M.restrictScalars ℚ))
      (BSD_algebraMapSubmonoid_le_nonZeroDivisors_Q 𝔭T) _
  exact (isIntegrallyClosed_iff_isIntegralClosure
    (FractionRing _)).mpr IsDedekindRing.toIsIntegralClosure

/-- The residue field structure on the quotient of
    the localization at `𝔭T` by its maximal ideal
    (the analogue of `BSD_residueFieldOf_Q` for the
    localized base). -/
noncomputable instance BSD_localizedResidueField_Q :
    Field (Localization.AtPrime 𝔭T ⧸
      IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭T)) :=
  Ideal.Quotient.field _

/-- **Sub-package 1 (localization of the integer
    norm)**: the integer norm commutes with
    localization at `𝔭T`. -/
theorem BSD_intNorm_localization_Q
    (x : BSD_OLOf_Q (M.restrictScalars ℚ)) :
    algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (Localization.AtPrime 𝔭T)
        (Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
          (BSD_OLOf_Q (M.restrictScalars ℚ)) x)
      = Algebra.intNorm (Localization.AtPrime 𝔭T)
          (Localization (Algebra.algebraMapSubmonoid
            (BSD_OLOf_Q (M.restrictScalars ℚ)) 𝔭T.primeCompl))
          (algebraMap (BSD_OLOf_Q (M.restrictScalars ℚ))
            (Localization (Algebra.algebraMapSubmonoid
              (BSD_OLOf_Q (M.restrictScalars ℚ))
                𝔭T.primeCompl)) x) :=
  Algebra.intNorm_eq_of_isLocalization 𝔭T.primeCompl x

/-- **Sub-package 2a (freeness at the DVR)**: over
    the localization at `𝔭T` — a DVR, hence a PID —
    the localized ring of integers is finite free
    (finite torsion-free over a PID), so the integer
    norm there is the algebra norm. -/
theorem BSD_intNorm_localization_eq_norm_Q
    (y : Localization (Algebra.algebraMapSubmonoid
      (BSD_OLOf_Q (M.restrictScalars ℚ)) 𝔭T.primeCompl)) :
    Algebra.intNorm (Localization.AtPrime 𝔭T)
        (Localization (Algebra.algebraMapSubmonoid
          (BSD_OLOf_Q (M.restrictScalars ℚ)) 𝔭T.primeCompl)) y
      = Algebra.norm (Localization.AtPrime 𝔭T) y := by
  set Aₘ := Localization.AtPrime 𝔭T with hAₘ
  set Bₘ := Localization (Algebra.algebraMapSubmonoid
    (BSD_OLOf_Q (M.restrictScalars ℚ)) 𝔭T.primeCompl) with hBₘ
  rw [Algebra.intNorm_eq_norm Aₘ Bₘ]

/-- **Sub-package 2b (norm base change to the residue
    field)**: the algebra norm over the DVR localization
    commutes with reduction modulo the maximal ideal,
    the quotient carrying its canonical quotient-algebra
    structure over the residue field.  Via the tensor
    quotient identification
    `Bₘ ⧸ 𝔪Bₘ ≃ₐ (Aₘ ⧸ 𝔪) ⊗[Aₘ] Bₘ`, the norm is the
    determinant of left multiplication, and the
    determinant base-changes. -/
theorem BSD_norm_quotient_localization_Q
    (y : Localization (Algebra.algebraMapSubmonoid
      (BSD_OLOf_Q (M.restrictScalars ℚ)) 𝔭T.primeCompl)) :
    algebraMap (Localization.AtPrime 𝔭T)
        (Localization.AtPrime 𝔭T ⧸ IsLocalRing.maximalIdeal
          (Localization.AtPrime 𝔭T))
        (Algebra.norm (Localization.AtPrime 𝔭T) y)
      = Algebra.norm
          (Localization.AtPrime 𝔭T ⧸ IsLocalRing.maximalIdeal
            (Localization.AtPrime 𝔭T))
          (Ideal.Quotient.mk
            ((IsLocalRing.maximalIdeal
              (Localization.AtPrime 𝔭T)).map
              (algebraMap (Localization.AtPrime 𝔭T)
                (Localization (Algebra.algebraMapSubmonoid
                  (BSD_OLOf_Q (M.restrictScalars ℚ))
                    𝔭T.primeCompl)))) y) := by
  classical
  revert y
  set Aₘ := Localization.AtPrime 𝔭T with hAₘ
  set Bₘ := Localization (Algebra.algebraMapSubmonoid
    (BSD_OLOf_Q (M.restrictScalars ℚ)) 𝔭T.primeCompl) with hBₘ
  set 𝔪 := IsLocalRing.maximalIdeal Aₘ with h𝔪
  set κₘ := Aₘ ⧸ 𝔪 with hκₘ
  intro y
  -- the tensor quotient identification, rebuilt
  -- in-context (house pattern, cf. JCRT) so the
  -- algebra instances align with the norm transport
  set e' : @AlgEquiv κₘ (Bₘ ⧸ 𝔪.map (algebraMap Aₘ Bₘ))
      (κₘ ⊗[Aₘ] Bₘ) _ _ _
      Ideal.Quotient.algebraQuotientMapQuotient
      Algebra.TensorProduct.leftAlgebra :=
    @AlgEquiv.ofRingEquiv _ _ _ _ _ _
      Ideal.Quotient.algebraQuotientMapQuotient
      Algebra.TensorProduct.leftAlgebra
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor
        Bₘ 𝔪).toRingEquiv (by
        intro r
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
        exact (Algebra.TensorProduct.quotIdealMapEquivQuotTensor
          Bₘ 𝔪).commutes _) with hedef'
  have hmk : e' (Ideal.Quotient.mk
        (𝔪.map (algebraMap Aₘ Bₘ)) y) = 1 ⊗ₜ[Aₘ] y :=
    Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk
      Bₘ 𝔪 y
  -- the norm on the tensor product is the base-changed
  -- determinant
  have hlmul : Algebra.lmul κₘ (κₘ ⊗[Aₘ] Bₘ) (1 ⊗ₜ[Aₘ] y)
      = (Algebra.lmul Aₘ Bₘ y).baseChange κₘ := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [BSD_lmul_apply_Q,
        Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, LinearMap.baseChange_tmul,
        BSD_lmul_apply_Q]
    | add x₁ x₂ ih₁ ih₂ =>
      rw [map_add, map_add, ih₁, ih₂]
  have hdet : Algebra.norm κₘ
        ((1 ⊗ₜ[Aₘ] y) : κₘ ⊗[Aₘ] Bₘ)
      = algebraMap Aₘ κₘ (Algebra.norm Aₘ y) := by
    conv_lhs => rw [Algebra.norm_apply]
    rw [hlmul, LinearMap.det_baseChange,
      ← Algebra.norm_apply]
  rw [← hmk] at hdet
  have hnorme : Algebra.norm κₘ
        (e' (Ideal.Quotient.mk (𝔪.map (algebraMap Aₘ Bₘ)) y))
      = Algebra.norm κₘ
        (Ideal.Quotient.mk (𝔪.map (algebraMap Aₘ Bₘ)) y) :=
    BSD_norm_algEquiv_Q _ _
  exact hdet.symm.trans hnorme

end JNormLoc

end Towers.BSD
