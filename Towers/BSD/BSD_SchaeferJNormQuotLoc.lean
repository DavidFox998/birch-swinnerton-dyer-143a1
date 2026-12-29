import Towers.BSD.BSD_SchaeferJCRT
import Towers.BSD.BSD_SchaeferJNormLoc

namespace Towers.BSD

/-! # J component (b), sub-package 3 and headline:
    the quotient-of-localization identification and
    the norm–quotient compatibility

Sub-package 3 identifies the two residue quotients
across the localization at `𝔭T`: the residue fields
`𝓞_L ⧸ 𝔭T` and `Localization.AtPrime 𝔭T ⧸ 𝔪` are
ring-equivalent (`BSD_residueEquivLocalization_Q`),
and the quotient rings of integers
`𝓞_{Mˢ} ⧸ 𝔭T.map` and `Bₘ ⧸ 𝔪.map` are algebra
equivalent over the residue field
(`BSD_quotientLocalizationEquiv_Q`), the target
carrying the induced quotient algebra structure
(`BSD_localizedQuotientAlgebra_Q`).  Composing with
sub-packages 1–2 (`BSD_SchaeferJNormLoc`) gives the
headline compatibility: for `x : 𝓞_{Mˢ}`, the residue
class of the integer norm is the algebra norm, for
the `BSD_quotientAlgebra_Q` structure, of the residue
class of `x` (`BSD_norm_quotient_map_compat_Q`).

Model-internal.  No finiteness / Sel² = 0 /
Ш[2] = 0 claim. -/

open scoped Classical
open scoped nonZeroDivisors

set_option maxHeartbeats 12800000

section JNormQuotLoc

variable {M : IntermediateField ↥BSD_Lfield_Q BSD_KbarQ}
  [FiniteDimensional ↥BSD_Lfield_Q ↥M]
  [FiniteDimensional ℚ ↥BSD_Lfield_Q]
  [FiniteDimensional ℚ ↥(M.restrictScalars ℚ)]
variable (𝔭T : Ideal (BSD_OLOf_Q BSD_Lfield_Q)) [𝔭T.IsPrime]
  (h𝔭T0 : 𝔭T ≠ ⊥)

/-- The image of `𝔭T` in the localization at `𝔭T`
    lies in the maximal ideal. -/
theorem BSD_algebraMap_mem_maximalIdeal_localization_Q
    (r : BSD_OLOf_Q BSD_Lfield_Q) (hr : r ∈ 𝔭T) :
    algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (Localization.AtPrime 𝔭T) r
      ∈ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭T) := by
  have hr' : r ∈ (IsLocalRing.maximalIdeal
      (Localization.AtPrime 𝔭T)).under
      (BSD_OLOf_Q BSD_Lfield_Q) := by
    rw [Localization.AtPrime.under_maximalIdeal]
    exact hr
  exact hr'

/-- The image of `𝔭T` in the localized ring of
    integers lies in the extended maximal ideal. -/
theorem BSD_algebraMap_mem_map_localization_Q
    (r : BSD_OLOf_Q BSD_Lfield_Q) (hr : r ∈ 𝔭T) :
    algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (Localization (Algebra.algebraMapSubmonoid
          (BSD_OLOf_Q (M.restrictScalars ℚ)) 𝔭T.primeCompl)) r
      ∈ (IsLocalRing.maximalIdeal
          (Localization.AtPrime 𝔭T)).map
          (algebraMap (Localization.AtPrime 𝔭T)
            (Localization (Algebra.algebraMapSubmonoid
              (BSD_OLOf_Q (M.restrictScalars ℚ))
                𝔭T.primeCompl))) := by
  rw [IsScalarTower.algebraMap_apply
    (BSD_OLOf_Q BSD_Lfield_Q) (Localization.AtPrime 𝔭T)
    (Localization (Algebra.algebraMapSubmonoid
      (BSD_OLOf_Q (M.restrictScalars ℚ)) 𝔭T.primeCompl)) r]
  exact Ideal.mem_map_of_mem _
    (BSD_algebraMap_mem_maximalIdeal_localization_Q 𝔭T r hr)

/-- The canonical homomorphism from the residue field
    `𝓞_L ⧸ 𝔭T` to the residue field of the
    localization. -/
noncomputable def BSD_residueHomLocalization_Q :
    (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭T) →+*
      (Localization.AtPrime 𝔭T ⧸ IsLocalRing.maximalIdeal
        (Localization.AtPrime 𝔭T)) :=
  Ideal.Quotient.lift 𝔭T
    ((Ideal.Quotient.mk _).comp
      (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (Localization.AtPrime 𝔭T)))
    (fun r hr => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact BSD_algebraMap_mem_maximalIdeal_localization_Q
        𝔭T r hr)

theorem BSD_residueHomLocalization_mk_Q
    (a : BSD_OLOf_Q BSD_Lfield_Q) :
    BSD_residueHomLocalization_Q 𝔭T
        (Ideal.Quotient.mk 𝔭T a)
      = Ideal.Quotient.mk _
          (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
            (Localization.AtPrime 𝔭T) a) := by
  unfold BSD_residueHomLocalization_Q
  rw [Ideal.Quotient.lift_mk, RingHom.comp_apply]

/-- The homomorphism from the localization at `𝔭T`
    to the residue field `𝓞_L ⧸ 𝔭T` induced by the
    quotient map (elements of the prime complement map
    to units of the residue field). -/
noncomputable def BSD_localizationResidueLift_Q
    [𝔭T.IsMaximal] :
    (Localization.AtPrime 𝔭T) →+*
      (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭T) :=
  IsLocalization.lift
    (g := Ideal.Quotient.mk 𝔭T)
    (fun y => by
      have hy : (y : BSD_OLOf_Q BSD_Lfield_Q) ∉ 𝔭T :=
        Ideal.mem_primeCompl_iff.mp y.2
      exact isUnit_iff_ne_zero.mpr
        (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]))

theorem BSD_localizationResidueLift_algebraMap_Q
    [𝔭T.IsMaximal] (a : BSD_OLOf_Q BSD_Lfield_Q) :
    BSD_localizationResidueLift_Q 𝔭T
        (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
          (Localization.AtPrime 𝔭T) a)
      = Ideal.Quotient.mk 𝔭T a := by
  unfold BSD_localizationResidueLift_Q
  rw [IsLocalization.lift_eq]

/-- The canonical homomorphism from the residue field
    of the localization to `𝓞_L ⧸ 𝔭T`. -/
noncomputable def BSD_localizationResidueHom_Q
    [𝔭T.IsMaximal] :
    (Localization.AtPrime 𝔭T ⧸ IsLocalRing.maximalIdeal
      (Localization.AtPrime 𝔭T)) →+*
      (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭T) :=
  Ideal.Quotient.lift _
    (BSD_localizationResidueLift_Q 𝔭T)
    (fun b hb => by
      have hle : (IsLocalRing.maximalIdeal
          (Localization.AtPrime 𝔭T)) ≤ RingHom.ker
          (BSD_localizationResidueLift_Q 𝔭T) := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal,
          Ideal.map_le_iff_le_comap]
        intro r hr
        rw [Ideal.mem_comap, RingHom.mem_ker,
          BSD_localizationResidueLift_algebraMap_Q,
          Ideal.Quotient.eq_zero_iff_mem]
        exact hr
      have hb' := hle hb
      rwa [RingHom.mem_ker] at hb')

theorem BSD_localizationResidueHom_mk_Q [𝔭T.IsMaximal]
    (b : Localization.AtPrime 𝔭T) :
    BSD_localizationResidueHom_Q 𝔭T (Ideal.Quotient.mk _ b)
      = BSD_localizationResidueLift_Q 𝔭T b := by
  unfold BSD_localizationResidueHom_Q
  rw [Ideal.Quotient.lift_mk]

/-- **Sub-package 3a (the residue identification)**:
    the residue field of the localization at `𝔭T` is
    ring-equivalent to `𝓞_L ⧸ 𝔭T`. -/
noncomputable def BSD_residueEquivLocalization_Q
    [𝔭T.IsMaximal] :
    (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭T) ≃+*
      (Localization.AtPrime 𝔭T ⧸ IsLocalRing.maximalIdeal
        (Localization.AtPrime 𝔭T)) :=
  RingEquiv.ofBijective (BSD_residueHomLocalization_Q 𝔭T)
    (Function.bijective_iff_has_inverse.mpr
      ⟨BSD_localizationResidueHom_Q 𝔭T, by
        intro z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        rw [BSD_residueHomLocalization_mk_Q,
          BSD_localizationResidueHom_mk_Q,
          BSD_localizationResidueLift_algebraMap_Q], by
        intro z
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
        have hfl : (BSD_residueHomLocalization_Q 𝔭T).comp
            (BSD_localizationResidueLift_Q 𝔭T)
          = Ideal.Quotient.mk _ := by
          apply IsLocalization.ringHom_ext 𝔭T.primeCompl
          rw [RingHom.comp_assoc]
          apply RingHom.ext
          intro a
          simp only [RingHom.comp_apply,
            BSD_localizationResidueLift_algebraMap_Q,
            BSD_residueHomLocalization_mk_Q]
        rw [BSD_localizationResidueHom_mk_Q]
        exact DFunLike.congr_fun hfl b⟩)

/-- The residue identification sends a residue class
    to the residue class of its image in the
    localization. -/
theorem BSD_residueEquivLocalization_mk_Q [𝔭T.IsMaximal]
    (a : BSD_OLOf_Q BSD_Lfield_Q) :
    BSD_residueEquivLocalization_Q 𝔭T
        (Ideal.Quotient.mk 𝔭T a)
      = Ideal.Quotient.mk _
          (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
            (Localization.AtPrime 𝔭T) a) := by
  show BSD_residueHomLocalization_Q 𝔭T
      (Ideal.Quotient.mk 𝔭T a) = _
  rw [BSD_residueHomLocalization_mk_Q]

/-- The `𝓞_L ⧸ 𝔭T`-algebra structure on the
    quotient of the localized ring of integers by the
    extended maximal ideal, induced by
    `𝓞_L → Bₘ`. -/
noncomputable def BSD_localizedQuotientAlgebra_Q :
    Algebra (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭T)
      (Localization (Algebra.algebraMapSubmonoid
          (BSD_OLOf_Q (M.restrictScalars ℚ)) 𝔭T.primeCompl) ⧸
        (IsLocalRing.maximalIdeal
          (Localization.AtPrime 𝔭T)).map
          (algebraMap (Localization.AtPrime 𝔭T)
            (Localization (Algebra.algebraMapSubmonoid
              (BSD_OLOf_Q (M.restrictScalars ℚ))
                𝔭T.primeCompl)))) :=
  (Ideal.Quotient.lift 𝔭T
    ((Ideal.Quotient.mk _).comp
      (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (Localization (Algebra.algebraMapSubmonoid
          (BSD_OLOf_Q (M.restrictScalars ℚ)) 𝔭T.primeCompl))))
    (fun r hr => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact BSD_algebraMap_mem_map_localization_Q 𝔭T r hr)).toAlgebra

/-- The algebra map for the induced quotient algebra
    structure, at a residue class of the base ring, is
    the residue class of the algebra map. -/
theorem BSD_localizedQuotientAlgebra_algebraMap_mk_Q
    (a : BSD_OLOf_Q BSD_Lfield_Q) :
    @algebraMap (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭T)
        (Localization (Algebra.algebraMapSubmonoid
            (BSD_OLOf_Q (M.restrictScalars ℚ)) 𝔭T.primeCompl) ⧸
          (IsLocalRing.maximalIdeal
            (Localization.AtPrime 𝔭T)).map
            (algebraMap (Localization.AtPrime 𝔭T)
              (Localization (Algebra.algebraMapSubmonoid
                (BSD_OLOf_Q (M.restrictScalars ℚ))
                  𝔭T.primeCompl)))) _ _
        (BSD_localizedQuotientAlgebra_Q 𝔭T)
        (Ideal.Quotient.mk 𝔭T a)
      = Ideal.Quotient.mk _
          (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
            (Localization (Algebra.algebraMapSubmonoid
              (BSD_OLOf_Q (M.restrictScalars ℚ))
                𝔭T.primeCompl)) a) := by
  show (Ideal.Quotient.lift 𝔭T
      ((Ideal.Quotient.mk _).comp
        (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
          (Localization (Algebra.algebraMapSubmonoid
            (BSD_OLOf_Q (M.restrictScalars ℚ))
              𝔭T.primeCompl)))) _)
      (Ideal.Quotient.mk 𝔭T a) = _
  rw [Ideal.Quotient.lift_mk, RingHom.comp_apply]

/-- The homomorphism from the localized ring of
    integers to the quotient `𝓞_{Mˢ} ⧸ 𝔭T.map`
    induced by the quotient map. -/
noncomputable def BSD_localizationLiftQuotient_Q
    [𝔭T.IsMaximal] :
    (Localization (Algebra.algebraMapSubmonoid
        (BSD_OLOf_Q (M.restrictScalars ℚ)) 𝔭T.primeCompl)) →+*
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸
        𝔭T.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
          (BSD_OLOf_Q (M.restrictScalars ℚ)))) :=
  IsLocalization.lift
    (M := Algebra.algebraMapSubmonoid
      (BSD_OLOf_Q (M.restrictScalars ℚ)) 𝔭T.primeCompl)
    (g := Ideal.Quotient.mk _)
    (fun y => by
      obtain ⟨r, hr, hrr⟩ : ∃ r ∈ 𝔭T.primeCompl,
          algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
              (BSD_OLOf_Q (M.restrictScalars ℚ)) r
            = (y : BSD_OLOf_Q (M.restrictScalars ℚ)) :=
        Submonoid.mem_map.mp y.2
      have hunit : IsUnit (Ideal.Quotient.mk 𝔭T r) :=
        isUnit_iff_ne_zero.mpr
          (by rw [Ne, Ideal.Quotient.eq_zero_iff_mem]
              exact Ideal.mem_primeCompl_iff.mp hr)
      rw [← hrr, ← BSD_algebraMap_quotientAlgebra_mk_Q 𝔭T
        le_rfl r]
      exact hunit.map (@algebraMap
        (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭T)
        (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸
          𝔭T.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
            (BSD_OLOf_Q (M.restrictScalars ℚ)))) _ _
        (BSD_quotientAlgebra_Q 𝔭T le_rfl)))

theorem BSD_localizationLiftQuotient_algebraMap_Q
    [𝔭T.IsMaximal] (s : BSD_OLOf_Q (M.restrictScalars ℚ)) :
    BSD_localizationLiftQuotient_Q 𝔭T
        (algebraMap (BSD_OLOf_Q (M.restrictScalars ℚ))
          (Localization (Algebra.algebraMapSubmonoid
            (BSD_OLOf_Q (M.restrictScalars ℚ))
              𝔭T.primeCompl)) s)
      = Ideal.Quotient.mk _ s := by
  unfold BSD_localizationLiftQuotient_Q
  rw [IsLocalization.lift_eq]

/-- The canonical homomorphism from
    `𝓞_{Mˢ} ⧸ 𝔭T.map` to the quotient of the
    localized ring of integers by the extended maximal
    ideal. -/
noncomputable def BSD_quotientLocalizationHom_Q :
    (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸
      𝔭T.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ)))) →+*
      (Localization (Algebra.algebraMapSubmonoid
          (BSD_OLOf_Q (M.restrictScalars ℚ)) 𝔭T.primeCompl) ⧸
        (IsLocalRing.maximalIdeal
          (Localization.AtPrime 𝔭T)).map
          (algebraMap (Localization.AtPrime 𝔭T)
            (Localization (Algebra.algebraMapSubmonoid
              (BSD_OLOf_Q (M.restrictScalars ℚ))
                𝔭T.primeCompl)))) :=
  Ideal.Quotient.lift _
    ((Ideal.Quotient.mk
      ((IsLocalRing.maximalIdeal
        (Localization.AtPrime 𝔭T)).map
        (algebraMap (Localization.AtPrime 𝔭T)
          (Localization (Algebra.algebraMapSubmonoid
            (BSD_OLOf_Q (M.restrictScalars ℚ))
              𝔭T.primeCompl))))).comp
      (algebraMap (BSD_OLOf_Q (M.restrictScalars ℚ))
        (Localization (Algebra.algebraMapSubmonoid
          (BSD_OLOf_Q (M.restrictScalars ℚ)) 𝔭T.primeCompl))))
    (fun s hs => by
      have hle : 𝔭T.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
            (BSD_OLOf_Q (M.restrictScalars ℚ)))
          ≤ RingHom.ker ((Ideal.Quotient.mk
            ((IsLocalRing.maximalIdeal
              (Localization.AtPrime 𝔭T)).map
              (algebraMap (Localization.AtPrime 𝔭T)
                (Localization (Algebra.algebraMapSubmonoid
                  (BSD_OLOf_Q (M.restrictScalars ℚ))
                    𝔭T.primeCompl))))).comp
            (algebraMap (BSD_OLOf_Q (M.restrictScalars ℚ))
              (Localization (Algebra.algebraMapSubmonoid
                (BSD_OLOf_Q (M.restrictScalars ℚ))
                  𝔭T.primeCompl)))) := by
        rw [Ideal.map_le_iff_le_comap]
        intro r hr
        rw [Ideal.mem_comap, RingHom.mem_ker,
          RingHom.comp_apply,
          ← IsScalarTower.algebraMap_apply
            (BSD_OLOf_Q BSD_Lfield_Q)
            (BSD_OLOf_Q (M.restrictScalars ℚ))
            (Localization (Algebra.algebraMapSubmonoid
              (BSD_OLOf_Q (M.restrictScalars ℚ))
                𝔭T.primeCompl)) r,
          Ideal.Quotient.eq_zero_iff_mem]
        exact BSD_algebraMap_mem_map_localization_Q 𝔭T r hr
      have hs' := hle hs
      rwa [RingHom.mem_ker, RingHom.comp_apply] at hs')

theorem BSD_quotientLocalizationHom_mk_Q
    (s : BSD_OLOf_Q (M.restrictScalars ℚ)) :
    BSD_quotientLocalizationHom_Q 𝔭T (Ideal.Quotient.mk _ s)
      = Ideal.Quotient.mk _
          (algebraMap (BSD_OLOf_Q (M.restrictScalars ℚ))
            (Localization (Algebra.algebraMapSubmonoid
              (BSD_OLOf_Q (M.restrictScalars ℚ))
                𝔭T.primeCompl)) s) := by
  unfold BSD_quotientLocalizationHom_Q
  rw [Ideal.Quotient.lift_mk, RingHom.comp_apply]

/-- The canonical homomorphism from the quotient of
    the localized ring of integers by the extended
    maximal ideal to `𝓞_{Mˢ} ⧸ 𝔭T.map`. -/
noncomputable def BSD_localizationQuotientHom_Q
    [𝔭T.IsMaximal] :
    (Localization (Algebra.algebraMapSubmonoid
        (BSD_OLOf_Q (M.restrictScalars ℚ)) 𝔭T.primeCompl) ⧸
      (IsLocalRing.maximalIdeal
        (Localization.AtPrime 𝔭T)).map
        (algebraMap (Localization.AtPrime 𝔭T)
          (Localization (Algebra.algebraMapSubmonoid
            (BSD_OLOf_Q (M.restrictScalars ℚ))
              𝔭T.primeCompl)))) →+*
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸
        𝔭T.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
          (BSD_OLOf_Q (M.restrictScalars ℚ)))) :=
  Ideal.Quotient.lift _
    (BSD_localizationLiftQuotient_Q 𝔭T)
    (fun b hb => by
      have hle : (IsLocalRing.maximalIdeal
            (Localization.AtPrime 𝔭T)).map
          (algebraMap (Localization.AtPrime 𝔭T)
            (Localization (Algebra.algebraMapSubmonoid
              (BSD_OLOf_Q (M.restrictScalars ℚ))
                𝔭T.primeCompl)))
          ≤ RingHom.ker (BSD_localizationLiftQuotient_Q 𝔭T) := by
        rw [Ideal.map_le_iff_le_comap]
        refine le_trans
          (le_of_eq (Localization.AtPrime.map_eq_maximalIdeal).symm) ?_
        rw [Ideal.map_le_iff_le_comap]
        intro r hr
        simp only [Ideal.mem_comap, RingHom.mem_ker]
        rw [← IsScalarTower.algebraMap_apply
            (BSD_OLOf_Q BSD_Lfield_Q) (Localization.AtPrime 𝔭T)
            (Localization (Algebra.algebraMapSubmonoid
              (BSD_OLOf_Q (M.restrictScalars ℚ))
                𝔭T.primeCompl)) r,
          IsScalarTower.algebraMap_apply
            (BSD_OLOf_Q BSD_Lfield_Q)
            (BSD_OLOf_Q (M.restrictScalars ℚ))
            (Localization (Algebra.algebraMapSubmonoid
              (BSD_OLOf_Q (M.restrictScalars ℚ))
                𝔭T.primeCompl)) r,
          BSD_localizationLiftQuotient_algebraMap_Q,
          Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_map_of_mem _ hr
      have hb' := hle hb
      rwa [RingHom.mem_ker] at hb')

theorem BSD_localizationQuotientHom_mk_Q [𝔭T.IsMaximal]
    (b : Localization (Algebra.algebraMapSubmonoid
      (BSD_OLOf_Q (M.restrictScalars ℚ)) 𝔭T.primeCompl)) :
    BSD_localizationQuotientHom_Q 𝔭T (Ideal.Quotient.mk _ b)
      = BSD_localizationLiftQuotient_Q 𝔭T b := by
  unfold BSD_localizationQuotientHom_Q
  rw [Ideal.Quotient.lift_mk]

/-- The canonical homomorphism from
    `𝓞_{Mˢ} ⧸ 𝔭T.map` to the quotient of the
    localized ring of integers is bijective, with
    inverse `BSD_localizationQuotientHom_Q`. -/
theorem BSD_quotientLocalizationHom_bijective_Q
    [𝔭T.IsMaximal] :
    Function.Bijective (BSD_quotientLocalizationHom_Q (M := M) 𝔭T) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨BSD_localizationQuotientHom_Q 𝔭T, by
      intro z
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [BSD_quotientLocalizationHom_mk_Q,
        BSD_localizationQuotientHom_mk_Q,
        BSD_localizationLiftQuotient_algebraMap_Q], by
      intro z
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hfl : (BSD_quotientLocalizationHom_Q 𝔭T).comp
          (BSD_localizationLiftQuotient_Q 𝔭T)
        = Ideal.Quotient.mk
          ((IsLocalRing.maximalIdeal
            (Localization.AtPrime 𝔭T)).map
            (algebraMap (Localization.AtPrime 𝔭T)
              (Localization (Algebra.algebraMapSubmonoid
                (BSD_OLOf_Q (M.restrictScalars ℚ))
                  𝔭T.primeCompl)))) := by
        apply IsLocalization.ringHom_ext
          (Algebra.algebraMapSubmonoid
            (BSD_OLOf_Q (M.restrictScalars ℚ)) 𝔭T.primeCompl)
        rw [RingHom.comp_assoc]
        apply RingHom.ext
        intro s
        simp only [RingHom.comp_apply,
          BSD_localizationLiftQuotient_algebraMap_Q,
          BSD_quotientLocalizationHom_mk_Q]
      rw [BSD_localizationQuotientHom_mk_Q]
      exact DFunLike.congr_fun hfl b⟩

/-- **Sub-package 3b (the quotient-of-localization
    identification)**: the quotient of the ring of
    integers by the extended prime is algebra
    equivalent, over the residue field, to the
    quotient of the localized ring of integers by the
    extended maximal ideal, the target carrying the
    induced quotient algebra structure. -/
noncomputable def BSD_quotientLocalizationEquiv_Q
    [𝔭T.IsMaximal] :
    @AlgEquiv (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭T)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸
        𝔭T.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
          (BSD_OLOf_Q (M.restrictScalars ℚ))))
      (Localization (Algebra.algebraMapSubmonoid
          (BSD_OLOf_Q (M.restrictScalars ℚ)) 𝔭T.primeCompl) ⧸
        (IsLocalRing.maximalIdeal
          (Localization.AtPrime 𝔭T)).map
          (algebraMap (Localization.AtPrime 𝔭T)
            (Localization (Algebra.algebraMapSubmonoid
              (BSD_OLOf_Q (M.restrictScalars ℚ))
                𝔭T.primeCompl)))) _ _ _
      (BSD_quotientAlgebra_Q 𝔭T le_rfl)
      (BSD_localizedQuotientAlgebra_Q 𝔭T) :=
  @AlgEquiv.ofRingEquiv _ _ _ _ _ _
    (BSD_quotientAlgebra_Q 𝔭T le_rfl)
    (BSD_localizedQuotientAlgebra_Q 𝔭T)
    (RingEquiv.ofBijective (BSD_quotientLocalizationHom_Q 𝔭T)
      (BSD_quotientLocalizationHom_bijective_Q 𝔭T))
    (by
      intro r
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
      rw [BSD_algebraMap_quotientAlgebra_mk_Q,
        BSD_localizedQuotientAlgebra_algebraMap_mk_Q]
      show BSD_quotientLocalizationHom_Q 𝔭T
          (Ideal.Quotient.mk _
            (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
              (BSD_OLOf_Q (M.restrictScalars ℚ)) a)) = _
      rw [BSD_quotientLocalizationHom_mk_Q,
        ← IsScalarTower.algebraMap_apply
          (BSD_OLOf_Q BSD_Lfield_Q)
          (BSD_OLOf_Q (M.restrictScalars ℚ))
          (Localization (Algebra.algebraMapSubmonoid
            (BSD_OLOf_Q (M.restrictScalars ℚ))
              𝔭T.primeCompl)) a])

/-- The quotient-of-localization identification
    sends a residue class to the residue class of its
    image in the localized ring of integers. -/
theorem BSD_quotientLocalizationEquiv_mk_Q [𝔭T.IsMaximal]
    (s : BSD_OLOf_Q (M.restrictScalars ℚ)) :
    BSD_quotientLocalizationEquiv_Q 𝔭T
        (Ideal.Quotient.mk _ s)
      = Ideal.Quotient.mk _
          (algebraMap (BSD_OLOf_Q (M.restrictScalars ℚ))
            (Localization (Algebra.algebraMapSubmonoid
              (BSD_OLOf_Q (M.restrictScalars ℚ))
                𝔭T.primeCompl)) s) := by
  have h1 : ∀ z : BSD_OLOf_Q (M.restrictScalars ℚ) ⧸
        𝔭T.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
          (BSD_OLOf_Q (M.restrictScalars ℚ))),
      BSD_quotientLocalizationEquiv_Q 𝔭T z
      = BSD_quotientLocalizationHom_Q 𝔭T z := fun z => rfl
  rw [h1, BSD_quotientLocalizationHom_mk_Q]

/-- The quotient-of-localization identification,
    with the canonical quotient algebra structure on
    the source (the same underlying ring equivalence
    as `BSD_quotientLocalizationEquiv_Q`). -/
noncomputable def BSD_quotientLocalizationEquivCanonical_Q
    [𝔭T.IsMaximal] :
    @AlgEquiv (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭T)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸
        𝔭T.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
          (BSD_OLOf_Q (M.restrictScalars ℚ))))
      (Localization (Algebra.algebraMapSubmonoid
          (BSD_OLOf_Q (M.restrictScalars ℚ)) 𝔭T.primeCompl) ⧸
        (IsLocalRing.maximalIdeal
          (Localization.AtPrime 𝔭T)).map
          (algebraMap (Localization.AtPrime 𝔭T)
            (Localization (Algebra.algebraMapSubmonoid
              (BSD_OLOf_Q (M.restrictScalars ℚ))
                𝔭T.primeCompl)))) _ _ _
      Ideal.Quotient.algebraQuotientMapQuotient
      (BSD_localizedQuotientAlgebra_Q 𝔭T) :=
  @AlgEquiv.ofRingEquiv _ _ _ _ _ _
    Ideal.Quotient.algebraQuotientMapQuotient
    (BSD_localizedQuotientAlgebra_Q 𝔭T)
    (RingEquiv.ofBijective (BSD_quotientLocalizationHom_Q 𝔭T)
      (BSD_quotientLocalizationHom_bijective_Q 𝔭T))
    (by
      intro r
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
      rw [Ideal.Quotient.algebraMap_quotient_map_quotient,
        BSD_localizedQuotientAlgebra_algebraMap_mk_Q]
      show BSD_quotientLocalizationHom_Q 𝔭T
          (Ideal.Quotient.mk _
            (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
              (BSD_OLOf_Q (M.restrictScalars ℚ)) a)) = _
      rw [BSD_quotientLocalizationHom_mk_Q,
        ← IsScalarTower.algebraMap_apply
          (BSD_OLOf_Q BSD_Lfield_Q)
          (BSD_OLOf_Q (M.restrictScalars ℚ))
          (Localization (Algebra.algebraMapSubmonoid
            (BSD_OLOf_Q (M.restrictScalars ℚ))
              𝔭T.primeCompl)) a])

/-- The canonical-source quotient-of-localization
    identification sends a residue class to the
    residue class of its image in the localized ring
    of integers. -/
theorem BSD_quotientLocalizationEquivCanonical_mk_Q
    [𝔭T.IsMaximal] (s : BSD_OLOf_Q (M.restrictScalars ℚ)) :
    BSD_quotientLocalizationEquivCanonical_Q 𝔭T
        (Ideal.Quotient.mk _ s)
      = Ideal.Quotient.mk _
          (algebraMap (BSD_OLOf_Q (M.restrictScalars ℚ))
            (Localization (Algebra.algebraMapSubmonoid
              (BSD_OLOf_Q (M.restrictScalars ℚ))
                𝔭T.primeCompl)) s) := by
  have h1 : ∀ z : BSD_OLOf_Q (M.restrictScalars ℚ) ⧸
        𝔭T.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
          (BSD_OLOf_Q (M.restrictScalars ℚ))),
      BSD_quotientLocalizationEquivCanonical_Q 𝔭T z
      = BSD_quotientLocalizationHom_Q 𝔭T z := fun z => rfl
  rw [h1, BSD_quotientLocalizationHom_mk_Q]

/-- The canonical-source quotient-of-localization
    identification, as a ring equivalence, sends a
    residue class to the residue class of its image
    in the localized ring of integers. -/
theorem BSD_quotientLocalizationEquivCanonical_toRingEquiv_mk_Q
    [𝔭T.IsMaximal] (s : BSD_OLOf_Q (M.restrictScalars ℚ)) :
    ((BSD_quotientLocalizationEquivCanonical_Q (M := M) 𝔭T :
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸
        𝔭T.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
          (BSD_OLOf_Q (M.restrictScalars ℚ)))) ≃+*
      (Localization (Algebra.algebraMapSubmonoid
          (BSD_OLOf_Q (M.restrictScalars ℚ)) 𝔭T.primeCompl) ⧸
        (IsLocalRing.maximalIdeal
          (Localization.AtPrime 𝔭T)).map
          (algebraMap (Localization.AtPrime 𝔭T)
            (Localization (Algebra.algebraMapSubmonoid
              (BSD_OLOf_Q (M.restrictScalars ℚ))
                𝔭T.primeCompl))))))
        (Ideal.Quotient.mk _ s)
      = Ideal.Quotient.mk _
          (algebraMap (BSD_OLOf_Q (M.restrictScalars ℚ))
            (Localization (Algebra.algebraMapSubmonoid
              (BSD_OLOf_Q (M.restrictScalars ℚ))
                𝔭T.primeCompl)) s) :=
  BSD_quotientLocalizationEquivCanonical_mk_Q 𝔭T s

/-- The norm transport across the residue
    identification: the residue equivalence carries
    the norm for the induced quotient algebra
    structure to the norm for the canonical quotient
    algebra structure over the localized residue
    field. -/
theorem BSD_norm_residue_transport_Q [𝔭T.IsMaximal]
    (z : Localization (Algebra.algebraMapSubmonoid
        (BSD_OLOf_Q (M.restrictScalars ℚ)) 𝔭T.primeCompl) ⧸
      (IsLocalRing.maximalIdeal
        (Localization.AtPrime 𝔭T)).map
        (algebraMap (Localization.AtPrime 𝔭T)
          (Localization (Algebra.algebraMapSubmonoid
            (BSD_OLOf_Q (M.restrictScalars ℚ))
              𝔭T.primeCompl)))) :
    BSD_residueEquivLocalization_Q 𝔭T
        (@Algebra.norm (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭T)
          (Localization (Algebra.algebraMapSubmonoid
              (BSD_OLOf_Q (M.restrictScalars ℚ)) 𝔭T.primeCompl) ⧸
            (IsLocalRing.maximalIdeal
              (Localization.AtPrime 𝔭T)).map
              (algebraMap (Localization.AtPrime 𝔭T)
                (Localization (Algebra.algebraMapSubmonoid
                  (BSD_OLOf_Q (M.restrictScalars ℚ))
                    𝔭T.primeCompl)))) _ _
          (BSD_localizedQuotientAlgebra_Q 𝔭T) z)
      = @Algebra.norm
          (Localization.AtPrime 𝔭T ⧸ IsLocalRing.maximalIdeal
            (Localization.AtPrime 𝔭T))
          (Localization (Algebra.algebraMapSubmonoid
              (BSD_OLOf_Q (M.restrictScalars ℚ)) 𝔭T.primeCompl) ⧸
            (IsLocalRing.maximalIdeal
              (Localization.AtPrime 𝔭T)).map
              (algebraMap (Localization.AtPrime 𝔭T)
                (Localization (Algebra.algebraMapSubmonoid
                  (BSD_OLOf_Q (M.restrictScalars ℚ))
                    𝔭T.primeCompl)))) _ _
          Ideal.Quotient.algebraQuotientMapQuotient z := by
  have hhe : (algebraMap
        (Localization.AtPrime 𝔭T ⧸ IsLocalRing.maximalIdeal
          (Localization.AtPrime 𝔭T))
        (Localization (Algebra.algebraMapSubmonoid
            (BSD_OLOf_Q (M.restrictScalars ℚ)) 𝔭T.primeCompl) ⧸
          (IsLocalRing.maximalIdeal
            (Localization.AtPrime 𝔭T)).map
            (algebraMap (Localization.AtPrime 𝔭T)
              (Localization (Algebra.algebraMapSubmonoid
                (BSD_OLOf_Q (M.restrictScalars ℚ))
                  𝔭T.primeCompl))))).comp
        (BSD_residueEquivLocalization_Q 𝔭T)
      = RingHom.comp (RingHom.id _)
        (@algebraMap (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭T)
          (Localization (Algebra.algebraMapSubmonoid
              (BSD_OLOf_Q (M.restrictScalars ℚ)) 𝔭T.primeCompl) ⧸
            (IsLocalRing.maximalIdeal
              (Localization.AtPrime 𝔭T)).map
              (algebraMap (Localization.AtPrime 𝔭T)
                (Localization (Algebra.algebraMapSubmonoid
                  (BSD_OLOf_Q (M.restrictScalars ℚ))
                    𝔭T.primeCompl)))) _ _
          (BSD_localizedQuotientAlgebra_Q 𝔭T)) := by
    apply RingHom.ext
    intro r
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [RingHom.comp_apply, RingHom.comp_apply,
      RingEquiv.coe_toRingHom,
      BSD_residueEquivLocalization_mk_Q,
      Ideal.Quotient.algebraMap_quotient_map_quotient,
      BSD_localizedQuotientAlgebra_algebraMap_mk_Q,
      RingHom.id_apply,
      ← IsScalarTower.algebraMap_apply
        (BSD_OLOf_Q BSD_Lfield_Q) (Localization.AtPrime 𝔭T)
        (Localization (Algebra.algebraMapSubmonoid
          (BSD_OLOf_Q (M.restrictScalars ℚ))
            𝔭T.primeCompl)) a]
  have h := @Algebra.norm_eq_of_equiv_equiv
    (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭T)
    (Localization (Algebra.algebraMapSubmonoid
        (BSD_OLOf_Q (M.restrictScalars ℚ)) 𝔭T.primeCompl) ⧸
      (IsLocalRing.maximalIdeal
        (Localization.AtPrime 𝔭T)).map
        (algebraMap (Localization.AtPrime 𝔭T)
          (Localization (Algebra.algebraMapSubmonoid
            (BSD_OLOf_Q (M.restrictScalars ℚ))
              𝔭T.primeCompl))))
    (Localization.AtPrime 𝔭T ⧸ IsLocalRing.maximalIdeal
      (Localization.AtPrime 𝔭T))
    (Localization (Algebra.algebraMapSubmonoid
        (BSD_OLOf_Q (M.restrictScalars ℚ)) 𝔭T.primeCompl) ⧸
      (IsLocalRing.maximalIdeal
        (Localization.AtPrime 𝔭T)).map
        (algebraMap (Localization.AtPrime 𝔭T)
          (Localization (Algebra.algebraMapSubmonoid
            (BSD_OLOf_Q (M.restrictScalars ℚ))
              𝔭T.primeCompl)))) _ _ _ _
    (BSD_localizedQuotientAlgebra_Q 𝔭T)
    Ideal.Quotient.algebraQuotientMapQuotient
    (BSD_residueEquivLocalization_Q 𝔭T) (RingEquiv.refl _)
    hhe z
  have h' : @Algebra.norm (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭T)
        (Localization (Algebra.algebraMapSubmonoid
            (BSD_OLOf_Q (M.restrictScalars ℚ)) 𝔭T.primeCompl) ⧸
          (IsLocalRing.maximalIdeal
            (Localization.AtPrime 𝔭T)).map
            (algebraMap (Localization.AtPrime 𝔭T)
              (Localization (Algebra.algebraMapSubmonoid
                (BSD_OLOf_Q (M.restrictScalars ℚ))
                  𝔭T.primeCompl)))) _ _
        (BSD_localizedQuotientAlgebra_Q 𝔭T) z
      = (BSD_residueEquivLocalization_Q 𝔭T).symm
        (@Algebra.norm
          (Localization.AtPrime 𝔭T ⧸ IsLocalRing.maximalIdeal
            (Localization.AtPrime 𝔭T))
          (Localization (Algebra.algebraMapSubmonoid
              (BSD_OLOf_Q (M.restrictScalars ℚ)) 𝔭T.primeCompl) ⧸
            (IsLocalRing.maximalIdeal
              (Localization.AtPrime 𝔭T)).map
              (algebraMap (Localization.AtPrime 𝔭T)
                (Localization (Algebra.algebraMapSubmonoid
                  (BSD_OLOf_Q (M.restrictScalars ℚ))
                    𝔭T.primeCompl)))) _ _
          Ideal.Quotient.algebraQuotientMapQuotient z) := h
  rw [h']
  exact RingEquiv.apply_symm_apply _ _

/-- The norm for the `BSD_quotientAlgebra_Q`
    structure on `𝓞_{Mˢ} ⧸ 𝔭T.map` agrees with the
    norm for the canonical quotient algebra structure:
    the two algebra structures have the same algebra
    map. -/
theorem BSD_norm_quotientAlgebra_eq_canonical_Q
    (z : BSD_OLOf_Q (M.restrictScalars ℚ) ⧸
      𝔭T.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ)))) :
    @Algebra.norm (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭T)
        (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸
          𝔭T.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
            (BSD_OLOf_Q (M.restrictScalars ℚ)))) _ _
        (BSD_quotientAlgebra_Q 𝔭T le_rfl) z
      = Algebra.norm (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭T) z := by
  have he : RingHom.comp
        (algebraMap (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭T)
          (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸
            𝔭T.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
              (BSD_OLOf_Q (M.restrictScalars ℚ)))))
        (RingHom.id _)
      = RingHom.comp
          (RingHom.id _)
          (@algebraMap (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭T)
            (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸
              𝔭T.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
                (BSD_OLOf_Q (M.restrictScalars ℚ)))) _ _
            (BSD_quotientAlgebra_Q 𝔭T le_rfl)) := by
    apply RingHom.ext
    intro r
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [RingHom.comp_apply, RingHom.comp_apply,
      RingHom.id_apply,
      Ideal.Quotient.algebraMap_quotient_map_quotient,
      BSD_algebraMap_quotientAlgebra_mk_Q,
      RingHom.id_apply]
  have h := @Algebra.norm_eq_of_equiv_equiv
    (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭T)
    (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸
      𝔭T.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))))
    (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭T)
    (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸
      𝔭T.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ)))) _ _ _ _
    (BSD_quotientAlgebra_Q 𝔭T le_rfl)
    Ideal.Quotient.algebraQuotientMapQuotient
    (RingEquiv.refl _) (RingEquiv.refl _) he z
  exact h

/-- **J component (b) headline (the norm–quotient
    compatibility)**: for `x : 𝓞_{Mˢ}`, the residue
    class of the integer norm is the algebra norm,
    for the `BSD_quotientAlgebra_Q` structure, of the
    residue class of `x`. -/
theorem BSD_norm_quotient_map_compat_Q
    (h𝔭T0 : 𝔭T ≠ ⊥) (x : BSD_OLOf_Q (M.restrictScalars ℚ)) :
    Ideal.Quotient.mk 𝔭T
        (Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
          (BSD_OLOf_Q (M.restrictScalars ℚ)) x)
      = @Algebra.norm (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭T)
          (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸
            𝔭T.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
              (BSD_OLOf_Q (M.restrictScalars ℚ)))) _ _
          (BSD_quotientAlgebra_Q 𝔭T le_rfl)
          (Ideal.Quotient.mk _ x) := by
  haveI : 𝔭T.IsMaximal :=
    IsDedekindDomain.HeightOneSpectrum.isMaximal
      ⟨𝔭T, inferInstance, h𝔭T0⟩
  apply (BSD_residueEquivLocalization_Q 𝔭T).injective
  calc BSD_residueEquivLocalization_Q 𝔭T
        (Ideal.Quotient.mk 𝔭T
          (Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
            (BSD_OLOf_Q (M.restrictScalars ℚ)) x))
      = Ideal.Quotient.mk _
          (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
            (Localization.AtPrime 𝔭T)
            (Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
              (BSD_OLOf_Q (M.restrictScalars ℚ)) x)) :=
        BSD_residueEquivLocalization_mk_Q 𝔭T _
    _ = Ideal.Quotient.mk _
          (Algebra.intNorm (Localization.AtPrime 𝔭T)
            (Localization (Algebra.algebraMapSubmonoid
              (BSD_OLOf_Q (M.restrictScalars ℚ))
                𝔭T.primeCompl))
            (algebraMap (BSD_OLOf_Q (M.restrictScalars ℚ))
              (Localization (Algebra.algebraMapSubmonoid
                (BSD_OLOf_Q (M.restrictScalars ℚ))
                  𝔭T.primeCompl)) x)) := by
        rw [BSD_intNorm_localization_Q]
    _ = Ideal.Quotient.mk _
          (Algebra.norm (Localization.AtPrime 𝔭T)
            (algebraMap (BSD_OLOf_Q (M.restrictScalars ℚ))
              (Localization (Algebra.algebraMapSubmonoid
                (BSD_OLOf_Q (M.restrictScalars ℚ))
                  𝔭T.primeCompl)) x)) := by
        rw [BSD_intNorm_localization_eq_norm_Q]
    _ = @Algebra.norm
          (Localization.AtPrime 𝔭T ⧸ IsLocalRing.maximalIdeal
            (Localization.AtPrime 𝔭T))
          (Localization (Algebra.algebraMapSubmonoid
              (BSD_OLOf_Q (M.restrictScalars ℚ)) 𝔭T.primeCompl) ⧸
            (IsLocalRing.maximalIdeal
              (Localization.AtPrime 𝔭T)).map
              (algebraMap (Localization.AtPrime 𝔭T)
                (Localization (Algebra.algebraMapSubmonoid
                  (BSD_OLOf_Q (M.restrictScalars ℚ))
                    𝔭T.primeCompl)))) _ _
          Ideal.Quotient.algebraQuotientMapQuotient
          (Ideal.Quotient.mk _
            (algebraMap (BSD_OLOf_Q (M.restrictScalars ℚ))
              (Localization (Algebra.algebraMapSubmonoid
                (BSD_OLOf_Q (M.restrictScalars ℚ))
                  𝔭T.primeCompl)) x)) := by
        rw [← Ideal.Quotient.algebraMap_eq
            (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭T)),
          BSD_norm_quotient_localization_Q]
    _ = BSD_residueEquivLocalization_Q 𝔭T
          (@Algebra.norm (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭T)
            (Localization (Algebra.algebraMapSubmonoid
                (BSD_OLOf_Q (M.restrictScalars ℚ)) 𝔭T.primeCompl) ⧸
              (IsLocalRing.maximalIdeal
                (Localization.AtPrime 𝔭T)).map
                (algebraMap (Localization.AtPrime 𝔭T)
                  (Localization (Algebra.algebraMapSubmonoid
                    (BSD_OLOf_Q (M.restrictScalars ℚ))
                      𝔭T.primeCompl)))) _ _
            (BSD_localizedQuotientAlgebra_Q 𝔭T)
            (Ideal.Quotient.mk _
              (algebraMap (BSD_OLOf_Q (M.restrictScalars ℚ))
                (Localization (Algebra.algebraMapSubmonoid
                  (BSD_OLOf_Q (M.restrictScalars ℚ))
                    𝔭T.primeCompl)) x))) :=
        (BSD_norm_residue_transport_Q 𝔭T _).symm
    _ = BSD_residueEquivLocalization_Q 𝔭T
          (@Algebra.norm (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭T)
            (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸
              𝔭T.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
                (BSD_OLOf_Q (M.restrictScalars ℚ)))) _ _
            (BSD_quotientAlgebra_Q 𝔭T le_rfl)
            (Ideal.Quotient.mk _ x)) := by
        congr 1
        rw [BSD_norm_quotientAlgebra_eq_canonical_Q,
          ← BSD_quotientLocalizationEquivCanonical_mk_Q]
        have h := @Algebra.norm_eq_of_equiv_equiv
          (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭T)
          (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸
            𝔭T.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
              (BSD_OLOf_Q (M.restrictScalars ℚ))))
          (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭T)
          (Localization (Algebra.algebraMapSubmonoid
              (BSD_OLOf_Q (M.restrictScalars ℚ)) 𝔭T.primeCompl) ⧸
            (IsLocalRing.maximalIdeal
              (Localization.AtPrime 𝔭T)).map
              (algebraMap (Localization.AtPrime 𝔭T)
                (Localization (Algebra.algebraMapSubmonoid
                  (BSD_OLOf_Q (M.restrictScalars ℚ))
                    𝔭T.primeCompl)))) _ _ _ _
          Ideal.Quotient.algebraQuotientMapQuotient
          (BSD_localizedQuotientAlgebra_Q 𝔭T)
          (RingEquiv.refl _)
          ((BSD_quotientLocalizationEquivCanonical_Q (M := M) 𝔭T :
            (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸
              𝔭T.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
                (BSD_OLOf_Q (M.restrictScalars ℚ)))) ≃+*
            (Localization (Algebra.algebraMapSubmonoid
                (BSD_OLOf_Q (M.restrictScalars ℚ)) 𝔭T.primeCompl) ⧸
              (IsLocalRing.maximalIdeal
                (Localization.AtPrime 𝔭T)).map
                (algebraMap (Localization.AtPrime 𝔭T)
                  (Localization (Algebra.algebraMapSubmonoid
                    (BSD_OLOf_Q (M.restrictScalars ℚ))
                      𝔭T.primeCompl))))))
          (by
            apply RingHom.ext
            intro r
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
            rw [RingHom.comp_apply, RingHom.comp_apply,
              RingEquiv.coe_toRingHom, RingEquiv.refl_apply,
              BSD_localizedQuotientAlgebra_algebraMap_mk_Q,
              Ideal.Quotient.algebraMap_quotient_map_quotient,
              RingEquiv.coe_toRingHom,
              BSD_quotientLocalizationEquivCanonical_toRingEquiv_mk_Q,
              ← IsScalarTower.algebraMap_apply
                (BSD_OLOf_Q BSD_Lfield_Q)
                (BSD_OLOf_Q (M.restrictScalars ℚ))
                (Localization (Algebra.algebraMapSubmonoid
                  (BSD_OLOf_Q (M.restrictScalars ℚ))
                    𝔭T.primeCompl)) a])
          (Ideal.Quotient.mk _ x)
        exact h.symm

end JNormQuotLoc

end Towers.BSD
