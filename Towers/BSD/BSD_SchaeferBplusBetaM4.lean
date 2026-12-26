import Towers.BSD.BSD_SchaeferBplusBetaRestricted
import Towers.BSD.BSD_SchaeferG3Assembly

namespace Towers.BSD

/-- The house finiteness of the embedded field over
    `ℚ`, as a file-local instance (the landed J/G3
    pattern). -/
noncomputable local instance :
    FiniteDimensional ℚ ↥BSD_Lfield_Q :=
  BSD_LfieldEquiv_Q.toLinearEquiv.finiteDimensional

/-! # Track 1 piece (b), hypothesis-free form: the M4
    evaluation at `[M : L] = 1`

BUILD under David's T-MEP 2026-12-26 07:53 PST
(recovery part 2; probe first: M4-PROBE-2026-12-26,
TRUE — the identity holds on all 169 probed global
transfers, 680/680 leg checks, descent identity
169/169, ν-leg shadow 676/676; READOUT-RECORD-2026-
12-24 §J.7-CONT M4 entry carries the resume point).

## What is in this file

The hypothesis-free legPin M-side sum evaluation at
`[M : L] = 1` (§J.5 M4 in its `[M : L] = 1`
specialization, as probed): for a global point the
pinned leg of the descent class at a leg prime is
the `legOf` of the descent element at the unique
prime above it, plus the valuation-weighted pinned
leg of the house prime element.  This is
`BSD_legPin_normOf_Q` (G3 assembly, landed) applied
at the bottom field `M = ⊥` of the `Lfield/Kbar`
tower — the generated subextension of an element of
the embedded `L` is `L` itself — with the fibre
over each leg prime a singleton.  No `SUnitGen`
argument appears anywhere in this file: the
hypothesis-free form of piece (b) stands alongside
the carrying form of `BSD_SchaeferBplusBetaRestricted`
(consumers cite this form). -/

/-- The bottom field of the `Lfield/Kbar` tower,
    restricted to `ℚ`, is the embedded `L` itself:
    both are the field range of the chosen embedding
    `ι₀`. -/
theorem BSD_bot_restrictScalars_Q :
    (⊥ : IntermediateField ↥BSD_Lfield_Q
      BSD_KbarQ).restrictScalars ℚ
      = BSD_Lfield_Q := by
  ext x
  simp only [BSD_Lfield_Q, AlgHom.mem_fieldRange]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨BSD_LfieldEquiv_Q.symm w, ?_⟩
    rw [← hw]
    show BSD_schaeferEmb0_Q (BSD_LfieldEquiv_Q.symm w)
      = algebraMap ↥BSD_Lfield_Q BSD_KbarQ w
    rw [← BSD_LfieldEquiv_Q_val]
    simp
  · rintro ⟨v, hv⟩
    refine ⟨BSD_LfieldEquiv_Q v, ?_⟩
    rw [← hv, ← BSD_LfieldEquiv_Q_val]
    simp

noncomputable local instance :
    FiniteDimensional ℚ
      ↥((⊥ : IntermediateField ↥BSD_Lfield_Q
        BSD_KbarQ).restrictScalars ℚ) := by
  rw [BSD_bot_restrictScalars_Q]
  infer_instance

/-- The ring equivalence of integer rings induced
    by the identification of the bottom restricted
    field with the embedded `L`. -/
noncomputable def BSD_botRingEquiv_Q :
    BSD_OLOf_Q ((⊥ : IntermediateField ↥BSD_Lfield_Q
        BSD_KbarQ).restrictScalars ℚ)
      ≃+* BSD_OLOf_Q BSD_Lfield_Q :=
  NumberField.RingOfIntegers.mapRingEquiv
    (IntermediateField.equivOfEq
      BSD_bot_restrictScalars_Q).toRingEquiv

/-- The algebra map from the integers of the
    embedded `L` to the integers of the bottom
    restricted field is the inverse ring equivalence:
    both are the value-preserving map. -/
theorem BSD_algebraMap_botRingEquiv_Q :
    algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q ((⊥ : IntermediateField
          ↥BSD_Lfield_Q BSD_KbarQ).restrictScalars ℚ))
      = BSD_botRingEquiv_Q.symm.toRingHom := by
  apply RingHom.ext
  intro x
  apply NumberField.RingOfIntegers.coe_injective
  apply Subtype.ext
  show (((algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
      (BSD_OLOf_Q ((⊥ : IntermediateField
        ↥BSD_Lfield_Q BSD_KbarQ).restrictScalars ℚ))
      x : BSD_OLOf_Q ((⊥ : IntermediateField
        ↥BSD_Lfield_Q BSD_KbarQ).restrictScalars ℚ))
      : ↥((⊥ : IntermediateField ↥BSD_Lfield_Q
        BSD_KbarQ).restrictScalars ℚ)) : BSD_KbarQ)
    = (((BSD_botRingEquiv_Q.symm x
      : BSD_OLOf_Q ((⊥ : IntermediateField
        ↥BSD_Lfield_Q BSD_KbarQ).restrictScalars ℚ))
      : ↥((⊥ : IntermediateField ↥BSD_Lfield_Q
        BSD_KbarQ).restrictScalars ℚ)) : BSD_KbarQ)
  rw [show (((algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q ((⊥ : IntermediateField
          ↥BSD_Lfield_Q BSD_KbarQ).restrictScalars ℚ))
        x : BSD_OLOf_Q ((⊥ : IntermediateField
          ↥BSD_Lfield_Q BSD_KbarQ).restrictScalars ℚ))
        : ↥((⊥ : IntermediateField ↥BSD_Lfield_Q
          BSD_KbarQ).restrictScalars ℚ)) : BSD_KbarQ)
      = ((x : ↥BSD_Lfield_Q) : BSD_KbarQ) from rfl,
    show (((BSD_botRingEquiv_Q.symm x
        : BSD_OLOf_Q ((⊥ : IntermediateField
          ↥BSD_Lfield_Q BSD_KbarQ).restrictScalars ℚ))
        : ↥((⊥ : IntermediateField ↥BSD_Lfield_Q
          BSD_KbarQ).restrictScalars ℚ)) : BSD_KbarQ)
      = ((x : ↥BSD_Lfield_Q) : BSD_KbarQ) from rfl]

/-- The prime of the bottom restricted field's
    integers designated by a place `𝔯`: the
    transported prime of the embedded `L` itself. -/
noncomputable def BSD_primeOverBot_Q (𝔯 : BSD_PlaceQ) :
    Ideal (BSD_OLOf_Q ((⊥ : IntermediateField
      ↥BSD_Lfield_Q BSD_KbarQ).restrictScalars ℚ)) :=
  Ideal.map BSD_botRingEquiv_Q.symm
    (BSD_primeOver_Q 𝔯)

/-- The designated prime lies over the transported
    prime. -/
theorem BSD_primeOverBot_liesOver_Q (𝔯 : BSD_PlaceQ) :
    (BSD_primeOverBot_Q 𝔯).LiesOver
      (BSD_primeOver_Q 𝔯) := by
  constructor
  ext x
  rw [Ideal.under_def, Ideal.mem_comap,
    BSD_algebraMap_botRingEquiv_Q,
    RingEquiv.toRingHom_eq_coe]
  exact Ideal.apply_mem_of_equiv_iff.symm

/-- Every prime of the bottom restricted field over
    the transported prime is the designated one:
    the fibre over a leg prime at `[M : L] = 1` is a
    singleton. -/
theorem BSD_primeOverBot_unique_Q (𝔯 : BSD_PlaceQ)
    (𝔓 : (BSD_primeOver_Q 𝔯).primesOver
      (BSD_OLOf_Q ((⊥ : IntermediateField
        ↥BSD_Lfield_Q BSD_KbarQ).restrictScalars ℚ))) :
    𝔓.1 = BSD_primeOverBot_Q 𝔯 := by
  have hover : BSD_primeOver_Q 𝔯
      = Ideal.comap BSD_botRingEquiv_Q.symm 𝔓.1 := by
    have h := 𝔓.2.2.over
    rw [Ideal.under_def, BSD_algebraMap_botRingEquiv_Q,
      RingEquiv.toRingHom_eq_coe] at h
    exact h
  calc 𝔓.1 = Ideal.map BSD_botRingEquiv_Q.symm
          (Ideal.comap BSD_botRingEquiv_Q.symm 𝔓.1) :=
        (Ideal.map_comap_eq_self_of_equiv _ _).symm
    _ = Ideal.map BSD_botRingEquiv_Q.symm
          (BSD_primeOver_Q 𝔯) := by rw [← hover]
    _ = BSD_primeOverBot_Q 𝔯 := rfl

/-- The fibre over a leg prime at `[M : L] = 1` is
    a unique prime. -/
noncomputable instance BSD_primesOverBot_unique_Q
    (𝔯 : BSD_PlaceQ) :
    Unique ((BSD_primeOver_Q 𝔯).primesOver
      (BSD_OLOf_Q ((⊥ : IntermediateField
        ↥BSD_Lfield_Q BSD_KbarQ).restrictScalars ℚ))) :=
  ⟨⟨⟨BSD_primeOverBot_Q 𝔯,
    by
      have hprime : (BSD_primeOverBot_Q 𝔯).IsPrime := by
        rw [BSD_primeOverBot_Q, Ideal.map_symm]
        exact (BSD_primeOver_isPrime_Q 𝔯).comap _
      exact ⟨hprime, BSD_primeOverBot_liesOver_Q 𝔯⟩⟩⟩,
    fun 𝔓 => Subtype.ext
      (BSD_primeOverBot_unique_Q 𝔯 𝔓)⟩

/-- The element of the bottom field corresponding
    to an element of the embedded `L`: the same
    element of `ℚ̄`. -/
noncomputable def BSD_botElemOf_Q (w : ↥BSD_Lfield_Q) :
    ↥(⊥ : IntermediateField ↥BSD_Lfield_Q
      BSD_KbarQ) :=
  ⟨(w : BSD_KbarQ),
    IntermediateField.mem_bot.mpr ⟨w, rfl⟩⟩

/-- The unit of the bottom field corresponding to
    a unit of the embedded `L`. -/
noncomputable def BSD_unitBotOf_Q
    (w : (↥BSD_Lfield_Q)ˣ) :
    (↥(⊥ : IntermediateField ↥BSD_Lfield_Q
      BSD_KbarQ))ˣ :=
  Units.mk0 (BSD_botElemOf_Q (w : ↥BSD_Lfield_Q))
    (by
      intro h
      apply Units.ne_zero w
      have h2 := congrArg Subtype.val h
      simpa [BSD_botElemOf_Q] using h2)

/-- The fixed-extension norm at the bottom field is
    the identity on corresponding elements: the
    bottom field is the embedded `L` itself. -/
theorem BSD_normOf_botElemOf_Q (w : ↥BSD_Lfield_Q) :
    BSD_normOf_Q
        (⊥ : IntermediateField ↥BSD_Lfield_Q
          BSD_KbarQ)
        (BSD_botElemOf_Q w)
      = w := by
  have h1 : BSD_botElemOf_Q w
      = algebraMap ↥BSD_Lfield_Q
          ↥(⊥ : IntermediateField ↥BSD_Lfield_Q
            BSD_KbarQ) w :=
    Subtype.ext rfl
  rw [BSD_normOf_Q, h1, Algebra.norm_algebraMap,
    IntermediateField.finrank_bot, pow_one]

/-- The transfer at the bottom field of a
    corresponding unit is the unit itself, read back
    through the embedding equivalence. -/
theorem BSD_transferNormOf_bot_Q
    (w : (↥BSD_Lfield_Q)ˣ) :
    BSD_transferNormOf_Q
        (⊥ : IntermediateField ↥BSD_Lfield_Q
          BSD_KbarQ)
        (BSD_unitBotOf_Q w)
      = Units.map
          BSD_LfieldEquiv_Q.symm.toRingEquiv.toMonoidHom
          w := by
  apply Units.ext
  rw [BSD_transferNormOf_val_Q]
  have hnorm : BSD_normOf_Q
        (⊥ : IntermediateField ↥BSD_Lfield_Q
          BSD_KbarQ)
        ((BSD_unitBotOf_Q w
          : (↥(⊥ : IntermediateField ↥BSD_Lfield_Q
            BSD_KbarQ))ˣ)
          : ↥(⊥ : IntermediateField ↥BSD_Lfield_Q
            BSD_KbarQ))
      = (w : ↥BSD_Lfield_Q) := by
    have hval : ((BSD_unitBotOf_Q w
          : (↥(⊥ : IntermediateField ↥BSD_Lfield_Q
            BSD_KbarQ))ˣ)
          : ↥(⊥ : IntermediateField ↥BSD_Lfield_Q
            BSD_KbarQ))
        = BSD_botElemOf_Q (w : ↥BSD_Lfield_Q) := rfl
    rw [hval, BSD_normOf_botElemOf_Q]
  rw [hnorm]
  rfl

/-- The transfer at the bottom field of the
    correspondent of a Schaefer unit is that unit. -/
theorem BSD_transferNormOf_bot_of_schaefer_Q
    (u : BSD_SchaeferL_Qˣ) :
    BSD_transferNormOf_Q
        (⊥ : IntermediateField ↥BSD_Lfield_Q
          BSD_KbarQ)
        (BSD_unitBotOf_Q
          (Units.map
            BSD_LfieldEquiv_Q.toRingEquiv.toMonoidHom
            u))
      = u := by
  rw [BSD_transferNormOf_bot_Q]
  apply Units.ext
  show BSD_LfieldEquiv_Q.symm
      (BSD_LfieldEquiv_Q (u : BSD_SchaeferL_Q))
    = (u : BSD_SchaeferL_Q)
  exact RingEquiv.symm_apply_apply _ _

/-- **Valuation transport at the bottom field**:
    the fractional valuation at the designated prime
    of a corresponding unit is the fractional
    valuation at the transported prime in the
    embedded `L`. -/
theorem BSD_valuationFracOf_bot_Q (𝔯 : BSD_PlaceQ)
    (w : (↥BSD_Lfield_Q)ˣ) :
    BSD_valuationFracOf_Q
        ((⊥ : IntermediateField ↥BSD_Lfield_Q
          BSD_KbarQ).restrictScalars ℚ)
        (BSD_primeOverBot_Q 𝔯)
        (BSD_unitRestrictScalars_Q (BSD_unitBotOf_Q w))
      = BSD_valuationFracOf_Q BSD_Lfield_Q
          (BSD_primeOver_Q 𝔯) w := by
  classical
  set E := BSD_botRingEquiv_Q with hEdef
  obtain ⟨hb, hpres⟩ := BSD_presentationOf_spec_Q
    BSD_Lfield_Q w
  have hz : (BSD_presentationOf_Q BSD_Lfield_Q w).1
      ≠ 0 :=
    BSD_presentationOf_fst_ne_zero_Q BSD_Lfield_Q w
  have hb' : E.symm
        (BSD_presentationOf_Q BSD_Lfield_Q w).2
        ≠ 0 := by
    intro h
    have h3 := congrArg E h
    rw [RingEquiv.apply_symm_apply, map_zero] at h3
    exact hb h3
  have hpres' : (BSD_unitRestrictScalars_Q
        (BSD_unitBotOf_Q w)
        : ↥((⊥ : IntermediateField ↥BSD_Lfield_Q
          BSD_KbarQ).restrictScalars ℚ))
      = (E.symm
          (BSD_presentationOf_Q BSD_Lfield_Q w).1
          : ↥((⊥ : IntermediateField ↥BSD_Lfield_Q
            BSD_KbarQ).restrictScalars ℚ))
        / (E.symm
          (BSD_presentationOf_Q BSD_Lfield_Q w).2
          : ↥((⊥ : IntermediateField ↥BSD_Lfield_Q
            BSD_KbarQ).restrictScalars ℚ)) := by
    apply Subtype.ext
    have hdiv : ∀ a b :
        ↥((⊥ : IntermediateField ↥BSD_Lfield_Q
          BSD_KbarQ).restrictScalars ℚ),
        ((a / b : ↥((⊥ : IntermediateField
            ↥BSD_Lfield_Q BSD_KbarQ).restrictScalars
            ℚ)) : BSD_KbarQ)
          = (a : BSD_KbarQ) / (b : BSD_KbarQ) :=
      fun a b => rfl
    rw [hdiv]
    have hza : ((E.symm
          (BSD_presentationOf_Q BSD_Lfield_Q w).1
          : ↥((⊥ : IntermediateField ↥BSD_Lfield_Q
            BSD_KbarQ).restrictScalars ℚ))
          : BSD_KbarQ)
        = ((BSD_presentationOf_Q BSD_Lfield_Q w).1
            : BSD_KbarQ) := rfl
    have hzb : ((E.symm
          (BSD_presentationOf_Q BSD_Lfield_Q w).2
          : ↥((⊥ : IntermediateField ↥BSD_Lfield_Q
            BSD_KbarQ).restrictScalars ℚ))
          : BSD_KbarQ)
        = ((BSD_presentationOf_Q BSD_Lfield_Q w).2
            : BSD_KbarQ) := rfl
    rw [hza, hzb]
    exact congrArg
      (fun x : ↥BSD_Lfield_Q => (x : BSD_KbarQ)) hpres
  have hfact : ∀ z : BSD_OLOf_Q BSD_Lfield_Q,
      z ≠ 0 →
      factorization
          (Ideal.span {E.symm z})
          (BSD_primeOverBot_Q 𝔯)
        = factorization (Ideal.span {z})
            (BSD_primeOver_Q 𝔯) := by
    intro z hz0
    have hI : Ideal.span {z} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact hz0
    have hspan : Ideal.map E.symm.toRingHom
          (Ideal.span {z})
        = Ideal.span {E.symm z} := by
      have hcoe : E.symm.toRingHom z = E.symm z := rfl
      rw [Ideal.map_span, Set.image_singleton, hcoe]
    have key := BSD_factorization_map_equiv_Q
      E.symm hI (BSD_primeOverBot_Q 𝔯)
    rw [hspan] at key
    rw [key]
    have hcomap : Ideal.comap E.symm.toRingHom
          (BSD_primeOverBot_Q 𝔯)
        = BSD_primeOver_Q 𝔯 := by
      ext y
      simp only [Ideal.mem_comap,
        BSD_primeOverBot_Q, Ideal.mem_map_of_equiv,
        RingEquiv.toRingHom_eq_coe]
      constructor
      · rintro ⟨x, hx, hxy⟩
        have hxy' : x = y :=
          EquivLike.injective E.symm hxy
        rwa [hxy'] at hx
      · intro hy
        exact ⟨y, hy, rfl⟩
    rw [hcomap]
  rw [BSD_valuationFracOf_spec_Q _ _
      (by exact hb') hpres',
    BSD_valuationFracOf_spec_Q _ _ hb hpres,
    hfact _ hz, hfact _ hb]

/-- The designated prime is prime. -/
theorem BSD_primeOverBot_isPrime_Q (𝔯 : BSD_PlaceQ) :
    (BSD_primeOverBot_Q 𝔯).IsPrime := by
  rw [BSD_primeOverBot_Q, Ideal.map_symm]
  exact (BSD_primeOver_isPrime_Q 𝔯).comap _

/-- The ramification index of the designated prime
    over the embedded `L` is `1`: the bottom field
    is unramified over itself. -/
theorem BSD_ramificationIdx_primeOverBot_Q
    (𝔯 : BSD_PlaceQ) :
    (BSD_primeOverBot_Q 𝔯).ramificationIdx
        (BSD_OLOf_Q BSD_Lfield_Q)
      = 1 := by
  haveI : (BSD_primeOverBot_Q 𝔯).IsPrime :=
    BSD_primeOverBot_isPrime_Q 𝔯
  have hunder : (BSD_primeOverBot_Q 𝔯).under
        (BSD_OLOf_Q BSD_Lfield_Q)
      = BSD_primeOver_Q 𝔯 := by
    rw [Ideal.under_def,
      BSD_algebraMap_botRingEquiv_Q,
      RingEquiv.toRingHom_eq_coe]
    ext y
    simp only [Ideal.mem_comap,
      BSD_primeOverBot_Q, Ideal.mem_map_of_equiv]
    constructor
    · rintro ⟨x, hx, hxy⟩
      have hxy' : x = y :=
        EquivLike.injective _ hxy
      rwa [hxy'] at hx
    · intro hy
      exact ⟨y, hy, rfl⟩
  rw [Ideal.ramificationIdx_def, hunder,
    IsScalarTower.algebraMap_eq
      (BSD_OLOf_Q BSD_Lfield_Q)
      (BSD_OLOf_Q
        ((⊥ : IntermediateField ↥BSD_Lfield_Q
          BSD_KbarQ).restrictScalars ℚ))
      (Localization.AtPrime (BSD_primeOverBot_Q 𝔯)),
    ← Ideal.map_map,
    BSD_algebraMap_botRingEquiv_Q,
    RingEquiv.toRingHom_eq_coe]
  rw [ENat.toNat_eq_iff_eq_natCast, Nat.cast_one,
    Module.length_eq_one_iff,
    isSimpleModule_iff_isCoatom,
    ← Ideal.isMaximal_def,
    IsLocalRing.isMaximal_iff]
  exact Localization.AtPrime.map_eq_maximalIdeal

/-- **The M4 evaluation at `[M : L] = 1` — the
    hypothesis-free form of piece (b)**: the pinned
    leg of the class of a unit `u` of the embedded
    `L` is the leg of `u` at the unique prime of the
    bottom field above the leg prime, plus the
    valuation-weighted pinned leg of the class of
    the pinned uniformizer.  This is
    `BSD_legPin_normOf_Q` at `M = ⊥`: the fibre is
    a singleton (`BSD_primesOverBot_unique_Q`), the
    ramification index is `1`
    (`BSD_ramificationIdx_primeOverBot_Q`), the
    bottom valuation is the Schaefer valuation
    (`BSD_valuationFracOf_bot_Q` and
    `BSD_valuationFracOf_primeOver_map_Q`), and the
    transfer at the bottom field is the identity
    (`BSD_transferNormOf_bot_of_schaefer_Q`).  No
    `SUnitGen` argument appears, and no `δ_alg` /
    LC-I input is consumed. -/
theorem BSD_legPin_normOf_bot_Q
    (𝔯 : BSD_PlaceQ) (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q (BSD_contractToL_Q 𝔯) π = 1)
    (u : BSD_SchaeferL_Qˣ) :
    BSD_legPin_Q 𝔯 π hπ (BSD_SchaeferClassOf_Q u)
      = BSD_legOf_Q (BSD_primeOverBot_Q 𝔯)
          (BSD_primeOverBot_isPrime_Q 𝔯)
          (Ideal.ne_bot_of_mem_primesOver
            (BSD_primeOver_ne_bot_Q 𝔯)
            ⟨BSD_primeOverBot_isPrime_Q 𝔯,
              BSD_primeOverBot_liesOver_Q 𝔯⟩)
          (BSD_unitBotOf_Q
            (Units.map
              BSD_LfieldEquiv_Q.toRingEquiv.toMonoidHom π))
          ((BSD_valuationFracOf_bot_Q 𝔯
            (Units.map
              BSD_LfieldEquiv_Q.toRingEquiv.toMonoidHom
              π)).trans
            ((BSD_valuationFracOf_primeOver_map_Q 𝔯
              π).trans hπ))
          (BSD_unitBotOf_Q
            (Units.map
              BSD_LfieldEquiv_Q.toRingEquiv.toMonoidHom u))
        + (BSD_valuationFrac_Q (BSD_contractToL_Q 𝔯) u
            : ZMod 2)
          * BSD_legPin_Q 𝔯 π hπ
              (BSD_SchaeferClassOf_Q π) := by
  classical
  have hπval₀ : BSD_valuationFracOf_Q
        ((⊥ : IntermediateField ↥BSD_Lfield_Q
          BSD_KbarQ).restrictScalars ℚ)
        (BSD_primeOverBot_Q 𝔯)
        (BSD_unitRestrictScalars_Q (BSD_unitBotOf_Q
          (Units.map
            BSD_LfieldEquiv_Q.toRingEquiv.toMonoidHom
            π)))
      = 1 :=
    (BSD_valuationFracOf_bot_Q 𝔯 _).trans
      ((BSD_valuationFracOf_primeOver_map_Q 𝔯 π).trans
        hπ)
  have hπval : ∀ 𝔓 : (BSD_primeOver_Q 𝔯).primesOver
        (BSD_OLOf_Q ((⊥ : IntermediateField
          ↥BSD_Lfield_Q BSD_KbarQ).restrictScalars ℚ)),
      BSD_valuationFracOf_Q
          ((⊥ : IntermediateField ↥BSD_Lfield_Q
            BSD_KbarQ).restrictScalars ℚ) 𝔓.1
          (BSD_unitRestrictScalars_Q (BSD_unitBotOf_Q
            (Units.map
              BSD_LfieldEquiv_Q.toRingEquiv.toMonoidHom
              π)))
        = 1 := by
    intro 𝔓
    rw [BSD_primeOverBot_unique_Q 𝔯 𝔓]
    exact hπval₀
  have hiso : ∀ 𝔓 𝔓' : (BSD_primeOver_Q 𝔯).primesOver
        (BSD_OLOf_Q ((⊥ : IntermediateField
          ↥BSD_Lfield_Q BSD_KbarQ).restrictScalars ℚ)),
      𝔓'.1 ≠ 𝔓.1 →
      BSD_valuationFracOf_Q
          ((⊥ : IntermediateField ↥BSD_Lfield_Q
            BSD_KbarQ).restrictScalars ℚ) 𝔓'.1
          (BSD_unitRestrictScalars_Q (BSD_unitBotOf_Q
            (Units.map
              BSD_LfieldEquiv_Q.toRingEquiv.toMonoidHom
              π)))
        = 0
      ∧ BSD_unitPartOf_Q 𝔓'.1 𝔓'.2.1
          (Ideal.ne_bot_of_mem_primesOver
            (BSD_primeOver_ne_bot_Q 𝔯) 𝔓'.2)
          (BSD_unitBotOf_Q
            (Units.map
              BSD_LfieldEquiv_Q.toRingEquiv.toMonoidHom
              π))
          (hπval 𝔓')
          (BSD_unitBotOf_Q
            (Units.map
              BSD_LfieldEquiv_Q.toRingEquiv.toMonoidHom
              π))
        = 1 := by
    intro 𝔓 𝔓' hne
    exact absurd ((BSD_primeOverBot_unique_Q 𝔯 𝔓').trans
      (BSD_primeOverBot_unique_Q 𝔯 𝔓).symm) hne
  have h := BSD_legPin_normOf_Q 𝔯 π hπ
    (⊥ : IntermediateField ↥BSD_Lfield_Q BSD_KbarQ)
    (BSD_unitBotOf_Q
      (Units.map BSD_LfieldEquiv_Q.toRingEquiv.toMonoidHom
        u))
    (fun _ => BSD_unitBotOf_Q
      (Units.map BSD_LfieldEquiv_Q.toRingEquiv.toMonoidHom
        π))
    hπval hiso
  rw [BSD_transferNormOf_bot_of_schaefer_Q] at h
  have hcollapse : ∀ 𝔓 : (BSD_primeOver_Q 𝔯).primesOver
        (BSD_OLOf_Q ((⊥ : IntermediateField
          ↥BSD_Lfield_Q BSD_KbarQ).restrictScalars ℚ)),
      ((𝔓.1.ramificationIdx (BSD_OLOf_Q BSD_Lfield_Q)
          : ZMod 2)
        * BSD_legOf_Q 𝔓.1 𝔓.2.1
            (Ideal.ne_bot_of_mem_primesOver
              (BSD_primeOver_ne_bot_Q 𝔯) 𝔓.2)
            ((fun _ => BSD_unitBotOf_Q
              (Units.map
                BSD_LfieldEquiv_Q.toRingEquiv.toMonoidHom
                π)) 𝔓)
            (hπval 𝔓)
            (BSD_unitBotOf_Q
              (Units.map
                BSD_LfieldEquiv_Q.toRingEquiv.toMonoidHom
                u))
      + (BSD_valuationFracOf_Q
            ((⊥ : IntermediateField ↥BSD_Lfield_Q
              BSD_KbarQ).restrictScalars ℚ) 𝔓.1
            (BSD_unitRestrictScalars_Q (BSD_unitBotOf_Q
              (Units.map
                BSD_LfieldEquiv_Q.toRingEquiv.toMonoidHom
                u))) : ZMod 2)
        * BSD_legPin_Q 𝔯 π hπ (BSD_SchaeferClassOf_Q
            (BSD_transferNormOf_Q
              (⊥ : IntermediateField ↥BSD_Lfield_Q
                BSD_KbarQ)
              ((fun _ => BSD_unitBotOf_Q
                (Units.map
                  BSD_LfieldEquiv_Q.toRingEquiv.toMonoidHom
                  π)) 𝔓))))
      = BSD_legOf_Q (BSD_primeOverBot_Q 𝔯)
          (BSD_primeOverBot_isPrime_Q 𝔯)
          (Ideal.ne_bot_of_mem_primesOver
            (BSD_primeOver_ne_bot_Q 𝔯)
            ⟨BSD_primeOverBot_isPrime_Q 𝔯,
              BSD_primeOverBot_liesOver_Q 𝔯⟩)
          (BSD_unitBotOf_Q
            (Units.map
              BSD_LfieldEquiv_Q.toRingEquiv.toMonoidHom π))
          ((BSD_valuationFracOf_bot_Q 𝔯
            (Units.map
              BSD_LfieldEquiv_Q.toRingEquiv.toMonoidHom
              π)).trans
            ((BSD_valuationFracOf_primeOver_map_Q 𝔯
              π).trans hπ))
          (BSD_unitBotOf_Q
            (Units.map
              BSD_LfieldEquiv_Q.toRingEquiv.toMonoidHom u))
        + (BSD_valuationFrac_Q (BSD_contractToL_Q 𝔯) u
            : ZMod 2)
          * BSD_legPin_Q 𝔯 π hπ
              (BSD_SchaeferClassOf_Q π) := by
    intro 𝔓
    obtain ⟨P, hPmem⟩ := 𝔓
    have hP : P = BSD_primeOverBot_Q 𝔯 :=
      BSD_primeOverBot_unique_Q 𝔯 ⟨P, hPmem⟩
    subst hP
    simp only [BSD_ramificationIdx_primeOverBot_Q,
      Nat.cast_one, one_mul,
      BSD_valuationFracOf_bot_Q,
      BSD_valuationFracOf_primeOver_map_Q,
      BSD_transferNormOf_bot_of_schaefer_Q]
  rw [Finset.sum_congr rfl
    (fun 𝔓 _ => hcollapse 𝔓)] at h
  rw [h]
  exact Fintype.sum_unique _

end Towers.BSD
