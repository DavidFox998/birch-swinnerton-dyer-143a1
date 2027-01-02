import Towers.BSD.BSD_VAN_Compat

/-!
# VAN continuation — (COMPAT) consumed per instance, in coset form

Scoped in `BUILD-COMPOSITION-RECORD-2027-01-01.md` §6.
The production proof of brick A1-3
(`BSD_chiKill_of_compat`, `BSD_VAN_Produce`) consumes
its ∀-hypothesis `hC` at exactly one instance per
goal-instance: the instance the goal itself hands it,
`(ξ, N₀, σ, M)`. The ∀-form's additional strength is
concentrated at instances the production never
separately invokes — above all at
`N₀ = BSD_chiLevelField ξ`, where (COMPAT) collapses
to `χ_ξ σ = 1` (`BSD_compat_chiLevelField_iff`), i.e.
to the triviality of the characters the trace exists
to evaluate (`BSD_chi_eq_one_of_compat_all`).

This module relocates the (COMPAT) obligation to the
instance and the form the production actually
consumes:

* `BSD_chiKill_instance_of_compat` — the production
  itself, one instance deep: (COMPAT) at the single
  instance `(ξ, N₀, σ)`, plus the χ-level at `ξ`,
  produces the (CHI-KILL) existential at that
  instance. The proof is the A1-3 production proof
  verbatim, with the single `hC`-application replaced
  by the instance hypothesis.
* `BSD_chiKill_instance_of_coset` — the same, with
  the instance obligation in its characterized form
  (`BSD_compat_iff`): the finite, checkable coset
  condition `∃ ε ∈ fixingSubgroup N₀ ∩ D₂,
  χ_ξ (σ · ε) = 1`.
* `BSD_ResHC_instance_of_coset` — the (RES-HC)
  existential at the instance, through brick A-1a.
* `BSD_chiKill_of_coset` / `BSD_ResHC_of_coset` —
  the global forms: the frozen Props `BSD_ChiKill` /
  `BSD_ResHC` from the ∀-coset hypothesis, so the
  composition path can be stated against the coset
  form at the top level as well.
-/

namespace Towers.BSD

open NumberField IntermediateField WeierstrassCurve Polynomial
open IsDedekindDomain (HeightOneSpectrum)
open scoped Pointwise

noncomputable section

set_option maxHeartbeats 1600000 in
/-- **A1-3, production, per instance.** (COMPAT) at
the single instance `(ξ, N₀, σ)` and the χ-level at
`ξ` produce the (CHI-KILL) existential at that
instance: a produced prime at which `χ_ξ` vanishes on
the whole decomposition∩`D₂` locus, with a lift of
`σ`'s `N₀`-shadow. This is the exact consumption
content of `BSD_chiKill_of_compat`: its proof applies
the ∀-hypothesis only here. -/
theorem BSD_chiKill_instance_of_compat
    (ξ : BSD_H1_E2) (hξ : ξ ∈ BSD_Selmer2)
    (M : IntermediateField BSD_K43 BSD_Kbar43)
      [FiniteDimensional BSD_K43 M] [IsGalois BSD_K43 M]
    (𝔓₀ : BSD_PlaceK)
    (F₀ : IntermediateField BSD_K43 BSD_Kbar43)
      [FiniteDimensional BSD_K43 F₀] [IsGalois BSD_K43 F₀]
    (hF₀ : BSD_isVanishingFieldAt ξ 𝔓₀ F₀)
    (N₀ : IntermediateField BSD_K43 BSD_Kbar43)
      [FiniteDimensional BSD_K43 N₀] [IsGalois BSD_K43 N₀]
    (hMN₀ : M ≤ N₀) (hF₀N₀ : F₀ ≤ N₀)
    (σ : BSD_GK) (hσ2 : σ ∈ BSD_D2)
    (hσM : σ ∈ M.fixingSubgroup)
    (hCinst : BSD_COMPAT ξ N₀ σ) (hLξ : BSD_ChiLevel ξ) :
    ∃ (𝔓₁ : BSD_PlaceK) (ρ : BSD_GK),
      ρ ∈ BSD_D2 ∧
      ρ ∈ BSD_decompGroup 𝔓₁.1 ∧
      BSD_restrictHom N₀ ρ = BSD_restrictHom N₀ σ ∧
      ∀ τ : BSD_GK, τ ∈ BSD_decompGroup 𝔓₁.1 →
        ∀ hτ2 : τ ∈ BSD_D2,
          (⟨τ, hτ2⟩ : BSD_D2) ∈ MonoidHom.ker (BSD_chi ξ) := by
  obtain ⟨γ, hγE, hγN, hγeval⟩ := hCinst
  -- Chebotarev at `W`, avoiding the primes above `BSD_S43`.
  have hSfin : {𝔥 : HeightOneSpectrum (𝓞 BSD_K43) |
      𝔥.asIdeal ∈ BSD_S43}.Finite := by
    have hset : {𝔥 : HeightOneSpectrum (𝓞 BSD_K43) |
        𝔥.asIdeal ∈ BSD_S43}
        = HeightOneSpectrum.asIdeal ⁻¹' ↑BSD_S43 := rfl
    rw [hset]
    exact Set.Finite.preimage
      (Set.injOn_of_injective HeightOneSpectrum.asIdeal_injective)
      BSD_S43.finite_toSet
  obtain ⟨𝔭, h𝔭, h𝔭S⟩ :=
    (NumberField.Chebotarev.infinite_frobeniusPrimeSet BSD_K43
      ↥(N₀ ⊔ BSD_chiLevelField ξ) (ConjClasses.mk γ)).exists_notMem_finset
        hSfin.toFinset
  have h𝔭S' : 𝔭.asIdeal ∉ BSD_S43 :=
    fun h => h𝔭S (hSfin.mem_toFinset.mpr h)
  obtain ⟨Q, hQ⟩ :=
    NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk
      h𝔭
  haveI : Q.1.IsPrime := Q.2.1
  haveI : Q.1.LiesOver 𝔭.asIdeal := Q.2.2
  haveI : Algebra.IsUnramifiedAt (𝓞 BSD_K43) Q.1 :=
    NumberField.Chebotarev.isUnramifiedAt_of_mem_frobeniusPrimeSet
      h𝔭 Q.1
  have hram1 : Ideal.ramificationIdx Q.1 (𝓞 BSD_K43) = 1 :=
    Ideal.ramificationIdx_eq_one Q.1 (𝓞 BSD_K43)
  -- A closure prime above `Q`.
  have hInt : Algebra.IsIntegral (𝓞 ↥(N₀ ⊔ BSD_chiLevelField ξ))
      BSD_IntClosureK :=
    ⟨fun x => IsIntegral.tower_top (integralClosure.isIntegral x)⟩
  have hinj : Function.Injective
      (BSD_intClosureEmbed (N₀ ⊔ BSD_chiLevelField ξ)) := by
    intro a b hab
    have h2 := congrArg (fun z : BSD_IntClosureK => (z : BSD_Kbar43))
      hab
    rw [BSD_intClosureEmbed_coe, BSD_intClosureEmbed_coe] at h2
    exact Subtype.ext (FaithfulSMul.algebraMap_injective
      ↥(N₀ ⊔ BSD_chiLevelField ξ) BSD_Kbar43 h2)
  obtain ⟨𝔓t, h𝔓tprime, h𝔓tunder⟩ := by
    haveI := hInt
    exact Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain Q.1
      (by
        rw [BSD_algebraMap_intClosureEmbed,
          (RingHom.injective_iff_ker_eq_bot _).mp hinj]
        exact bot_le)
  haveI := h𝔓tprime
  have h𝔓tM : BSD_contractedPrimeM (N₀ ⊔ BSD_chiLevelField ξ) 𝔓t
      = Q.1 := h𝔓tunder
  have h𝔓t0 : 𝔓t ≠ ⊥ := by
    intro h
    have hbot : BSD_contractedPrimeM (N₀ ⊔ BSD_chiLevelField ξ) 𝔓t
        = ⊥ := by
      rw [h]
      exact Ideal.comap_bot_of_injective _ hinj
    rw [h𝔓tM] at hbot
    exact (Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot Q.1) hbot
  have hOK : BSD_OK43ToIntClosure
      = (BSD_intClosureEmbed (N₀ ⊔ BSD_chiLevelField ξ)).comp
        (algebraMap (𝓞 BSD_K43) (𝓞 ↥(N₀ ⊔ BSD_chiLevelField ξ))) := by
    apply RingHom.ext
    intro y
    apply Subtype.ext
    show algebraMap BSD_K43 BSD_Kbar43 (y : BSD_K43) =
      ((BSD_intClosureEmbed (N₀ ⊔ BSD_chiLevelField ξ) (algebraMap
        (𝓞 BSD_K43) (𝓞 ↥(N₀ ⊔ BSD_chiLevelField ξ)) y) :
        BSD_IntClosureK) : BSD_Kbar43)
    rw [BSD_intClosureEmbed_coe]
    show algebraMap BSD_K43 BSD_Kbar43 (y : BSD_K43) =
      algebraMap ↥(N₀ ⊔ BSD_chiLevelField ξ) BSD_Kbar43
        (algebraMap BSD_K43 ↥(N₀ ⊔ BSD_chiLevelField ξ) (y : BSD_K43))
    exact (IsScalarTower.algebraMap_apply BSD_K43
      ↥(N₀ ⊔ BSD_chiLevelField ξ) BSD_Kbar43 (y : BSD_K43)).symm
  have hS : BSD_contractedPrimeK43 𝔓t ∉ BSD_S43 := by
    have e1 : BSD_contractedPrimeK43 𝔓t
        = 𝔓t.comap BSD_OK43ToIntClosure := rfl
    have hcontract : BSD_contractedPrimeK43 𝔓t = 𝔭.asIdeal := by
      calc BSD_contractedPrimeK43 𝔓t
          = 𝔓t.comap BSD_OK43ToIntClosure := e1
        _ = (𝔓t.comap (BSD_intClosureEmbed
              (N₀ ⊔ BSD_chiLevelField ξ))).comap
              (algebraMap (𝓞 BSD_K43)
                (𝓞 ↥(N₀ ⊔ BSD_chiLevelField ξ))) := by
            rw [hOK, ← Ideal.comap_comap]
        _ = Q.1.comap (algebraMap (𝓞 BSD_K43)
              (𝓞 ↥(N₀ ⊔ BSD_chiLevelField ξ))) := by
            rw [show 𝔓t.comap (BSD_intClosureEmbed
              (N₀ ⊔ BSD_chiLevelField ξ)) = Q.1 from h𝔓tM]
        _ = 𝔭.asIdeal := Ideal.LiesOver.over.symm
    rw [hcontract]; exact h𝔭S'
  -- The §D.4 lift.
  obtain ⟨ρ, hρW, hρdecomp⟩ := by
    refine BSD_Cheb_exists_stabilizer_lift (N₀ ⊔ BSD_chiLevelField ξ)
      𝔓t (τ := γ) ?_
    rw [h𝔓tM]
    exact BSD_Cheb_stabilizer_transport (N₀ ⊔ BSD_chiLevelField ξ) γ Q.1
      (@IsArithFrobAt.mem_stabilizer (𝓞 BSD_K43)
        (𝓞 ↥(N₀ ⊔ BSD_chiLevelField ξ)) _ _ _
        Gal(↥(N₀ ⊔ BSD_chiLevelField ξ)/BSD_K43) _
        (@NumberField.RingOfIntegers.instMulSemiringAction
          ↥(N₀ ⊔ BSD_chiLevelField ξ) _
          Gal(↥(N₀ ⊔ BSD_chiLevelField ξ)/BSD_K43) _ _) _
        Q.1 γ _ hQ)
  have hρD : ρ ∈ BSD_D2 := BSD_lift_mem_D2 ξ N₀ γ hγE hρW
  have hχρ : BSD_chi ξ ⟨ρ, hρD⟩ = 1 :=
    (BSD_chiEval_eq ξ hLξ N₀ γ hγE hρD hρW).symm.trans hγeval
  -- The `N₀`-shadow of `ρ` is that of `σ`.
  have hρN : BSD_restrictHom N₀ ρ = BSD_restrictHom N₀ σ := by
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    show ((BSD_restrictHom N₀ ρ) x : BSD_Kbar43)
      = ((BSD_restrictHom N₀ σ) x : BSD_Kbar43)
    rw [BSD_restrictHom_apply_coe, BSD_restrictHom_apply_coe,
      ← BSD_restrictHom_apply_coe (N₀ ⊔ BSD_chiLevelField ξ) ρ
        ⟨(x : BSD_Kbar43), (IsConcreteLE.le_iff.mp le_sup_left) x.2⟩, hρW]
    exact hγN (x : BSD_Kbar43) x.2
  -- Generation at the produced prime.
  have hgen : ∀ τ ∈ BSD_decompGroup 𝔓t,
      ∃ a : ℤ, ∃ ι ∈ 𝔓t.inertia BSD_GK,
        BSD_restrictHom (BSD_chiLevelField ξ) τ
          = (BSD_restrictHom (BSD_chiLevelField ξ) ρ) ^ a
            * BSD_restrictHom (BSD_chiLevelField ξ) ι := by
    intro τ hτ
    have hτW := BSD_map_decompGroup_le (N₀ ⊔ BSD_chiLevelField ξ)
      𝔓t (Subgroup.mem_map.mpr ⟨τ, hτ, rfl⟩)
    rw [h𝔓tM] at hτW
    have h1 := MulAction.mem_stabilizer_iff.mp hτW
    have hmapH := h1
    simp only [Ideal.pointwise_smul_def] at hmapH
    obtain ⟨φ, hφgen, hφpt⟩ :=
      BSD_Cheb_decompGroup_eq_zpowers_frobenius BSD_K43
        ↥(N₀ ⊔ BSD_chiLevelField ξ) 𝔭.asIdeal 𝔭.ne_bot Q.1 hram1
    have hγφ := @IsArithFrobAt.mul_inv_mem_inertia (𝓞 BSD_K43)
      (𝓞 ↥(N₀ ⊔ BSD_chiLevelField ξ)) _ _ _
      Gal(↥(N₀ ⊔ BSD_chiLevelField ξ)/BSD_K43) _
      (@NumberField.RingOfIntegers.instMulSemiringAction
        ↥(N₀ ⊔ BSD_chiLevelField ξ) _
        Gal(↥(N₀ ⊔ BSD_chiLevelField ξ)/BSD_K43) _ _) _
      Q.1 γ (φ : Gal(↥(N₀ ⊔ BSD_chiLevelField ξ)/BSD_K43)) hQ (by
      intro x
      rw [MulSemiringAction.toAlgHom_apply,
        show Q.1.under (𝓞 BSD_K43) = 𝔭.asIdeal from
          Ideal.LiesOver.over.symm,
        ← Ideal.Quotient.eq, map_pow]
      exact hφpt x)
    have hbot :=
      BSD_Cheb_inertia_eq_bot_of_ramificationIdx_eq_one BSD_K43
        ↥(N₀ ⊔ BSD_chiLevelField ξ) 𝔭.asIdeal Q.1 hram1
    rw [hbot, Subgroup.mem_bot] at hγφ
    have hφγ : (φ : Gal(↥(N₀ ⊔ BSD_chiLevelField ξ)/BSD_K43)) = γ :=
      (mul_inv_eq_one.mp hγφ).symm
    have hτmem : BSD_restrictHom (N₀ ⊔ BSD_chiLevelField ξ) τ
        ∈ Subgroup.zpowers γ := by
      rw [← hφγ, ← hφgen]
      refine Iff.mpr (BSD_Cheb_mem_decompGroup BSD_K43
        ↥(N₀ ⊔ BSD_chiLevelField ξ)) ?_
      simp only [Ideal.pointwise_smul_def]
      rw [← hmapH]
      congr 1
      ext y
      rw [MulSemiringAction.toRingHom_apply,
        MulSemiringAction.toRingHom_apply, BSD_gal_smul_coe]
      rfl
    obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp hτmem
    refine ⟨a, 1, one_mem _, ?_⟩
    rw [map_one, mul_one]
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    show ((BSD_restrictHom (BSD_chiLevelField ξ) τ) x : BSD_Kbar43)
      = (((BSD_restrictHom (BSD_chiLevelField ξ) ρ) ^ a) x :
        BSD_Kbar43)
    rw [BSD_restrictHom_apply_coe,
      BSD_restrictHom_zpow_coe (BSD_chiLevelField ξ) ρ a
        (x : BSD_Kbar43) x.2,
      ← BSD_restrictHom_apply_coe (N₀ ⊔ BSD_chiLevelField ξ) τ
        ⟨(x : BSD_Kbar43), (IsConcreteLE.le_iff.mp le_sup_right) x.2⟩,
      ← BSD_restrictHom_zpow_coe (N₀ ⊔ BSD_chiLevelField ξ) ρ a
        (x : BSD_Kbar43) ((IsConcreteLE.le_iff.mp le_sup_right) x.2),
      hρW, ← ha]
  exact ⟨⟨𝔓t, h𝔓tprime, h𝔓t0⟩, ρ, hρD, hρdecomp, hρN,
    fun τ hτ hτD => BSD_chi_vanishing_on_decomp_of_frobenius hξ
      hLξ ⟨𝔓t, h𝔓tprime, h𝔓t0⟩ hS ρ hρdecomp hρD
      (MonoidHom.mem_ker.mpr hχρ) hgen τ hτ hτD⟩

/-- **A1-3, production, per instance, coset form.**
The instance obligation of
`BSD_chiKill_instance_of_compat` stated as the
characterized coset condition of `BSD_compat_iff`:
some `ε ∈ fixingSubgroup N₀ ∩ D₂` moves `σ` into
`ker χ_ξ`. This is the finite check the composition
owes at each instance it invokes. -/
theorem BSD_chiKill_instance_of_coset
    (ξ : BSD_H1_E2) (hξ : ξ ∈ BSD_Selmer2)
    (M : IntermediateField BSD_K43 BSD_Kbar43)
      [FiniteDimensional BSD_K43 M] [IsGalois BSD_K43 M]
    (𝔓₀ : BSD_PlaceK)
    (F₀ : IntermediateField BSD_K43 BSD_Kbar43)
      [FiniteDimensional BSD_K43 F₀] [IsGalois BSD_K43 F₀]
    (hF₀ : BSD_isVanishingFieldAt ξ 𝔓₀ F₀)
    (N₀ : IntermediateField BSD_K43 BSD_Kbar43)
      [FiniteDimensional BSD_K43 N₀] [IsGalois BSD_K43 N₀]
    (hMN₀ : M ≤ N₀) (hF₀N₀ : F₀ ≤ N₀)
    (σ : BSD_GK) (hσ2 : σ ∈ BSD_D2)
    (hσM : σ ∈ M.fixingSubgroup)
    (hCoset : ∃ ε : BSD_D2, (ε : BSD_GK) ∈ N₀.fixingSubgroup ∧
        BSD_chi ξ (⟨σ, hσ2⟩ * ε) = 1)
    (hLξ : BSD_ChiLevel ξ) :
    ∃ (𝔓₁ : BSD_PlaceK) (ρ : BSD_GK),
      ρ ∈ BSD_D2 ∧
      ρ ∈ BSD_decompGroup 𝔓₁.1 ∧
      BSD_restrictHom N₀ ρ = BSD_restrictHom N₀ σ ∧
      ∀ τ : BSD_GK, τ ∈ BSD_decompGroup 𝔓₁.1 →
        ∀ hτ2 : τ ∈ BSD_D2,
          (⟨τ, hτ2⟩ : BSD_D2) ∈ MonoidHom.ker (BSD_chi ξ) :=
  BSD_chiKill_instance_of_compat ξ hξ M 𝔓₀ F₀ hF₀ N₀ hMN₀ hF₀N₀
    σ hσ2 hσM ((BSD_compat_iff hLξ N₀ hσ2).mpr hCoset) hLξ

/-- **(RES-HC) at an instance, coset form.** The
(RES-HC) existential at the instance `(ξ, M, 𝔓₀, F₀,
N₀, σ)`, from the coset condition at that instance
and the χ-level at `ξ`: brick A-1a applied to the
per-instance production. -/
theorem BSD_ResHC_instance_of_coset
    (ξ : BSD_H1_E2) (hξ : ξ ∈ BSD_Selmer2)
    (M : IntermediateField BSD_K43 BSD_Kbar43)
      [FiniteDimensional BSD_K43 M] [IsGalois BSD_K43 M]
    (𝔓₀ : BSD_PlaceK)
    (F₀ : IntermediateField BSD_K43 BSD_Kbar43)
      [FiniteDimensional BSD_K43 F₀] [IsGalois BSD_K43 F₀]
    (hF₀ : BSD_isVanishingFieldAt ξ 𝔓₀ F₀)
    (N₀ : IntermediateField BSD_K43 BSD_Kbar43)
      [FiniteDimensional BSD_K43 N₀] [IsGalois BSD_K43 N₀]
    (hMN₀ : M ≤ N₀) (hF₀N₀ : F₀ ≤ N₀)
    (σ : BSD_GK) (hσ2 : σ ∈ BSD_D2)
    (hσM : σ ∈ M.fixingSubgroup)
    (hCoset : ∃ ε : BSD_D2, (ε : BSD_GK) ∈ N₀.fixingSubgroup ∧
        BSD_chi ξ (⟨σ, hσ2⟩ * ε) = 1)
    (hLξ : BSD_ChiLevel ξ) :
    ∃ (𝔓₁ : BSD_PlaceK) (ρ : BSD_GK)
        (F : IntermediateField BSD_K43 BSD_Kbar43),
      ρ ∈ BSD_D2 ∧
      ρ ∈ BSD_decompGroup 𝔓₁.1 ∧
      BSD_restrictHom N₀ ρ = BSD_restrictHom N₀ σ ∧
      BSD_isVanishingFieldAt ξ 𝔓₁ F ∧
      ρ ∈ F.fixingSubgroup := by
  obtain ⟨𝔓₁, ρ, hρ2, hρD, hρlift, hχ⟩ :=
    BSD_chiKill_instance_of_coset ξ hξ M 𝔓₀ F₀ hF₀ N₀ hMN₀
      hF₀N₀ σ hσ2 hσM hCoset hLξ
  refine ⟨𝔓₁, ρ, ⊥, hρ2, hρD, hρlift,
    BSD_isVanishingFieldAt_bot_of_chi_vanishing ξ 𝔓₁ hχ, ?_⟩
  rw [IntermediateField.fixingSubgroup_bot]
  exact Subgroup.mem_top ρ

/-- **A1-3, global form, coset hypothesis.**
`BSD_ChiKill` from the ∀-form of the coset condition:
at the top level the composition may consume (COMPAT)
in its characterized form throughout. -/
theorem BSD_chiKill_of_coset
    (hCoset : ∀ (ξ : BSD_H1_E2), ξ ∈ BSD_Selmer2 →
      ∀ (N₀ : IntermediateField BSD_K43 BSD_Kbar43)
        [FiniteDimensional BSD_K43 N₀] [IsGalois BSD_K43 N₀]
        (σ : BSD_GK) (hσ : σ ∈ BSD_D2),
        ∃ ε : BSD_D2, (ε : BSD_GK) ∈ N₀.fixingSubgroup ∧
          BSD_chi ξ (⟨σ, hσ⟩ * ε) = 1)
    (hL : ∀ ξ : BSD_H1_E2, BSD_ChiLevel ξ) :
    BSD_ChiKill := by
  refine BSD_chiKill_of_compat ?_ hL
  intro ξ hξ N₀ _ _ σ hσ2 M _hσM
  exact (BSD_compat_iff (hL ξ) N₀ hσ2).mpr (hCoset ξ hξ N₀ σ hσ2)

/-- **A1-3, corollary, coset hypothesis.** (RES-HC)
from the ∀-coset condition and the χ-level, through
A-1b. -/
theorem BSD_ResHC_of_coset
    (hCoset : ∀ (ξ : BSD_H1_E2), ξ ∈ BSD_Selmer2 →
      ∀ (N₀ : IntermediateField BSD_K43 BSD_Kbar43)
        [FiniteDimensional BSD_K43 N₀] [IsGalois BSD_K43 N₀]
        (σ : BSD_GK) (hσ : σ ∈ BSD_D2),
        ∃ ε : BSD_D2, (ε : BSD_GK) ∈ N₀.fixingSubgroup ∧
          BSD_chi ξ (⟨σ, hσ⟩ * ε) = 1)
    (hL : ∀ ξ : BSD_H1_E2, BSD_ChiLevel ξ) :
    BSD_ResHC :=
  BSD_ResHC_of_chiKill (BSD_chiKill_of_coset hCoset hL)

end

end Towers.BSD
