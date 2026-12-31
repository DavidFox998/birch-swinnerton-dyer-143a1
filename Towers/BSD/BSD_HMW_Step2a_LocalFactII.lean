import Towers.BSD.BSD_HMW_Step2a_ProjReduction
import Towers.BSD.BSD_HMW_Step2a_FiniteBridgeImage
import Towers.BSD.BSD_HMW_Step2a_Continuity

namespace Towers.BSD

open scoped Pointwise

noncomputable section

/-- **B6 auxiliary — inertia at a prime outside `S` fixes `E[2]`
    pointwise, as a `BSD_D2` membership.** From B4's
    `BSD_inertia_fixes_E2_GK_of_not_mem_S`, converting `hS` via
    `BSD_mem_S43_iff`. -/
theorem BSD_inertia_mem_D2_of_not_mem_S {𝔓t : Ideal BSD_IntClosureK}
    (h𝔭 : (BSD_contractedPrimeK43 𝔓t).IsPrime)
    (hS : BSD_contractedPrimeK43 𝔓t ∉ BSD_S43)
    {σ : BSD_GK} (hσ : σ ∈ 𝔓t.inertia BSD_GK) :
    σ ∈ BSD_D2 :=
  BSD_mem_D2.mpr (fun P => BSD_inertia_fixes_E2_GK_of_not_mem_S h𝔭
    (fun p hp hmem => hS (BSD_mem_S43_iff.mpr ⟨p, hp, hmem⟩)) hσ P)

/-- **B6 auxiliary — rep-independence.** Two cocycle reps of one
    local class at `D = BSD_decompGroup 𝔓t` differ by a coboundary,
    whose value at an inertia element `σ` (at a prime outside
    `BSD_S43`) is `σS - S = 0` by B4; hence vanishing of the cocycle
    value at `σ` is a property of the class, not the rep. -/
theorem BSD_cocycle_value_eq_zero_of_rep_eq {𝔓t : Ideal BSD_IntClosureK}
    (h𝔭 : (BSD_contractedPrimeK43 𝔓t).IsPrime)
    (hS : BSD_contractedPrimeK43 𝔓t ∉ BSD_S43)
    {σ : BSD_GK} (hσ : σ ∈ 𝔓t.inertia BSD_GK)
    (u v : BSD_cocycleSubgroupOfE2 (BSD_decompGroup 𝔓t))
    (huv : QuotientAddGroup.mk' (AddMonoidHom.range
        (BSD_coboundaryOfE2 (BSD_decompGroup 𝔓t))) u =
      QuotientAddGroup.mk' (AddMonoidHom.range
        (BSD_coboundaryOfE2 (BSD_decompGroup 𝔓t))) v)
    (hu : u.1 ⟨σ, BSD_inertia_le_decompGroup 𝔓t hσ⟩ = 0) :
    v.1 ⟨σ, BSD_inertia_le_decompGroup 𝔓t hσ⟩ = 0 := by
  classical
  have hfix : ∀ P : BSD_E2, BSD_galoisActionE2 σ P = P :=
    fun P => BSD_inertia_fixes_E2_GK_of_not_mem_S h𝔭
      (fun p hp hmem => hS (BSD_mem_S43_iff.mpr ⟨p, hp, hmem⟩)) hσ P
  have hσD : σ ∈ BSD_decompGroup 𝔓t := BSD_inertia_le_decompGroup 𝔓t hσ
  have hmem : u - v ∈ AddMonoidHom.range
      (BSD_coboundaryOfE2 (BSD_decompGroup 𝔓t)) :=
    QuotientAddGroup.eq_iff_sub_mem.mp huv
  obtain ⟨S, hS'⟩ := AddMonoidHom.mem_range.mp hmem
  have hval : (u - v).1 ⟨σ, hσD⟩ = 0 := by
    rw [← hS']
    apply Subtype.ext
    show ((BSD_coboundaryOfE2 (BSD_decompGroup 𝔓t) S).1 ⟨σ, hσD⟩ :
      BSD_E2).1 = ((0 : BSD_E2)).1
    rw [BSD_coboundaryOfE2_apply]
    have h6 : BSD_galoisAction σ (S : BSD_E143Points BSD_Kbar43) =
        (S : BSD_E143Points BSD_Kbar43) := by
      have h7 := congrArg
        (fun P : BSD_E2 => (P : BSD_E143Points BSD_Kbar43)) (hfix S)
      rwa [BSD_galoisActionE2_apply] at h7
    show BSD_galoisAction σ (S : BSD_E143Points BSD_Kbar43) -
      (S : BSD_E143Points BSD_Kbar43) = ((0 : BSD_E2)).1
    rw [h6]
    exact sub_self _
  have h5 : v.1 ⟨σ, hσD⟩ = u.1 ⟨σ, hσD⟩ - (u - v).1 ⟨σ, hσD⟩ :=
    (sub_sub_self (u.1 ⟨σ, hσD⟩) (v.1 ⟨σ, hσD⟩)).symm
  rw [h5, hu, hval, sub_self]

set_option maxHeartbeats 1600000 in
/-- **B6 auxiliary — the predicate `Ψ`.** Every cocycle rep of a
    local class in `BSD_localCond (BSD_decompGroup 𝔓t)` has value
    `0` at an inertia element `σ` at a prime outside `BSD_S43`:
    closure induction on the local condition — the zero class by
    rep-independence, the generators (Kummer classes) by B5's
    `BSD_inertia_fixes_halving` applied to the canonical rep,
    additivity and negation by rep transport. -/
theorem BSD_localCond_cocycle_value_eq_zero {𝔓t : Ideal BSD_IntClosureK}
    (h𝔓t : 𝔓t.IsPrime)
    (h𝔭 : (BSD_contractedPrimeK43 𝔓t).IsPrime)
    (hS : BSD_contractedPrimeK43 𝔓t ∉ BSD_S43)
    {σ : BSD_GK} (hσ : σ ∈ 𝔓t.inertia BSD_GK)
    (η : BSD_H1_localE2 (BSD_decompGroup 𝔓t))
    (hη : η ∈ BSD_localCond (BSD_decompGroup 𝔓t)) :
    ∀ w : BSD_cocycleSubgroupOfE2 (BSD_decompGroup 𝔓t),
      QuotientAddGroup.mk' (AddMonoidHom.range
        (BSD_coboundaryOfE2 (BSD_decompGroup 𝔓t))) w = η →
      w.1 ⟨σ, BSD_inertia_le_decompGroup 𝔓t hσ⟩ = 0 := by
  classical
  have hσD : σ ∈ BSD_decompGroup 𝔓t := BSD_inertia_le_decompGroup 𝔓t hσ
  have hη' : η ∈ AddSubgroup.closure
      (Set.range (BSD_kummerClass (BSD_decompGroup 𝔓t))) := hη
  refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hη'
  · rintro x ⟨P, rfl⟩
    intro w hw
    apply BSD_cocycle_value_eq_zero_of_rep_eq h𝔭 hS hσ
      (BSD_kummerCocycle (BSD_decompGroup 𝔓t) P) w hw.symm
    apply Subtype.ext
    show ((BSD_kummerCocycle (BSD_decompGroup 𝔓t) P).1 ⟨σ, hσD⟩ :
      BSD_E2).1 = ((0 : BSD_E2)).1
    rw [BSD_kummerCocycle_apply]
    have hPfix : (P : BSD_E143Points BSD_Kbar43) ∈
        BSD_fixedPoints (BSD_decompGroup 𝔓t) :=
      BSD_mem_fixedPoints.mpr (BSD_mem_kummerDomain.mp P.2).1
    have hQ := BSD_inertia_fixes_halving h𝔓t h𝔭 hS hPfix
      (BSD_two_smul_kummerHalving (BSD_decompGroup 𝔓t) P) hσ
    show BSD_galoisAction σ (BSD_kummerHalving (BSD_decompGroup 𝔓t) P) -
      BSD_kummerHalving (BSD_decompGroup 𝔓t) P = ((0 : BSD_E2)).1
    rw [hQ]
    exact sub_self _
  · intro w hw
    have hmk : QuotientAddGroup.mk' (AddMonoidHom.range
        (BSD_coboundaryOfE2 (BSD_decompGroup 𝔓t)))
        (0 : BSD_cocycleSubgroupOfE2 (BSD_decompGroup 𝔓t)) =
        QuotientAddGroup.mk' (AddMonoidHom.range
        (BSD_coboundaryOfE2 (BSD_decompGroup 𝔓t))) w :=
      (map_zero _).trans hw.symm
    exact BSD_cocycle_value_eq_zero_of_rep_eq h𝔭 hS hσ 0 w hmk (by rfl)
  · rintro x y _ _ ih₁ ih₂
    intro w hw
    obtain ⟨w₁, hw₁⟩ := QuotientAddGroup.mk'_surjective _ x
    obtain ⟨w₂, hw₂⟩ := QuotientAddGroup.mk'_surjective _ y
    refine BSD_cocycle_value_eq_zero_of_rep_eq h𝔭 hS hσ (w₁ + w₂) w ?_ ?_
    · rw [map_add, hw₁, hw₂]
      exact hw.symm
    · have e : (w₁ + w₂).1 ⟨σ, hσD⟩ = w₁.1 ⟨σ, hσD⟩ + w₂.1 ⟨σ, hσD⟩ := rfl
      rw [e, ih₁ w₁ hw₁, ih₂ w₂ hw₂, add_zero]
  · rintro x _ ih
    intro w hw
    obtain ⟨w₁, hw₁⟩ := QuotientAddGroup.mk'_surjective _ x
    refine BSD_cocycle_value_eq_zero_of_rep_eq h𝔭 hS hσ (-w₁) w ?_ ?_
    · rw [map_neg, hw₁]
      exact hw.symm
    · have e : (-w₁).1 ⟨σ, hσD⟩ = -(w₁.1 ⟨σ, hσD⟩) := rfl
      rw [e, ih w₁ hw₁, neg_zero]

/-- **B6 deliverable 1 — the master lemma (fact (ii), character
    form).** For a Selmer class `ξ` and an inertia element `σ` at a
    prime `𝔓t` of `BSD_IntClosureK` lying over a prime of
    `𝓞 BSD_K43` outside `BSD_S43`, the character value `χ_ξ(σ)`
    vanishes: `σ`, viewed in `BSD_D2` via B4, lies in the kernel of
    `BSD_chi ξ`. The local class of `ξ` at `𝔓t` lies in
    `BSD_localCond` (Selmer condition), so `Ψ` kills the restricted
    rep's value at `σ`; that value is the cocycle value computing
    `χ_ξ(σ)`. -/
theorem BSD_chi_eq_zero_of_inertia {ξ : BSD_H1_E2} (hξ : ξ ∈ BSD_Selmer2)
    {𝔓t : Ideal BSD_IntClosureK} (h𝔓t : 𝔓t.IsPrime) (h𝔓t0 : 𝔓t ≠ ⊥)
    (h𝔭 : (BSD_contractedPrimeK43 𝔓t).IsPrime)
    (hS : BSD_contractedPrimeK43 𝔓t ∉ BSD_S43)
    {σ : BSD_GK} (hσ : σ ∈ 𝔓t.inertia BSD_GK) :
    (⟨σ, BSD_inertia_mem_D2_of_not_mem_S h𝔭 hS hσ⟩ : BSD_D2) ∈
      MonoidHom.ker (BSD_chi ξ) := by
  classical
  rw [MonoidHom.mem_ker]
  have hσD : σ ∈ BSD_decompGroup 𝔓t := BSD_inertia_le_decompGroup 𝔓t hσ
  obtain ⟨z, hz⟩ := QuotientAddGroup.mk'_surjective _ ξ
  have hηmem : BSD_restrictionE2 (BSD_decompGroup 𝔓t) ξ ∈
      BSD_localCond (BSD_decompGroup 𝔓t) :=
    (BSD_mem_selmer2_iff ξ).mp hξ ⟨𝔓t, h𝔓t, h𝔓t0⟩
  have hw0 : (BSD_restrictCocycleE2 (BSD_decompGroup 𝔓t) z).1 ⟨σ, hσD⟩ = 0 :=
    BSD_localCond_cocycle_value_eq_zero h𝔓t h𝔭 hS hσ _ hηmem _ (by
      rw [← hz]
      exact (BSD_restrictionE2_mk' (BSD_decompGroup 𝔓t) z).symm)
  have hz0 : z.1 σ = 0 := by
    have h1 : ((BSD_restrictCocycleE2 (BSD_decompGroup 𝔓t) z).1 ⟨σ, hσD⟩ :
        BSD_E2).1 = (z.1 σ : BSD_E2).1 :=
      BSD_restrictCocycleE2_apply (BSD_decompGroup 𝔓t) z ⟨σ, hσD⟩
    have h2 : ((BSD_restrictCocycleE2 (BSD_decompGroup 𝔓t) z).1 ⟨σ, hσD⟩ :
        BSD_E2).1 = ((0 : BSD_E2)).1 := congrArg Subtype.val hw0
    exact Subtype.ext (h1.symm.trans h2)
  have hchi : BSD_chi ξ =
      BSD_cocycleD2_homFun (BSD_restrictCocycleE2 BSD_D2 z) :=
    BSD_chi_eq_of_rep ξ z hz
  rw [hchi, BSD_cocycleD2_homFun_apply]
  have h3 : (BSD_restrictCocycleE2 BSD_D2 z).1
      ⟨σ, BSD_inertia_mem_D2_of_not_mem_S h𝔭 hS hσ⟩ = 0 := by
    apply Subtype.ext
    show ((BSD_restrictCocycleE2 BSD_D2 z).1
      ⟨σ, BSD_inertia_mem_D2_of_not_mem_S h𝔭 hS hσ⟩ : BSD_E2).1 =
      ((0 : BSD_E2)).1
    rw [BSD_restrictCocycleE2_apply]
    exact congrArg Subtype.val hz0
  rw [h3]
  simp

/-- **B6 deliverable 2 — the (4b) discharge, abstract-field form.**
    For a finite Galois intermediate field `L` whose inertia above
    every prime of `BSD_IntClosureK` outside `BSD_S43` restricts
    trivially (hypothesis `hL`, the form the composition supplies
    from deliverable 1 at conjugate primes), every prime
    `𝔓` of `𝓞 L` above a prime `𝔭 ∉ BSD_S43` of `𝓞 BSD_K43` has
    ramification index `1`. (The binder `[IsGalois BSD_K43 L]` is
    carried because `BSD_restrictHom`, `BSD_inertiaGroup_image_eq`
    and `BSD_ramificationIdx_eq_one_of_inertia_trivial` carry it at
    the pin; Phase C consumes this at Galois-closure resolvent
    fields.) -/
theorem BSD_4b_ramification_of_selmer (ξ : BSD_H1_E2) (hξ : ξ ∈ BSD_Selmer2)
    (L : IntermediateField BSD_K43 BSD_Kbar43) [FiniteDimensional BSD_K43 L]
    [IsGalois BSD_K43 L]
    (hL : ∀ {𝔓t : Ideal BSD_IntClosureK} (h𝔓t : 𝔓t.IsPrime) (h𝔓t0 : 𝔓t ≠ ⊥)
      (hS : BSD_contractedPrimeK43 𝔓t ∉ BSD_S43),
      ∀ σ ∈ BSD_inertiaGroup 𝔓t, BSD_restrictHom L (σ : BSD_GK) = 1)
    {𝔭 : Ideal (NumberField.RingOfIntegers BSD_K43)} (h𝔭 : 𝔭.IsPrime)
    (h𝔭0 : 𝔭 ≠ ⊥) (h𝔭S : 𝔭 ∉ BSD_S43)
    {𝔓 : Ideal (NumberField.RingOfIntegers L)} (h𝔓 : 𝔓.IsPrime)
    (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓under : 𝔓.under (NumberField.RingOfIntegers BSD_K43) = 𝔭) :
    Ideal.ramificationIdx 𝔓 (NumberField.RingOfIntegers BSD_K43) = 1 := by
  classical
  haveI := h𝔭
  haveI := h𝔓
  have hInt : Algebra.IsIntegral (NumberField.RingOfIntegers L)
      BSD_IntClosureK :=
    ⟨fun x => IsIntegral.tower_top (integralClosure.isIntegral x)⟩
  have hinj : Function.Injective (BSD_intClosureEmbed L) := by
    intro a b hab
    have h2 := congrArg (fun z : BSD_IntClosureK => (z : BSD_Kbar43)) hab
    rw [BSD_intClosureEmbed_coe, BSD_intClosureEmbed_coe] at h2
    exact Subtype.ext (FaithfulSMul.algebraMap_injective L BSD_Kbar43 h2)
  obtain ⟨𝔓t, h𝔓tprime, h𝔓tunder⟩ := by
    haveI := hInt
    exact Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain 𝔓 (by
      rw [BSD_algebraMap_intClosureEmbed,
        (RingHom.injective_iff_ker_eq_bot _).mp hinj]
      exact bot_le)
  haveI := h𝔓tprime
  have h𝔓tM : BSD_contractedPrimeM L 𝔓t = 𝔓 := h𝔓tunder
  have h𝔓t0 : 𝔓t ≠ ⊥ := by
    intro h
    have hbot : BSD_contractedPrimeM L 𝔓t = ⊥ := by
      rw [h]
      exact Ideal.comap_bot_of_injective (BSD_intClosureEmbed L) hinj
    rw [h𝔓tM] at hbot
    exact h𝔓0 hbot
  have hOK : BSD_OK43ToIntClosure = (BSD_intClosureEmbed L).comp
      (algebraMap (NumberField.RingOfIntegers BSD_K43)
        (NumberField.RingOfIntegers L)) := by
    apply RingHom.ext
    intro y
    apply Subtype.ext
    show algebraMap BSD_K43 BSD_Kbar43 (y : BSD_K43) =
      ((BSD_intClosureEmbed L (algebraMap
        (NumberField.RingOfIntegers BSD_K43)
        (NumberField.RingOfIntegers L) y) : BSD_IntClosureK) : BSD_Kbar43)
    rw [BSD_intClosureEmbed_coe]
    show algebraMap BSD_K43 BSD_Kbar43 (y : BSD_K43) =
      algebraMap L BSD_Kbar43 (algebraMap BSD_K43 L (y : BSD_K43))
    exact (IsScalarTower.algebraMap_apply BSD_K43 L BSD_Kbar43
      (y : BSD_K43)).symm
  have hcontract : BSD_contractedPrimeK43 𝔓t = 𝔭 := by
    have e1 : BSD_contractedPrimeK43 𝔓t = 𝔓t.comap BSD_OK43ToIntClosure :=
      rfl
    have e2 : 𝔓t.comap (BSD_intClosureEmbed L) = 𝔓 := h𝔓tM
    calc BSD_contractedPrimeK43 𝔓t = 𝔓t.comap BSD_OK43ToIntClosure := e1
      _ = (𝔓t.comap (BSD_intClosureEmbed L)).comap
            (algebraMap (NumberField.RingOfIntegers BSD_K43)
              (NumberField.RingOfIntegers L)) := by
          rw [hOK, ← Ideal.comap_comap]
      _ = 𝔓.comap (algebraMap (NumberField.RingOfIntegers BSD_K43)
            (NumberField.RingOfIntegers L)) := by rw [e2]
      _ = 𝔭 := h𝔓under
  have hS' : BSD_contractedPrimeK43 𝔓t ∉ BSD_S43 := by
    rw [hcontract]
    exact h𝔭S
  have hmap : (BSD_inertiaGroup 𝔓t).map
      ((BSD_restrictHom L).comp (Subgroup.subtype (BSD_decompGroup 𝔓t))) =
      ⊥ := by
    rw [Subgroup.map_eq_bot_iff]
    intro σ hσ
    rw [MonoidHom.mem_ker]
    exact hL h𝔓tprime h𝔓t0 hS' σ hσ
  have hInertia : Ideal.inertia Gal(L/BSD_K43) 𝔓 = ⊥ := by
    rw [← h𝔓tM, ← BSD_inertiaGroup_image_eq L 𝔓t]
    exact hmap
  exact BSD_ramificationIdx_eq_one_of_inertia_trivial L 𝔭 h𝔭0 𝔓 h𝔓0
    h𝔓under hInertia

end

end Towers.BSD
