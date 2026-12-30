import Towers.BSD.BSD_HMW_Step2a_FiniteBridge
import Mathlib.FieldTheory.Galois.Profinite

namespace Towers.BSD

open scoped Pointwise

noncomputable section

variable (M : IntermediateField BSD_K43 BSD_Kbar43)
  [FiniteDimensional BSD_K43 M] [IsGalois BSD_K43 M]
variable (𝔓t : Ideal BSD_IntClosureK) [𝔓t.IsPrime]

-- ============================================================
-- The (⊇) direction: top-level inertia surjectivity (L4-B2b)
-- ============================================================

/-- The embedding of rings of integers along an inclusion of
    intermediate fields: an element of `𝓞 ↥A`, mapped into `↥B`
    along `A ≤ B`, is integral over `ℤ`. -/
noncomputable def BSD_intClosureEmbedOfLe {A B : IntermediateField BSD_K43 BSD_Kbar43}
    (h : A ≤ B) : NumberField.RingOfIntegers A →+* NumberField.RingOfIntegers B :=
  ((IntermediateField.inclusion h).toRingHom.comp
    (algebraMap (NumberField.RingOfIntegers A) A)).codRestrict (integralClosure ℤ B)
    (fun y => (mem_integralClosure_iff ℤ _).mpr <|
      (isIntegral_algebraMap_iff (R := ℤ) (A := ↥B) (B := BSD_Kbar43)).mp (by
        have hy : IsIntegral ℤ (y : A) := (mem_integralClosure_iff ℤ _).mp y.2
        have h2 := IsIntegral.map (IsScalarTower.toAlgHom BSD_K43 A BSD_Kbar43) hy
        rw [IsScalarTower.toAlgHom_apply, IntermediateField.algebraMap_apply] at h2
        exact h2))

theorem BSD_intClosureEmbedOfLe_coe {A B : IntermediateField BSD_K43 BSD_Kbar43}
    (h : A ≤ B) (y : NumberField.RingOfIntegers A) :
    ((BSD_intClosureEmbedOfLe h y : NumberField.RingOfIntegers B) : BSD_Kbar43) =
      (y : BSD_Kbar43) :=
  rfl

/-- The embedding along `A ≤ B` is the factorization of
    `BSD_intClosureEmbed A` through `BSD_intClosureEmbed B`. -/
theorem BSD_intClosureEmbed_comp {A B : IntermediateField BSD_K43 BSD_Kbar43}
    [FiniteDimensional BSD_K43 A] [IsGalois BSD_K43 A]
    [FiniteDimensional BSD_K43 B] [IsGalois BSD_K43 B]
    (h : A ≤ B) (y : NumberField.RingOfIntegers A) :
    BSD_intClosureEmbed B (BSD_intClosureEmbedOfLe h y) = BSD_intClosureEmbed A y := by
  apply Subtype.ext
  rw [BSD_intClosureEmbed_coe, IntermediateField.algebraMap_apply,
    BSD_intClosureEmbedOfLe_coe, BSD_intClosureEmbed_coe,
    IntermediateField.algebraMap_apply]

/-- `BSD_intClosureEmbed B` is injective: its values in
    `BSD_Kbar43` are the elements themselves. -/
theorem BSD_intClosureEmbed_injective (B : IntermediateField BSD_K43 BSD_Kbar43)
    [FiniteDimensional BSD_K43 B] [IsGalois BSD_K43 B] :
    Function.Injective (BSD_intClosureEmbed B) := by
  intro a b hab
  have h2 := congrArg (fun z : BSD_IntClosureK => (z : BSD_Kbar43)) hab
  rw [BSD_intClosureEmbed_coe, IntermediateField.algebraMap_apply,
    BSD_intClosureEmbed_coe, IntermediateField.algebraMap_apply] at h2
  exact Subtype.ext (Subtype.ext h2)

/-- The embedding along `A ≤ B` intertwines the top-level action
    of `σ ∈ G_K` on the two rings of integers. -/
theorem BSD_intClosureEmbedOfLe_smul {A B : IntermediateField BSD_K43 BSD_Kbar43}
    [FiniteDimensional BSD_K43 A] [IsGalois BSD_K43 A]
    [FiniteDimensional BSD_K43 B] [IsGalois BSD_K43 B]
    (h : A ≤ B) (σ : BSD_GK) (y : NumberField.RingOfIntegers A) :
    BSD_intClosureEmbedOfLe h (BSD_restrictHom A σ • y) =
      BSD_restrictHom B σ • BSD_intClosureEmbedOfLe h y := by
  apply BSD_intClosureEmbed_injective B
  rw [BSD_intClosureEmbed_comp h, BSD_intClosureEmbed_smul A σ y,
    ← BSD_intClosureEmbed_comp h, BSD_intClosureEmbed_smul]

set_option maxHeartbeats 1600000 in
/-- **Brick B2b, finite step.** Let `E ≤ N` be finite Galois
    intermediate fields and `τ ∈ Gal(E/K)` inertia at the
    contracted prime of `E`. Then `τ` lifts to `σ ∈ G_K` whose
    restriction to `N` is inertia at the contracted prime of
    `N`: the finite-level inertia surjectivity
    `Ideal.map_inertia_of_surjective` between the finite groups
    `Gal(N/K)` and `Gal(E/K)` (the latter via the inclusion
    algebra `↥E → ↥N`), applied to the kernel of restriction,
    whose fixed field is `E` itself. -/
theorem BSD_inertia_lift_finite_aux
    (E N : IntermediateField BSD_K43 BSD_Kbar43)
    [FiniteDimensional BSD_K43 E] [IsGalois BSD_K43 E]
    [FiniteDimensional BSD_K43 N] [IsGalois BSD_K43 N] (hEN : E ≤ N)
    {τ : Gal(E/BSD_K43)}
    (hτ : τ ∈ Ideal.inertia Gal(E/BSD_K43) (BSD_contractedPrimeM E 𝔓t)) :
    ∃ σ : BSD_GK, BSD_restrictHom E σ = τ ∧
      BSD_restrictHom N σ ∈ Ideal.inertia Gal(N/BSD_K43) (BSD_contractedPrimeM N 𝔓t) := by
  classical
  algebraize [(IntermediateField.inclusion hEN).toRingHom]
  letI : Algebra (NumberField.RingOfIntegers ↥E) (NumberField.RingOfIntegers ↥N) :=
    (BSD_intClosureEmbedOfLe hEN).toAlgebra
  set f : Gal(↥N/BSD_K43) →* Gal(↥E/BSD_K43) := AlgEquiv.restrictNormalHom ↥E with hfdef
  have hfrw : ∀ (g : Gal(↥N/BSD_K43)) (z : ↥E),
      f g z = g.restrictNormal ↥E z := fun g z => rfl
  have hcoe : ∀ w : ↥E, ((algebraMap ↥E ↥N w : ↥N) : BSD_Kbar43) = (w : BSD_Kbar43) :=
    fun w => rfl
  -- the kernel of restriction is the fixing subgroup of `E` in `↥N`
  have hker : (f).ker = (E.restrict hEN).fixingSubgroup := by
    ext g
    constructor
    · intro hg
      rw [MonoidHom.mem_ker] at hg
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      obtain ⟨z, rfl⟩ : ∃ z : ↥E, IntermediateField.inclusion hEN z = x :=
        ⟨⟨(x : BSD_Kbar43), (IntermediateField.mem_restrict hEN x).mp hx⟩, Subtype.ext rfl⟩
      have h1 := AlgEquiv.restrictNormal_commutes g ↥E z
      rw [← hfrw, hg, AlgEquiv.one_apply] at h1
      exact h1.symm
    · intro hg
      rw [MonoidHom.mem_ker]
      apply AlgEquiv.ext
      intro z
      rw [AlgEquiv.one_apply]
      have h1 := AlgEquiv.restrictNormal_commutes g ↥E z
      have h2 : g (IntermediateField.inclusion hEN z) = IntermediateField.inclusion hEN z :=
        (IntermediateField.mem_fixingSubgroup_iff (E.restrict hEN) g).mp hg _
          ((IntermediateField.mem_restrict hEN _).mpr z.2)
      refine FaithfulSMul.algebraMap_injective ↥E ↥N
        (a₁ := f g z) (a₂ := z) ?_
      rw [hfrw, h1]
      exact h2
  -- invariance of `𝓞 ↥E` under the kernel of restriction
  have hinv : ∀ x : NumberField.RingOfIntegers ↥N,
      (∀ g : ↥(f).ker, g • x = x) →
      ∃ a : NumberField.RingOfIntegers ↥E,
        algebraMap (NumberField.RingOfIntegers ↥E)
          (NumberField.RingOfIntegers ↥N) a = x := by
    intro x hx
    have hfix : ∀ g ∈ (f).ker, g (x : ↥N) = (x : ↥N) := by
      intro g hg
      have h2 : (⟨g, hg⟩ : ↥(f).ker) • x = x := hx ⟨g, hg⟩
      have h4 : (⟨g, hg⟩ : ↥(f).ker) • x = g • x := rfl
      rw [h4] at h2
      have h3 : ((g • x : NumberField.RingOfIntegers ↥N) : ↥N) = (x : ↥N) :=
        congrArg _ h2
      rwa [BSD_gal_smul_coe] at h3
    have hmem : (x : ↥N) ∈ IntermediateField.fixedField
        (f).ker :=
      (IntermediateField.mem_fixedField_iff _ _).mpr hfix
    rw [hker, InfiniteGalois.fixedField_fixingSubgroup] at hmem
    have hmemE : ((x : ↥N) : BSD_Kbar43) ∈ E :=
      (IntermediateField.mem_restrict hEN (x : ↥N)).mp hmem
    obtain ⟨a, ha⟩ : ∃ a : NumberField.RingOfIntegers ↥E,
        ((a : ↥E) : BSD_Kbar43) = ((x : ↥N) : BSD_Kbar43) := by
      refine ⟨⟨⟨((x : ↥N) : BSD_Kbar43), hmemE⟩, ?_⟩, rfl⟩
      rw [mem_integralClosure_iff,
        show (@Ring.toIntAlgebra ↥E inferInstance : Algebra ℤ ↥E) = E.algebra' from
          Subsingleton.elim _ _,
        ← isIntegral_algebraMap_iff (R := ℤ) (A := ↥E) (B := BSD_Kbar43),
        IntermediateField.algebraMap_apply]
      have h2 := IsIntegral.map (IsScalarTower.toAlgHom BSD_K43 ↥N BSD_Kbar43)
        ((mem_integralClosure_iff ℤ _).mp x.2)
      rwa [IsScalarTower.toAlgHom_apply, IntermediateField.algebraMap_apply] at h2
    refine ⟨a, ?_⟩
    show BSD_intClosureEmbedOfLe hEN a = x
    apply BSD_intClosureEmbed_injective N
    rw [BSD_intClosureEmbed_comp hEN]
    apply Subtype.ext
    rw [BSD_intClosureEmbed_coe, IntermediateField.algebraMap_apply,
      BSD_intClosureEmbed_coe, IntermediateField.algebraMap_apply]
    exact ha
  haveI : Algebra.IsInvariant (NumberField.RingOfIntegers ↥E)
      (NumberField.RingOfIntegers ↥N) ↥(f).ker := ⟨hinv⟩
  -- the contracted prime of `N` lies over that of `E`
  haveI : (BSD_contractedPrimeM N 𝔓t).LiesOver (BSD_contractedPrimeM E 𝔓t) := ⟨by
    show BSD_contractedPrimeM E 𝔓t =
      (BSD_contractedPrimeM N 𝔓t).comap (algebraMap _ _)
    ext y
    simp only [BSD_contractedPrimeM, Ideal.mem_comap, RingHom.algebraMap_toAlgebra,
      BSD_intClosureEmbed_comp]⟩
  -- compatibility of the two restriction maps
  have hcomp : ∀ σ : BSD_GK, f (BSD_restrictHom N σ) =
      BSD_restrictHom E σ := by
    intro σ
    apply AlgEquiv.ext
    intro z
    apply FaithfulSMul.algebraMap_injective ↥E ↥N
    have h1 := AlgEquiv.restrictNormal_commutes (BSD_restrictHom N σ) ↥E z
    rw [← hfrw] at h1
    rw [h1]
    apply Subtype.ext
    rw [BSD_restrictHom_apply_coe, hcoe, hcoe, BSD_restrictHom_apply_coe]
  have hf : ∀ (g : Gal(↥N/BSD_K43)) (x : NumberField.RingOfIntegers ↥E),
      algebraMap (NumberField.RingOfIntegers ↥E)
        (NumberField.RingOfIntegers ↥N) (f g • x) =
        g • algebraMap (NumberField.RingOfIntegers ↥E)
          (NumberField.RingOfIntegers ↥N) x := by
    intro g x
    obtain ⟨σ, hσ⟩ := BSD_restrictHom_surjective N g
    subst hσ
    show BSD_intClosureEmbedOfLe hEN
        (f (BSD_restrictHom N σ) • x) =
      BSD_restrictHom N σ • BSD_intClosureEmbedOfLe hEN x
    rw [hcomp]
    exact BSD_intClosureEmbedOfLe_smul hEN σ x
  have hmap := Ideal.map_inertia_of_surjective (f)
    (f).ker (BSD_contractedPrimeM E 𝔓t)
    (BSD_contractedPrimeM N 𝔓t) (AlgEquiv.restrictNormalHom_surjective ↥N) le_rfl hf
  rw [← hmap] at hτ
  obtain ⟨ρ, hρ, hρτ⟩ := hτ
  obtain ⟨σ, hσ⟩ := BSD_restrictHom_surjective N ρ
  refine ⟨σ, ?_, hσ ▸ hρ⟩
  rw [← hσ, hcomp] at hρτ
  exact hρτ

/-- The inertia condition at a single element `x` of the
    integral closure cuts out a closed subset of `G_K`: the
    element lives at some finite Galois level `N`, where the
    condition is a condition on the finite Galois group. -/
theorem BSD_inertia_condition_closed (x : BSD_IntClosureK) (τ : Gal(M/BSD_K43)) :
    IsClosed {σ : BSD_GK | BSD_restrictHom M σ = τ ∧ σ • x - x ∈ 𝔓t} := by
  classical
  obtain ⟨N, hNfin, hNgal, hxN⟩ : ∃ N : IntermediateField BSD_K43 BSD_Kbar43,
      FiniteDimensional BSD_K43 N ∧ IsGalois BSD_K43 N ∧ (x : BSD_Kbar43) ∈ N :=
    ⟨IntermediateField.normalClosure BSD_K43
      ↥(M ⊔ IntermediateField.adjoin BSD_K43 {(x : BSD_Kbar43)}) BSD_Kbar43,
    inferInstance, inferInstance,
    IntermediateField.le_normalClosure _
      ((SetLike.le_def.mp le_sup_right)
        (IntermediateField.subset_adjoin BSD_K43 _ (Set.mem_singleton _)))⟩
  haveI := hNfin; haveI := hNgal
  set y : NumberField.RingOfIntegers ↥N := ⟨⟨(x : BSD_Kbar43), hxN⟩,
    (mem_integralClosure_iff ℤ _).mpr (isIntegral_algebraMap_iff.mp (by
      rw [IntermediateField.algebraMap_apply]
      exact (mem_integralClosure_iff ℤ _).mp x.2))⟩ with hy
  have hxy : BSD_intClosureEmbed N y = x := rfl
  have hchar : {σ : BSD_GK | BSD_restrictHom M σ = τ ∧ σ • x - x ∈ 𝔓t} =
      (BSD_restrictHom M) ⁻¹' {τ} ∩ (BSD_restrictHom N) ⁻¹'
        {ρ : Gal(↥N/BSD_K43) | ρ • y - y ∈ BSD_contractedPrimeM N 𝔓t} := by
    ext σ
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    have h3 : BSD_intClosureEmbed N (BSD_restrictHom N σ • y - y) = σ • x - x := by
      rw [map_sub, BSD_intClosureEmbed_smul, hxy]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [BSD_contractedPrimeM, Ideal.mem_comap, h3]; exact h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by
        rw [BSD_contractedPrimeM, Ideal.mem_comap, h3] at h2; exact h2⟩
  rw [hchar]
  exact IsClosed.inter
    (isClosed_singleton.preimage (InfiniteGalois.restrictNormalHom_continuous M))
    ((Set.toFinite _).isClosed.preimage (InfiniteGalois.restrictNormalHom_continuous N))

/-- **Brick B2b — the lift.** Every finite-level inertia element
    at `M` lifts to a top-level inertia element: the finite-step
    lifts are compatible over finite Galois levels, and the
    Krull topology on `G_K` is compact, so the closed conditions
    of `BSD_inertia_condition_closed` have a common point. -/
theorem BSD_exists_inertia_lift {τ : Gal(M/BSD_K43)}
    (hτ : τ ∈ Ideal.inertia Gal(M/BSD_K43) (BSD_contractedPrimeM M 𝔓t)) :
    ∃ σ : BSD_GK, BSD_restrictHom M σ = τ ∧ σ ∈ 𝔓t.inertia BSD_GK := by
  classical
  obtain ⟨σ, hσ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun s : Finset BSD_IntClosureK => ⋂ x ∈ s,
      {σ : BSD_GK | BSD_restrictHom M σ = τ ∧ σ • x - x ∈ 𝔓t})
    (by
      intro s₁ s₂
      exact ⟨s₁ ∪ s₂,
        fun σ hσ => Set.mem_iInter₂.mpr fun x hx =>
          Set.mem_iInter₂.mp hσ x (Finset.mem_union_left _ hx),
        fun σ hσ => Set.mem_iInter₂.mpr fun x hx =>
          Set.mem_iInter₂.mp hσ x (Finset.mem_union_right _ hx)⟩)
    (by
      intro s
      obtain ⟨N, hNfin, hNgal, hMN, hsN⟩ : ∃ N : IntermediateField BSD_K43 BSD_Kbar43,
          FiniteDimensional BSD_K43 N ∧ IsGalois BSD_K43 N ∧ M ≤ N ∧
          ∀ x ∈ s, (x : BSD_Kbar43) ∈ N :=
        ⟨IntermediateField.normalClosure BSD_K43
          ↥(M ⊔ IntermediateField.adjoin BSD_K43 ((fun x : BSD_IntClosureK => (x : BSD_Kbar43)) '' ↑s))
          BSD_Kbar43,
        inferInstance, inferInstance,
        le_sup_left.trans (IntermediateField.le_normalClosure _),
        fun x hx => IntermediateField.le_normalClosure _
          ((SetLike.le_def.mp le_sup_right)
            (IntermediateField.subset_adjoin BSD_K43 _
              (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hx))))⟩
      haveI := hNfin; haveI := hNgal
      obtain ⟨σ, hσM, hσN⟩ := BSD_inertia_lift_finite_aux 𝔓t M N hMN hτ
      refine ⟨σ, Set.mem_iInter₂.mpr fun x hx => ⟨hσM, ?_⟩⟩
      set y : NumberField.RingOfIntegers ↥N := ⟨⟨(x : BSD_Kbar43), hsN x hx⟩,
        (mem_integralClosure_iff ℤ _).mpr (isIntegral_algebraMap_iff.mp (by
          rw [IntermediateField.algebraMap_apply]
          exact (mem_integralClosure_iff ℤ _).mp x.2))⟩ with hy
      have hxy : BSD_intClosureEmbed N y = x := rfl
      have hmem : BSD_restrictHom N σ • y - y ∈ BSD_contractedPrimeM N 𝔓t :=
        Ideal.mem_inertia.mp hσN y
      rw [BSD_contractedPrimeM, Ideal.mem_comap] at hmem
      have h3 : BSD_intClosureEmbed N (BSD_restrictHom N σ • y - y) = σ • x - x := by
        rw [map_sub, BSD_intClosureEmbed_smul, hxy]
      rwa [h3] at hmem)
    (fun s => ((isClosed_biInter fun x _ =>
      BSD_inertia_condition_closed M 𝔓t x τ)).isCompact)
    (fun s => isClosed_biInter fun x _ => BSD_inertia_condition_closed M 𝔓t x τ)
  refine ⟨σ, ?_, Ideal.mem_inertia.mpr fun x => ?_⟩
  · exact (Set.mem_iInter₂.mp (Set.mem_iInter.mp hσ {0}) 0 (Finset.mem_singleton_self 0)).1
  · exact (Set.mem_iInter₂.mp (Set.mem_iInter.mp hσ {x}) x
      (Finset.mem_singleton_self x)).2

/-- **Brick B2b, (⊇) for the inertia image.** The finite inertia
    at `M` is contained in the image of the top-level inertia. -/
theorem BSD_le_map_inertia :
    Ideal.inertia Gal(M/BSD_K43) (BSD_contractedPrimeM M 𝔓t) ≤
      (𝔓t.inertia BSD_GK).map (BSD_restrictHom M) := by
  intro τ hτ
  obtain ⟨σ, hσ, hσI⟩ := BSD_exists_inertia_lift M 𝔓t hτ
  exact Subgroup.mem_map.mpr ⟨σ, hσI, hσ⟩

/-- **Brick B2b — the inertia image, equality form.** -/
theorem BSD_inertia_image_eq :
    (𝔓t.inertia BSD_GK).map (BSD_restrictHom M) =
      Ideal.inertia Gal(M/BSD_K43) (BSD_contractedPrimeM M 𝔓t) :=
  le_antisymm (BSD_map_inertia_le M 𝔓t) (BSD_le_map_inertia M 𝔓t)

/-- **Brick B2b, (⊇) in the form B6 consumes.** The finite
    inertia at `M` is contained in the image of B1's
    `BSD_inertiaGroup 𝔓t` under restriction through the
    decomposition group. -/
theorem BSD_le_map_inertiaGroup :
    Ideal.inertia Gal(M/BSD_K43) (BSD_contractedPrimeM M 𝔓t) ≤
      (BSD_inertiaGroup 𝔓t).map
        ((BSD_restrictHom M).comp (Subgroup.subtype (BSD_decompGroup 𝔓t))) := by
  intro τ hτ
  obtain ⟨σ, hσ, hσI⟩ := BSD_exists_inertia_lift M 𝔓t hτ
  refine Subgroup.mem_map.mpr ⟨⟨σ, BSD_inertia_le_decompGroup 𝔓t hσI⟩, ?_, ?_⟩
  · rw [BSD_mem_inertiaGroup]
    exact fun x => Ideal.mem_inertia.mp hσI x
  · show BSD_restrictHom M σ = τ
    exact hσ

/-- **Brick B2b — the inertia group image, equality form.**
    Combined with `BSD_map_inertiaGroup_le` (B2 part 1), this is
    the identification of the finite inertia group at `M` with
    the image of the top-level inertia group. -/
theorem BSD_inertiaGroup_image_eq :
    (BSD_inertiaGroup 𝔓t).map
        ((BSD_restrictHom M).comp (Subgroup.subtype (BSD_decompGroup 𝔓t))) =
      Ideal.inertia Gal(M/BSD_K43) (BSD_contractedPrimeM M 𝔓t) :=
  le_antisymm (BSD_map_inertiaGroup_le M 𝔓t) (BSD_le_map_inertiaGroup M 𝔓t)
