/-
CHEB-0 §D — identification with the model's decomposition group
(CHEB programme, Lane 2; pricing: SCOPE-CHEBOTAREV-RECORD-2026-12-31 §3,
CHEB-0: "identification with the model's `BSD_decompGroup` at finite
level through landed B1/B2/B2b").

The model's top-level decomposition group `BSD_decompGroup 𝔓t`
(B1, a subgroup of the profinite group `BSD_GK`) has as its finite
shadow at a finite Galois level `M` exactly the CHEB-0 decomposition
group of §A–C: the contracted prime's stabiliser in `Gal(M/BSD_K43)`.

§D.1 is B1's identification restated. §D.2 is the finite step
(`Ideal.map_stabilizer_of_surjective` between two finite levels,
the stabiliser analogue of B2b's `BSD_inertia_lift_finite_aux`).
§D.3–D.4 are the lift: the stabiliser conditions are closed in
`BSD_GK` (§D.3, mirroring `BSD_inertia_condition_closed`), and the
compactness argument of `BSD_exists_inertia_lift` produces a
top-level stabiliser element over any finite-level one (§D.4).
§D.5 is the identification.
-/

import Towers.BSD.BSD_HMW_Step2a_FiniteBridgeImage
import Mathlib.RingTheory.Invariant.Basic

open NumberField
open scoped Pointwise

namespace Towers.BSD

/-- §D.1. The model's decomposition group is the stabiliser of `𝔓t`
in `BSD_GK` (B1, restated in CHEB naming). -/
theorem BSD_Cheb_decompGroup_model (𝔓t : Ideal BSD_IntClosureK) :
    BSD_decompGroup 𝔓t = MulAction.stabilizer BSD_GK 𝔓t :=
  BSD_decompGroup_eq_stabilizer 𝔓t

/-- Compatibility of the two restriction maps (B2b's `hcomp`,
standalone): restricting a top-level automorphism first to `N` and
then to `E` is restricting it to `E`. The `Algebra ↥E ↥N` instance
is carried explicitly (it is the inclusion algebra at every use
site, where `hcoe` holds by `rfl`). -/
theorem BSD_Cheb_restrictNormalHom_comp_restrictHom
    (E N : IntermediateField BSD_K43 BSD_Kbar43)
    [FiniteDimensional BSD_K43 E] [IsGalois BSD_K43 E]
    [FiniteDimensional BSD_K43 N] [IsGalois BSD_K43 N] (hEN : E ≤ N)
    [Algebra ↥E ↥N] [IsScalarTower BSD_K43 ↥E ↥N]
    (hcoe : ∀ w : ↥E, ((algebraMap ↥E ↥N w : ↥N) : BSD_Kbar43) =
      (w : BSD_Kbar43))
    (σ : BSD_GK) :
    AlgEquiv.restrictNormalHom ↥E (BSD_restrictHom N σ) =
      BSD_restrictHom E σ := by
  have hfrw : ∀ (g : Gal(↥N/BSD_K43)) (z : ↥E),
      AlgEquiv.restrictNormalHom ↥E g z = g.restrictNormal ↥E z :=
    fun g z => rfl
  apply AlgEquiv.ext
  intro z
  apply FaithfulSMul.algebraMap_injective ↥E ↥N
  have h1 := AlgEquiv.restrictNormal_commutes (BSD_restrictHom N σ) ↥E z
  rw [← hfrw] at h1
  rw [h1]
  apply Subtype.ext
  rw [BSD_restrictHom_apply_coe, hcoe, hcoe, BSD_restrictHom_apply_coe]

/-- §D.2, the finite step. For finite Galois levels `E ≤ N` inside
`BSD_Kbar43`, the stabiliser of the contracted prime at `N` maps
under restriction onto the stabiliser of the contracted prime
at `E`. -/
theorem BSD_Cheb_stabilizer_map_finite
    (E N : IntermediateField BSD_K43 BSD_Kbar43)
    [FiniteDimensional BSD_K43 E] [IsGalois BSD_K43 E]
    [FiniteDimensional BSD_K43 N] [IsGalois BSD_K43 N] (hEN : E ≤ N)
    [Algebra ↥E ↥N] [IsScalarTower BSD_K43 ↥E ↥N]
    (hcoe : ∀ w : ↥E, ((algebraMap ↥E ↥N w : ↥N) : BSD_Kbar43) =
      (w : BSD_Kbar43))
    (hmap : ∀ w : ↥E, algebraMap ↥E ↥N w =
      IntermediateField.inclusion hEN w)
    (𝔓t : Ideal BSD_IntClosureK) [𝔓t.IsPrime] :
    (MulAction.stabilizer Gal(↥N/BSD_K43) (BSD_contractedPrimeM N 𝔓t)).map
        (AlgEquiv.restrictNormalHom ↥E) =
      MulAction.stabilizer Gal(↥E/BSD_K43) (BSD_contractedPrimeM E 𝔓t) := by
  classical
  set f : Gal(↥N/BSD_K43) →* Gal(↥E/BSD_K43) :=
    AlgEquiv.restrictNormalHom ↥E with hfdef
  letI : Algebra (NumberField.RingOfIntegers ↥E)
      (NumberField.RingOfIntegers ↥N) :=
    (BSD_intClosureEmbedOfLe hEN).toAlgebra
  have hfrw : ∀ (g : Gal(↥N/BSD_K43)) (z : ↥E),
      f g z = g.restrictNormal ↥E z :=
    fun g z => rfl
  -- the kernel of restriction is the fixing subgroup of `E` in `↥N`
  have hker : (f).ker =
      (E.restrict hEN).fixingSubgroup := by
    ext g
    constructor
    · intro hg
      rw [MonoidHom.mem_ker] at hg
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      obtain ⟨z, rfl⟩ : ∃ z : ↥E, IntermediateField.inclusion hEN z = x :=
        ⟨⟨(x : BSD_Kbar43), (IntermediateField.mem_restrict hEN x).mp hx⟩,
          Subtype.ext rfl⟩
      have h1 := AlgEquiv.restrictNormal_commutes g ↥E z
      rw [← hfrw, hg, AlgEquiv.one_apply] at h1
      rw [hmap] at h1
      exact h1.symm
    · intro hg
      rw [MonoidHom.mem_ker]
      apply AlgEquiv.ext
      intro z
      rw [AlgEquiv.one_apply]
      have h1 := AlgEquiv.restrictNormal_commutes g ↥E z
      have h2 : g (IntermediateField.inclusion hEN z) =
          IntermediateField.inclusion hEN z :=
        (IntermediateField.mem_fixingSubgroup_iff (E.restrict hEN) g).mp hg _
          ((IntermediateField.mem_restrict hEN _).mpr z.2)
      refine FaithfulSMul.algebraMap_injective ↥E ↥N
        (a₁ := f g z) (a₂ := z) ?_
      rw [hfrw, h1, hmap]
      exact h2
  -- invariance of `𝓞 ↥E` under the kernel of restriction
  have hinv : ∀ x : NumberField.RingOfIntegers ↥N,
      (∀ g : ↥(f).ker, g • x = x) →
      ∃ a : NumberField.RingOfIntegers ↥E,
        algebraMap (NumberField.RingOfIntegers ↥E)
          (NumberField.RingOfIntegers ↥N) a = x := by
    intro x hx
    have hfix : ∀ g ∈ (f).ker,
        g (x : ↥N) = (x : ↥N) := by
      intro g hg
      have h2 : (⟨g, hg⟩ : ↥(f).ker) • x = x :=
        hx ⟨g, hg⟩
      have h4 : (⟨g, hg⟩ : ↥(f).ker) • x =
          g • x := rfl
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
        show (@Ring.toIntAlgebra ↥E inferInstance : Algebra ℤ ↥E) =
          E.algebra' from Subsingleton.elim _ _,
        ← isIntegral_algebraMap_iff (R := ℤ) (A := ↥E) (B := BSD_Kbar43),
        IntermediateField.algebraMap_apply]
      have h2 := IsIntegral.map (IsScalarTower.toAlgHom BSD_K43 ↥N BSD_Kbar43)
        ((mem_integralClosure_iff ℤ _).mp x.2)
      rwa [IsScalarTower.toAlgHom_apply, IntermediateField.algebraMap_apply]
        at h2
    refine ⟨a, ?_⟩
    show BSD_intClosureEmbedOfLe hEN a = x
    apply BSD_intClosureEmbed_injective N
    rw [BSD_intClosureEmbed_comp hEN]
    apply Subtype.ext
    rw [BSD_intClosureEmbed_coe, IntermediateField.algebraMap_apply,
      BSD_intClosureEmbed_coe, IntermediateField.algebraMap_apply]
    exact ha
  haveI : Algebra.IsInvariant (NumberField.RingOfIntegers ↥E)
      (NumberField.RingOfIntegers ↥N)
      ↥(f).ker := ⟨hinv⟩
  -- the contracted prime of `N` lies over that of `E`
  haveI : (BSD_contractedPrimeM N 𝔓t).LiesOver
      (BSD_contractedPrimeM E 𝔓t) := ⟨by
    show BSD_contractedPrimeM E 𝔓t =
      (BSD_contractedPrimeM N 𝔓t).comap (algebraMap _ _)
    ext y
    simp only [BSD_contractedPrimeM, Ideal.mem_comap,
      RingHom.algebraMap_toAlgebra, BSD_intClosureEmbed_comp]⟩
  -- the intertwining for the hand-built algebra
  have hf : ∀ (g : Gal(↥N/BSD_K43)) (x : NumberField.RingOfIntegers ↥E),
      algebraMap (NumberField.RingOfIntegers ↥E)
          (NumberField.RingOfIntegers ↥N)
          (f g • x) =
        g • algebraMap (NumberField.RingOfIntegers ↥E)
          (NumberField.RingOfIntegers ↥N) x := by
    intro g x
    obtain ⟨σ, hσ⟩ := BSD_restrictHom_surjective N g
    subst hσ
    show BSD_intClosureEmbedOfLe hEN
        (f (BSD_restrictHom N σ) • x) =
      BSD_restrictHom N σ • BSD_intClosureEmbedOfLe hEN x
    rw [hfdef, BSD_Cheb_restrictNormalHom_comp_restrictHom E N hEN hcoe σ]
    exact BSD_intClosureEmbedOfLe_smul hEN σ x
  exact Ideal.map_stabilizer_of_surjective
    f (f).ker
    (BSD_contractedPrimeM E 𝔓t) (BSD_contractedPrimeM N 𝔓t)
    (AlgEquiv.restrictNormalHom_surjective ↥N) le_rfl hf

/-- §D.3. The stabiliser condition at a single element `x` of the
integral closure, together with a prescribed restriction at `M`,
cuts out a closed subset of `BSD_GK`: the element lives at some
finite Galois level `N`, where both conditions are conditions on
the finite Galois group. -/
theorem BSD_Cheb_stabilizer_condition_closed
    (M : IntermediateField BSD_K43 BSD_Kbar43)
    [FiniteDimensional BSD_K43 M] [IsGalois BSD_K43 M]
    (𝔓t : Ideal BSD_IntClosureK) (x : BSD_IntClosureK)
    (τ : Gal(M/BSD_K43)) :
    IsClosed {σ : BSD_GK | BSD_restrictHom M σ = τ ∧
      (x ∈ 𝔓t → σ • x ∈ 𝔓t) ∧ (x ∈ 𝔓t → σ⁻¹ • x ∈ 𝔓t)} := by
  classical
  obtain ⟨N, hNfin, hNgal, hxN⟩ : ∃ N : IntermediateField BSD_K43 BSD_Kbar43,
      FiniteDimensional BSD_K43 N ∧ IsGalois BSD_K43 N ∧
      (x : BSD_Kbar43) ∈ N :=
    ⟨IntermediateField.normalClosure BSD_K43
      ↥(IntermediateField.adjoin BSD_K43 {(x : BSD_Kbar43)}) BSD_Kbar43,
    inferInstance, inferInstance,
    IntermediateField.le_normalClosure _
      (IntermediateField.subset_adjoin BSD_K43 _ (Set.mem_singleton _))⟩
  haveI := hNfin; haveI := hNgal
  set y : NumberField.RingOfIntegers ↥N := ⟨⟨(x : BSD_Kbar43), hxN⟩,
    (mem_integralClosure_iff ℤ _).mpr (isIntegral_algebraMap_iff.mp (by
      rw [IntermediateField.algebraMap_apply]
      exact (mem_integralClosure_iff ℤ _).mp x.2))⟩ with hy
  have hxy : BSD_intClosureEmbed N y = x := rfl
  have h3 : ∀ σ : BSD_GK,
      BSD_intClosureEmbed N (BSD_restrictHom N σ • y) = σ • x := by
    intro σ
    rw [BSD_intClosureEmbed_smul, hxy]
  have h3i : ∀ σ : BSD_GK,
      BSD_intClosureEmbed N ((BSD_restrictHom N σ)⁻¹ • y) = σ⁻¹ • x := by
    intro σ
    rw [← map_inv (BSD_restrictHom N) σ]
    exact h3 σ⁻¹
  have hmem : ∀ z : NumberField.RingOfIntegers ↥N,
      z ∈ BSD_contractedPrimeM N 𝔓t ↔ BSD_intClosureEmbed N z ∈ 𝔓t := by
    intro z
    rw [BSD_contractedPrimeM, Ideal.mem_comap]
  have hchar : {σ : BSD_GK | BSD_restrictHom M σ = τ ∧
      (x ∈ 𝔓t → σ • x ∈ 𝔓t) ∧ (x ∈ 𝔓t → σ⁻¹ • x ∈ 𝔓t)} =
      (BSD_restrictHom M) ⁻¹' {τ} ∩ (BSD_restrictHom N) ⁻¹'
        {ρ : Gal(↥N/BSD_K43) |
          (y ∈ BSD_contractedPrimeM N 𝔓t → ρ • y ∈ BSD_contractedPrimeM N 𝔓t) ∧
          (y ∈ BSD_contractedPrimeM N 𝔓t →
            ρ⁻¹ • y ∈ BSD_contractedPrimeM N 𝔓t)} := by
    ext σ
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2, h3'⟩
      refine ⟨h1, ?_, ?_⟩
      · intro hy'
        rw [hmem] at hy' ⊢
        rw [hxy] at hy'
        have := h2 hy'
        rwa [← h3 σ] at this
      · intro hy'
        rw [hmem] at hy' ⊢
        rw [hxy] at hy'
        have := h3' hy'
        rwa [← h3i σ] at this
    · rintro ⟨h1, h2, h3'⟩
      refine ⟨h1, ?_, ?_⟩
      · intro hx'
        have hy' : y ∈ BSD_contractedPrimeM N 𝔓t := by
          rw [hmem, hxy]; exact hx'
        have := h2 hy'
        rw [hmem, h3 σ] at this
        exact this
      · intro hx'
        have hy' : y ∈ BSD_contractedPrimeM N 𝔓t := by
          rw [hmem, hxy]; exact hx'
        have := h3' hy'
        rw [hmem, h3i σ] at this
        exact this
  rw [hchar]
  exact IsClosed.inter
    (isClosed_singleton.preimage (InfiniteGalois.restrictNormalHom_continuous M))
    ((Set.toFinite _).isClosed.preimage
      (InfiniteGalois.restrictNormalHom_continuous N))

/-- §D.4, the lift. Every finite-level stabiliser element at `M`
lifts to a top-level element of the model's decomposition group:
the finite-step lifts are compatible over finite Galois levels,
and the Krull topology on `BSD_GK` is compact, so the closed
conditions of §D.3 have a common point. -/
theorem BSD_Cheb_exists_stabilizer_lift
    (M : IntermediateField BSD_K43 BSD_Kbar43)
    [FiniteDimensional BSD_K43 M] [IsGalois BSD_K43 M]
    (𝔓t : Ideal BSD_IntClosureK) [𝔓t.IsPrime] {τ : Gal(M/BSD_K43)}
    (hτ : τ ∈ MulAction.stabilizer Gal(M/BSD_K43)
      (BSD_contractedPrimeM M 𝔓t)) :
    ∃ σ : BSD_GK, BSD_restrictHom M σ = τ ∧ σ ∈ BSD_decompGroup 𝔓t := by
  classical
  obtain ⟨σ, hσ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun s : Finset BSD_IntClosureK => ⋂ x ∈ s,
      {σ : BSD_GK | BSD_restrictHom M σ = τ ∧
        (x ∈ 𝔓t → σ • x ∈ 𝔓t) ∧ (x ∈ 𝔓t → σ⁻¹ • x ∈ 𝔓t)})
    (by
      intro s₁ s₂
      exact ⟨s₁ ∪ s₂,
        fun σ hσ => Set.mem_iInter₂.mpr fun x hx =>
          Set.mem_iInter₂.mp hσ x (Finset.mem_union_left _ hx),
        fun σ hσ => Set.mem_iInter₂.mpr fun x hx =>
          Set.mem_iInter₂.mp hσ x (Finset.mem_union_right _ hx)⟩)
    (by
      intro s
      obtain ⟨N, hNfin, hNgal, hMN, hsN⟩ :
          ∃ N : IntermediateField BSD_K43 BSD_Kbar43,
          FiniteDimensional BSD_K43 N ∧ IsGalois BSD_K43 N ∧ M ≤ N ∧
          ∀ x ∈ s, (x : BSD_Kbar43) ∈ N :=
        ⟨IntermediateField.normalClosure BSD_K43
          ↥(M ⊔ IntermediateField.adjoin BSD_K43
            ((fun x : BSD_IntClosureK => (x : BSD_Kbar43)) '' ↑s))
          BSD_Kbar43,
        inferInstance, inferInstance,
        le_sup_left.trans (IntermediateField.le_normalClosure _),
        fun x hx => IntermediateField.le_normalClosure _
          ((SetLike.le_def.mp le_sup_right)
            (IntermediateField.subset_adjoin BSD_K43 _
              (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hx))))⟩
      haveI := hNfin; haveI := hNgal
      algebraize [(IntermediateField.inclusion hMN).toRingHom]
      have hcoeMN : ∀ w : ↥M, ((algebraMap ↥M ↥N w : ↥N) : BSD_Kbar43) =
          (w : BSD_Kbar43) :=
        fun w => rfl
      have hmapMN : ∀ w : ↥M, algebraMap ↥M ↥N w =
          IntermediateField.inclusion hMN w :=
        fun w => rfl
      have hτN : τ ∈ (MulAction.stabilizer Gal(↥N/BSD_K43)
          (BSD_contractedPrimeM N 𝔓t)).map
          (AlgEquiv.restrictNormalHom ↥M) := by
        rw [BSD_Cheb_stabilizer_map_finite M N hMN hcoeMN hmapMN 𝔓t]
        exact hτ
      obtain ⟨ρ, hρ, hρτ⟩ := hτN
      obtain ⟨σ, hσN⟩ := BSD_restrictHom_surjective N ρ
      refine ⟨σ, Set.mem_iInter₂.mpr fun x hx => ⟨?_, ?_, ?_⟩⟩
      · have hc := BSD_Cheb_restrictNormalHom_comp_restrictHom M N hMN
          hcoeMN σ
        rw [hσN, hρτ] at hc
        exact hc.symm
      · intro hx'
        set y : NumberField.RingOfIntegers ↥N :=
          ⟨⟨(x : BSD_Kbar43), hsN x hx⟩,
            (mem_integralClosure_iff ℤ _).mpr (isIntegral_algebraMap_iff.mp
              (by
                rw [IntermediateField.algebraMap_apply]
                exact (mem_integralClosure_iff ℤ _).mp x.2))⟩ with hy
        have hxy : BSD_intClosureEmbed N y = x := rfl
        have hy' : y ∈ BSD_contractedPrimeM N 𝔓t := by
          rw [BSD_contractedPrimeM, Ideal.mem_comap, hxy]
          exact hx'
        have hρy : ρ • y ∈ BSD_contractedPrimeM N 𝔓t := by
          have hstab : ρ • BSD_contractedPrimeM N 𝔓t =
              BSD_contractedPrimeM N 𝔓t :=
            MulAction.mem_stabilizer_iff.mp hρ
          have h2 : ρ • y ∈ ρ • BSD_contractedPrimeM N 𝔓t := by
            rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul]
            exact hy'
          rwa [hstab] at h2
        have h4 : σ • x = BSD_intClosureEmbed N (ρ • y) := by
          rw [← hxy, ← BSD_intClosureEmbed_smul, hσN]
        rw [h4]
        rw [BSD_contractedPrimeM, Ideal.mem_comap] at hρy
        exact hρy
      · intro hx'
        set y : NumberField.RingOfIntegers ↥N :=
          ⟨⟨(x : BSD_Kbar43), hsN x hx⟩,
            (mem_integralClosure_iff ℤ _).mpr (isIntegral_algebraMap_iff.mp
              (by
                rw [IntermediateField.algebraMap_apply]
                exact (mem_integralClosure_iff ℤ _).mp x.2))⟩ with hy
        have hxy : BSD_intClosureEmbed N y = x := rfl
        have hy' : y ∈ BSD_contractedPrimeM N 𝔓t := by
          rw [BSD_contractedPrimeM, Ideal.mem_comap, hxy]
          exact hx'
        have hρy : ρ⁻¹ • y ∈ BSD_contractedPrimeM N 𝔓t := by
          have hstab : ρ⁻¹ • BSD_contractedPrimeM N 𝔓t =
              BSD_contractedPrimeM N 𝔓t :=
            MulAction.mem_stabilizer_iff.mp (Subgroup.inv_mem _ hρ)
          have h2 : ρ⁻¹ • y ∈ ρ⁻¹ • BSD_contractedPrimeM N 𝔓t := by
            rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul]
            exact hy'
          rwa [hstab] at h2
        have h4 : σ⁻¹ • x = BSD_intClosureEmbed N (ρ⁻¹ • y) := by
          have hσN' : BSD_restrictHom N σ⁻¹ = ρ⁻¹ := by
            rw [map_inv, hσN]
          rw [← hxy, ← BSD_intClosureEmbed_smul, hσN']
        rw [h4]
        rw [BSD_contractedPrimeM, Ideal.mem_comap] at hρy
        exact hρy)
    (fun s => ((isClosed_biInter fun x _ =>
      BSD_Cheb_stabilizer_condition_closed M 𝔓t x τ)).isCompact)
    (fun s => isClosed_biInter fun x _ =>
      BSD_Cheb_stabilizer_condition_closed M 𝔓t x τ)
  refine ⟨σ, ?_, ?_⟩
  · exact (Set.mem_iInter₂.mp (Set.mem_iInter.mp hσ {0}) 0
      (Finset.mem_singleton_self 0)).1
  · rw [BSD_decompGroup_eq_stabilizer, MulAction.mem_stabilizer_iff]
    ext z
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    constructor
    · intro hz
      have hT := (Set.mem_iInter₂.mp (Set.mem_iInter.mp hσ {σ⁻¹ • z})
        (σ⁻¹ • z) (Finset.mem_singleton_self _)).2.1 hz
      rwa [smul_inv_smul] at hT
    · intro hz
      exact (Set.mem_iInter₂.mp (Set.mem_iInter.mp hσ {z}) z
        (Finset.mem_singleton_self _)).2.2 hz

/-- §D.5, the identification. The finite shadow of the model's
decomposition group at a finite Galois level `M` is the CHEB-0
decomposition group of the contracted prime: the image of
`BSD_decompGroup 𝔓t` under restriction to `M` is the stabiliser
of `BSD_contractedPrimeM M 𝔓t` in `Gal(M/BSD_K43)`. The `≤`
direction is B2's `BSD_map_decompGroup_le`; the `≥` direction is
the lift of §D.4. -/
theorem BSD_Cheb_decompGroup_map_restrictHom
    (M : IntermediateField BSD_K43 BSD_Kbar43)
    [FiniteDimensional BSD_K43 M] [IsGalois BSD_K43 M]
    (𝔓t : Ideal BSD_IntClosureK) [𝔓t.IsPrime] :
    (BSD_decompGroup 𝔓t).map (BSD_restrictHom M) =
      MulAction.stabilizer Gal(M/BSD_K43) (BSD_contractedPrimeM M 𝔓t) := by
  apply le_antisymm (BSD_map_decompGroup_le M 𝔓t)
  intro τ hτ
  obtain ⟨σ, hσM, hσD⟩ := BSD_Cheb_exists_stabilizer_lift M 𝔓t hτ
  exact Subgroup.mem_map.mpr ⟨σ, hσD, hσM⟩

end Towers.BSD
