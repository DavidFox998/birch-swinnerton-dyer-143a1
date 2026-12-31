import Towers.BSD.BSD_ChebModelIdent

/-!
# BSD_VAN_FiberTrans — VAN-sockets programme, Lane B, brick B-2

Piece: (κ-PLACE), Route A, brick B-2 (VAN-PROGRAMME-RECORD-
2026-12-31 §B.3): fiber transitivity of
`ker (BSD_restrictHom N₀)` on the closure primes above a
fixed `BSD_contractedPrimeM N₀` contraction. This file
carries the transport lemmas the compactness proof rests
on:

* **B-2a** — contraction is equivariant:
  `BSD_contractedPrimeM M (d • 𝔓t) =
  (BSD_restrictHom M d) • BSD_contractedPrimeM M 𝔓t`.
* **B-2u** — contraction commutes with `under`: the
  `𝓞 BSD_K43`-contraction of a contracted prime is the
  contraction of the closure prime itself. This is what
  puts two contracted primes over one base prime for
  Mathlib's finite-level transitivity
  (`Ideal.exists_smul_eq_of_isGaloisGroup`).
-/

open scoped Pointwise

namespace Towers.BSD

/-- **B-2a.** Contraction along `BSD_intClosureEmbed M`
    intertwines the top-level action on `BSD_IntClosureK`
    with the restricted action on `𝓞 M`. -/
theorem BSD_contractedPrimeM_smul
    (M : IntermediateField BSD_K43 BSD_Kbar43)
    [FiniteDimensional BSD_K43 M] [IsGalois BSD_K43 M]
    (d : BSD_GK) (𝔓t : Ideal BSD_IntClosureK) :
    BSD_contractedPrimeM M (d • 𝔓t) =
      (BSD_restrictHom M d) • BSD_contractedPrimeM M 𝔓t := by
  ext y
  have e1 : BSD_intClosureEmbed M ((BSD_restrictHom M d)⁻¹ • y) =
      d⁻¹ • BSD_intClosureEmbed M y := by
    rw [← map_inv, BSD_intClosureEmbed_smul]
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  simp only [BSD_contractedPrimeM, Ideal.mem_comap]
  rw [e1, Ideal.mem_pointwise_smul_iff_inv_smul_mem]

/-- **B-2u.** Two closure primes with the same
    `BSD_contractedPrimeM N₀` contraction have their
    `L`-contractions lying over the same prime of
    `𝓞 BSD_K43`: contraction to the base factors through
    any intermediate contraction. -/
theorem BSD_contractedPrimeM_under_eq
    (N₀ L : IntermediateField BSD_K43 BSD_Kbar43)
    [FiniteDimensional BSD_K43 N₀] [IsGalois BSD_K43 N₀]
    [FiniteDimensional BSD_K43 L] [IsGalois BSD_K43 L]
    (𝔓t 𝔓t' : Ideal BSD_IntClosureK)
    (h : BSD_contractedPrimeM N₀ 𝔓t = BSD_contractedPrimeM N₀ 𝔓t') :
    (BSD_contractedPrimeM L 𝔓t).under
        (NumberField.RingOfIntegers BSD_K43) =
      (BSD_contractedPrimeM L 𝔓t').under
        (NumberField.RingOfIntegers BSD_K43) := by
  have hval : ∀ (M : IntermediateField BSD_K43 BSD_Kbar43)
      [FiniteDimensional BSD_K43 M] [IsGalois BSD_K43 M]
      (z : NumberField.RingOfIntegers BSD_K43),
      BSD_intClosureEmbed M
          (algebraMap _ (NumberField.RingOfIntegers M) z) =
        BSD_intClosureEmbed N₀
          (algebraMap _ (NumberField.RingOfIntegers N₀) z) := by
    intro M _ _ z
    apply Subtype.ext
    rw [BSD_intClosureEmbed_coe, BSD_intClosureEmbed_coe]
    have e1 : ((algebraMap (NumberField.RingOfIntegers BSD_K43)
        (NumberField.RingOfIntegers M) z :
        NumberField.RingOfIntegers M) : M) =
        algebraMap BSD_K43 M (z : BSD_K43) := rfl
    have e2 : ((algebraMap (NumberField.RingOfIntegers BSD_K43)
        (NumberField.RingOfIntegers N₀) z :
        NumberField.RingOfIntegers N₀) : N₀) =
        algebraMap BSD_K43 N₀ (z : BSD_K43) := rfl
    rw [e1, e2, ← IsScalarTower.algebraMap_apply BSD_K43 M BSD_Kbar43,
      ← IsScalarTower.algebraMap_apply BSD_K43 N₀ BSD_Kbar43]
  have key : ∀ 𝔓 : Ideal BSD_IntClosureK,
      (BSD_contractedPrimeM L 𝔓).under
          (NumberField.RingOfIntegers BSD_K43) =
        (BSD_contractedPrimeM N₀ 𝔓).comap
          (algebraMap (NumberField.RingOfIntegers BSD_K43)
            (NumberField.RingOfIntegers N₀)) := by
    intro 𝔓
    ext z
    simp only [Ideal.under, BSD_contractedPrimeM, Ideal.mem_comap]
    rw [hval L z]
  rw [key 𝔓t, key 𝔓t', h]

/-- **B-2b.** The two-prime analogue of §D.3: the condition
    `BSD_restrictHom N₀ d = 1` together with the two
    one-element transfer conditions at `x` between `𝔓t`
    and `𝔓t'` cuts out a closed subset of `BSD_GK`. -/
theorem BSD_smul_prime_condition_closed
    (N₀ : IntermediateField BSD_K43 BSD_Kbar43)
    [FiniteDimensional BSD_K43 N₀] [IsGalois BSD_K43 N₀]
    (𝔓t 𝔓t' : Ideal BSD_IntClosureK) (x : BSD_IntClosureK) :
    IsClosed {d : BSD_GK | BSD_restrictHom N₀ d = 1 ∧
      (x ∈ 𝔓t → d • x ∈ 𝔓t') ∧ (x ∈ 𝔓t' → d⁻¹ • x ∈ 𝔓t)} := by
  classical
  obtain ⟨N, hNfin, hNgal, hxN⟩ :
      ∃ N : IntermediateField BSD_K43 BSD_Kbar43,
        FiniteDimensional BSD_K43 N ∧ IsGalois BSD_K43 N ∧
        (x : BSD_Kbar43) ∈ N :=
    ⟨IntermediateField.normalClosure BSD_K43
      ↥(IntermediateField.adjoin BSD_K43 {(x : BSD_Kbar43)})
      BSD_Kbar43,
    inferInstance, inferInstance,
    IntermediateField.le_normalClosure _
      (IntermediateField.subset_adjoin BSD_K43 _
        (Set.mem_singleton _))⟩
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
      BSD_intClosureEmbed N ((BSD_restrictHom N σ)⁻¹ • y) =
        σ⁻¹ • x := by
    intro σ
    rw [← map_inv (BSD_restrictHom N) σ]
    exact h3 σ⁻¹
  have hmem : ∀ (𝔓 : Ideal BSD_IntClosureK)
      (z : NumberField.RingOfIntegers ↥N),
      z ∈ BSD_contractedPrimeM N 𝔓 ↔ BSD_intClosureEmbed N z ∈ 𝔓 := by
    intro 𝔓 z
    rw [BSD_contractedPrimeM, Ideal.mem_comap]
  have hchar : {d : BSD_GK | BSD_restrictHom N₀ d = 1 ∧
      (x ∈ 𝔓t → d • x ∈ 𝔓t') ∧ (x ∈ 𝔓t' → d⁻¹ • x ∈ 𝔓t)} =
      (BSD_restrictHom N₀) ⁻¹' {1} ∩ (BSD_restrictHom N) ⁻¹'
        {ρ : Gal(↥N/BSD_K43) |
          (y ∈ BSD_contractedPrimeM N 𝔓t →
            ρ • y ∈ BSD_contractedPrimeM N 𝔓t') ∧
          (y ∈ BSD_contractedPrimeM N 𝔓t' →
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
        have hy' : y ∈ BSD_contractedPrimeM N 𝔓t' := by
          rw [hmem, hxy]; exact hx'
        have := h3' hy'
        rw [hmem, h3i σ] at this
        exact this
  rw [hchar]
  exact IsClosed.inter
    (isClosed_singleton.preimage
      (InfiniteGalois.restrictNormalHom_continuous N₀))
    ((Set.toFinite _).isClosed.preimage
      (InfiniteGalois.restrictNormalHom_continuous N))

/-- The element of `𝓞 L` below `x : BSD_IntClosureK` when
    `(x : BSD_Kbar43) ∈ L`: the integrality transport used
    in §D.3/§D.4, hoisted so the big compactness lemmas do
    not pay its elaboration twice. -/
theorem BSD_intClosureElem
    (L : IntermediateField BSD_K43 BSD_Kbar43)
    [FiniteDimensional BSD_K43 L] [IsGalois BSD_K43 L]
    (x : BSD_IntClosureK) (hx : (x : BSD_Kbar43) ∈ L) :
    ∃ y : NumberField.RingOfIntegers ↥L,
      BSD_intClosureEmbed L y = x :=
  ⟨⟨⟨(x : BSD_Kbar43), hx⟩,
    (mem_integralClosure_iff ℤ _).mpr (isIntegral_algebraMap_iff.mp (by
      rw [IntermediateField.algebraMap_apply]
      exact (mem_integralClosure_iff ℤ _).mp x.2))⟩, rfl⟩

/-- **B-2c, finite-level correction.** At a finite Galois
    level `L ⊇ N₀`, some `g ∈ Gal(L/BSD_K43)` moves the
    contracted prime `BSD_contractedPrimeM L 𝔓t` to
    `BSD_contractedPrimeM L 𝔓t'` and restricts to `1` at
    `N₀`: Mathlib transitivity (B-2u puts both contractions
    over one base prime), B-2a transports the motion to
    `N₀`, §D.2 corrects the restriction. -/
theorem BSD_exists_gal_smul_eq_restrict_eq_one
    (N₀ : IntermediateField BSD_K43 BSD_Kbar43)
    [FiniteDimensional BSD_K43 N₀] [IsGalois BSD_K43 N₀]
    (𝔓t 𝔓t' : Ideal BSD_IntClosureK) [𝔓t.IsPrime] [𝔓t'.IsPrime]
    (h : BSD_contractedPrimeM N₀ 𝔓t = BSD_contractedPrimeM N₀ 𝔓t')
    (L : IntermediateField BSD_K43 BSD_Kbar43)
    [FiniteDimensional BSD_K43 L] [IsGalois BSD_K43 L]
    [Algebra ↥N₀ ↥L] [IsScalarTower BSD_K43 ↥N₀ ↥L]
    (hN₀L : N₀ ≤ L)
    (hcoe : ∀ w : ↥N₀, ((algebraMap ↥N₀ ↥L w : ↥L) :
      BSD_Kbar43) = (w : BSD_Kbar43))
    (hmap : ∀ w : ↥N₀, algebraMap ↥N₀ ↥L w =
      IntermediateField.inclusion hN₀L w) :
    ∃ g : Gal(↥L/BSD_K43),
      AlgEquiv.restrictNormalHom ↥N₀ g = 1 ∧
      g • BSD_contractedPrimeM L 𝔓t =
        BSD_contractedPrimeM L 𝔓t' := by
    letI : Algebra (NumberField.RingOfIntegers ↥N₀)
        (NumberField.RingOfIntegers ↥L) :=
      (BSD_intClosureEmbedOfLe hN₀L).toAlgebra
    have key : ∀ 𝔓 : Ideal BSD_IntClosureK,
        BSD_contractedPrimeM N₀ 𝔓 = (BSD_contractedPrimeM L 𝔓).comap
          (algebraMap (NumberField.RingOfIntegers ↥N₀)
            (NumberField.RingOfIntegers ↥L)) := by
      intro 𝔓
      ext z
      simp only [BSD_contractedPrimeM, Ideal.mem_comap,
        RingHom.algebraMap_toAlgebra, BSD_intClosureEmbed_comp]
    haveI : (BSD_contractedPrimeM L 𝔓t').LiesOver
        ((BSD_contractedPrimeM L 𝔓t).under
          (NumberField.RingOfIntegers BSD_K43)) :=
      ⟨BSD_contractedPrimeM_under_eq N₀ L 𝔓t 𝔓t' h⟩
    haveI := BSD_isGaloisGroup_integers L
    obtain ⟨gL, hgL⟩ := Ideal.exists_smul_eq_of_isGaloisGroup
      ((BSD_contractedPrimeM L 𝔓t).under
        (NumberField.RingOfIntegers BSD_K43))
      (BSD_contractedPrimeM L 𝔓t) (BSD_contractedPrimeM L 𝔓t')
      Gal(↥L/BSD_K43)
    set τ0 : Gal(↥N₀/BSD_K43) := AlgEquiv.restrictNormalHom ↥N₀ gL
      with hτ0def
    obtain ⟨d₀, hd₀⟩ := BSD_restrictHom_surjective L gL
    have hd₀N₀ : BSD_restrictHom N₀ d₀ = τ0 := by
      have hc := BSD_Cheb_restrictNormalHom_comp_restrictHom
        N₀ L hN₀L hcoe d₀
      rw [hd₀] at hc
      exact hc.symm
    have hτ0P : τ0 • BSD_contractedPrimeM N₀ 𝔓t =
        BSD_contractedPrimeM N₀ 𝔓t := by
      have e1 : BSD_contractedPrimeM N₀ (d₀ • 𝔓t) =
          BSD_contractedPrimeM N₀ 𝔓t' := by
        rw [key, key, BSD_contractedPrimeM_smul, hd₀, hgL]
      have e2 := BSD_contractedPrimeM_smul N₀ d₀ 𝔓t
      rw [hd₀N₀] at e2
      rw [← e2, e1, h]
    have hτ0map : τ0⁻¹ ∈ (MulAction.stabilizer Gal(↥L/BSD_K43)
        (BSD_contractedPrimeM L 𝔓t)).map
        (AlgEquiv.restrictNormalHom ↥N₀) := by
      rw [BSD_Cheb_stabilizer_map_finite N₀ L hN₀L hcoe hmap 𝔓t]
      exact Subgroup.inv_mem _
        (MulAction.mem_stabilizer_iff.mpr hτ0P)
    obtain ⟨g', hg'stab, hg'τ⟩ := hτ0map
    have hhL1 : AlgEquiv.restrictNormalHom ↥N₀ (gL * g') = 1 := by
      rw [map_mul, hg'τ, ← hτ0def, mul_inv_cancel]
    have hhLP : (gL * g') • BSD_contractedPrimeM L 𝔓t =
        BSD_contractedPrimeM L 𝔓t' := by
      rw [mul_smul, MulAction.mem_stabilizer_iff.mp hg'stab, hgL]
    exact ⟨gL * g', hhL1, hhLP⟩


/-- **B-2c, finite step.** At any finite stage `s`, the
    two-prime transfer conditions are satisfiable by an
    element of `ker (BSD_restrictHom N₀)`: at a finite
    Galois level `L ⊇ N₀` containing the stage, Mathlib's
    transitivity moves the contracted prime (B-2u puts
    both contractions over one base prime), B-2a
    transports the motion to `N₀`, and §D.2 corrects the
    restriction to `1`. -/
theorem BSD_ker_smul_conditions_finset
    (N₀ : IntermediateField BSD_K43 BSD_Kbar43)
    [FiniteDimensional BSD_K43 N₀] [IsGalois BSD_K43 N₀]
    (𝔓t 𝔓t' : Ideal BSD_IntClosureK) [𝔓t.IsPrime] [𝔓t'.IsPrime]
    (h : BSD_contractedPrimeM N₀ 𝔓t = BSD_contractedPrimeM N₀ 𝔓t')
    (s : Finset BSD_IntClosureK) :
    ∃ d : BSD_GK, BSD_restrictHom N₀ d = 1 ∧
      ∀ x ∈ s, (x ∈ 𝔓t → d • x ∈ 𝔓t') ∧
        (x ∈ 𝔓t' → d⁻¹ • x ∈ 𝔓t) := by
    obtain ⟨L, hLfin, hLgal, hN₀L, hsL⟩ :
        ∃ L : IntermediateField BSD_K43 BSD_Kbar43,
        FiniteDimensional BSD_K43 L ∧ IsGalois BSD_K43 L ∧
        N₀ ≤ L ∧ ∀ x ∈ s, (x : BSD_Kbar43) ∈ L :=
      ⟨IntermediateField.normalClosure BSD_K43
        ↥(N₀ ⊔ IntermediateField.adjoin BSD_K43
          ((fun x : BSD_IntClosureK => (x : BSD_Kbar43)) '' ↑s))
        BSD_Kbar43,
      inferInstance, inferInstance,
      le_sup_left.trans (IntermediateField.le_normalClosure _),
      fun x hx => IntermediateField.le_normalClosure _
        ((SetLike.le_def.mp le_sup_right)
          (IntermediateField.subset_adjoin BSD_K43 _
            (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hx))))⟩
    algebraize [(IntermediateField.inclusion hN₀L).toRingHom]
    have hcoe : ∀ w : ↥N₀, ((algebraMap ↥N₀ ↥L w : ↥L) :
        BSD_Kbar43) = (w : BSD_Kbar43) :=
      fun w => rfl
    have hmap : ∀ w : ↥N₀, algebraMap ↥N₀ ↥L w =
        IntermediateField.inclusion hN₀L w :=
      fun w => rfl
    obtain ⟨g, hg1, hgP⟩ :=
      BSD_exists_gal_smul_eq_restrict_eq_one N₀ 𝔓t 𝔓t' h L
        hN₀L hcoe hmap
    obtain ⟨d, hdL⟩ := BSD_restrictHom_surjective L g
    have hd1 : BSD_restrictHom N₀ d = 1 := by
      have hc := BSD_Cheb_restrictNormalHom_comp_restrictHom
        N₀ L hN₀L hcoe d
      rw [hdL, hg1] at hc
      exact hc.symm
    refine ⟨d, hd1, fun x hx => ⟨?_, ?_⟩⟩
    · intro hx'
      obtain ⟨y, hxy⟩ := BSD_intClosureElem L x (hsL x hx)
      have hy' : y ∈ BSD_contractedPrimeM L 𝔓t := by
        rw [BSD_contractedPrimeM, Ideal.mem_comap, hxy]
        exact hx'
      have hhy : g • y ∈ BSD_contractedPrimeM L 𝔓t' := by
        have h2 : g • y ∈
            g • BSD_contractedPrimeM L 𝔓t := by
          rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem,
            inv_smul_smul]
          exact hy'
        rwa [hgP] at h2
      have h4 : d • x = BSD_intClosureEmbed L (g • y) := by
        rw [← hxy, ← BSD_intClosureEmbed_smul, hdL]
      rw [h4]
      rw [BSD_contractedPrimeM, Ideal.mem_comap] at hhy
      exact hhy
    · intro hx'
      obtain ⟨y, hxy⟩ := BSD_intClosureElem L x (hsL x hx)
      have hy' : y ∈ BSD_contractedPrimeM L 𝔓t' := by
        rw [BSD_contractedPrimeM, Ideal.mem_comap, hxy]
        exact hx'
      have hhy : g⁻¹ • y ∈ BSD_contractedPrimeM L 𝔓t := by
        have hP : g⁻¹ • BSD_contractedPrimeM L 𝔓t' =
            BSD_contractedPrimeM L 𝔓t := by
          rw [← hgP, inv_smul_smul]
        have h2 : g⁻¹ • y ∈
            g⁻¹ • BSD_contractedPrimeM L 𝔓t' := by
          rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv,
            smul_inv_smul]
          exact hy'
        rwa [hP] at h2
      have h4 : d⁻¹ • x =
          BSD_intClosureEmbed L (g⁻¹ • y) := by
        have hdL' : BSD_restrictHom L d⁻¹ = g⁻¹ := by
          rw [map_inv, hdL]
        rw [← hxy, ← BSD_intClosureEmbed_smul, hdL']
      rw [h4]
      rw [BSD_contractedPrimeM, Ideal.mem_comap] at hhy
      exact hhy

/-- **B-2c (Brick B-2).** Fiber transitivity of the kernel:
    two closure primes with the same
    `BSD_contractedPrimeM N₀` contraction are related by an
    element of `ker (BSD_restrictHom N₀)`. Proved by the
    §D.4 compactness pattern: the two-prime conditions of
    B-2b are closed (B-2b) and finitely satisfiable — at a
    finite Galois level `L ⊇ N₀`, Mathlib's transitivity
    moves the contracted prime, B-2u puts both contractions
    over one base prime, B-2a transports the motion to
    `N₀`, and §D.2 corrects the restriction to `1`. -/
theorem BSD_exists_ker_smul_eq_of_contractedPrimeM_eq
    (N₀ : IntermediateField BSD_K43 BSD_Kbar43)
    [FiniteDimensional BSD_K43 N₀] [IsGalois BSD_K43 N₀]
    (𝔓t 𝔓t' : Ideal BSD_IntClosureK) [𝔓t.IsPrime] [𝔓t'.IsPrime]
    (h : BSD_contractedPrimeM N₀ 𝔓t = BSD_contractedPrimeM N₀ 𝔓t') :
    ∃ d : BSD_GK, BSD_restrictHom N₀ d = 1 ∧ d • 𝔓t = 𝔓t' := by
  classical
  obtain ⟨d, hd⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun s : Finset BSD_IntClosureK => ⋂ x ∈ s,
      {d : BSD_GK | BSD_restrictHom N₀ d = 1 ∧
        (x ∈ 𝔓t → d • x ∈ 𝔓t') ∧ (x ∈ 𝔓t' → d⁻¹ • x ∈ 𝔓t)})
    (by
      intro s₁ s₂
      exact ⟨s₁ ∪ s₂,
        fun σ hσ => Set.mem_iInter₂.mpr fun x hx =>
          Set.mem_iInter₂.mp hσ x (Finset.mem_union_left _ hx),
        fun σ hσ => Set.mem_iInter₂.mpr fun x hx =>
          Set.mem_iInter₂.mp hσ x (Finset.mem_union_right _ hx)⟩)
    (by
      intro s
      obtain ⟨d, hd1, hdcond⟩ :=
        BSD_ker_smul_conditions_finset N₀ 𝔓t 𝔓t' h s
      exact ⟨d, Set.mem_iInter₂.mpr fun x hx =>
        ⟨hd1, (hdcond x hx).1, (hdcond x hx).2⟩⟩)
    (fun s => ((isClosed_biInter fun x _ =>
      BSD_smul_prime_condition_closed N₀ 𝔓t 𝔓t' x)).isCompact)
    (fun s => isClosed_biInter fun x _ =>
      BSD_smul_prime_condition_closed N₀ 𝔓t 𝔓t' x)
  refine ⟨d, ?_, ?_⟩
  · exact (Set.mem_iInter₂.mp (Set.mem_iInter.mp hd {0}) 0
      (Finset.mem_singleton_self 0)).1
  · ext z
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    constructor
    · intro hz
      have hT := (Set.mem_iInter₂.mp (Set.mem_iInter.mp hd {d⁻¹ • z})
        (d⁻¹ • z) (Finset.mem_singleton_self _)).2.1 hz
      rwa [smul_inv_smul] at hT
    · intro hz
      exact (Set.mem_iInter₂.mp (Set.mem_iInter.mp hd {z}) z
        (Finset.mem_singleton_self _)).2.2 hz

end Towers.BSD
