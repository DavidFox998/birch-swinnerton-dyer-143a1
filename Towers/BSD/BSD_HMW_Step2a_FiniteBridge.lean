import Towers.BSD.BSD_HMW_Step2a_Inertia
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Invariant.Galois

/-!
# BSD_HMW_Step2a_FiniteBridge — Phase B brick B2: the finite-level bridge

Piece L4-B2 (David's fire 2026-12-30 08:01 PST; inventory
`INVENTORY-4B.md` §(c) brick B2). B1 banked the top-level inertia
subgroup `BSD_inertiaGroup 𝔓t ≤ BSD_decompGroup 𝔓t` of
`G_K = Gal(BSD_Kbar43/BSD_K43)` acting on `BSD_IntClosureK`.
This brick bridges it to the finite level consumed by the
Hermite form (`BSD_G1Brick1.BSD_H3_hermite_galois_form`): for a
finite Galois intermediate field `M` of `BSD_Kbar43` over
`BSD_K43`,

* `BSD_restrictHom M : G_K →* Gal(M/BSD_K43)`, restriction of
  automorphisms of the algebraic closure, surjective
  (`BSD_restrictHom_surjective`);
* the action of `Gal(M/BSD_K43)` on `𝓞 M` is Mathlib's
  `galRestrict` action at the integral closure
  (`BSD_galRestrictIntegers`, `BSD_galActionIntegers`);
* the contraction `BSD_contractedPrimeM M 𝔓t` of a prime of
  `BSD_IntClosureK` along `BSD_intClosureEmbed M : 𝓞 M →+*
  BSD_IntClosureK`, with the decomposition group mapping into
  the finite stabilizer and the top inertia mapping into the
  finite inertia (`BSD_map_decompGroup_le`,
  `BSD_map_inertia_le`, `BSD_map_inertiaGroup_le`);
* the transport in the exact Hermite clause form:
  `BSD_ramificationIdx_eq_one_of_inertia_trivial` — inertia at
  `𝔓` trivial implies `Ideal.ramificationIdx 𝔓 (𝓞 BSD_K43) = 1`,
  via `Ideal.card_inertia_eq_ramificationIdxIn`.
-/

namespace Towers.BSD

open scoped Pointwise

noncomputable section

variable (M : IntermediateField BSD_K43 BSD_Kbar43)
  [FiniteDimensional BSD_K43 M] [IsGalois BSD_K43 M]

/-- The Hermite consumption form carries a `NumberField`
    instance on every finite intermediate field (cf.
    `BSD_G1Brick1`, where it is built from
    `FiniteDimensional.trans ℚ BSD_K43 L`); the same instance
    for a finite Galois intermediate field. -/
noncomputable instance BSD_intermediateNumberField : NumberField M :=
  @NumberField.mk _ _ inferInstance (FiniteDimensional.trans ℚ BSD_K43 M)

-- ============================================================
-- §1. Restriction of G_K-automorphisms to M
-- ============================================================

/-- **Brick B2, part 1 — restriction.** The restriction of
    automorphisms of the algebraic closure `BSD_Kbar43` to the
    finite Galois intermediate field `M`: Mathlib's
    `AlgEquiv.restrictNormalHom` (M is normal over `BSD_K43`
    since it is Galois). -/
noncomputable def BSD_restrictHom : BSD_GK →* Gal(M/BSD_K43) :=
  AlgEquiv.restrictNormalHom M

/-- Restriction is surjective onto `Gal(M/BSD_K43)`: every
    automorphism of `M` extends to the algebraic closure
    (`AlgEquiv.restrictNormalHom_surjective` at the pin). -/
theorem BSD_restrictHom_surjective : Function.Surjective (BSD_restrictHom M) :=
  AlgEquiv.restrictNormalHom_surjective BSD_Kbar43

/-- The kernel of restriction is the fixing subgroup of `M`. -/
theorem BSD_restrictHom_ker : (BSD_restrictHom M).ker = M.fixingSubgroup :=
  IntermediateField.restrictNormalHom_ker M

/-- A restricted automorphism applies as the original
    automorphism on elements of `M`, viewed in `BSD_Kbar43`. -/
theorem BSD_restrictHom_apply_coe (σ : BSD_GK) (x : M) :
    ((BSD_restrictHom M σ x : M) : BSD_Kbar43) = σ (x : BSD_Kbar43) := by
  have h := AlgEquiv.restrictNormal_commutes σ M x
  rwa [IntermediateField.algebraMap_apply, IntermediateField.algebraMap_apply] at h

-- ============================================================
-- §2. The Galois action on 𝓞 M via galRestrict
-- ============================================================

/-- **Brick B2, part 1 (integral form) — `galRestrict`.**
    The restriction of `Gal(M/BSD_K43)` to the ring of
    integers, as a multiplicative equivalence onto
    `𝓞 M ≃ₐ[𝓞 BSD_K43] 𝓞 M`: Mathlib's `galRestrict` at the
    integral closure `𝓞 M` of `𝓞 BSD_K43` in `M`
    (`IsIntegralClosure (𝓞 M) (𝓞 BSD_K43) M` is a Mathlib
    instance for rings of integers). -/
noncomputable def BSD_galRestrictIntegers :
    Gal(M/BSD_K43) ≃* (NumberField.RingOfIntegers M ≃ₐ[NumberField.RingOfIntegers BSD_K43]
      NumberField.RingOfIntegers M) :=
  galRestrict (NumberField.RingOfIntegers BSD_K43) BSD_K43 M (NumberField.RingOfIntegers M)

/-- The bundled `MulSemiringAction` of `Gal(M/BSD_K43)` on
    `𝓞 M` attached to `galRestrict` — Mathlib's
    `IsIntegralClosure.MulSemiringAction`. This is the action
    in which the finite-level `Ideal.inertia` below is taken. -/
noncomputable instance BSD_galActionIntegers :
    MulSemiringAction Gal(M/BSD_K43) (NumberField.RingOfIntegers M) :=
  IsIntegralClosure.MulSemiringAction (NumberField.RingOfIntegers BSD_K43) BSD_K43 M
    (NumberField.RingOfIntegers M)

/-- The action on `𝓞 M` applies as the automorphism itself on
    the underlying element of `M`. -/
theorem BSD_gal_smul_coe (τ : Gal(M/BSD_K43)) (y : NumberField.RingOfIntegers M) :
    ((τ • y : NumberField.RingOfIntegers M) : M) = τ (y : M) := by
  have h := algebraMap_galRestrict_apply (NumberField.RingOfIntegers BSD_K43) τ y
  exact h

-- ============================================================
-- §3. The embedding 𝓞 M → BSD_IntClosureK and contraction
-- ============================================================

/-- The inclusion of the ring of integers of `M` into the
    top-level integral closure: an element of `𝓞 M`, viewed in
    `BSD_Kbar43` along `M ⊆ BSD_Kbar43`, is integral over `ℤ`. -/
noncomputable def BSD_intClosureEmbed :
    NumberField.RingOfIntegers M →+* BSD_IntClosureK where
  toFun y := ⟨algebraMap M BSD_Kbar43 (y : M), by
    have hy : IsIntegral ℤ (y : M) := (mem_integralClosure_iff ℤ M).mp y.2
    have h := IsIntegral.map (IsScalarTower.toAlgHom BSD_K43 M BSD_Kbar43) hy
    rwa [IsScalarTower.toAlgHom_apply] at h⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

/-- `BSD_intClosureEmbed M` as the algebra map of the
    `𝓞 M`-algebra structure on `BSD_IntClosureK`. -/
noncomputable instance BSD_intClosureAlgebra :
    Algebra (NumberField.RingOfIntegers M) BSD_IntClosureK :=
  (BSD_intClosureEmbed M).toAlgebra

theorem BSD_algebraMap_intClosureEmbed :
    algebraMap (NumberField.RingOfIntegers M) BSD_IntClosureK = BSD_intClosureEmbed M :=
  rfl

/-- The embedding applies as `algebraMap M BSD_Kbar43` on
    underlying elements. -/
theorem BSD_intClosureEmbed_coe (y : NumberField.RingOfIntegers M) :
    ((BSD_intClosureEmbed M y : BSD_IntClosureK) : BSD_Kbar43) =
      algebraMap M BSD_Kbar43 (y : M) :=
  rfl

/-- **The contracted prime.** The prime of `𝓞 M` below a prime
    `𝔓t` of `BSD_IntClosureK`: contraction along
    `BSD_intClosureEmbed M`. -/
noncomputable def BSD_contractedPrimeM (𝔓t : Ideal BSD_IntClosureK) :
    Ideal (NumberField.RingOfIntegers M) :=
  𝔓t.comap (BSD_intClosureEmbed M)

instance BSD_contractedPrimeM_isPrime (𝔓t : Ideal BSD_IntClosureK) [𝔓t.IsPrime] :
    (BSD_contractedPrimeM M 𝔓t).IsPrime :=
  Ideal.comap_isPrime _ _

instance BSD_contractedPrimeM_liesOver (𝔓t : Ideal BSD_IntClosureK) :
    (BSD_contractedPrimeM M 𝔓t).LiesOver
      ((BSD_contractedPrimeM M 𝔓t).under (NumberField.RingOfIntegers BSD_K43)) :=
  ⟨rfl⟩

/-- The key commutation: the embedding intertwines the
    top-level action of `σ ∈ G_K` on `BSD_IntClosureK` with
    the `galRestrict` action of its restriction to `M` on
    `𝓞 M`. -/
theorem BSD_intClosureEmbed_smul (σ : BSD_GK) (y : NumberField.RingOfIntegers M) :
    BSD_intClosureEmbed M (BSD_restrictHom M σ • y) = σ • BSD_intClosureEmbed M y := by
  apply Subtype.ext
  change algebraMap M BSD_Kbar43 ((BSD_restrictHom M σ • y : NumberField.RingOfIntegers M) : M) =
    σ (algebraMap M BSD_Kbar43 (y : M))
  rw [BSD_gal_smul_coe]
  exact BSD_restrictHom_apply_coe M σ (y : M)

-- ============================================================
-- §4. Decomposition and inertia map to the finite level
-- ============================================================

/-- **Brick B2, part 2a — decomposition maps to the finite
    stabilizer.** The image of `BSD_decompGroup 𝔓t` under
    restriction lies in the stabilizer of the contracted
    prime `BSD_contractedPrimeM M 𝔓t` in `Gal(M/BSD_K43)`:
    if `σ • 𝔓t = 𝔓t` then the restriction of `σ` fixes
    `𝔓_M = 𝔓t.comap (BSD_intClosureEmbed M)`, by the
    intertwining of §3. -/
theorem BSD_map_decompGroup_le (𝔓t : Ideal BSD_IntClosureK) :
    (BSD_decompGroup 𝔓t).map (BSD_restrictHom M) ≤
      MulAction.stabilizer Gal(M/BSD_K43) (BSD_contractedPrimeM M 𝔓t) := by
  rintro τ ⟨σ, hσ, rfl⟩
  have hσ : σ • 𝔓t = 𝔓t := by
    have hmem : σ ∈ MulAction.stabilizer BSD_GK 𝔓t := by
      rw [← BSD_decompGroup_eq_stabilizer]; exact hσ
    exact MulAction.mem_stabilizer_iff.mp hmem
  rw [MulAction.mem_stabilizer_iff]
  ext y
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv (BSD_restrictHom M) σ]
  simp only [BSD_contractedPrimeM, Ideal.mem_comap]
  rw [BSD_intClosureEmbed_smul, ← Ideal.mem_pointwise_smul_iff_inv_smul_mem, hσ]

/-- **Brick B2, part 2b — inertia maps into the finite
    inertia.** The image of the top-level inertia subgroup
    `𝔓t.inertia G_K` under restriction lies in the finite
    inertia subgroup of the contracted prime: if
    `σ • x - x ∈ 𝔓t` for all `x` in `BSD_IntClosureK`, then
    in particular for `x` in the image of `𝓞 M`, and the
    intertwining of §3 transports this to
    `BSD_restrictHom M σ • y - y ∈ 𝔓_M` for all `y : 𝓞 M`. -/
theorem BSD_map_inertia_le (𝔓t : Ideal BSD_IntClosureK) :
    (𝔓t.inertia BSD_GK).map (BSD_restrictHom M) ≤
      Ideal.inertia Gal(M/BSD_K43) (BSD_contractedPrimeM M 𝔓t) := by
  rintro τ ⟨σ, hσ, rfl⟩
  refine Ideal.mem_inertia.mpr fun y => ?_
  have h := Ideal.mem_inertia.mp hσ (BSD_intClosureEmbed M y)
  rw [← BSD_intClosureEmbed_smul, ← map_sub] at h
  exact h

/-- **Brick B2, part 2c — the B1 inertia group maps into the
    finite inertia.** The form B6 consumes: B1's
    `BSD_inertiaGroup 𝔓t`, a subgroup of the decomposition
    group, maps under restriction (through the decomposition
    group's inclusion in `G_K`) into
    `Ideal.inertia Gal(M/BSD_K43) (BSD_contractedPrimeM M 𝔓t)`. -/
theorem BSD_map_inertiaGroup_le (𝔓t : Ideal BSD_IntClosureK) :
    (BSD_inertiaGroup 𝔓t).map
        ((BSD_restrictHom M).comp (Subgroup.subtype (BSD_decompGroup 𝔓t))) ≤
      Ideal.inertia Gal(M/BSD_K43) (BSD_contractedPrimeM M 𝔓t) := by
  intro τ hτ
  obtain ⟨⟨σ, hσD⟩, hσI, rfl⟩ := hτ
  apply BSD_map_inertia_le M 𝔓t
  refine Subgroup.mem_map.mpr ⟨σ, ?_, rfl⟩
  have hσI' : (⟨σ, hσD⟩ : BSD_decompGroup 𝔓t) ∈ BSD_inertiaGroup 𝔓t := hσI
  rwa [BSD_inertiaGroup, Subgroup.mem_subgroupOf] at hσI'

-- ============================================================
-- §5. The transport: trivial inertia ⇒ ramification index 1
-- ============================================================

/-- The finite-level Galois group of `M/BSD_K43` is a Galois
    group of the ring extension `𝓞 M / 𝓞 BSD_K43`, in the
    form `Ideal.card_inertia_eq_ramificationIdxIn` consumes
    (Mathlib's `IsGaloisGroup.of_isFractionRing`). -/
theorem BSD_isGaloisGroup_integers :
    IsGaloisGroup Gal(M/BSD_K43) (NumberField.RingOfIntegers BSD_K43)
      (NumberField.RingOfIntegers M) :=
  IsGaloisGroup.of_isFractionRing Gal(M/BSD_K43)
    (NumberField.RingOfIntegers BSD_K43) (NumberField.RingOfIntegers M) BSD_K43 M

/-- **Brick B2, part 3 — the transport, in the exact Hermite
    clause form.** Let `𝔭` be a prime of `𝓞 BSD_K43` and `𝔓`
    a prime of `𝓞 M` above it (`𝔓.under (𝓞 BSD_K43) = 𝔭`,
    as in `BSD_H3_hermite_galois_form`). If the inertia
    subgroup of `Gal(M/BSD_K43)` at `𝔓` is trivial, then
    `Ideal.ramificationIdx 𝔓 (𝓞 BSD_K43) = 1`: by
    `Ideal.card_inertia_eq_ramificationIdxIn` the cardinality
    of the inertia group is the ramification index
    (`Ideal.ramificationIdxIn_eq_ramificationIdx` identifies
    the two forms of the index in the Galois case). This is
    the theorem B6 cites. -/
theorem BSD_ramificationIdx_eq_one_of_inertia_trivial
    (𝔭 : Ideal (NumberField.RingOfIntegers BSD_K43)) [𝔭.IsPrime] (𝔭_ne : 𝔭 ≠ ⊥)
    (𝔓 : Ideal (NumberField.RingOfIntegers M)) [𝔓.IsPrime] (𝔓_ne : 𝔓 ≠ ⊥)
    (h𝔓 : 𝔓.under (NumberField.RingOfIntegers BSD_K43) = 𝔭)
    (hI : Ideal.inertia Gal(M/BSD_K43) 𝔓 = ⊥) :
    Ideal.ramificationIdx 𝔓 (NumberField.RingOfIntegers BSD_K43) = 1 := by
  haveI : 𝔓.LiesOver 𝔭 := ⟨h𝔓.symm⟩
  haveI := BSD_isGaloisGroup_integers M
  have hcard := Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(M/BSD_K43)) 𝔭 𝔓
  rw [hI] at hcard
  simp only [Subgroup.card_bot] at hcard
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx 𝔭 𝔓 Gal(M/BSD_K43)] at hcard
  exact hcard.symm

end

end Towers.BSD
