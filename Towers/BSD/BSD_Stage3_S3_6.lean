/-
# Stage 3, part S3-6: Sha identification — the place-wise reconstruction (PIPE PART, scratch)

Scope: STUDY2-STAGE3-SELMER-GROUNDING-2026-12-05.md, step S3-6, taken
after S3-4 and S3-5. S3-4's Setting B is complete and degenerate: its
Selmer group quantifies over *all* fixing subgroups, the `M = ⊥`
condition is the global Kummer condition, so Setting-B Selmer collapses
to the Kummer image and its Sha-shaped quotient is `0`. The classical
content therefore lives in the *place-wise* theory, which this part
reconstructs at the level the pin + tree support:

* **§1. Decomposition data.** Places are primes `𝔭` of `↥AbarSub`, the
  ring of integers of `Kbar` (the integral closure of `𝓞 K43` in
  `Kbar`). The Galois action restricts to `↥AbarSub`
  (`galAbarEquiv`, via integrality transport along algebra
  equivalences), the **decomposition subgroup** `decompSubgroup 𝔭 ≤
  G_K` is the stabilizer of `𝔭`, and the **decomposition field**
  `decompField 𝔭` is its fixed field. Every prime of `𝓞 K43` has a
  prime of `↥AbarSub` above it (`exists_prime_above`, the pin's
  going-up theorem for integral extensions) — the place family is not
  vacuous at any prime. Quantifying over *all* `𝔭` is the
  conjugacy-invariant formulation: no prime above a place is chosen.

* **§2. The place-wise Selmer group.** `SelPlaces` is the subgroup of
  `H¹(G_K, E[3])` of classes whose restriction to every decomposition
  field's Galois group lies in S3-5's local condition `H1fSub`. It
  receives the Kummer image (`range_kummerDelta_le_SelPlaces`), it
  contains S3-4's collapsed Setting-B Selmer group
  (`SelmerSub_le_SelPlaces`), and the Selmer sequence
  `E(K)/3 ↪ SelPlaces → ShaPlaces` is exact
  (`selmer_places_exact`), where `ShaPlaces := SelPlaces ⧸ δ(E(K)/3)`
  is the place-wise Sha candidate.

* **§3. Sha identification — what is proved, what is walled.** In
  Setting B the locally trivial subgroup is *zero*
  (`LocallyTrivialSub_eq_bot`, from S3-4's injectivity of `resSub ⊥`):
  there is no Setting-B Sha beyond the collapse. Place-wise, the
  locally trivial classes `LocallyTrivialPlaces` map to `ShaPlaces`,
  and the kernel of that map is *exactly*
  `LocallyTrivialPlaces ∩ δ(E(K)/3E(K))`
  (`locTrivPlacesQuotientMap_eq_zero_iff`) — the classical
  `Ш[3] ≅ Sel ⧸ δ(E(K)/3)` shape, with the locally-trivial classes in
  place of `Ш[3]`. Setting A is present as `shaIntermediateFields`
  (the pin's `tateShafarevich` at the intermediate-field family) with
  its `resLoc` characterization; it is *not* identified with any
  Setting-B object (wall W-S3-6-2).

* **§4. The finiteness interface.** The **inertia subgroup**
  `inertiaSubgroupGen 𝔭 ≤ G_K` (elements acting trivially modulo `𝔭`),
  the unramified condition at `𝔭`, and the restricted-ramification
  group `H1Restricted S` (classes unramified at every `𝔭` above a
  prime outside the finite set `S`). The conditional transfer is
  proved: *if* `SelPlaces ≤ H1Restricted S` and `H1Restricted S` is
  finite, *then* `SelPlaces` — and hence `E(K)/3E(K)`, by the
  injectivity of `kummerDeltaSelPlaces` — is finite
  (`finite_SelPlaces_of`, `finite_EKmod3_of_finite_SelPlaces`). The two
  hypotheses are exactly the two walls W-S3-6-4 and W-S3-6-5.

* **Named walls (not socketed over, not re-scoped).**
  (W-S3-6-1) *`D_𝔭` vs its closure.* The local Kummer theory of §2
  runs at `galSubgroup (decompField 𝔭)`, the fixing subgroup of the
  fixed field of `D_𝔭`, which *contains* `D_𝔭`
  (`decompSubgroup_le_galSubgroup_decompField`, proved). Identifying
  the two needs `D_𝔭` closed in the Krull topology (the pin's
  `InfiniteGalois.fixingSubgroup_fixedField` then applies, in its
  bundled-`ClosedSubgroup` form) and invariance of continuous `H¹`
  under closure for discrete coefficients in the pin's cochain model
  — neither is available at the pin. The point group is unaffected:
  `E(decompField 𝔭)` is by definition the group of `D_𝔭`-fixed points
  of `E(Kbar)`.
  (W-S3-6-2) *Setting A vs Setting B* (S3-5's W1+W2, inherited). The
  pin's `absoluteGaloisGroup.map` is choice-based and has no
  fixed-point lemma for intermediate-field points, and `×3` is
  surjective only on `E(Kbar)`, not on `E(AlgebraicClosure ↥M)`; so
  `resLoc (L := ↥M)` is not identified with `resSub M`, no Setting-A
  local Kummer map exists, and `shaIntermediateFields` is not
  identified with `LocallyTrivialPlaces`, `LocallyTrivialSub`, or
  `ShaPlaces`. No inclusion either way is proved.
  (W-S3-6-3) *The kernel of `LocallyTrivialPlaces → ShaPlaces`.*
  By `locTrivPlacesQuotientMap_eq_zero_iff` the kernel is
  `LocallyTrivialPlaces ∩ δ(E(K)/3E(K))`; its vanishing — equivalently
  the injectivity of the map, equivalently "a point of `E(K)`
  divisible by `3` in every decomposition field is divisible by `3`
  in `E(K)`" — is a local–global divisibility statement whose standard
  proof is Chebotarev density in the division field
  `K43(E[3], 3⁻¹P)`. Chebotarev is S3-8's object and is absent at the
  pin, so the map is *not* claimed injective.
  (W-S3-6-4) *Good reduction: `H¹_f = H¹_unr` outside `S`.* The
  inclusion `SelPlaces ≤ H1Restricted S` (for `S` containing the
  primes above `3·11·13`, the bad primes of `143a1` over `K43`)
  needs: at `𝔭` above a good prime `v ∤ 3`, the Kummer image in
  `H¹(Gal(Kbar/decompField 𝔭), E[3])` is exactly the classes killed
  by inertia. This is the Néron-model / reduction-of-points
  computation; the tree carries `E` as a bare Weierstrass curve over
  each intermediate field and Mathlib has no Néron models, so the
  pointwise identity of local conditions is registered here as the
  exact missing lemma, unproved.
  (W-S3-6-5) *Restricted-ramification `H¹` finiteness.*
  `Finite ↥(H1Restricted S)` is the Hermite–Minkowski-flavored
  finiteness of `H¹` with bounded ramification for finite
  coefficients — absent at the pin (S3-4's route (i) register:
  Hermite–Minkowski is grep-absent; class-group finiteness and the
  unit theorem are present but unassembled into `H¹` finiteness; no
  inflation–restriction for `continuousCohomology` at the pin).
  (Torsion, the pin Sha file's TODO #2.) The statement
  `∀ c : ↥(continuousCohomology 1 E3TopRep), 3 • c = 0` is *not*
  proved: the pin's `ContinuousCohomology.map` carries no
  additivity/zero API in the representation argument of the needed
  form, and termwise `3`-torsion of the homogeneous cochain complex
  does not transport through homology with the functor API available
  at the pin. Registered, not claimed.

* **Archimedean place.** The family above is the nonzero primes of
  `↥AbarSub` (the finite places). `K43` has one complex place; its
  local condition at `3` is classically vacuous (the archimedean
  decomposition group has order `2`, prime to `3`), but the tree
  carries no archimedean decomposition data (no chosen embedding
  `Kbar → ℂ`), so it is outside the family — named here, not hidden.

No `axiom`, no `opaque`, no `sorry`. New file only; no tree file is
modified, so the K12 socket and the descent module are untouched.
-/

import Towers.BSD.BSD_Stage3_S3_4

open CategoryTheory Limits
open scoped Pointwise Topology

namespace Towers.BSD

noncomputable section

/-! ### §1. Decomposition data: primes of `↥AbarSub`, decomposition
subgroups and decomposition fields -/

/-- The ring of integers of `K43`. -/
abbrev OK43 : Type := NumberField.RingOfIntegers K43

/-- The ring of integers of `Kbar` over `K43`: the integral closure of
`𝓞 K43` in the algebraic closure, as a subalgebra. Its elements are
the primes' ambient ring for the place-wise theory. -/
abbrev AbarSub : Subalgebra (NumberField.RingOfIntegers K43) Kbar :=
  integralClosure _ _

theorem mem_AbarSub {x : Kbar} :
    x ∈ AbarSub ↔ IsIntegral (NumberField.RingOfIntegers K43) x :=
  mem_integralClosure_iff _ _

/-- An element of the absolute Galois group, coerced to the algebra
equivalence it is defined to be (the pin's `absoluteGaloisGroup` is a
plain definition, so its elements are not directly applicable). -/
noncomputable def galEquiv (σ : Field.absoluteGaloisGroup K43) :
    Kbar ≃ₐ[K43] Kbar :=
  σ

theorem galEquiv_one :
    galEquiv (1 : Field.absoluteGaloisGroup K43) = (1 : Kbar ≃ₐ[K43] Kbar) :=
  rfl

theorem galEquiv_mul (σ τ : Field.absoluteGaloisGroup K43) :
    galEquiv (σ * τ) = galEquiv σ * galEquiv τ :=
  rfl

theorem galEquiv_inv (σ : Field.absoluteGaloisGroup K43) :
    galEquiv σ⁻¹ = (galEquiv σ)⁻¹ :=
  rfl

theorem galEquiv_symm_apply (σ : Field.absoluteGaloisGroup K43) (x : Kbar) :
    galEquiv σ⁻¹ x = (galEquiv σ).symm x :=
  rfl

/-- A `K43`-algebra automorphism of `Kbar`, viewed as an
`𝓞 K43`-algebra automorphism (it fixes `K43` pointwise, hence the
image of `𝓞 K43`). -/
noncomputable def algEquivOK43 (σ : Field.absoluteGaloisGroup K43) :
    Kbar ≃ₐ[NumberField.RingOfIntegers K43] Kbar where
  toRingEquiv := (galEquiv σ).toRingEquiv
  commutes' := by
    intro x
    show (galEquiv σ) (algebraMap (NumberField.RingOfIntegers K43) Kbar x) = _
    rw [IsScalarTower.algebraMap_apply (NumberField.RingOfIntegers K43) K43 Kbar x,
      AlgEquiv.commutes]

theorem algEquivOK43_apply (σ : Field.absoluteGaloisGroup K43) (x : Kbar) :
    algEquivOK43 σ x = galEquiv σ x :=
  rfl

/-- Galois conjugation preserves integrality over `𝓞 K43`. -/
theorem isIntegral_gal_apply (σ : Field.absoluteGaloisGroup K43) {x : Kbar}
    (hx : IsIntegral (NumberField.RingOfIntegers K43) x) :
    IsIntegral (NumberField.RingOfIntegers K43) (galEquiv σ x) := by
  rw [← algEquivOK43_apply σ x]
  exact (isIntegral_algEquiv (algEquivOK43 σ)).mpr hx

/-- The Galois action restricted to the ring of integers of `Kbar`. -/
noncomputable def galAbarEquiv (σ : Field.absoluteGaloisGroup K43) :
    ↥AbarSub ≃+* ↥AbarSub where
  toFun x := ⟨galEquiv σ x.1,
    mem_AbarSub.mpr (isIntegral_gal_apply σ (mem_AbarSub.mp x.2))⟩
  invFun x := ⟨galEquiv σ⁻¹ x.1,
    mem_AbarSub.mpr (isIntegral_gal_apply σ⁻¹ (mem_AbarSub.mp x.2))⟩
  left_inv x := Subtype.ext (by
    show galEquiv σ⁻¹ (galEquiv σ x.1) = x.1
    rw [galEquiv_symm_apply, AlgEquiv.symm_apply_apply])
  right_inv x := Subtype.ext (by
    show galEquiv σ (galEquiv σ⁻¹ x.1) = x.1
    rw [galEquiv_symm_apply, AlgEquiv.apply_symm_apply])
  map_mul' x y := Subtype.ext (map_mul (galEquiv σ) x.1 y.1)
  map_add' x y := Subtype.ext (map_add (galEquiv σ) x.1 y.1)

theorem galAbarEquiv_apply (σ : Field.absoluteGaloisGroup K43) (x : ↥AbarSub) :
    ((galAbarEquiv σ x : ↥AbarSub) : Kbar) = galEquiv σ x.1 :=
  rfl

theorem galAbarEquiv_one_apply (x : ↥AbarSub) :
    galAbarEquiv (1 : Field.absoluteGaloisGroup K43) x = x :=
  Subtype.ext (by
    show galEquiv (1 : Field.absoluteGaloisGroup K43) x.1 = x.1
    rw [galEquiv_one, AlgEquiv.one_apply])

theorem galAbarEquiv_mul_apply (σ τ : Field.absoluteGaloisGroup K43)
    (x : ↥AbarSub) :
    galAbarEquiv (σ * τ) x = galAbarEquiv σ (galAbarEquiv τ x) :=
  Subtype.ext (by
    show galEquiv (σ * τ) x.1 = galEquiv σ (galEquiv τ x.1)
    rw [galEquiv_mul, AlgEquiv.mul_apply])

theorem galAbarEquiv_inv_apply (σ : Field.absoluteGaloisGroup K43)
    (x : ↥AbarSub) :
    galAbarEquiv σ⁻¹ x = (galAbarEquiv σ).symm x :=
  Subtype.ext (galEquiv_symm_apply σ x.1)

theorem galAbarEquiv_sub (σ : Field.absoluteGaloisGroup K43) (x y : ↥AbarSub) :
    galAbarEquiv σ (x - y) = galAbarEquiv σ x - galAbarEquiv σ y :=
  Subtype.ext (map_sub (galEquiv σ) x.1 y.1)

/-- The **decomposition subgroup** at a prime `𝔭` of the ring of
integers of `Kbar`: the stabilizer of `𝔭` under the Galois action.
This is the classical decomposition group of the place, in the
prime-of-the-integral-closure presentation. -/
def decompSubgroup (𝔭 : Ideal ↥AbarSub) :
    Subgroup (Field.absoluteGaloisGroup K43) where
  carrier := {σ | ∀ x : ↥AbarSub, galAbarEquiv σ x ∈ 𝔭 ↔ x ∈ 𝔭}
  one_mem' := by
    intro x
    rw [galAbarEquiv_one_apply]
  mul_mem' := by
    intro σ τ hσ hτ x
    rw [galAbarEquiv_mul_apply, hσ, hτ]
  inv_mem' := by
    intro σ hσ x
    rw [galAbarEquiv_inv_apply]
    have h := hσ ((galAbarEquiv σ).symm x)
    rw [RingEquiv.apply_symm_apply] at h
    exact h.symm

theorem mem_decompSubgroup {𝔭 : Ideal ↥AbarSub}
    {σ : Field.absoluteGaloisGroup K43} :
    σ ∈ decompSubgroup 𝔭 ↔ ∀ x : ↥AbarSub, galAbarEquiv σ x ∈ 𝔭 ↔ x ∈ 𝔭 :=
  Iff.rfl

/-- The **decomposition field** at `𝔭`: the fixed field of the
decomposition subgroup. Its points are exactly the `D_𝔭`-fixed points
of `E(Kbar)`, so S3-5's local Kummer theory at this field is the local
theory of the place (at the closure of `D_𝔭`; see wall W-S3-6-1 in
the header). -/
noncomputable def decompField (𝔭 : Ideal ↥AbarSub) : IntermediateField K43 Kbar :=
  IntermediateField.fixedField (decompSubgroup 𝔭)

theorem mem_decompField {𝔭 : Ideal ↥AbarSub} {x : Kbar} :
    x ∈ decompField 𝔭 ↔ ∀ σ ∈ decompSubgroup 𝔭, galEquiv σ x = x :=
  IntermediateField.mem_fixedField_iff (decompSubgroup 𝔭) x

/-- The decomposition subgroup is contained in the Galois group of
its decomposition field (the fixing subgroup of the fixed field —
classically the closure of `D_𝔭`; the equality is wall W-S3-6-1). -/
theorem decompSubgroup_le_galSubgroup_decompField (𝔭 : Ideal ↥AbarSub) :
    decompSubgroup 𝔭 ≤ galSubgroup (decompField 𝔭) := by
  intro σ hσ
  show galEquiv σ ∈ (decompField 𝔭).fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro z hz
  exact (mem_decompField.mp hz) σ hσ

/-- The algebra map `𝓞 K43 → ↥AbarSub` is injective (it is the
composite of the two field-side inclusions). -/
theorem algebraMap_AbarSub_injective :
    Function.Injective (algebraMap OK43 ↥AbarSub) := by
  have e1 : Function.Injective (algebraMap OK43 Kbar) := by
    rw [IsScalarTower.algebraMap_eq OK43 K43 Kbar]
    exact (FaithfulSMul.algebraMap_injective K43 Kbar).comp
      NumberField.RingOfIntegers.coe_injective
  intro a b hab
  apply e1
  have h2 := congrArg (fun x : ↥AbarSub => (x : Kbar)) hab
  exact h2

/-- **Lying over**: every prime of `𝓞 K43` is the contraction of a
prime of the ring of integers of `Kbar` (going-up for the integral
extension `𝓞 K43 → ↥AbarSub`, at the pin). The place family of §2 is
therefore nonempty over every prime. -/
theorem exists_prime_above (v : Ideal OK43) [v.IsPrime] :
    ∃ 𝔭 : Ideal ↥AbarSub, 𝔭.IsPrime ∧ 𝔭.under OK43 = v := by
  have hker : RingHom.ker (algebraMap OK43 ↥AbarSub) ≤ v := by
    intro x hx
    rw [RingHom.mem_ker] at hx
    have hx0 : x = 0 :=
      algebraMap_AbarSub_injective (hx.trans (map_zero _).symm)
    rw [hx0]
    exact zero_mem v
  obtain ⟨𝔭, h𝔭, hunder⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := ↥AbarSub) v hker
  exact ⟨𝔭, h𝔭, hunder⟩

/-- Every *nonzero* prime of `𝓞 K43` has a nonzero prime of
`↥AbarSub` above it. -/
theorem exists_nonzero_prime_above (v : Ideal OK43) [v.IsPrime] (hv : v ≠ ⊥) :
    ∃ 𝔭 : Ideal ↥AbarSub, 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ 𝔭.under OK43 = v := by
  obtain ⟨𝔭, h𝔭, hunder⟩ := exists_prime_above v
  have hbot : (⊥ : Ideal ↥AbarSub).under OK43 = ⊥ := by
    rw [Ideal.under_def, Ideal.comap_bot_of_injective _
      algebraMap_AbarSub_injective]
  refine ⟨𝔭, h𝔭, ?_, hunder⟩
  rintro rfl
  exact hv (hunder.symm.trans hbot)

/-! ### §2. The place-wise Selmer group and its exact sequence -/

/-- The **place-wise `3`-Selmer group** `Sel⁽³⁾_places(E/K43)`: the
subgroup of `H¹(G_K, E[3])` of classes whose restriction to every
decomposition field's Galois group satisfies S3-5's local condition.
Quantifying over all primes `𝔭` of `↥AbarSub` is the
conjugacy-invariant form of the classical place-wise condition: no
prime above any place is chosen. -/
def SelPlaces : AddSubgroup ↥(continuousCohomology 1 E3TopRep) where
  carrier := {c | ∀ 𝔭 : Ideal ↥AbarSub, 𝔭.IsPrime → 𝔭 ≠ ⊥ →
    resSub (decompField 𝔭) c ∈ H1fSub (decompField 𝔭)}
  zero_mem' := by
    intro 𝔭 _ _
    rw [map_zero]
    exact zero_mem _
  add_mem' := by
    intro a b ha hb 𝔭 h𝔭 hne
    rw [map_add]
    exact add_mem (ha 𝔭 h𝔭 hne) (hb 𝔭 h𝔭 hne)
  neg_mem' := by
    intro a ha 𝔭 h𝔭 hne
    rw [map_neg]
    exact neg_mem (ha 𝔭 h𝔭 hne)

theorem mem_SelPlaces {c : ↥(continuousCohomology 1 E3TopRep)} :
    c ∈ SelPlaces ↔
      ∀ 𝔭 : Ideal ↥AbarSub, 𝔭.IsPrime → 𝔭 ≠ ⊥ →
        resSub (decompField 𝔭) c ∈ H1fSub (decompField 𝔭) :=
  Iff.rfl

/-- The global Kummer image lies in the place-wise Selmer group:
S3-5's restriction-compatibility, one decomposition field at a
time. -/
theorem range_kummerDelta_le_SelPlaces :
    AddMonoidHom.range kummerDeltaQuotient ≤ SelPlaces := by
  rintro c ⟨q, rfl⟩
  obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [kummerDeltaQuotient_mk]
  exact fun 𝔭 _ _ => kummerDelta_resSub_mem_H1fSub (decompField 𝔭) P

/-- S3-4's Setting-B Selmer group is contained in the place-wise one:
it imposes the local condition at *every* intermediate field, the
decomposition fields among them. (By S3-4's collapse it equals the
Kummer image, so this also follows from
`range_kummerDelta_le_SelPlaces`; the direct inclusion is the
structural statement.) -/
theorem SelmerSub_le_SelPlaces : SelmerSub ≤ SelPlaces := by
  intro c hc
  rw [mem_SelPlaces]
  intro 𝔭 _ _
  exact (mem_SelmerSub.mp hc) (decompField 𝔭)

/-- The induced map `E(K)/3E(K) → Sel⁽³⁾_places`: S3-3's Kummer
quotient map, codomain-restricted along
`range_kummerDelta_le_SelPlaces`. -/
noncomputable def kummerDeltaSelPlaces : E143KPoints ⧸ D3 →+ ↥SelPlaces :=
  kummerDeltaQuotient.codRestrict SelPlaces (fun q => by
    obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [kummerDeltaQuotient_mk]
    exact range_kummerDelta_le_SelPlaces
      (AddMonoidHom.mem_range.mpr
        ⟨QuotientAddGroup.mk P, kummerDeltaQuotient_mk P⟩))

theorem kummerDeltaSelPlaces_mk (P : E143KPoints) :
    kummerDeltaSelPlaces (QuotientAddGroup.mk P) =
      ⟨kummerDelta P, range_kummerDelta_le_SelPlaces
        (AddMonoidHom.mem_range.mpr
          ⟨QuotientAddGroup.mk P, kummerDeltaQuotient_mk P⟩)⟩ :=
  Subtype.ext (kummerDeltaQuotient_mk P)

/-- The induced map `E(K)/3E(K) → Sel⁽³⁾_places` is injective: it is
the codomain restriction of S3-3's injective Kummer quotient map. -/
theorem kummerDeltaSelPlaces_injective :
    Function.Injective kummerDeltaSelPlaces := by
  intro x y h
  apply kummerDeltaQuotient_injective
  exact congrArg (fun z : ↥SelPlaces =>
    (z : ↥(continuousCohomology 1 E3TopRep))) h

/-- The Kummer image, viewed as a subgroup of the place-wise Selmer
group. -/
def rangeDeltaPlacesSub : AddSubgroup ↥SelPlaces :=
  (AddMonoidHom.range kummerDeltaQuotient).addSubgroupOf SelPlaces

theorem mem_rangeDeltaPlacesSub {c : ↥SelPlaces} :
    c ∈ rangeDeltaPlacesSub ↔
      (c : ↥(continuousCohomology 1 E3TopRep)) ∈
        AddMonoidHom.range kummerDeltaQuotient :=
  AddSubgroup.mem_addSubgroupOf

instance : rangeDeltaPlacesSub.Normal :=
  ⟨fun n hn g => by
    have e : g + n + -g = n := by abel
    rwa [e]⟩

/-- The **place-wise Sha candidate** `Ш⁽³⁾_places := Sel⁽³⁾_places ⧸
δ(E(K)/3E(K))`: the third term of the place-wise Selmer sequence.
Its identification with the `3`-torsion of the classical
Tate–Shafarevich group is the content of §3 — proved there in the
form the tree supports, with the remaining identifications walled
(W-S3-6-2, W-S3-6-3). -/
abbrev ShaPlaces : Type :=
  ↥SelPlaces ⧸ rangeDeltaPlacesSub

/-- The quotient map `Sel⁽³⁾_places → Ш⁽³⁾_places`. -/
def selPlacesQuotientMap : ↥SelPlaces →+ ShaPlaces :=
  QuotientAddGroup.mk' rangeDeltaPlacesSub

/-- The kernel of the quotient map is exactly the Kummer image. -/
theorem selPlacesQuotientMap_ker :
    AddMonoidHom.ker selPlacesQuotientMap = rangeDeltaPlacesSub :=
  QuotientAddGroup.ker_mk' _

/-- The place-wise Selmer sequence is exact at `Sel⁽³⁾_places`: the
composite `E(K)/3E(K) → Sel⁽³⁾_places → Ш⁽³⁾_places` is zero. -/
theorem selPlacesQuotientMap_comp_kummerDeltaSelPlaces :
    selPlacesQuotientMap.comp kummerDeltaSelPlaces = 0 := by
  apply AddMonoidHom.ext
  intro q
  obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply, kummerDeltaSelPlaces_mk]
  show selPlacesQuotientMap ⟨kummerDelta P, _⟩ = 0
  rw [show selPlacesQuotientMap ⟨kummerDelta P, _⟩ =
      QuotientAddGroup.mk' rangeDeltaPlacesSub ⟨kummerDelta P, _⟩ from rfl,
    QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact mem_rangeDeltaPlacesSub.mpr
    (AddMonoidHom.mem_range.mpr
      ⟨QuotientAddGroup.mk P, kummerDeltaQuotient_mk P⟩)

/-- **Place-wise Selmer exactness**, packaged: the sequence
`E(K)/3E(K) ↪ Sel⁽³⁾_places → Ш⁽³⁾_places` has injective first map,
kernel of the second map equal to the Kummer image, and surjective
second map — the place-wise form of `E(K)/3 ↪ Sel⁽³⁾ → Ш[3]`. -/
theorem selmer_places_exact :
    Function.Injective kummerDeltaSelPlaces ∧
      AddMonoidHom.ker selPlacesQuotientMap = rangeDeltaPlacesSub ∧
        Function.Surjective selPlacesQuotientMap := by
  refine ⟨kummerDeltaSelPlaces_injective, selPlacesQuotientMap_ker, ?_⟩
  intro q
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective q
  exact ⟨c, rfl⟩

/-! ### §3. Sha identification -/

/-- **Setting-B Sha vanishes**: the subgroup of classes trivial
under every fixing-subgroup restriction is zero — the `M = ⊥`
restriction is already injective (S3-4's `resSub_bot_injective`).
So in Setting B there is no Sha-shaped kernel beyond the Kummer
collapse; the classical Sha content is place-wise
(`LocallyTrivialPlaces`, `ShaPlaces`) and Setting-A
(`shaIntermediateFields`). -/
theorem LocallyTrivialSub_eq_bot : LocallyTrivialSub = ⊥ := by
  apply le_antisymm _ (bot_le)
  intro c hc
  rw [AddSubgroup.mem_bot]
  apply resSub_bot_injective
  rw [(mem_LocallyTrivialSub.mp hc) ⊥, map_zero]

/-- The **place-wise locally trivial subgroup**: classes of
`H¹(G_K, E[3])` whose restriction to every decomposition field's
Galois group vanishes. This is the Setting-B form of the kernel the
pin's `tateShafarevich` cuts out in Setting A. -/
def LocallyTrivialPlaces : AddSubgroup ↥(continuousCohomology 1 E3TopRep) where
  carrier := {c | ∀ 𝔭 : Ideal ↥AbarSub, 𝔭.IsPrime → 𝔭 ≠ ⊥ →
    resSub (decompField 𝔭) c = 0}
  zero_mem' := by
    intro 𝔭 _ _
    exact map_zero _
  add_mem' := by
    intro a b ha hb 𝔭 h𝔭 hne
    rw [map_add, ha 𝔭 h𝔭 hne, hb 𝔭 h𝔭 hne, add_zero]
  neg_mem' := by
    intro a ha 𝔭 h𝔭 hne
    rw [map_neg, ha 𝔭 h𝔭 hne, neg_zero]

theorem mem_LocallyTrivialPlaces {c : ↥(continuousCohomology 1 E3TopRep)} :
    c ∈ LocallyTrivialPlaces ↔
      ∀ 𝔭 : Ideal ↥AbarSub, 𝔭.IsPrime → 𝔭 ≠ ⊥ →
        resSub (decompField 𝔭) c = 0 :=
  Iff.rfl

/-- Place-wise locally trivial classes satisfy every place-wise
local condition. -/
theorem LocallyTrivialPlaces_le_SelPlaces :
    LocallyTrivialPlaces ≤ SelPlaces := by
  intro c hc
  rw [mem_SelPlaces]
  intro 𝔭 h𝔭 hne
  rw [(mem_LocallyTrivialPlaces.mp hc) 𝔭 h𝔭 hne]
  exact zero_mem _

/-- The all-fields locally trivial subgroup is contained in the
place-wise one (it imposes vanishing at every intermediate field,
the decomposition fields among them) — consistent with
`LocallyTrivialSub_eq_bot`, and the structural reason the place-wise
notion is the weaker, classical one. -/
theorem LocallyTrivialSub_le_LocallyTrivialPlaces :
    LocallyTrivialSub ≤ LocallyTrivialPlaces := by
  intro c hc
  rw [mem_LocallyTrivialPlaces]
  intro 𝔭 _ _
  exact (mem_LocallyTrivialSub.mp hc) (decompField 𝔭)

/-- The map from place-wise locally trivial classes to the
place-wise Sha candidate, induced by the Selmer quotient map. -/
noncomputable def locTrivPlacesQuotientMap :
    ↥LocallyTrivialPlaces →+ ShaPlaces :=
  selPlacesQuotientMap.comp
    (AddSubgroup.inclusion LocallyTrivialPlaces_le_SelPlaces)

theorem locTrivPlacesQuotientMap_apply (c : ↥LocallyTrivialPlaces) :
    locTrivPlacesQuotientMap c =
      selPlacesQuotientMap
        ⟨c.1, LocallyTrivialPlaces_le_SelPlaces c.2⟩ :=
  rfl

/-- **The kernel of `LocallyTrivialPlaces → Ш⁽³⁾_places`, exactly**:
a place-wise locally trivial class maps to zero in `Ш⁽³⁾_places` if
and only if it is a Kummer class. So the kernel is
`LocallyTrivialPlaces ∩ δ(E(K)/3E(K))` — the classical identification
`Ш[3] ≅ Sel ⧸ δ(E(K)/3)` holds in this tree exactly up to this
kernel, whose vanishing is wall W-S3-6-3 (a Chebotarev-flavored
local–global divisibility statement, S3-8's territory). The map is
*not* claimed injective. -/
theorem locTrivPlacesQuotientMap_eq_zero_iff
    {c : ↥LocallyTrivialPlaces} :
    locTrivPlacesQuotientMap c = 0 ↔
      (c : ↥(continuousCohomology 1 E3TopRep)) ∈
        AddMonoidHom.range kummerDeltaQuotient := by
  rw [locTrivPlacesQuotientMap_apply]
  show selPlacesQuotientMap ⟨c.1, LocallyTrivialPlaces_le_SelPlaces c.2⟩ = 0 ↔ _
  rw [show selPlacesQuotientMap ⟨c.1, LocallyTrivialPlaces_le_SelPlaces c.2⟩ =
      QuotientAddGroup.mk' rangeDeltaPlacesSub
        ⟨c.1, LocallyTrivialPlaces_le_SelPlaces c.2⟩ from rfl,
    QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact mem_rangeDeltaPlacesSub

/-- **Setting-A Sha at the intermediate-field family**: the pin's
`tateShafarevich` for the family of all intermediate fields of
`Kbar/K43` — the only place-family the tree carries in Setting A's
form. It is *not* identified with any Setting-B object in this part:
the identification is wall W-S3-6-2 (S3-5's W1+W2). -/
noncomputable def shaIntermediateFields :
    AddSubgroup ↥(continuousCohomology 1 E3TopRep) :=
  ContinuousCohomology.tateShafarevich
    (fun M : IntermediateField K43 Kbar => ↥M) E3TopRep 1

theorem mem_shaIntermediateFields {c : ↥(continuousCohomology 1 E3TopRep)} :
    c ∈ shaIntermediateFields ↔
      ∀ M : IntermediateField K43 Kbar, resLoc (L := ↥M) c = 0 :=
  mem_tateShafarevich_iff_resLoc _ c

/-! ### §4. Inertia, restricted ramification, and the finiteness
interface -/

/-- The inclusion of an arbitrary subgroup of `G_K`, as a continuous
monoid homomorphism (the subspace topology). This is S3-5's
`subIncl` with the fixing subgroup replaced by a general subgroup. -/
noncomputable def inclGen (H : Subgroup (Field.absoluteGaloisGroup K43)) :
    ↥H →ₜ* Field.absoluteGaloisGroup K43 where
  toFun σ := σ.1
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_subtype_val

/-- The coefficient module `E[3]` restricted along a general
subgroup inclusion. -/
noncomputable def E3TopRepSubGen (H : Subgroup (Field.absoluteGaloisGroup K43)) :
    TopRep ℤ ↥H :=
  TopRep.res (inclGen H) E3TopRep

/-- The restriction map `H¹(G_K, E[3]) → H¹(H, E[3])` for a general
subgroup `H ≤ G_K`, by the pin's continuous-cohomology
functoriality. -/
noncomputable def resSubGen (H : Subgroup (Field.absoluteGaloisGroup K43)) :
    ↥(continuousCohomology 1 E3TopRep) →+
      ↥(continuousCohomology 1 (E3TopRepSubGen H)) :=
  (ContinuousCohomology.map (inclGen H) (𝟙 _) 1).hom.toAddMonoidHom

/-- At a fixing subgroup, the general restriction is S3-5's `resSub`
(definitional at the pin). -/
theorem resSubGen_galSubgroup (M : IntermediateField K43 Kbar) :
    resSubGen (galSubgroup M) = resSub M :=
  rfl

/-- An element acting trivially modulo `𝔭` on every integral point
stabilizes `𝔭` (it lies in the decomposition subgroup). -/
theorem galAbarEquiv_mem_decomp_of_forall_sub_mem {𝔭 : Ideal ↥AbarSub}
    {σ : Field.absoluteGaloisGroup K43}
    (h : ∀ x : ↥AbarSub, galAbarEquiv σ x - x ∈ 𝔭) :
    σ ∈ decompSubgroup 𝔭 := by
  rw [mem_decompSubgroup]
  intro x
  constructor
  · intro hx
    have e : x = galAbarEquiv σ x - (galAbarEquiv σ x - x) :=
      (sub_sub_self _ _).symm
    rw [e]
    exact sub_mem hx (h x)
  · intro hx
    have e : galAbarEquiv σ x = (galAbarEquiv σ x - x) + x :=
      (sub_add_cancel _ _).symm
    rw [e]
    exact add_mem (h x) hx

/-- The **inertia subgroup** at `𝔭`: the elements of `G_K` acting
trivially on the residue ring `↥AbarSub ⧸ 𝔭` (i.e.
`σ x - x ∈ 𝔭` for every integral `x`). This is the classical inertia
group of the place, in the prime-of-the-integral-closure
presentation; it is contained in the decomposition subgroup
(`inertiaSubgroupGen_le_decompSubgroup`). -/
def inertiaSubgroupGen (𝔭 : Ideal ↥AbarSub) :
    Subgroup (Field.absoluteGaloisGroup K43) where
  carrier := {σ | ∀ x : ↥AbarSub, galAbarEquiv σ x - x ∈ 𝔭}
  one_mem' := by
    intro x
    rw [galAbarEquiv_one_apply, sub_self]
    exact zero_mem 𝔭
  mul_mem' := by
    intro σ τ hσ hτ x
    have hσD : σ ∈ decompSubgroup 𝔭 :=
      galAbarEquiv_mem_decomp_of_forall_sub_mem hσ
    have e : galAbarEquiv (σ * τ) x - x
        = galAbarEquiv σ (galAbarEquiv τ x - x) + (galAbarEquiv σ x - x) := by
      rw [galAbarEquiv_mul_apply, galAbarEquiv_sub]
      abel
    rw [e]
    apply add_mem _ (hσ x)
    exact (mem_decompSubgroup.mp hσD (galAbarEquiv τ x - x)).mpr (hτ x)
  inv_mem' := by
    intro σ hσ x
    have hσD : σ ∈ decompSubgroup 𝔭 :=
      galAbarEquiv_mem_decomp_of_forall_sub_mem hσ
    have hσiD : σ⁻¹ ∈ decompSubgroup 𝔭 := inv_mem hσD
    have hcomp : galAbarEquiv σ⁻¹ (galAbarEquiv σ x) = x := by
      rw [← galAbarEquiv_mul_apply, inv_mul_cancel, galAbarEquiv_one_apply]
    have e : galAbarEquiv σ⁻¹ x - x
        = - galAbarEquiv σ⁻¹ (galAbarEquiv σ x - x) := by
      rw [galAbarEquiv_sub, hcomp]
      abel
    rw [e]
    apply neg_mem
    exact (mem_decompSubgroup.mp hσiD (galAbarEquiv σ x - x)).mpr (hσ x)

theorem mem_inertiaSubgroupGen {𝔭 : Ideal ↥AbarSub}
    {σ : Field.absoluteGaloisGroup K43} :
    σ ∈ inertiaSubgroupGen 𝔭 ↔
      ∀ x : ↥AbarSub, galAbarEquiv σ x - x ∈ 𝔭 :=
  Iff.rfl

theorem inertiaSubgroupGen_le_decompSubgroup (𝔭 : Ideal ↥AbarSub) :
    inertiaSubgroupGen 𝔭 ≤ decompSubgroup 𝔭 :=
  fun σ hσ => galAbarEquiv_mem_decomp_of_forall_sub_mem (σ := σ) hσ

/-- The **unramified condition at `𝔭`**: classes of `H¹(G_K, E[3])`
whose restriction to the inertia subgroup at `𝔭` vanishes. -/
def H1UnramifiedAt (𝔭 : Ideal ↥AbarSub) :
    AddSubgroup ↥(continuousCohomology 1 E3TopRep) :=
  AddMonoidHom.ker (resSubGen (inertiaSubgroupGen 𝔭))

theorem mem_H1UnramifiedAt {𝔭 : Ideal ↥AbarSub}
    {c : ↥(continuousCohomology 1 E3TopRep)} :
    c ∈ H1UnramifiedAt 𝔭 ↔ resSubGen (inertiaSubgroupGen 𝔭) c = 0 :=
  AddMonoidHom.mem_ker

/-- The **restricted-ramification group** `H¹(G_K, E[3]; S)`: classes
unramified at every prime `𝔭` of `↥AbarSub` lying above a prime of
`𝓞 K43` outside the finite set `S`. Classically `S` is the set of
primes above `3·11·13` (and the archimedean place, outside this
tree's family; see the header). Finiteness of this group is wall
W-S3-6-5; the inclusion of the Selmer group in it (for the classical
`S`) is wall W-S3-6-4. -/
def H1Restricted (S : Finset (Ideal OK43)) :
    AddSubgroup ↥(continuousCohomology 1 E3TopRep) where
  carrier := {c | ∀ 𝔭 : Ideal ↥AbarSub, 𝔭.IsPrime → 𝔭 ≠ ⊥ →
    𝔭.under OK43 ∉ S → resSubGen (inertiaSubgroupGen 𝔭) c = 0}
  zero_mem' := by
    intro 𝔭 _ _ _
    exact map_zero _
  add_mem' := by
    intro a b ha hb 𝔭 h𝔭 hne hS
    rw [map_add, ha 𝔭 h𝔭 hne hS, hb 𝔭 h𝔭 hne hS, add_zero]
  neg_mem' := by
    intro a ha 𝔭 h𝔭 hne hS
    rw [map_neg, ha 𝔭 h𝔭 hne hS, neg_zero]

theorem mem_H1Restricted {S : Finset (Ideal OK43)}
    {c : ↥(continuousCohomology 1 E3TopRep)} :
    c ∈ H1Restricted S ↔
      ∀ 𝔭 : Ideal ↥AbarSub, 𝔭.IsPrime → 𝔭 ≠ ⊥ → 𝔭.under OK43 ∉ S →
        resSubGen (inertiaSubgroupGen 𝔭) c = 0 :=
  Iff.rfl

/-- Finiteness transfers down an inclusion of subgroups. -/
theorem finite_of_le_addSubgroup {G : Type*} [AddCommGroup G]
    {H K : AddSubgroup G} (h : H ≤ K) [Finite ↥K] : Finite ↥H :=
  Finite.of_injective (fun x : ↥H => (⟨x.1, h x.2⟩ : ↥K))
    (fun a b hab => by
      have hval : (a : G) = (b : G) :=
        congrArg (fun x : ↥K => (x : G)) hab
      exact Subtype.ext hval)

/-- **The finiteness interface, conditional form**: the two walled
inputs — the good-reduction inclusion `SelPlaces ≤ H1Restricted S`
(W-S3-6-4) and restricted-ramification finiteness
`Finite ↥(H1Restricted S)` (W-S3-6-5) — are *exactly* what the
finiteness of the place-wise Selmer group needs; given both, it
follows. -/
theorem finite_SelPlaces_of (S : Finset (Ideal OK43))
    (hle : SelPlaces ≤ H1Restricted S) [Finite ↥(H1Restricted S)] :
    Finite ↥SelPlaces :=
  finite_of_le_addSubgroup hle

/-- The weak-MW payoff of the interface: finiteness of the
place-wise Selmer group implies finiteness of `E(K)/3E(K)`, via the
injectivity of `kummerDeltaSelPlaces`. This is the statement the
weak-MW part's descent assemblies (`fg_of_weakMW3`) consume. -/
theorem finite_EKmod3_of_finite_SelPlaces [Finite ↥SelPlaces] :
    Finite (E143KPoints ⧸ D3) :=
  Finite.of_injective kummerDeltaSelPlaces kummerDeltaSelPlaces_injective

end

end Towers.BSD
