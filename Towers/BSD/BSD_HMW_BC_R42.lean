import Mathlib
import Towers.BSD.BSD_HMW_BC_C3
import Towers.BSD.BSD_HMW_BC_TAIL4
import Towers.BSD.BSD_HMW_BC_R41

/-!
# BSD_HMW_BC_R42 — R4-2: the sub-pair numerics (Route 4's crux)

Brick R4-2 of 5 of the Route 4 repair of TAIL-5
(TAIL5-REPAIR-SCOPING-2026-12-16.md §5, decomposition;
RULING-ROUTE4-2026-12-16.md). Route 4 replaces the scoped
`(K, ↥F)` induction step by the inertia chain

`K ⊆ L^{G₀} ⊆ L^{G₁} ⊆ ↥F ⊆ L`,   `F := fixedField ⟨σ⟩`, `σ ∈ Z(G₁)`,

and this brick proves the chain's ramification numerics, in
the forms the TAIL-5 re-fire's telescope consumes:

* the `i = 0` sub-pair filtration identification
  `G₀(↥F_H, L) = H ∩ G₀` (transported along
  `fixingSubgroupEquiv`), for any `H ≤ Gal(L/K)` — the
  mechanism: (L7) at the Galois sub-pairs plus this
  identification plus tower multiplicativity of
  `ramificationIdx`;
* `e(L^{G₀}/K) = 1` at `𝔓₀` (the bottom leg is unramified);
* `e(L/L^{G₀}) = |G₀|` and `e(L/L^{G₁}) = |G₁|`
  ((L7) at the sub-pairs, via the identification);
* `e(L^{G₁}/L^{G₀}) = |G₀|/|G₁|` with `p ∤` it, `p` the
  residue characteristic — via (L8)'s landed injection
  `G₀ ⧸ G₁ ↪ (𝓞 L ⧸ 𝔓)ˣ`;
* `e(↥F/L^{G₁}) = |G₁|/p` for a central `σ` of order `p`
  (consuming TAIL-3's landed `e(L/↥F) = p`).

`e(L/↥F) = p` itself is landed (TAIL-3 (3b),
`BSD_TAIL3_ramificationIdx_fixedField_eq`) and is consumed,
not re-proved. `BSD_TAIL_bound` / `BSD_TAIL_inequality` do
NOT land here; they land verbatim at the TAIL-5 re-fire
(R4-5). R4-1 landed the chain's Galois pairs
(`BSD_R41_isGalois_inertia_pair`, `BSD_R41_isGalois_wild_pair`);
producing the central `σ` is R4-3's content — here centrality
is a hypothesis, in R4-1's form.

PIN: build-head tree, Lean / Mathlib **v4.12.0**.

## Caveats carried forward (printed, not absorbed)

* The instance-binder caveat from L1/T4/B4 stands: L3
  still owes the A3-basis localised algebra package.
  Nothing here consumes it. The sub-pair packages are
  supplied in the landed patterns: the `NumberField ↥F`
  instances are carried as binders (TAIL-3 §3 / TAIL-4
  pattern), the `IsGalois ↥F_H L` instances are installed
  in proofs from `IsGalois.of_fixed_field`, and the
  `(↥E, ↥F)` ring-of-integers map is the explicit
  `BSD_R42_ringOfIntegersMap` (the pin has no
  `Algebra ↥E ↥F` instance for `E ≤ F` — R4-1's finding;
  its `ramificationIdx` is the pin's, which is the
  factorisation of the extended prime).
* Budget `set_option` pairs (synthInstance.maxHeartbeats
  400000 / maxHeartbeats 1600000, T2 precedent) stand at
  lines 260–261, 277–278, 311–312, 452–453, 500–501,
  602–603, 651–652, 732–733; they raise only elaboration
  budgets, no statement is altered. The local instance
  `Ideal.Quotient.field` is disclosed at its site (§4).

No (TAIL)-level or (c)-level claim is made: this is
brick R4-2 of 5 of the Route 4 repair. R4-3 waits for
David's separate word.
PORT NOTE (Route 1 S13, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim
except the pin's renamed-definition name forms in (1)–(2)
(same content, TAIL4/C2d precedent). Repairs: (1)
`Ideal.ramificationIdx (algebraMap R S) p P` ->
`Ideal.ramificationIdx' p P` (16 sites, statements included);
(2) sub-pair sites `Ideal.ramificationIdx
(BSD_R42_ringOfIntegersMap h) p P` -> `@Ideal.ramificationIdx'
_ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _
(BSD_R41_algebra h)) p P` (7 sites, statements included) —
the pin's `ramificationIdx'` under the ring-of-integers
algebra of R4-1's inclusion algebra, whose algebra map is
the sub-pair map (§4's `hmap`); (3) one `Fintype.card_units`
proof step -> `Nat.card_units _` (the pin's `Nat.card` form);
(4) `Nat.dvd_sub'` -> `Nat.dvd_sub` (TAIL3/C2Gen precedent).
Original header above carried verbatim.
-/

open scoped NumberField nonZeroDivisors Pointwise Classical

namespace Towers.BSD

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L] [IsGalois K L]
variable {𝔭 : Ideal (𝓞 K)} [𝔭.IsMaximal] {𝔓 : Ideal (𝓞 L)} [𝔓.IsPrime]

/-! ### §0. The ring-of-integers map of a sub-pair -/

/-- **R4-2 §0 — the ring-of-integers map of a sub-pair:**
for `E ≤ F` intermediate fields of `L/K`, the map
`𝓞 ↥E →+* 𝓞 ↥F` restricting the field inclusion. A
definition, not an `algebraMap`: at this pin no
`Algebra ↥E ↥F` instance exists (R4-1's finding), so the
map is built from `RingOfIntegers.mapRingHom` of the
inclusion. -/
noncomputable def BSD_R42_ringOfIntegersMap
    {E F : IntermediateField K L} (h : E ≤ F) :
    𝓞 ↥E →+* 𝓞 ↥F :=
  NumberField.RingOfIntegers.mapRingHom (IntermediateField.inclusion h)

/-- **R4-2 §0 — the sub-pair map coerces to the identity
in `L`:** the value of the map at `x`, read in `L`, is `x`
itself read in `L` (the inclusion is the identity on
elements, R4-1 §0's `BSD_R41_algebraMap_apply` at the
level of the inclusion hom). -/
theorem BSD_R42_ringOfIntegersMap_coe
    {E F : IntermediateField K L} (h : E ≤ F) (x : 𝓞 ↥E) :
    ((BSD_R42_ringOfIntegersMap h x : ↥F) : L) = ((x : ↥E) : L) :=
  rfl

/-- **R4-2 §0 — the sub-pair map composes with the top
algebra map:** `(𝓞 ↥E) → (𝓞 ↥F) → (𝓞 L)` is the algebra
map `(𝓞 ↥E) → (𝓞 L)`. Elementwise by §0's coercion
identity and `RingOfIntegers.ext`. -/
theorem BSD_R42_ringOfIntegersMap_comp
    {E F : IntermediateField K L} (h : E ≤ F) :
    (algebraMap (𝓞 ↥F) (𝓞 L)).comp (BSD_R42_ringOfIntegersMap h)
      = algebraMap (𝓞 ↥E) (𝓞 L) := by
  ext x
  simp only [RingHom.comp_apply]
  rw [show ((algebraMap (𝓞 ↥F) (𝓞 L)) (BSD_R42_ringOfIntegersMap h x) : L)
      = ((BSD_R42_ringOfIntegersMap h x : ↥F) : L) from rfl,
    BSD_R42_ringOfIntegersMap_coe]
  rfl

/-- **R4-2 §0 — comaps compose along the sub-pair map:**
the prime of `𝓞 ↥E` below `𝔓` is the comap, along the
sub-pair map, of the prime of `𝓞 ↥F` below `𝔓`. -/
theorem BSD_R42_comap_ringOfIntegersMap
    {E F : IntermediateField K L} (h : E ≤ F) :
    (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))).comap
        (BSD_R42_ringOfIntegersMap h)
      = 𝔓.comap (algebraMap (𝓞 ↥E) (𝓞 L)) := by
  rw [Ideal.comap_comap, BSD_R42_ringOfIntegersMap_comp]

/-- **R4-2 §0 — a prime of a ring of integers factorises
at itself with exponent `1`** (B4 §2.1's proof, at a
general number field in the tower). -/
theorem BSD_R42_factorization_self {A : Type*} [Field A] [NumberField A]
    {I : Ideal (𝓞 A)} [I.IsPrime] (hI : I ≠ ⊥) :
    factorization I I = 1 := by
  rw [factorization_eq_count,
    UniqueFactorizationMonoid.normalizedFactors_irreducible
      (UniqueFactorizationMonoid.irreducible_iff_prime.mpr
        (Ideal.prime_of_isPrime hI inferInstance)),
    normalize_eq, Multiset.count_singleton_self]

/-! ### §1. The `i = 0` sub-pair filtration identification -/

/-- **R4-2 §1 — the `i = 0` sub-pair filtration
identification:** for `H ≤ Gal(L/K)` and
`F_H := BSD_C2Gen_fixedField H`, an `↥F_H`-automorphism
`τ` of `L` lies in the `i = 0` ramification group of the
pair `(↥F_H, L)` at `𝔓` if and only if its transport
along `fixingSubgroupEquiv` lies in `H ⊓ G₀(K, L)`. The
two (D4) carriers agree on `𝓞 L` by TAIL-4 §0's restrict
bridge; membership in `H` is the Galois correspondence
`fixingSubgroup (fixedField H) = H`. -/
theorem BSD_R42_mem_ramificationGroup_zero_fixedField
    {H : Subgroup (L ≃ₐ[K] L)}
    [NumberField ↥(BSD_C2Gen_fixedField H)]
    (τ : L ≃ₐ[↥(BSD_C2Gen_fixedField H)] L) :
    τ ∈ BSD_C2_ramificationGroup
        (K := ↥(BSD_C2Gen_fixedField H)) 𝔓 0
      ↔ ((IntermediateField.fixingSubgroupEquiv
            (BSD_C2Gen_fixedField H)).symm τ : L ≃ₐ[K] L)
          ∈ H ⊓ BSD_C2_ramificationGroup (K := K) 𝔓 0 := by
  classical
  have hfixeq : IntermediateField.fixingSubgroup
        (BSD_C2Gen_fixedField H) = H := by
    show IntermediateField.fixingSubgroup
      (IntermediateField.fixedField H) = H
    exact IntermediateField.fixingSubgroup_fixedField _
  obtain ⟨⟨τ₀, hfix⟩, hτ⟩ := (IntermediateField.fixingSubgroupEquiv
    (BSD_C2Gen_fixedField H)).toEquiv.surjective τ
  have hsymm : (IntermediateField.fixingSubgroupEquiv
        (BSD_C2Gen_fixedField H)).symm τ = ⟨τ₀, hfix⟩ :=
    (MulEquiv.symm_apply_eq _).mpr hτ.symm
  have hH : τ₀ ∈ H := hfixeq ▸ hfix
  have hbridge : ∀ x : 𝓞 L, BSD_C2_restrictRingEquiv τ x
      = BSD_C2_restrictRingEquiv τ₀ x := by
    intro x
    rw [← hτ]
    exact BSD_TAIL4_restrict_fixingSubgroupEquiv hfix x
  rw [show ((IntermediateField.fixingSubgroupEquiv
        (BSD_C2Gen_fixedField H)).symm τ : L ≃ₐ[K] L) = τ₀ by
    rw [hsymm]]
  constructor
  · intro hτmem
    refine Subgroup.mem_inf.mpr ⟨hH, ?_⟩
    rw [BSD_C2_mem_ramificationGroup] at hτmem ⊢
    intro x
    rw [← hbridge x]
    exact hτmem x
  · intro h
    have h2 := (Subgroup.mem_inf.mp h).2
    rw [BSD_C2_mem_ramificationGroup] at h2 ⊢
    intro x
    rw [hbridge x]
    exact h2 x

/-- **R4-2 §1 — the identification, cardinal form:**
`|G₀(↥F_H, L)| = |H ⊓ G₀(K, L)|`, by transport along
`fixingSubgroupEquiv` and §1's membership identity. -/
theorem BSD_R42_card_ramificationGroup_zero_fixedField
    {H : Subgroup (L ≃ₐ[K] L)}
    [NumberField ↥(BSD_C2Gen_fixedField H)] :
    Nat.card ↥(BSD_C2_ramificationGroup
        (K := ↥(BSD_C2Gen_fixedField H)) 𝔓 0)
      = Nat.card ↥(H ⊓ BSD_C2_ramificationGroup (K := K) 𝔓 0) := by
  classical
  have hfixeq : IntermediateField.fixingSubgroup
        (BSD_C2Gen_fixedField H) = H := by
    show IntermediateField.fixingSubgroup
      (IntermediateField.fixedField H) = H
    exact IntermediateField.fixingSubgroup_fixedField _
  apply Nat.card_congr
  refine (Equiv.subtypeEquiv
    (IntermediateField.fixingSubgroupEquiv
      (BSD_C2Gen_fixedField H)).symm.toEquiv
    (fun τ => BSD_R42_mem_ramificationGroup_zero_fixedField τ)).trans
    { toFun := fun s => ⟨(s.1 : L ≃ₐ[K] L), s.2⟩
      invFun := fun x => (⟨⟨x.1, by
        rw [hfixeq]
        exact (Subgroup.mem_inf.mp x.2).1⟩, x.2⟩ :
        { s : ↥(IntermediateField.fixingSubgroup
            (BSD_C2Gen_fixedField H)) //
          (s : L ≃ₐ[K] L) ∈ H ⊓ BSD_C2_ramificationGroup (K := K) 𝔓 0 })
      left_inv := fun s => by
        apply Subtype.ext
        apply Subtype.ext
        rfl
      right_inv := fun x => by
        apply Subtype.ext
        rfl }

/-! ### §2. (L7) at a fixed-field pair -/

/-- **R4-2 §2 — (L7) at a fixed-field pair, in the
identification's form:** for `H ≤ Gal(L/K)`, the
ramification index of `L` over `↥F_H` at `𝔓` is
`|H ⊓ G₀|`: (L7)'s second cardinal at the Galois pair
`(↥F_H, L)` (the instance installed from
`IsGalois.of_fixed_field`), read through §1's cardinal
identification. -/
theorem BSD_R42_ramificationIdx_fixedField_eq_card
    {H : Subgroup (L ≃ₐ[K] L)}
    [NumberField ↥(BSD_C2Gen_fixedField H)]
    (h𝔓0 : 𝔓 ≠ ⊥) :
    Ideal.ramificationIdx' (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField H)) (𝓞 L))) 𝔓
      = Nat.card ↥(H ⊓ BSD_C2_ramificationGroup (K := K) 𝔓 0) := by
  classical
  haveI : IsGalois ↥(BSD_C2Gen_fixedField H) L :=
    IsGalois.of_fixed_field L H
  have h𝔓H : 𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField H)) (𝓞 L))
      ≠ ⊥ :=
    BSD_TAIL4_comap_ne_bot h𝔓0
  haveI : (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField H))
      (𝓞 L))).IsMaximal :=
    (inferInstance : (𝔓.comap (algebraMap
      (𝓞 ↥(BSD_C2Gen_fixedField H)) (𝓞 L))).IsPrime).isMaximal h𝔓H
  have hL7 := BSD_C2_card_ramificationGroup_zero
    (K := ↥(BSD_C2Gen_fixedField H)) (L := L) h𝔓H h𝔓0 rfl
  rw [← hL7, BSD_R42_card_ramificationGroup_zero_fixedField]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **R4-2 §2 — the inertia leg's top index:**
`e(L/L^{G₀}) = |G₀|` — §2's helper at `H = G₀`, where
`G₀ ⊓ G₀ = G₀`. -/
theorem BSD_R42_ramificationIdx_inertia_zero
    [NumberField ↥(BSD_C2Gen_fixedField
      (BSD_C2_ramificationGroup (K := K) 𝔓 0))]
    (h𝔓0 : 𝔓 ≠ ⊥) :
    Ideal.ramificationIdx' (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) 𝔓
      = Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) := by
  rw [BSD_R42_ramificationIdx_fixedField_eq_card h𝔓0, inf_idem]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **R4-2 §2 — the wild leg's top index:**
`e(L/L^{G₁}) = |G₁|` — §2's helper at `H = G₁`, where
`G₁ ⊓ G₀ = G₁` since `G₁ ≤ G₀` (C2c (L4) antitonicity). -/
theorem BSD_R42_ramificationIdx_inertia_one
    [NumberField ↥(BSD_C2Gen_fixedField
      (BSD_C2_ramificationGroup (K := K) 𝔓 1))]
    (h𝔓0 : 𝔓 ≠ ⊥) :
    Ideal.ramificationIdx' (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))) 𝔓
      = Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 1) := by
  rw [BSD_R42_ramificationIdx_fixedField_eq_card h𝔓0,
    inf_eq_left.mpr (BSD_C2_ramificationGroup_antitone (K := K) 𝔓 (Nat.zero_le 1))]

/-! ### §3. The bottom leg: `e(L^{G₀}/K) = 1` -/

/-- **R4-2 §3 — the prime of `𝓞 K` below the fixed
field's prime is `𝔭`:** comaps compose along the scalar
tower `(𝓞 K) → (𝓞 ↥F) → (𝓞 L)` (TAIL-4 §4's discharge,
at a general intermediate field). -/
theorem BSD_R42_comap_algebraMap {F : IntermediateField K L}
    [NumberField ↥F]
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) :
    (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))).comap
        (algebraMap (𝓞 K) (𝓞 ↥F))
      = 𝔭 := by
  rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq
    (𝓞 K) (𝓞 ↥F) (𝓞 L)]
  exact h𝔓𝔭

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **R4-2 §3 — the bottom leg is unramified:**
`e(L^{G₀}/K) = 1` at `𝔓₀`. Tower multiplicativity of
the ramification index (C2d's factorisation-of-extension
at the three pairs, TAIL-4 §4's pattern) writes
`e(L/K) = e(L/L^{G₀}) · e(L^{G₀}/K)`; both outer indices
are `|G₀|` — the left by landed (L7) at `(K, L)`, the
first factor by §2 — and cancelling the positive
`|G₀|` leaves `1`. -/
theorem BSD_R42_ramificationIdx_bottom_eq_one
    [NumberField ↥(BSD_C2Gen_fixedField
      (BSD_C2_ramificationGroup (K := K) 𝔓 0))]
    (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) :
    Ideal.ramificationIdx' 𝔭 (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L)))
      = 1 := by
  classical
  have h𝔓₀ : 𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField
      (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L)) ≠ ⊥ :=
    BSD_TAIL4_comap_ne_bot h𝔓0
  have hcomap : (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField
        (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))).comap
        (algebraMap (𝓞 K) (𝓞 ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0))))
      = 𝔭 :=
    BSD_R42_comap_algebraMap h𝔓𝔭
  have step1 : factorization (𝔭.map (algebraMap (𝓞 K) (𝓞 L))) 𝔓
      = Ideal.ramificationIdx' 𝔭 𝔓 := by
    have h := BSD_C2d_factorization_map (K' := K) (L' := L)
      (I := 𝔭) h𝔭0 inferInstance h𝔓0
      (by rw [h𝔓𝔭]; exact h𝔭0)
    rwa [h𝔓𝔭, BSD_TAIL4_factorization_self h𝔭0, mul_one] at h
  have step3 : factorization (𝔭.map (algebraMap (𝓞 K)
        (𝓞 ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0)))))
        (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L)))
      = Ideal.ramificationIdx' 𝔭 (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) := by
    have h := BSD_C2d_factorization_map (K' := K)
      (L' := ↥(BSD_C2Gen_fixedField
        (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (I := 𝔭) h𝔭0
      inferInstance h𝔓₀ (by rw [hcomap]; exact h𝔭0)
    rwa [hcomap, BSD_TAIL4_factorization_self h𝔭0, mul_one] at h
  have step2 : factorization (𝔭.map (algebraMap (𝓞 K) (𝓞 L))) 𝔓
      = Ideal.ramificationIdx' (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) 𝔓
        * factorization (𝔭.map (algebraMap (𝓞 K)
            (𝓞 ↥(BSD_C2Gen_fixedField
              (BSD_C2_ramificationGroup (K := K) 𝔓 0)))))
            (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField
              (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) := by
    have h := BSD_C2d_factorization_map
      (K' := ↥(BSD_C2Gen_fixedField
        (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (L' := L)
      (I := 𝔭.map (algebraMap (𝓞 K) (𝓞 ↥(BSD_C2Gen_fixedField
        (BSD_C2_ramificationGroup (K := K) 𝔓 0)))))
      (BSD_TAIL4_map_prime_ne_bot h𝔭0) inferInstance h𝔓0 h𝔓₀
    rwa [Ideal.map_map, ← IsScalarTower.algebraMap_eq (𝓞 K)
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
      (𝓞 L)] at h
  have htop : Ideal.ramificationIdx' 𝔭 𝔓
      = Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) :=
    (BSD_C2_card_ramificationGroup_zero h𝔭0 h𝔓0 h𝔓𝔭).symm
  have hmid : Ideal.ramificationIdx' (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) 𝔓
      = Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) :=
    BSD_R42_ramificationIdx_inertia_zero h𝔓0
  have hprod : Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0)
      = Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0)
        * Ideal.ramificationIdx' 𝔭 (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) := by
    calc Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0)
        = Ideal.ramificationIdx' 𝔭 𝔓 :=
          htop.symm
      _ = factorization (𝔭.map (algebraMap (𝓞 K) (𝓞 L))) 𝔓 :=
          step1.symm
      _ = Ideal.ramificationIdx' (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) 𝔓
          * factorization (𝔭.map (algebraMap (𝓞 K)
              (𝓞 ↥(BSD_C2Gen_fixedField
                (BSD_C2_ramificationGroup (K := K) 𝔓 0)))))
              (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField
                (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) := step2
      _ = Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0)
          * Ideal.ramificationIdx' 𝔭 (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) := by
          rw [hmid, step3]
  have hpos : 0 < Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) :=
    Nat.card_pos
  have hcan : Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) * 1
      = Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0)
        * Ideal.ramificationIdx' 𝔭 (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) := by
    rw [mul_one]; exact hprod
  exact (Nat.mul_left_cancel hpos hcan).symm

/-! ### §4. The tame leg: `e(L^{G₁}/L^{G₀}) = |G₀|/|G₁|`, prime to `p` -/

/-- **R4-2 §4 — the sub-pair map is injective:** its
values coerce to the identity in `L` (§0), and the
coercion of `↥E` into `L` is injective. -/
theorem BSD_R42_ringOfIntegersMap_injective
    {E F : IntermediateField K L} (h : E ≤ F) :
    Function.Injective (BSD_R42_ringOfIntegersMap h) := by
  intro x y hxy
  apply NumberField.RingOfIntegers.ext
  have h3 : ((BSD_R42_ringOfIntegersMap h x : ↥F) : L)
      = ((BSD_R42_ringOfIntegersMap h y : ↥F) : L) :=
    congrArg (fun z : 𝓞 ↥F => ((z : ↥F) : L)) hxy
  rw [BSD_R42_ringOfIntegersMap_coe, BSD_R42_ringOfIntegersMap_coe]
    at h3
  have h5 : algebraMap ↥E L (x : ↥E)
      = algebraMap ↥E L (y : ↥E) := h3
  exact (algebraMap ↥E L).injective h5

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **R4-2 §4 — the sub-pair bridge:** the
`ramificationIdx` of the sub-pair map `𝓞 ↥E → 𝓞 ↥F` at
the primes below `𝔓` is the factorisation of the
extended bottom prime at the top prime. C2d's
factorisation-of-extension at the pair `(↥E, ↥F)` —
with R4-1's inclusion algebra installed, under which
the sub-pair map *is* the algebra map — the comap
identification of §0, and factorisation of the bottom
prime at itself (§0). -/
theorem BSD_R42_ramificationIdx_ringOfIntegersMap
    {E F : IntermediateField K L}
    [NumberField ↥E] [NumberField ↥F] (h : E ≤ F)
    (h𝔓E : 𝔓.comap (algebraMap (𝓞 ↥E) (𝓞 L)) ≠ ⊥)
    (h𝔓F : 𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L)) ≠ ⊥) :
    @Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra h)) (𝔓.comap (algebraMap (𝓞 ↥E) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L)))
      = factorization
          ((𝔓.comap (algebraMap (𝓞 ↥E) (𝓞 L))).map
            (BSD_R42_ringOfIntegersMap h))
          (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) := by
  classical
  letI := BSD_R41_algebra h
  haveI : FiniteDimensional ↥E ↥F :=
    FiniteDimensional.of_injective
      ({ toFun := fun x => (x : L),
         map_add' := fun x y => rfl,
         map_smul' := fun r x => rfl } : ↥F →ₗ[↥E] L)
      (fun x y hxy => Subtype.ext hxy)
  have hmap : BSD_R42_ringOfIntegersMap h
      = algebraMap (𝓞 ↥E) (𝓞 ↥F) := by
    ext x
    have h1 : ((BSD_R42_ringOfIntegersMap h x : ↥F) : L)
        = ((x : ↥E) : L) := rfl
    have h2 : ((algebraMap (𝓞 ↥E) (𝓞 ↥F) x : ↥F) : L)
        = ((algebraMap ↥E ↥F (x : ↥E) : ↥F) : L) := rfl
    rw [h1, h2, BSD_R41_algebraMap_apply]
  have h := BSD_C2d_factorization_map (K' := ↥E) (L' := ↥F)
    (I := 𝔓.comap (algebraMap (𝓞 ↥E) (𝓞 L))) h𝔓E inferInstance
    h𝔓F (by
      rw [← hmap, BSD_R42_comap_ringOfIntegersMap]
      exact h𝔓E)
  rw [← hmap, BSD_R42_comap_ringOfIntegersMap,
    BSD_R42_factorization_self h𝔓E, mul_one] at h
  exact h.symm

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **R4-2 §4 — the tame leg, product form:**
`|G₁| · e(L^{G₁}/L^{G₀}) = |G₀|`. Tower
multiplicativity along `L^{G₀} ⊆ L^{G₁} ⊆ L` (C2d's
factorisation-of-extension at the two top pairs, the
sub-pair map carrying the middle extension), with §2's
two top indices. -/
theorem BSD_R42_ramificationIdx_tame_leg
    [NumberField ↥(BSD_C2Gen_fixedField
      (BSD_C2_ramificationGroup (K := K) 𝔓 0))]
    [NumberField ↥(BSD_C2Gen_fixedField
      (BSD_C2_ramificationGroup (K := K) 𝔓 1))]
    (h𝔓0 : 𝔓 ≠ ⊥) :
    Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 1)
      * @Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra BSD_R41_chain_inertia)) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L)))
    = Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) := by
  classical
  have h𝔓₀ : 𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField
      (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L)) ≠ ⊥ :=
    BSD_TAIL4_comap_ne_bot h𝔓0
  have h𝔓₁ : 𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField
      (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L)) ≠ ⊥ :=
    BSD_TAIL4_comap_ne_bot h𝔓0
  have hI_ne : (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField
        (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))).map
        (BSD_R42_ringOfIntegersMap BSD_R41_chain_inertia)
      ≠ ⊥ := by
    obtain ⟨a, ha𝔓₀, ha0⟩ : ∃ a ∈ 𝔓.comap
        (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L)),
        a ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact h𝔓₀ ((Submodule.eq_bot_iff _).mpr hcon)
    intro hmap
    have hmem : BSD_R42_ringOfIntegersMap BSD_R41_chain_inertia a
        ∈ (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
            (𝓞 L))).map
          (BSD_R42_ringOfIntegersMap BSD_R41_chain_inertia) :=
      Ideal.mem_map_of_mem _ ha𝔓₀
    rw [hmap, Ideal.mem_bot] at hmem
    exact ha0 (BSD_R42_ringOfIntegersMap_injective
      BSD_R41_chain_inertia (by rw [hmem, map_zero]))
  have key : factorization
        ((𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
            (𝓞 L))).map (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) 𝔓
      = Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) := by
    have h := BSD_C2d_factorization_map
      (K' := ↥(BSD_C2Gen_fixedField
        (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (L' := L)
      (I := 𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField
        (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L)))
      h𝔓₀ inferInstance h𝔓0 h𝔓₀
    rwa [BSD_R42_factorization_self h𝔓₀, mul_one,
      BSD_R42_ramificationIdx_inertia_zero h𝔓0] at h
  have key2 : factorization
        ((𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
            (𝓞 L))).map (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) 𝔓
      = Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 1)
        * @Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra BSD_R41_chain_inertia)) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))) := by
    have hdecomp : (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
            (𝓞 L))).map (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))
        = ((𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField
              (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
              (𝓞 L))).map
            (BSD_R42_ringOfIntegersMap
              BSD_R41_chain_inertia)).map
            (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField
              (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L)) := by
      rw [Ideal.map_map, BSD_R42_ringOfIntegersMap_comp]
    rw [hdecomp]
    have h := BSD_C2d_factorization_map
      (K' := ↥(BSD_C2Gen_fixedField
        (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (L' := L)
      (I := (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
            (𝓞 L))).map
          (BSD_R42_ringOfIntegersMap BSD_R41_chain_inertia))
      hI_ne inferInstance h𝔓0 h𝔓₁
    rwa [BSD_R42_ramificationIdx_inertia_one h𝔓0,
      ← BSD_R42_ramificationIdx_ringOfIntegersMap
        BSD_R41_chain_inertia h𝔓₀ h𝔓₁] at h
  exact key2.symm.trans key

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **R4-2 §4 — the tame leg, quotient form:**
`e(L^{G₁}/L^{G₀}) = |G₀ ⧸ G₁|`. Lagrange for
`G₁ ≤ G₀` (the subgroup cardinal via
`subgroupOfEquivOfLe`), cancelled against §4's
product form. -/
theorem BSD_R42_ramificationIdx_tame_leg_eq_card_quotient
    [NumberField ↥(BSD_C2Gen_fixedField
      (BSD_C2_ramificationGroup (K := K) 𝔓 0))]
    [NumberField ↥(BSD_C2Gen_fixedField
      (BSD_C2_ramificationGroup (K := K) 𝔓 1))]
    (h𝔓0 : 𝔓 ≠ ⊥) :
    @Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra BSD_R41_chain_inertia)) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L)))
    = Nat.card (↥(BSD_C2_ramificationGroup (K := K) 𝔓 0)
        ⧸ ((BSD_C2_ramificationGroup (K := K) 𝔓 1).subgroupOf
          (BSD_C2_ramificationGroup (K := K) 𝔓 0))) := by
  classical
  have hsubcard : Nat.card
        ↥((BSD_C2_ramificationGroup (K := K) 𝔓 1).subgroupOf
          (BSD_C2_ramificationGroup (K := K) 𝔓 0))
      = Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 1) :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      (BSD_C2_ramificationGroup_antitone (K := K) 𝔓
        (Nat.zero_le 1))).toEquiv
  have hquot := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (α := ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0))
    ((BSD_C2_ramificationGroup (K := K) 𝔓 1).subgroupOf
      (BSD_C2_ramificationGroup (K := K) 𝔓 0))
  rw [hsubcard] at hquot
  have hA := BSD_R42_ramificationIdx_tame_leg (K := K) h𝔓0
  have hpos : 0 < Nat.card
      ↥(BSD_C2_ramificationGroup (K := K) 𝔓 1) := Nat.card_pos
  apply Nat.mul_left_cancel hpos
  rw [hA, hquot]
  exact Nat.mul_comm _ _

-- Disclosure (B4/C2d precedent): at this pin
-- `Ideal.Quotient.field` is not a global instance; the
-- residue field's field structure — the world C2d's
-- (L8) homomorphism and `Fintype.card_units` live in —
-- is installed locally from here on.
attribute [local instance] Ideal.Quotient.field

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **R4-2 §4 — the tame leg is prime to `p`:**
`p ∤ e(L^{G₁}/L^{G₀})`, where
`p = ringChar (𝓞 L ⧸ 𝔓)`. By §4's quotient form and
(L8) (C2d §7, at the uniformiser `π` of the (L8)
line): an element of order `p` in the quotient would
map to a unit of order `p`, forcing
`p ∣ |(𝓞 L ⧸ 𝔓)ˣ| = p^f − 1` — impossible. The
residue field's finiteness is B4's landed
`BSD_B4_finite_quotient`. -/
theorem BSD_R42_not_dvd_ramificationIdx_tame_leg
    [NumberField ↥(BSD_C2Gen_fixedField
      (BSD_C2_ramificationGroup (K := K) 𝔓 0))]
    [NumberField ↥(BSD_C2Gen_fixedField
      (BSD_C2_ramificationGroup (K := K) 𝔓 1))]
    {π : 𝓞 L} (hπ : factorization (Ideal.span {π}) 𝔓 = 1)
    (h𝔓0 : 𝔓 ≠ ⊥) :
    ¬ ringChar (𝓞 L ⧸ 𝔓) ∣ @Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra BSD_R41_chain_inertia)) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))) := by
  classical
  rw [BSD_R42_ramificationIdx_tame_leg_eq_card_quotient
    (K := K) h𝔓0]
  intro hdvd
  have hp : (ringChar (𝓞 L ⧸ 𝔓)).Prime :=
    BSD_TAIL2_residue_char_prime h𝔓0
  haveI : Fact (ringChar (𝓞 L ⧸ 𝔓)).Prime := ⟨hp⟩
  haveI : Fintype (↥(BSD_C2_ramificationGroup (K := K) 𝔓 0)
      ⧸ ((BSD_C2_ramificationGroup (K := K) 𝔓 1).subgroupOf
        (BSD_C2_ramificationGroup (K := K) 𝔓 0))) :=
    Fintype.ofFinite _
  have hdvdF : ringChar (𝓞 L ⧸ 𝔓)
      ∣ Fintype.card (↥(BSD_C2_ramificationGroup (K := K) 𝔓 0)
        ⧸ ((BSD_C2_ramificationGroup (K := K) 𝔓 1).subgroupOf
          (BSD_C2_ramificationGroup (K := K) 𝔓 0))) := by
    rwa [Nat.card_eq_fintype_card] at hdvd
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card
    (ringChar (𝓞 L ⧸ 𝔓)) hdvdF
  haveI : 𝔓.IsMaximal :=
    Ideal.IsPrime.isMaximal inferInstance h𝔓0
  have hinj : Function.Injective
      (BSD_C2d_serreQuotientZero (K := K) h𝔓0 hπ) :=
    BSD_C2d_serreQuotientZero_injective (K := K) h𝔓0 hπ
  have hord : orderOf
      ((BSD_C2d_serreQuotientZero (K := K) h𝔓0 hπ) x)
      = ringChar (𝓞 L ⧸ 𝔓) := by
    rw [orderOf_injective _ hinj x]
    exact hx
  have hdvd2 : ringChar (𝓞 L ⧸ 𝔓) ∣ Nat.card (𝓞 L ⧸ 𝔓)ˣ := by
    rw [← hord]
    exact orderOf_dvd_natCard _
  haveI : Finite (𝓞 L ⧸ 𝔓) := BSD_B4_finite_quotient h𝔓0
  haveI : Fintype (𝓞 L ⧸ 𝔓) := Fintype.ofFinite _
  have hcard : Nat.card (𝓞 L ⧸ 𝔓)ˣ
      = Nat.card (𝓞 L ⧸ 𝔓) - 1 := by
    exact Nat.card_units _
  obtain ⟨n, -, hncard⟩ := FiniteField.card (𝓞 L ⧸ 𝔓)
    (ringChar (𝓞 L ⧸ 𝔓))
  have hcardN : Nat.card (𝓞 L ⧸ 𝔓)
      = ringChar (𝓞 L ⧸ 𝔓) ^ (n : ℕ) := by
    rw [Nat.card_eq_fintype_card]
    exact hncard
  have hpdvd : ringChar (𝓞 L ⧸ 𝔓)
      ∣ ringChar (𝓞 L ⧸ 𝔓) ^ (n : ℕ) - 1 := by
    rwa [hcard, hcardN] at hdvd2
  have hpdvd2 : ringChar (𝓞 L ⧸ 𝔓)
      ∣ ringChar (𝓞 L ⧸ 𝔓) ^ (n : ℕ) :=
    dvd_pow_self _ (Nat.pos_iff_ne_zero.mp n.pos)
  have hsub := Nat.dvd_sub hpdvd2 hpdvd
  rw [Nat.sub_sub_self (Nat.one_le_pow _ _ hp.pos)] at hsub
  have h1 : ringChar (𝓞 L ⧸ 𝔓) = 1 := Nat.dvd_one.mp hsub
  rw [h1] at hp
  exact Nat.not_prime_one hp

/-! ### §5. The wild leg: `e(↥F/L^{G₁}) = |G₁|/p` -/

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **R4-2 §5 — the wild leg, product form:**
`p · e(↥F/L^{G₁}) = |G₁|` for `σ ∈ G₁` of order
`p = ringChar (𝓞 L ⧸ 𝔓)`, `↥F` the fixed field of
`⟨σ⟩`. Tower multiplicativity along
`L^{G₁} ⊆ ↥F ⊆ L`: the top index is `p` (landed
TAIL-3), the total index is `|G₁|` (§2). Centrality
of `σ` is not consumed — the numerics do not need
it; it is R4-1/R4-3's input to the Galois pair. -/
theorem BSD_R42_ramificationIdx_wild_leg
    {σ : L ≃ₐ[K] L}
    [NumberField ↥(BSD_C2Gen_fixedField
      (BSD_C2_ramificationGroup (K := K) 𝔓 1))]
    [NumberField ↥(BSD_C2Gen_fixedField
      (Subgroup.zpowers σ))]
    (h𝔓0 : 𝔓 ≠ ⊥)
    (hσ : σ ∈ BSD_C2_ramificationGroup (K := K) 𝔓 1)
    (hσord : orderOf σ = ringChar (𝓞 L ⧸ 𝔓)) :
    ringChar (𝓞 L ⧸ 𝔓)
      * @Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra (BSD_R41_chain_zpowers hσ))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L)))
    = Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 1) := by
  classical
  have h𝔓₁ : 𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField
      (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L)) ≠ ⊥ :=
    BSD_TAIL4_comap_ne_bot h𝔓0
  have h𝔓F : 𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField
      (Subgroup.zpowers σ))) (𝓞 L)) ≠ ⊥ :=
    BSD_TAIL4_comap_ne_bot h𝔓0
  have hI_ne : (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField
        (BSD_C2_ramificationGroup (K := K) 𝔓 1)))
        (𝓞 L))).map
        (BSD_R42_ringOfIntegersMap (BSD_R41_chain_zpowers hσ))
      ≠ ⊥ := by
    obtain ⟨a, ha𝔓₁, ha0⟩ : ∃ a ∈ 𝔓.comap
        (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L)),
        a ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact h𝔓₁ ((Submodule.eq_bot_iff _).mpr hcon)
    intro hmap
    have hmem : BSD_R42_ringOfIntegersMap
          (BSD_R41_chain_zpowers hσ) a
        ∈ (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 1)))
            (𝓞 L))).map
          (BSD_R42_ringOfIntegersMap
            (BSD_R41_chain_zpowers hσ)) :=
      Ideal.mem_map_of_mem _ ha𝔓₁
    rw [hmap, Ideal.mem_bot] at hmem
    exact ha0 (BSD_R42_ringOfIntegersMap_injective
      (BSD_R41_chain_zpowers hσ) (by rw [hmem, map_zero]))
  have key : factorization
        ((𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 1)))
            (𝓞 L))).map (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))) 𝔓
      = Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 1) := by
    have h := BSD_C2d_factorization_map
      (K' := ↥(BSD_C2Gen_fixedField
        (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (L' := L)
      (I := 𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField
        (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L)))
      h𝔓₁ inferInstance h𝔓0 h𝔓₁
    rwa [BSD_R42_factorization_self h𝔓₁, mul_one,
      BSD_R42_ramificationIdx_inertia_one (K := K) h𝔓0] at h
  have key2 : factorization
        ((𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 1)))
            (𝓞 L))).map (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))) 𝔓
      = Ideal.ramificationIdx' (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L))) 𝔓
        * @Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra (BSD_R41_chain_zpowers hσ))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L))) := by
    have hdecomp : (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 1)))
            (𝓞 L))).map (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))
        = ((𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField
              (BSD_C2_ramificationGroup (K := K) 𝔓 1)))
              (𝓞 L))).map
            (BSD_R42_ringOfIntegersMap
              (BSD_R41_chain_zpowers hσ))).map
            (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField
              (Subgroup.zpowers σ))) (𝓞 L)) := by
      rw [Ideal.map_map, BSD_R42_ringOfIntegersMap_comp]
    rw [hdecomp]
    have h := BSD_C2d_factorization_map
      (K' := ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
      (L' := L)
      (I := (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 1)))
            (𝓞 L))).map
          (BSD_R42_ringOfIntegersMap
            (BSD_R41_chain_zpowers hσ)))
      hI_ne inferInstance h𝔓0 h𝔓F
    rwa [← BSD_R42_ramificationIdx_ringOfIntegersMap (K := K)
      (BSD_R41_chain_zpowers hσ) h𝔓₁ h𝔓F] at h
  have htop : Ideal.ramificationIdx' (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L))) 𝔓
    = ringChar (𝓞 L ⧸ 𝔓) :=
    BSD_TAIL3_ramificationIdx_fixedField_eq (K := K) h𝔓0 hσ
      hσord h𝔓F
  rw [htop] at key2
  exact key2.symm.trans key

end Towers.BSD
