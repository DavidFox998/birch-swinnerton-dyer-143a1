/-
# Stage 3, part S3-7: Poitou–Tate — the target, the conditional
assembly, and the wall (PIPE PART, scratch)

Scope: STUDY2-STAGE3-SELMER-GROUNDING-2026-12-05.md, step S3-7 —
"the nine-term exact sequence / global duality giving the Selmer
bound from the Euler system's local data", which the study calls
the single largest missing theorem of Stage 3. This part does
**not** prove Poitou–Tate. It does three things, each labeled:

* **§1 (formalism, unconditional).** The orthogonal-complement
  machinery for a biadditive `ZMod 3`-valued pairing on an abstract
  abelian group, and the two pairings local duality induces:
  `A ⧸ H → (↥H)*` (injective under maximality `H^⊥ ≤ H`) and
  `↥H → (A ⧸ H)*` (injective under nondegeneracy). These are the
  local duality isomorphism shapes `H¹ ⧸ H¹_f ≅ (H¹_f)*` and
  `H¹_f ≅ (H¹ ⧸ H¹_f)*`, proved here as pure algebra: the pairing
  is *data*, and what local Tate duality would supply is exactly
  a pairing with the stated properties.

* **§2 (unconditional fragments of the PT complex).** The
  localization maps into the product of the local `H¹`'s over all
  places (`locProd`, `locQuot`), with the kernels identified
  exactly: `ker locProd = LocallyTrivialPlaces` (the
  compact-support-style kernel: the place-wise locally trivial
  classes) and `ker locQuot = SelPlaces`, and the Kummer image in
  the kernel (`locQuot.comp kummerDelta = 0`) — so the Selmer spot
  of the nine-term sequence is exact in this tree, unconditionally.
  Also: S3-6's restricted-ramification group is the kernel of the
  inertia localization outside `S` (`ker_locInertiaOutside`). The
  two-step restriction map `H¹(H, E[3]) → H¹(J, E[3])` for `J ≤ H`
  is *defined* (`resSubGenGen`); its factorization property
  (`resSubGen J = resSubGenGen ∘ resSubGen H`) is **not** proved —
  the exact obstruction is registered at the end of §2 (a pin-API
  transport failure in `ContinuousCohomology.map_comp`, the same
  species as S3-6's torsion obstruction).

* **§3 (conditional assembly, labeled).** The **dual Selmer group**
  `DualSelPlaces β`: the Selmer group cut out by the
  *orthogonal* local conditions for a family `β` of local pairings
  — the Selmer group of the Cartier-dual module, at the level the
  tree supports (the dual module `E[3]' = Hom(E[3], μ)` and its
  identification with `E[3]` via the Weil pairing do not exist
  in-tree; see the wall in the part report). Under the isotropy
  half of local duality (`H¹_f ≤ (H¹_f)^⊥` at every place),
  `SelPlaces ≤ DualSelPlaces β`; under maximality, the reverse;
  under both (self-orthogonality), they are *equal*. The
  finiteness transfer follows formally: finiteness of the dual
  Selmer group implies finiteness of `SelPlaces`, of `ShaPlaces`,
  and of `E(K)/3E(K)` (`finite_*_of_finite_dual`). The hypothesis
  package is named once, as `LocalDualityPackage β` — a `Prop`,
  consumed as a hypothesis binder by the conditional theorems,
  in the form of Track A's `corankOneInput143a1` precedent. It is
  **not** asserted, not an axiom, not an opaque.

* **The target and the wall** live in the part report
  (PART-REPORT-S3-7.md) at statement precision: the nine-term
  Poitou–Tate sequence for `E[3]` over `K43` in the tree's
  vocabulary, and the exact local statements whose formalization
  is missing (local fields and their Galois groups in-tree, the
  Weil pairing — absent from Mathlib in all forms, grep-verified —
  the cup product on continuous cohomology, the invariant map /
  local class field theory, and local Tate duality itself). In
  this module the target appears only as the hypotheses of §3's
  conditional theorems.

No `axiom`, no `opaque`, no `sorry`. New file only; no tree file
is modified, so the K12 socket and the descent module are
untouched.
-/

import Towers.BSD.BSD_Stage3_S3_6

open CategoryTheory Limits
open scoped Pointwise Topology

namespace Towers.BSD

/-! ### §1. Orthogonal complements and the induced pairings -/

section OrthogonalAPI

variable {A : Type*} [AddCommGroup A]

/-- The **orthogonal complement** of a subgroup `H` under a
biadditive pairing `β : A →+ A →+ ZMod 3`: the subgroup of
elements annihilating `H` in the first variable. Pure algebra —
the pairing is data; for the local cohomology groups the
existence of a pairing with the duality properties is the walled
input (local Tate duality). -/
def orthSub (β : A →+ A →+ ZMod 3) (H : AddSubgroup A) : AddSubgroup A where
  carrier := {x | ∀ y ∈ H, β x y = 0}
  zero_mem' := by
    intro y _
    simp
  add_mem' := by
    intro a b ha hb y hy
    rw [map_add, AddMonoidHom.add_apply, ha y hy, hb y hy, add_zero]
  neg_mem' := by
    intro a ha y hy
    rw [map_neg, AddMonoidHom.neg_apply, ha y hy, neg_zero]

theorem mem_orthSub {β : A →+ A →+ ZMod 3} {H : AddSubgroup A} {x : A} :
    x ∈ orthSub β H ↔ ∀ y ∈ H, β x y = 0 :=
  Iff.rfl

/-- Orthogonal complements are antitone in the subgroup. -/
theorem orthSub_le_orthSub {β : A →+ A →+ ZMod 3} {H K : AddSubgroup A}
    (h : H ≤ K) : orthSub β K ≤ orthSub β H := by
  intro x hx y hy
  exact hx y (h hy)

/-- The pairing on `A`, restricted to `H` in the second variable,
as a homomorphism `A → (↥H →+ ZMod 3)`. -/
noncomputable def pairingPre (β : A →+ A →+ ZMod 3) (H : AddSubgroup A) :
    A →+ (↥H →+ ZMod 3) where
  toFun x := (β x).comp H.subtype
  map_zero' := by
    ext y
    simp
  map_add' := by
    intro x₁ x₂
    ext y
    simp [map_add, AddMonoidHom.add_apply, AddMonoidHom.comp_apply]

theorem pairingPre_apply (β : A →+ A →+ ZMod 3) (H : AddSubgroup A)
    (x : A) (y : ↥H) : pairingPre β H x y = β x y.1 := by
  simp [pairingPre, AddMonoidHom.comp_apply]

/-- The pairing **induced on the quotient** `A ⧸ H` against `H`:
well-defined exactly when `H` is isotropic (`H ≤ H^⊥`). Under
local Tate duality this is the local duality map
`H¹ ⧸ H¹_f → (H¹_f)*`. -/
noncomputable def pairingQuotient (β : A →+ A →+ ZMod 3) (H : AddSubgroup A)
    [H.Normal] (hH : H ≤ orthSub β H) : (A ⧸ H) →+ (↥H →+ ZMod 3) :=
  QuotientAddGroup.lift H (pairingPre β H) (by
    intro x hx
    rw [AddMonoidHom.mem_ker]
    ext y
    rw [pairingPre_apply]
    exact hH hx y.1 y.2)

theorem pairingQuotient_apply (β : A →+ A →+ ZMod 3) (H : AddSubgroup A)
    [H.Normal] (hH : H ≤ orthSub β H) (x : A) (y : ↥H) :
    pairingQuotient β H hH (QuotientAddGroup.mk x) y = β x y.1 := by
  show (QuotientAddGroup.lift H (pairingPre β H) _) _ y = β x y.1
  rw [QuotientAddGroup.lift_mk, pairingPre_apply]

/-- The induced pairing on the quotient is **injective** under
maximality (`H^⊥ ≤ H`): its kernel is exactly `H^⊥ ⧸ H`. This is
one half of the local duality identification
`H¹ ⧸ H¹_f ≅ (H¹_f)*`. -/
theorem pairingQuotient_injective (β : A →+ A →+ ZMod 3) (H : AddSubgroup A)
    [H.Normal] (hH : H ≤ orthSub β H) (hmax : orthSub β H ≤ H) :
    Function.Injective (pairingQuotient β H hH) := by
  intro a b hab
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective b
  rw [QuotientAddGroup.eq]
  apply hmax
  rw [mem_orthSub]
  intro z hz
  have hpt : β x z = β y z := by
    have h2 := AddMonoidHom.ext_iff.mp hab ⟨z, hz⟩
    rwa [pairingQuotient_apply, pairingQuotient_apply] at h2
  rw [map_add, AddMonoidHom.add_apply, map_neg, AddMonoidHom.neg_apply, hpt,
    neg_add_cancel]

/-- The pairing of a fixed `y : ↥H` against the quotient
`A ⧸ H`: the homomorphism `x̄ ↦ β x y`, well-defined exactly
when `H` is isotropic. -/
noncomputable def pairingSubQuotientHom (β : A →+ A →+ ZMod 3)
    (H : AddSubgroup A) [H.Normal] (hH : H ≤ orthSub β H) (y : ↥H) :
    (A ⧸ H) →+ ZMod 3 :=
  QuotientAddGroup.lift H ((AddMonoidHom.flip β) y.1) (by
    intro x hx
    rw [AddMonoidHom.mem_ker, AddMonoidHom.flip_apply]
    exact hH hx y.1 y.2)

theorem pairingSubQuotientHom_apply (β : A →+ A →+ ZMod 3)
    (H : AddSubgroup A) [H.Normal] (hH : H ≤ orthSub β H) (y : ↥H)
    (x : A) :
    pairingSubQuotientHom β H hH y (QuotientAddGroup.mk x) = β x y.1 := by
  unfold pairingSubQuotientHom
  rw [QuotientAddGroup.lift_mk, AddMonoidHom.flip_apply]

/-- The pairing **induced from `H`** against the quotient:
`↥H → (A ⧸ H)*`, well-defined exactly when `H` is isotropic.
Under local Tate duality this is the other half of the local
duality identification, `H¹_f ≅ (H¹ ⧸ H¹_f)*`. -/
noncomputable def pairingSubQuotient (β : A →+ A →+ ZMod 3)
    (H : AddSubgroup A) [H.Normal] (hH : H ≤ orthSub β H) :
    ↥H →+ ((A ⧸ H) →+ ZMod 3) where
  toFun y := pairingSubQuotientHom β H hH y
  map_zero' := by
    ext a
    simp [AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      pairingSubQuotientHom_apply]
  map_add' := by
    intro y₁ y₂
    ext a
    simp [AddMonoidHom.comp_apply, AddMonoidHom.add_apply,
      QuotientAddGroup.mk'_apply, pairingSubQuotientHom_apply,
      AddSubgroup.coe_add, map_add]

theorem pairingSubQuotient_apply (β : A →+ A →+ ZMod 3) (H : AddSubgroup A)
    [H.Normal] (hH : H ≤ orthSub β H) (y : ↥H) (x : A) :
    pairingSubQuotient β H hH y (QuotientAddGroup.mk x) = β x y.1 :=
  pairingSubQuotientHom_apply β H hH y x

/-- The induced pairing from `H` is **injective** under right
nondegeneracy of `β`. -/
theorem pairingSubQuotient_injective (β : A →+ A →+ ZMod 3)
    (H : AddSubgroup A) [H.Normal] (hH : H ≤ orthSub β H)
    (hnd : ∀ y : A, (∀ x : A, β x y = 0) → y = 0) :
    Function.Injective (pairingSubQuotient β H hH) := by
  intro y₁ y₂ h
  have h0 : pairingSubQuotient β H hH (y₁ - y₂) = 0 := by
    rw [map_sub, h, sub_self]
  have hpt : ∀ x : A, β x (y₁ - y₂).1 = 0 := by
    intro x
    have hx : pairingSubQuotient β H hH (y₁ - y₂)
        (QuotientAddGroup.mk x) = 0 := by
      rw [h0]
      rfl
    rwa [pairingSubQuotient_apply] at hx
  have hval : (y₁ - y₂).1 = 0 := hnd _ hpt
  rw [AddSubgroup.coe_sub] at hval
  exact Subtype.ext (sub_eq_zero.mp hval)

end OrthogonalAPI

/-! ### §2. The localization maps and their kernels (unconditional) -/

/-- The index type of the place family: the nonzero prime ideals
of `↥AbarSub`. Quantifying over all of them is the
conjugacy-invariant form of "every place of `K43`" (S3-6, §1). -/
abbrev PlacesIndex : Type := {𝔭 : Ideal ↥AbarSub // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}

/-- The **local `H¹` at the place `𝔭`**: continuous cohomology of
`E[3]` over the decomposition field's Galois group — S3-5's local
group, the one `SelPlaces` conditions on. (The local theory runs
at `galSubgroup (decompField 𝔭)`, which *contains*
`decompSubgroup 𝔭` — wall W-S3-6-1, inherited unchanged.) -/
abbrev LocalH1At (𝔭 : Ideal ↥AbarSub) : Type :=
  ↥(continuousCohomology 1 (E3TopRepSub (decompField 𝔭)))

/-- The **localization map** into the product of the local `H¹`'s
over all places: the middle map of the Poitou–Tate sequence at
the `H¹` spot, in the tree's place-wise form. (The classical
target is the *restricted* product with respect to the
unramified subgroups; the kernel computations below are
unaffected, since the Selmer and locally-trivial conditions are
pointwise. The restricted product itself is part of the walled
target — see the part report.) -/
noncomputable def locProd : ↥(continuousCohomology 1 E3TopRep) →+
    ∀ 𝔭 : PlacesIndex, LocalH1At 𝔭.1 :=
  AddMonoidHom.pi fun 𝔭 => resSub (decompField 𝔭.1)

theorem locProd_apply (c : ↥(continuousCohomology 1 E3TopRep))
    (𝔭 : PlacesIndex) : locProd c 𝔭 = resSub (decompField 𝔭.1) c :=
  AddMonoidHom.pi_apply _ _ _

/-- **The kernel of the localization map is exactly the place-wise
locally trivial classes** — the compact-support-style kernel of
the Poitou–Tate complex, in the tree's place-wise form. (Its
identification with Setting-A Sha, `shaIntermediateFields`, is
wall W-S3-6-2, unchanged by this part.) -/
theorem ker_locProd : AddMonoidHom.ker locProd = LocallyTrivialPlaces := by
  ext c
  rw [AddMonoidHom.mem_ker, mem_LocallyTrivialPlaces]
  constructor
  · intro h 𝔭 h𝔭 hne
    have e : locProd c ⟨𝔭, h𝔭, hne⟩ = 0 := by
      have h2 := congrFun h ⟨𝔭, h𝔭, hne⟩
      simpa using h2
    rwa [locProd_apply] at e
  · intro h
    funext 𝔭
    rw [locProd_apply]
    exact h 𝔭.1 𝔭.2.1 𝔭.2.2

/-- The **localization map to the local quotients**
`H¹_𝔭 ⧸ H¹_f,𝔭`: the map at the Selmer spot of the Poitou–Tate
sequence, whose kernel is the Selmer group. -/
noncomputable def locQuot : ↥(continuousCohomology 1 E3TopRep) →+
    ∀ 𝔭 : PlacesIndex, LocalH1At 𝔭.1 ⧸ H1fSub (decompField 𝔭.1) :=
  AddMonoidHom.pi fun 𝔭 =>
    (QuotientAddGroup.mk' _).comp (resSub (decompField 𝔭.1))

theorem locQuot_apply (c : ↥(continuousCohomology 1 E3TopRep))
    (𝔭 : PlacesIndex) :
    locQuot c 𝔭 =
      (QuotientAddGroup.mk' _) (resSub (decompField 𝔭.1) c) :=
  AddMonoidHom.pi_apply _ _ _

/-- **The kernel of the quotient localization is exactly the
place-wise Selmer group**: exactness at the Selmer spot of the
nine-term sequence, unconditionally. -/
theorem ker_locQuot : AddMonoidHom.ker locQuot = SelPlaces := by
  ext c
  rw [AddMonoidHom.mem_ker, mem_SelPlaces]
  constructor
  · intro h 𝔭 h𝔭 hne
    have e : locQuot c ⟨𝔭, h𝔭, hne⟩ = 0 := congrFun h ⟨𝔭, h𝔭, hne⟩
    have e2 : (QuotientAddGroup.mk' _) (resSub (decompField 𝔭) c) = 0 := e
    have e' : (QuotientAddGroup.mk (resSub (decompField 𝔭) c) :
        LocalH1At 𝔭 ⧸ H1fSub (decompField 𝔭)) = 0 := e2
    exact (QuotientAddGroup.eq_zero_iff _).mp e'
  · intro h
    funext 𝔭
    have e' : (QuotientAddGroup.mk (resSub (decompField 𝔭.1) c) :
        LocalH1At 𝔭.1 ⧸ H1fSub (decompField 𝔭.1)) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr (h 𝔭.1 𝔭.2.1 𝔭.2.2)
    have e2 : (QuotientAddGroup.mk' _) (resSub (decompField 𝔭.1) c) = 0 :=
      e'
    have e3 : locQuot c 𝔭 = 0 := e2
    exact e3

/-- The global Kummer image localizes trivially into the local
quotients: the composite `E(K) → H¹(G_K, E[3]) → ∏ H¹_𝔭 ⧸ H¹_f,𝔭`
is zero — exactness of the Selmer sequence at the `H¹` spot,
unconditionally. -/
theorem locQuot_comp_kummerDelta : locQuot.comp kummerDelta = 0 := by
  ext P 𝔭
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply, Pi.zero_apply,
    locQuot_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact kummerDelta_resSub_mem_H1fSub _ P

/-- **Exactness at the Selmer spot**, packaged: the sequence
`E(K) → H¹(G_K, E[3]) → ∏_𝔭 (H¹_𝔭 ⧸ H¹_f,𝔭)` has the place-wise
Selmer group as the exact kernel at `H¹`. This is the portion of
the Poitou–Tate sequence the tree proves unconditionally; the
next spot's exactness (the annihilator description of the image)
is the walled global content — see the part report. -/
theorem selmer_spot_exact :
    AddMonoidHom.ker locQuot = SelPlaces ∧ locQuot.comp kummerDelta = 0 :=
  ⟨ker_locQuot, locQuot_comp_kummerDelta⟩

/-- The **inertia localization outside `S`**: the product, over
the places above primes outside the finite set `S`, of the
restrictions to the inertia subgroups. -/
noncomputable def locInertiaOutside (S : Finset (Ideal OK43)) :
    ↥(continuousCohomology 1 E3TopRep) →+
      ∀ 𝔭 : {𝔭 : Ideal ↥AbarSub // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧
          𝔭.under OK43 ∉ S},
        ↥(continuousCohomology 1 (E3TopRepSubGen (inertiaSubgroupGen 𝔭.1))) :=
  AddMonoidHom.pi fun 𝔭 => resSubGen (inertiaSubgroupGen 𝔭.1)

theorem locInertiaOutside_apply (S : Finset (Ideal OK43))
    (c : ↥(continuousCohomology 1 E3TopRep))
    (𝔭 : {𝔭 : Ideal ↥AbarSub // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ 𝔭.under OK43 ∉ S}) :
    locInertiaOutside S c 𝔭 = resSubGen (inertiaSubgroupGen 𝔭.1) c :=
  AddMonoidHom.pi_apply _ _ _

/-- **S3-6's restricted-ramification group is the kernel of the
inertia localization outside `S`** — the compact-support
description of `H¹` with bounded ramification. (Finiteness of
this kernel is wall W-S3-6-5, unchanged.) -/
theorem ker_locInertiaOutside (S : Finset (Ideal OK43)) :
    AddMonoidHom.ker (locInertiaOutside S) = H1Restricted S := by
  ext c
  rw [AddMonoidHom.mem_ker, mem_H1Restricted]
  constructor
  · intro h 𝔭 h𝔭 hne hS
    have e : locInertiaOutside S c ⟨𝔭, h𝔭, hne, hS⟩ = 0 := by
      have h2 := congrFun h ⟨𝔭, h𝔭, hne, hS⟩
      simpa using h2
    rwa [locInertiaOutside_apply] at e
  · intro h
    funext 𝔭
    rw [locInertiaOutside_apply]
    exact h 𝔭.1 𝔭.2.1 𝔭.2.2.1 𝔭.2.2.2

/-- The inclusion of a subgroup `J ≤ H` of `G_K` into `↥H`, as a
continuous monoid homomorphism. -/
noncomputable def inclSub {J H : Subgroup (Field.absoluteGaloisGroup K43)}
    (h : J ≤ H) : ↥J →ₜ* ↥H where
  toFun σ := ⟨σ.1, h σ.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val _

theorem inclGen_comp_inclSub {J H : Subgroup (Field.absoluteGaloisGroup K43)}
    (h : J ≤ H) : (inclGen H).comp (inclSub h) = inclGen J := by
  ext σ
  rfl

/-- The restriction map `H¹(H, E[3]) → H¹(J, E[3])` for a subgroup
inclusion `J ≤ H` of subgroups of `G_K`, by the pin's
continuous-cohomology functoriality. **Defined, but its
factorization property is not proved** — see the registration
immediately below. -/
noncomputable def resSubGenGen {J H : Subgroup (Field.absoluteGaloisGroup K43)}
    (h : J ≤ H) :
    ↥(continuousCohomology 1 (E3TopRepSubGen H)) →+
      ↥(continuousCohomology 1 (E3TopRepSubGen J)) :=
  (ContinuousCohomology.map (inclSub h) (𝟙 _) 1).hom.toAddMonoidHom

/- **Registration — the unproved factorization (a pin-API
transport failure, not a mathematical gap).** The expected
statement is

  `resSubGen J = (resSubGenGen h).comp (resSubGen H)`
  for `h : J ≤ H`,

i.e. restriction from `G_K` to `J` factors as restriction to `H`
followed by restriction to `J`; and with it the two-step form of
the unramified condition at a prime `𝔭`,

  `c ∈ H1UnramifiedAt 𝔭 ↔
    resSubGenGen (inertiaSubgroupGen_le_decompSubgroup 𝔭)
      (resSubGen (decompSubgroup 𝔭) c) = 0`.

The only proof route at the pin is transporting
`ContinuousCohomology.map_comp` along
`inclGen_comp_inclSub : (inclGen H).comp (inclSub h) = inclGen J`.
That transport fails at the pin for a *formal* reason, verified
by direct attempts (race log): the coefficient morphism of
`map_comp`,
`(resFunctor ↑(inclSub h)).map (𝟙 _) ≫ 𝟙 _`, has a *type* that
depends on the composite group homomorphism
`(inclGen H).comp (inclSub h)`, so rewriting the composite inside
`map_comp`'s statement fails the dependent-motive check; and
every rewrite/simp/`erw` pattern-match against the coefficient
(including the `Functor.map_id` simplification of it) times out
at `whnf` over the `TopRep` category data. The statement is
therefore registered here, unproved, in the same species as
S3-6's torsion obstruction (termwise facts do not transport
through the pin's homology functor API). Nothing in this part
consumes it: the kernels of §2 are computed directly from the
one-step restrictions. -/

/-! ### §3. The dual Selmer group and the conditional assembly -/

/-- A **family of local pairings**: for every prime `𝔭` of
`↥AbarSub`, a biadditive `ZMod 3`-valued pairing on the local
`H¹` at `𝔭`. This is the *shape* of the local Tate pairing for
`E[3]` (cup product against the Weil pairing, followed by the
local invariant map `H²(K_𝔭, μ₃) ≅ ZMod 3`). No such family is
constructed in this tree: its existence is the content of local
Tate duality, absent at the pin (see the part report's wall). -/
abbrev PairingFamily : Type :=
  ∀ 𝔭 : Ideal ↥AbarSub, LocalH1At 𝔭 →+ LocalH1At 𝔭 →+ ZMod 3

/-- The **dual Selmer group** for a pairing family `β`: the
subgroup of `H¹(G_K, E[3])` of classes whose localization at
every place lies in the *orthogonal complement* of the local
condition. This is the Selmer group of the Cartier-dual module
with the dual (orthogonal) local conditions — at the level the
tree supports: the dual module `E[3]' = Hom(E[3], μ)` and its
Weil-pairing identification with `E[3]` do not exist in-tree, so
the dual Selmer group is built on the same `H¹` with orthogonal
conditions, and `β` is a hypothesis, not a construction. -/
def DualSelPlaces (β : PairingFamily) :
    AddSubgroup ↥(continuousCohomology 1 E3TopRep) where
  carrier := {c | ∀ 𝔭 : Ideal ↥AbarSub, 𝔭.IsPrime → 𝔭 ≠ ⊥ →
    resSub (decompField 𝔭) c ∈ orthSub (β 𝔭) (H1fSub (decompField 𝔭))}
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

theorem mem_DualSelPlaces {β : PairingFamily}
    {c : ↥(continuousCohomology 1 E3TopRep)} :
    c ∈ DualSelPlaces β ↔
      ∀ 𝔭 : Ideal ↥AbarSub, 𝔭.IsPrime → 𝔭 ≠ ⊥ →
        resSub (decompField 𝔭) c ∈ orthSub (β 𝔭) (H1fSub (decompField 𝔭)) :=
  Iff.rfl

/-- **Isotropy** of the local conditions under `β`: at every
place, `H¹_f` is contained in its own orthogonal complement.
Classically this is the local Tate duality statement that the
Kummer image is isotropic (a consequence of the local pairing's
properties at the decomposition group). A hypothesis here. -/
def IsotropicAt (β : PairingFamily) : Prop :=
  ∀ 𝔭 : Ideal ↥AbarSub, 𝔭.IsPrime → 𝔭 ≠ ⊥ →
    H1fSub (decompField 𝔭) ≤ orthSub (β 𝔭) (H1fSub (decompField 𝔭))

/-- **Maximality** of the local conditions under `β`: at every
place, the orthogonal complement of `H¹_f` is contained in
`H¹_f`. Classically this is the other half of
`H¹_f = (H¹_f)^⊥` in local Tate duality. A hypothesis here. -/
def MaximalAt (β : PairingFamily) : Prop :=
  ∀ 𝔭 : Ideal ↥AbarSub, 𝔭.IsPrime → 𝔭 ≠ ⊥ →
    orthSub (β 𝔭) (H1fSub (decompField 𝔭)) ≤ H1fSub (decompField 𝔭)

/-- **Nondegeneracy** of `β` at every place, both sides: the
local pairing detects every nonzero local class from the left
and from the right. Classically part of local Tate duality
(the pairing is perfect). A hypothesis here. -/
def NondegenerateAt (β : PairingFamily) : Prop :=
  ∀ 𝔭 : Ideal ↥AbarSub, 𝔭.IsPrime → 𝔭 ≠ ⊥ →
    (∀ x : LocalH1At 𝔭, (∀ y : LocalH1At 𝔭, β 𝔭 x y = 0) → x = 0) ∧
      (∀ y : LocalH1At 𝔭, (∀ x : LocalH1At 𝔭, β 𝔭 x y = 0) → y = 0)

/-- **The local Tate duality package** for `E[3]` over `K43`, as
a single named hypothesis: a pairing family that is isotropic,
maximal, and nondegenerate at every place, with finite local
`H¹`'s. This `Prop` is the exact statement whose proof is
missing (local Tate duality, absent at the pin in all degrees —
see the part report's wall, W-PT). It appears in this module
only as the hypothesis of conditional theorems, in the form of
Track A's `corankOneInput143a1` precedent: named, checkable,
unasserted. -/
def LocalDualityPackage (β : PairingFamily) : Prop :=
  IsotropicAt β ∧ MaximalAt β ∧ NondegenerateAt β ∧
    ∀ 𝔭 : Ideal ↥AbarSub, 𝔭.IsPrime → 𝔭 ≠ ⊥ → Finite (LocalH1At 𝔭)

/-- **Conditional (isotropy)**: the place-wise Selmer group is
contained in the dual Selmer group. -/
theorem SelPlaces_le_DualSelPlaces (β : PairingFamily)
    (h : IsotropicAt β) : SelPlaces ≤ DualSelPlaces β := by
  intro c hc 𝔭 h𝔭 hne
  exact h 𝔭 h𝔭 hne ((mem_SelPlaces.mp hc) 𝔭 h𝔭 hne)

/-- **Conditional (maximality)**: the dual Selmer group is
contained in the place-wise Selmer group. -/
theorem DualSelPlaces_le_SelPlaces (β : PairingFamily)
    (h : MaximalAt β) : DualSelPlaces β ≤ SelPlaces := by
  intro c hc 𝔭 h𝔭 hne
  exact h 𝔭 h𝔭 hne ((mem_DualSelPlaces.mp hc) 𝔭 h𝔭 hne)

/-- **Conditional (self-orthogonality)**: under isotropy and
maximality — the local duality identity `H¹_f = (H¹_f)^⊥` at
every place — the dual Selmer group *equals* the place-wise
Selmer group. This is the formal content of self-duality of
`E[3]` with self-dual local conditions, and the reason the
Poitou–Tate bound for `E[3]` is a bound on one group rather than
a relation between two. -/
theorem DualSelPlaces_eq_SelPlaces (β : PairingFamily)
    (hi : IsotropicAt β) (hm : MaximalAt β) :
    DualSelPlaces β = SelPlaces :=
  le_antisymm (DualSelPlaces_le_SelPlaces β hm)
    (SelPlaces_le_DualSelPlaces β hi)

/-- Finiteness passes to the quotient `ShaPlaces` (unconditional
lemma; S3-6's interface left this step to the consumer). -/
theorem finite_ShaPlaces_of_finite_SelPlaces [Finite ↥SelPlaces] :
    Finite ShaPlaces :=
  Finite.of_surjective (QuotientAddGroup.mk' rangeDeltaPlacesSub)
    (QuotientAddGroup.mk'_surjective _)

/-- **The finiteness transfer, conditional form**: under the
isotropy half of local duality, finiteness of the *dual* Selmer
group implies finiteness of the place-wise Selmer group. (What
supplies the dual finiteness is *not* duality itself: classically
it is the same restricted-ramification finiteness as W-S3-6-5,
applied to the dual conditions, or — for the bound K11 consumes —
the Euler-system argument. This theorem is the formal transfer,
with its exact input named.) -/
theorem finite_SelPlaces_of_finite_dual (β : PairingFamily)
    (h : IsotropicAt β) [Finite ↥(DualSelPlaces β)] :
    Finite ↥SelPlaces :=
  finite_of_le_addSubgroup (SelPlaces_le_DualSelPlaces β h)

/-- **Finiteness transfer to `ShaPlaces`**: under isotropy,
finiteness of the dual Selmer group implies finiteness of the
place-wise Sha candidate. -/
theorem finite_ShaPlaces_of_finite_dual (β : PairingFamily)
    (h : IsotropicAt β) [Finite ↥(DualSelPlaces β)] : Finite ShaPlaces := by
  haveI := finite_SelPlaces_of_finite_dual β h
  exact finite_ShaPlaces_of_finite_SelPlaces

/-- **Finiteness transfer to weak MW at `3`**: under isotropy,
finiteness of the dual Selmer group implies finiteness of
`E(K)/3E(K)` — the statement the weak-MW part's descent
assemblies (`fg_of_weakMW3`) consume. -/
theorem finite_EKmod3_of_finite_dual (β : PairingFamily)
    (h : IsotropicAt β) [Finite ↥(DualSelPlaces β)] :
    Finite (E143KPoints ⧸ D3) := by
  haveI := finite_SelPlaces_of_finite_dual β h
  exact finite_EKmod3_of_finite_SelPlaces

/-- **The packaged conditional**: under the full local duality
package for some pairing family `β`, finiteness of the dual
Selmer group implies finiteness of `ShaPlaces`. Only the
isotropy component is consumed by the transfer; the remaining
components (maximality, nondegeneracy, local finiteness) are
the parts of local Tate duality the *bound* (as opposed to this
transfer) consumes — see the part report. -/
theorem finite_ShaPlaces_of_localDuality (β : PairingFamily)
    (h : LocalDualityPackage β) [Finite ↥(DualSelPlaces β)] :
    Finite ShaPlaces :=
  finite_ShaPlaces_of_finite_dual β h.1

/-- **The local duality map at a place, injective form**
(conditional): under the duality package's isotropy and
maximality at `𝔭`, the induced pairing
`H¹_𝔭 ⧸ H¹_f,𝔭 → (H¹_f,𝔭)*` is injective — the injective half of
the local duality isomorphism at the Selmer condition. -/
theorem pairingQuotientAt_injective (β : PairingFamily)
    (𝔭 : Ideal ↥AbarSub) (h𝔭 : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥)
    (hi : IsotropicAt β) (hm : MaximalAt β) :
    Function.Injective
      (pairingQuotient (β 𝔭) (H1fSub (decompField 𝔭)) (hi 𝔭 h𝔭 hne)) :=
  pairingQuotient_injective _ _ _ (hm 𝔭 h𝔭 hne)

/-- **The other local duality map at a place, injective form**
(conditional): under isotropy and nondegeneracy at `𝔭`, the
induced pairing `H¹_f,𝔭 → (H¹_𝔭 ⧸ H¹_f,𝔭)*` is injective. -/
theorem pairingSubQuotientAt_injective (β : PairingFamily)
    (𝔭 : Ideal ↥AbarSub) (h𝔭 : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥)
    (hi : IsotropicAt β) (hnd : NondegenerateAt β) :
    Function.Injective
      (pairingSubQuotient (β 𝔭) (H1fSub (decompField 𝔭)) (hi 𝔭 h𝔭 hne)) :=
  pairingSubQuotient_injective _ _ _ (hnd 𝔭 h𝔭 hne).2

end Towers.BSD
