import Mathlib
import Towers.BSD.BSD_HMW_BC_GX2

/-!
# BSD_HMW_BC_GX3 — good-x construction, brick GX-3 of 5:
# CRT collision avoidance (THE CRUX)

Fired by David's word 2026-12-15 17:38 PST. Contents are
exactly the frozen GX-3 deliverable of
`GOODX-SCOPING-2026-12-15.md` §4: the good-x existential
itself — for the inertia fixed field
`F₀ := BSD_C2Gen_fixedField (BSD_C2_ramificationGroup 𝔓 0)`
and the prime `𝔓₀F := 𝔓.comap (algebraMap (𝓞 ↥F₀) (𝓞 L))`
below `𝔓`, some `x : 𝓞 ↥F₀` carries all three clauses:

1. primitivity: `Algebra.adjoin K {(algebraMap (𝓞 ↥F₀) ↥F₀) x} = ⊤`;
2. residue generation at `𝔓₀F` (B4 §0.3's quotient-algebra
   form, as C3α-1 landed it);
3. (α-eval): `aeval x (derivative (minpoly (𝓞 K) x)) ∉ 𝔓₀F`.

Route (the scoping's §2): prescribe the residues of `x` at
the finitely many primes of `𝓞 ↥F₀` above `𝔭` by CRT —
clause (2)'s generator at `𝔓₀F`, and at every other prime
`𝔔 | 𝔭` a residue avoiding the finitely many bad values
(the bad set at `𝔔` injects into the `κ(𝔭)`-embeddings
`κ(𝔔) ↪ κ(𝔓)`, whose count is `≤ f(𝔔|𝔭) < |κ(𝔔)|`) — then
force clause (1) inside the CRT coset by C3α-1's scalar-line
adjustment (`t ∈ 𝔭`, which lies in every prime above `𝔭`,
so no prescribed residue moves). Clause (3) is then read
off GX-2's collision identity: a collision at `𝔓` is an
embedding `ρ ≠ F₀.val` with `ρ(x) ≡ x (mod 𝔓)`; the
cross-prime collisions (`ρ⁻¹𝔓 ≠ 𝔓₀F`) are excluded by the
prescription at `ρ⁻¹𝔓`, and the same-prime collisions
(`ρ⁻¹𝔓 = 𝔓₀F`) are excluded by clause (2) (the induced
residue endomorphism fixes the generator, hence is the
identity) together with GX-1's `e(𝔓₀F|𝔭) = 1` (the
corrected automorphism lies in `G₀`, which fixes `F₀`
pointwise). No Kummer–Dedekind is used; no goodness is
inherited from C3α-1's `x` — the good `x` is constructed
here.

The avoidance is built once for an abstract intermediate
field `F` carrying the two inputs `F₀` provides (GX-1 §1's
`e = 1` and GX-1 §2.3's residue surjectivity at `𝔓`, plus
the fixed-field property of `G₀`), and specialised to
`F₀` in the deliverable.

No (α)-level and no (c)-level claim is made here: this is
GX-3 of 5, the good-x existential.

PIN: build-head tree, Lean / Mathlib **v4.12.0**.

## Caveats carried forward (printed, not absorbed)

* The instance-binder caveat from L1/T4/B4 stands: L3
  still owes the A3-basis localised algebra package. This
  module does not consume it; the localised algebra
  packages it needs over the intermediate field are
  installed locally from A2's landed plumbing (the three
  `attribute [local instance]` lines after the namespace
  opening), as in GX-1/GX-2/C3α-1.
* Budget `set_option` lines: disclosed at their sites if
  any are needed (T2 precedent); they raise only
  elaboration budgets, no statement is altered.

PORT NOTE (Route 1 S11, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim.
Repairs: (1) `FiniteDimensional.finrank` -> `Module.finrank`
(8 sites), `FiniteDimensional.finrank_pos` ->
`Module.finrank_pos`, `card_eq_pow_finrank` ->
`Module.card_eq_pow_finrank`; (2)
`NoZeroSMulDivisors.algebraMap_injective` ->
`FaithfulSMul.algebraMap_injective` (2 sites); (3)
`Nat.lt_two_pow` -> `Nat.lt_two_pow_self` (implicit argument
at this pin); (4) `Set.Infinite.exists_not_mem_finset` ->
`Set.Infinite.exists_notMem_finset`; (5)
`IntermediateField.adjoin_induction` in its new form
(C3Alpha1 (4) precedent) at two sites: explicit field
argument, `motive` in place of `p` (membership-carrying),
membership arguments added in the add/mul cases, the `neg`
case dropped (subsumed at this pin); (6)
`Algebra.adjoin_induction` in its new form at one site
(membership-carrying motive, hypothesis last, membership
arguments added); (7) in `BSD_GX3_badSet_card_le`, the
chosen proof `hρc c` (stated as a `BSD_GX3_embPrime` equation)
is recast once as `hρc'` with the unfolded comap type before
feeding `BSD_GX3_residueAlgHom`, so the pin's rewrite
matching sees the comap form (proof content unchanged); (8)
`IntermediateField.adjoin_simple_toSubalgebra_of_integral`
-> `IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic`
with the argument recast as `hint.isAlgebraic`. No statement
changed. Original header above carried verbatim.
-/

set_option linter.style.longLine false

open scoped NumberField nonZeroDivisors Pointwise Classical

namespace Towers.BSD

-- Disclosure (B4/C2d precedent): at this pin
-- `Ideal.Quotient.field` is not a global instance; installed
-- here as a local instance only.
attribute [local instance] Ideal.Quotient.field

-- Disclosure (A2/B4/C1 precedent): A2's ring-of-integers
-- plumbing theorems, installed as local instances of this
-- file only, so that the AKLB packages over intermediate
-- fields synthesise.
attribute [local instance] BSD_A2_isScalarTower_ringOfIntegers
attribute [local instance] BSD_A2_noZeroSMulDivisors_ringOfIntegers
attribute [local instance] BSD_A2_isIntegralClosure_ringOfIntegers

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L] [IsGalois K L]
variable {𝔭 : Ideal (𝓞 K)} [𝔭.IsMaximal] {𝔓 : Ideal (𝓞 L)} [𝔓.IsPrime]

/-! ### §1. The integral restriction of an embedding -/

/-- **GX-3 §1.1 — integrality transports along an
embedding:** if `b : 𝓞 ↥F` and `ρ : ↥F →ₐ[K] L`, then
`ρ (b : ↥F)` is integral over `ℤ` (the `isIntegral_algHom_iff`
transport GX-2 banked). -/
theorem BSD_GX3_isIntegral_map {F : IntermediateField K L} [NumberField ↥F]
    (ρ : ↥F →ₐ[K] L) (b : 𝓞 ↥F) : IsIntegral ℤ (ρ (b : ↥F)) :=
  (isIntegral_algHom_iff (ρ.restrictScalars ℤ) (RingHom.injective _)).mpr b.2

/- **GX-3 §1.2 — the integral restriction of an
embedding.** For `ρ : ↥F →ₐ[K] L`, the induced ring hom
`𝓞 ↥F →+* 𝓞 L`: on representatives it is `ρ` itself
(§1.3).
Budget disclosure (T2 precedent): the two `set_option`
lines below raise only elaboration budgets for this
declaration (subtype/structure synthesis at the abstract
intermediate field, as in C3α-1/GX-1); no statement is
altered. (Plain block comment: a doc comment cannot
precede `set_option … in` at this pin — GX-1 precedent.) -/
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
noncomputable def BSD_GX3_intMap {F : IntermediateField K L} [NumberField ↥F]
    (ρ : ↥F →ₐ[K] L) : 𝓞 ↥F →+* 𝓞 L where
  toFun b := ⟨ρ (b : ↥F), BSD_GX3_isIntegral_map ρ b⟩
  map_one' := Subtype.ext (show ρ ((1 : 𝓞 ↥F) : ↥F) = ((1 : 𝓞 L) : L) from map_one ρ)
  map_mul' a b := Subtype.ext
    (show ρ ((a : ↥F) * (b : ↥F)) = ρ (a : ↥F) * ρ (b : ↥F) from map_mul ρ _ _)
  map_zero' := Subtype.ext (show ρ ((0 : 𝓞 ↥F) : ↥F) = ((0 : 𝓞 L) : L) from map_zero ρ)
  map_add' a b := Subtype.ext
    (show ρ ((a : ↥F) + (b : ↥F)) = ρ (a : ↥F) + ρ (b : ↥F) from map_add ρ _ _)

/-- **GX-3 §1.3 — the integral restriction on
representatives:** coercing `BSD_GX3_intMap ρ b` to `L`
gives `ρ (b : ↥F)`. -/
theorem BSD_GX3_intMap_apply_coe {F : IntermediateField K L} [NumberField ↥F]
    (ρ : ↥F →ₐ[K] L) (b : 𝓞 ↥F) :
    ((BSD_GX3_intMap ρ b : 𝓞 L) : L) = ρ (b : ↥F) :=
  rfl

/-- **GX-3 §1.4 — the integral restriction is an
`𝓞 K`-algebra map on scalars:** it sends
`algebraMap (𝓞 K) (𝓞 ↥F) a` to `algebraMap (𝓞 K) (𝓞 L) a`. -/
theorem BSD_GX3_intMap_algebraMap {F : IntermediateField K L} [NumberField ↥F]
    (ρ : ↥F →ₐ[K] L) (a : 𝓞 K) :
    BSD_GX3_intMap ρ (algebraMap (𝓞 K) (𝓞 ↥F) a) = algebraMap (𝓞 K) (𝓞 L) a := by
  apply Subtype.ext
  show ρ (algebraMap (𝓞 K) ↥F a) = algebraMap (𝓞 K) L a
  rw [IsScalarTower.algebraMap_apply (𝓞 K) K ↥F a, ρ.commutes,
    ← IsScalarTower.algebraMap_apply (𝓞 K) K L a]

/-- **GX-3 §1.5 — the prime of `𝓞 ↥F` below `𝔓` along an
embedding:** `𝔓₀F` when `ρ` is the inclusion; in general
the comap of `𝔓` under the integral restriction. -/
noncomputable def BSD_GX3_embPrime {F : IntermediateField K L} [NumberField ↥F]
    (ρ : ↥F →ₐ[K] L) : Ideal (𝓞 ↥F) :=
  𝔓.comap (BSD_GX3_intMap ρ)

/-- **GX-3 §1.6 — the comap of the embedding prime to
`𝓞 K` is `𝔭`.** -/
theorem BSD_GX3_embPrime_comap {F : IntermediateField K L} [NumberField ↥F]
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) (ρ : ↥F →ₐ[K] L) :
    (BSD_GX3_embPrime (𝔓 := 𝔓) ρ).comap (algebraMap (𝓞 K) (𝓞 ↥F)) = 𝔭 := by
  have hcomp : (BSD_GX3_intMap ρ).comp (algebraMap (𝓞 K) (𝓞 ↥F))
      = algebraMap (𝓞 K) (𝓞 L) :=
    RingHom.ext fun a => BSD_GX3_intMap_algebraMap ρ a
  rw [BSD_GX3_embPrime, Ideal.comap_comap, hcomp, h𝔓𝔭]

/-- **GX-3 §1.7 — the embedding prime is nonzero.** -/
theorem BSD_GX3_embPrime_ne_bot {F : IntermediateField K L} [NumberField ↥F]
    (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    (ρ : ↥F →ₐ[K] L) : BSD_GX3_embPrime (𝔓 := 𝔓) ρ ≠ ⊥ := by
  intro hbot
  have h1 := BSD_GX3_embPrime_comap h𝔓𝔭 ρ
  rw [hbot] at h1
  have h2 : (⊥ : Ideal (𝓞 ↥F)).comap (algebraMap (𝓞 K) (𝓞 ↥F)) = ⊥ := by
    rw [Ideal.comap_bot_of_injective _
      (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 ↥F))]
  exact h𝔭0 (h2.symm.trans h1).symm

/-- **GX-3 §1.8 — the embedding prime lies above `𝔭`:**
it is a member of T1's prime set at `(K, ↥F)`. -/
theorem BSD_GX3_embPrime_mem_primesAbove {F : IntermediateField K L}
    [NumberField ↥F] (h𝔭0 : 𝔭 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) (ρ : ↥F →ₐ[K] L) :
    BSD_GX3_embPrime (𝔓 := 𝔓) ρ ∈ BSD_T1_primesAbove (L := ↥F) 𝔭 := by
  rw [BSD_T1_mem_primesAbove inferInstance h𝔭0]
  exact ⟨Ideal.IsPrime.comap _,
    BSD_GX3_embPrime_ne_bot h𝔭0 h𝔓𝔭 ρ,
    BSD_GX3_embPrime_comap h𝔓𝔭 ρ⟩

/-! ### §2. Residue maps along an embedding -/

/-- **GX-3 §2.1 — the residue map along an embedding.**
For `ρ : ↥F →ₐ[K] L` and a prime `𝔔` of `𝓞 ↥F` with
`𝔓.comap (BSD_GX3_intMap ρ) = 𝔔`, the induced ring hom
`𝓞 ↥F ⧸ 𝔔 →+* 𝓞 L ⧸ 𝔓`. -/
noncomputable def BSD_GX3_residueMapEmb {F : IntermediateField K L} [NumberField ↥F]
    (ρ : ↥F →ₐ[K] L) {𝔔 : Ideal (𝓞 ↥F)} (h𝔔 : 𝔓.comap (BSD_GX3_intMap ρ) = 𝔔) :
    (𝓞 ↥F ⧸ 𝔔) →+* (𝓞 L ⧸ 𝔓) :=
  Ideal.Quotient.lift 𝔔 ((Ideal.Quotient.mk 𝔓).comp (BSD_GX3_intMap ρ))
    (fun a ha => by
      have ha' : a ∈ 𝔓.comap (BSD_GX3_intMap ρ) := h𝔔.symm ▸ ha
      show Ideal.Quotient.mk 𝔓 (BSD_GX3_intMap ρ a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_comap.mp ha')

/-- **GX-3 §2.2 — the residue map on representatives.** -/
theorem BSD_GX3_residueMapEmb_mk {F : IntermediateField K L} [NumberField ↥F]
    (ρ : ↥F →ₐ[K] L) {𝔔 : Ideal (𝓞 ↥F)} (h𝔔 : 𝔓.comap (BSD_GX3_intMap ρ) = 𝔔)
    (b : 𝓞 ↥F) :
    BSD_GX3_residueMapEmb ρ h𝔔 (Ideal.Quotient.mk 𝔔 b)
      = Ideal.Quotient.mk 𝔓 (BSD_GX3_intMap ρ b) :=
  Ideal.Quotient.lift_mk _ _ _

/- **GX-3 §2.3 — the residue map as a `κ(𝔭)`-algebra
map,** for the B4 §0.3 quotient algebra structures on
both residue fields.
Budget disclosure (T2 precedent): the two `set_option`
lines below raise only elaboration budgets for this
declaration (quotient-algebra synthesis at the abstract
intermediate field, as in GX-1 §2); no statement is
altered. (Plain block comment: a doc comment cannot
precede `set_option … in` at this pin.) -/
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
noncomputable def BSD_GX3_residueAlgHom {F : IntermediateField K L} [NumberField ↥F]
    (ρ : ↥F →ₐ[K] L) {𝔔 : Ideal (𝓞 ↥F)} (h𝔔 : 𝔓.comap (BSD_GX3_intMap ρ) = 𝔔)
    (h𝔔𝔭 : 𝔔.comap (algebraMap (𝓞 K) (𝓞 ↥F)) = 𝔭)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) :
    @AlgHom (𝓞 K ⧸ 𝔭) (𝓞 ↥F ⧸ 𝔔) (𝓞 L ⧸ 𝔓) _ _ _
      (BSD_B4_algebraQuotientOfComapEq h𝔔𝔭) (BSD_B4_algebraQuotientOfComapEq h𝔓𝔭) :=
  @AlgHom.mk (𝓞 K ⧸ 𝔭) (𝓞 ↥F ⧸ 𝔔) (𝓞 L ⧸ 𝔓) _ _ _
    (BSD_B4_algebraQuotientOfComapEq h𝔔𝔭) (BSD_B4_algebraQuotientOfComapEq h𝔓𝔭)
    (BSD_GX3_residueMapEmb ρ h𝔔) (by
      intro r
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
      rw [BSD_B4_algebraMap_quotient_mk h𝔔𝔭 a, BSD_B4_algebraMap_quotient_mk h𝔓𝔭 a]
      show BSD_GX3_residueMapEmb ρ h𝔔 (Ideal.Quotient.mk 𝔔 (algebraMap (𝓞 K) (𝓞 ↥F) a))
          = Ideal.Quotient.mk 𝔓 (algebraMap (𝓞 K) (𝓞 L) a)
      rw [BSD_GX3_residueMapEmb_mk, BSD_GX3_intMap_algebraMap])

/-- **GX-3 §2.4 — the algebra map on representatives.** -/
theorem BSD_GX3_residueAlgHom_mk {F : IntermediateField K L} [NumberField ↥F]
    (ρ : ↥F →ₐ[K] L) {𝔔 : Ideal (𝓞 ↥F)} (h𝔔 : 𝔓.comap (BSD_GX3_intMap ρ) = 𝔔)
    (h𝔔𝔭 : 𝔔.comap (algebraMap (𝓞 K) (𝓞 ↥F)) = 𝔭)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) (b : 𝓞 ↥F) :
    BSD_GX3_residueAlgHom ρ h𝔔 h𝔔𝔭 h𝔓𝔭 (Ideal.Quotient.mk 𝔔 b)
      = Ideal.Quotient.mk 𝔓 (BSD_GX3_intMap ρ b) :=
  BSD_GX3_residueMapEmb_mk ρ h𝔔 b

/-- **GX-3 §2.5 — the integral restriction of the
inclusion is the algebra map.** -/
theorem BSD_GX3_intMap_val {F : IntermediateField K L} [NumberField ↥F] :
    BSD_GX3_intMap (F.val) = algebraMap (𝓞 ↥F) (𝓞 L) := by
  ext b
  rw [BSD_GX3_intMap_apply_coe]
  rfl

/-- **GX-3 §2.6 — the embedding prime of the inclusion
is the prime below `𝔓`:** `𝔓₀F`. -/
theorem BSD_GX3_embPrime_val {F : IntermediateField K L} [NumberField ↥F] :
    BSD_GX3_embPrime (𝔓 := 𝔓) (F.val) = 𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L)) := by
  rw [BSD_GX3_embPrime, BSD_GX3_intMap_val]

/-- **GX-3 §2.7 — the residue map of the inclusion is
C3α-1's residue hom.** -/
theorem BSD_GX3_residueMapEmb_val {F : IntermediateField K L} [NumberField ↥F]
    (h : 𝔓.comap (BSD_GX3_intMap (F.val))
      = 𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) :
    BSD_GX3_residueMapEmb (F.val) h = BSD_C3Alpha1_residueHom F := by
  apply Ideal.Quotient.ringHom_ext
  ext b
  show BSD_GX3_residueMapEmb (F.val) h (Ideal.Quotient.mk _ b)
      = BSD_C3Alpha1_residueHom F (Ideal.Quotient.mk _ b)
  rw [BSD_GX3_residueMapEmb_mk, BSD_C3Alpha1_residueHom_mk, BSD_GX3_intMap_val]

/-! ### §3. The counting: bad residues are few -/

/-- **GX-3 §3.1 — the bad set at a prime `𝔔`:** the
residue values `c` at `𝔔` for which some embedding
`ρ` with `BSD_GX3_embPrime ρ = 𝔔` collides with the
inclusion at `𝔓`, i.e. `ρ` sends a representative of
`c` to a representative of `θP` modulo `𝔓`. -/
noncomputable def BSD_GX3_badSet {F : IntermediateField K L} [NumberField ↥F]
    (θP : 𝓞 L ⧸ 𝔓) {𝔔 : Ideal (𝓞 ↥F)} (h𝔔0 : 𝔔 ≠ ⊥) : Finset (𝓞 ↥F ⧸ 𝔔) :=
  letI : Finite (𝓞 ↥F ⧸ 𝔔) := BSD_C3Alpha1_finite_quotient h𝔔0
  letI : Fintype (𝓞 ↥F ⧸ 𝔔) := Fintype.ofFinite _
  Finset.univ.filter (fun c => ∃ ρ : ↥F →ₐ[K] L, BSD_GX3_embPrime (𝔓 := 𝔓) ρ = 𝔔 ∧
    ∀ b : 𝓞 ↥F, Ideal.Quotient.mk 𝔔 b = c →
      Ideal.Quotient.mk 𝔓 (BSD_GX3_intMap ρ b) = θP)

/-- **GX-3 §3.2 — membership in the bad set.** -/
theorem BSD_GX3_mem_badSet {F : IntermediateField K L} [NumberField ↥F]
    (θP : 𝓞 L ⧸ 𝔓) {𝔔 : Ideal (𝓞 ↥F)} (h𝔔0 : 𝔔 ≠ ⊥) {c : 𝓞 ↥F ⧸ 𝔔} :
    c ∈ BSD_GX3_badSet θP h𝔔0 ↔ ∃ ρ : ↥F →ₐ[K] L, BSD_GX3_embPrime (𝔓 := 𝔓) ρ = 𝔔 ∧
      ∀ b : 𝓞 ↥F, Ideal.Quotient.mk 𝔔 b = c →
        Ideal.Quotient.mk 𝔓 (BSD_GX3_intMap ρ b) = θP := by
  simp [BSD_GX3_badSet]

/- **GX-3 §3.3 — residue embeddings are determined by
the image of a primitive element.**
Budget disclosure (T2 precedent): the two `set_option`
lines below raise only elaboration budgets for this
declaration (quotient-algebra synthesis at the abstract
intermediate field, as in §2.3); no statement is
altered. (Plain block comment: a doc comment cannot
precede `set_option … in` at this pin.) -/
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
theorem BSD_GX3_algHom_ext_primitive {F : IntermediateField K L} [NumberField ↥F]
    (h𝔓0 : 𝔓 ≠ ⊥) (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    {𝔔 : Ideal (𝓞 ↥F)} [𝔔.IsMaximal] (h𝔔𝔭 : 𝔔.comap (algebraMap (𝓞 K) (𝓞 ↥F)) = 𝔭)
    {β : 𝓞 ↥F ⧸ 𝔔}
    (hβ : @IntermediateField.adjoin (𝓞 K ⧸ 𝔭) _ (𝓞 ↥F ⧸ 𝔔) _
      (BSD_B4_algebraQuotientOfComapEq h𝔔𝔭) {β} = ⊤)
    {φ ψ : @AlgHom (𝓞 K ⧸ 𝔭) (𝓞 ↥F ⧸ 𝔔) (𝓞 L ⧸ 𝔓) _ _ _
      (BSD_B4_algebraQuotientOfComapEq h𝔔𝔭) (BSD_B4_algebraQuotientOfComapEq h𝔓𝔭)}
    (h : φ β = ψ β) : φ = ψ := by
  haveI : 𝔓.IsMaximal := Ideal.IsPrime.isMaximal inferInstance h𝔓0
  letI := BSD_B4_algebraQuotientOfComapEq h𝔔𝔭
  letI := BSD_B4_algebraQuotientOfComapEq h𝔓𝔭
  apply AlgHom.ext
  intro x
  have hx : x ∈ @IntermediateField.adjoin (𝓞 K ⧸ 𝔭) _ (𝓞 ↥F ⧸ 𝔔) _
      (BSD_B4_algebraQuotientOfComapEq h𝔔𝔭) {β} := by rw [hβ]; trivial
  exact IntermediateField.adjoin_induction (𝓞 K ⧸ 𝔭) (motive := fun z _ => φ z = ψ z)
    (fun z hz => by
      rw [Set.mem_singleton_iff] at hz
      rw [hz]; exact h)
    (fun r => by
      show φ (algebraMap (𝓞 K ⧸ 𝔭) (𝓞 ↥F ⧸ 𝔔) r) = ψ (algebraMap (𝓞 K ⧸ 𝔭) (𝓞 ↥F ⧸ 𝔔) r)
      rw [φ.commutes, ψ.commutes])
    (fun a b _ _ ha hb => by
      show φ (a + b) = ψ (a + b)
      rw [map_add, map_add, show φ a = ψ a from ha, show φ b = ψ b from hb])
    (fun a _ ha => by
      show φ a⁻¹ = ψ a⁻¹
      rw [map_inv₀, map_inv₀, show φ a = ψ a from ha])
    (fun a b _ _ ha hb => by
      show φ (a * b) = ψ (a * b)
      rw [map_mul, map_mul, show φ a = ψ a from ha, show φ b = ψ b from hb])
    hx

/- **GX-3 §3.4 — the number of residue embeddings is
at most the residue degree.** The embeddings are
determined by the image of a primitive element
(§3.3), that image is a root of the minimal polynomial,
and roots are at most the degree, which is at most
the residue degree `f(𝔔|𝔭)`.
Budget disclosure (T2 precedent): the two `set_option`
lines below raise only elaboration budgets for this
declaration (quotient-algebra synthesis at the abstract
intermediate field, as in §2.3/§3.3); no statement is
altered. (Plain block comment: a doc comment cannot
precede `set_option … in` at this pin.) -/
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
theorem BSD_GX3_card_algHom_le {F : IntermediateField K L} [NumberField ↥F]
    (h𝔓0 : 𝔓 ≠ ⊥) (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    {𝔔 : Ideal (𝓞 ↥F)} [𝔔.IsMaximal] (h𝔔𝔭 : 𝔔.comap (algebraMap (𝓞 K) (𝓞 ↥F)) = 𝔭)
    (h𝔔0 : 𝔔 ≠ ⊥) :
    Nat.card (@AlgHom (𝓞 K ⧸ 𝔭) (𝓞 ↥F ⧸ 𝔔) (𝓞 L ⧸ 𝔓) _ _ _
      (BSD_B4_algebraQuotientOfComapEq h𝔔𝔭) (BSD_B4_algebraQuotientOfComapEq h𝔓𝔭))
    ≤ @Module.finrank (𝓞 K ⧸ 𝔭) (𝓞 ↥F ⧸ 𝔔) _ _
        (@Algebra.toModule (𝓞 K ⧸ 𝔭) (𝓞 ↥F ⧸ 𝔔) _ _ (BSD_B4_algebraQuotientOfComapEq h𝔔𝔭)) := by
  haveI : 𝔓.IsMaximal := Ideal.IsPrime.isMaximal inferInstance h𝔓0
  haveI : Finite (𝓞 ↥F ⧸ 𝔔) := BSD_C3Alpha1_finite_quotient h𝔔0
  haveI : Fintype (𝓞 ↥F ⧸ 𝔔) := Fintype.ofFinite _
  letI := BSD_B4_algebraQuotientOfComapEq h𝔔𝔭
  letI := BSD_B4_algebraQuotientOfComapEq h𝔓𝔭
  haveI : Module.Finite (𝓞 K ⧸ 𝔭) (𝓞 ↥F ⧸ 𝔔) :=
    Module.finite_def.2 ⟨Finset.univ, by
      rw [Finset.coe_univ]; exact Submodule.span_univ⟩
  obtain ⟨β, hβ⟩ := Field.exists_primitive_element_of_finite_top (𝓞 K ⧸ 𝔭) (𝓞 ↥F ⧸ 𝔔)
  have hΦ : ∀ φ : (𝓞 ↥F ⧸ 𝔔) →ₐ[𝓞 K ⧸ 𝔭] (𝓞 L ⧸ 𝔓),
      φ β ∈ (minpoly (𝓞 K ⧸ 𝔭) β).aroots (𝓞 L ⧸ 𝔓) := by
    intro φ
    rw [Polynomial.mem_aroots]
    refine ⟨minpoly.ne_zero_of_finite _ _, ?_⟩
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have hinj : Function.Injective
      (fun φ : (𝓞 ↥F ⧸ 𝔔) →ₐ[𝓞 K ⧸ 𝔭] (𝓞 L ⧸ 𝔓) => φ β) :=
    fun φ ψ h => BSD_GX3_algHom_ext_primitive h𝔓0 h𝔓𝔭 h𝔔𝔭 hβ h
  calc Nat.card ((𝓞 ↥F ⧸ 𝔔) →ₐ[𝓞 K ⧸ 𝔭] (𝓞 L ⧸ 𝔓))
      = Fintype.card ((𝓞 ↥F ⧸ 𝔔) →ₐ[𝓞 K ⧸ 𝔭] (𝓞 L ⧸ 𝔓)) := Nat.card_eq_fintype_card
    _ ≤ ((minpoly (𝓞 K ⧸ 𝔭) β).aroots (𝓞 L ⧸ 𝔓)).toFinset.card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_le_of_injective
          (fun φ => ⟨φ β, Multiset.mem_toFinset.2 (hΦ φ)⟩)
          (fun φ ψ h => hinj (Subtype.ext_iff.1 h))
    _ ≤ (minpoly (𝓞 K ⧸ 𝔭) β).natDegree := by
        refine le_trans (Multiset.toFinset_card_le _) ?_
        show Multiset.card ((minpoly (𝓞 K ⧸ 𝔭) β).map
            (algebraMap (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓))).roots ≤ _
        refine le_trans (Polynomial.card_roots' _) ?_
        rw [Polynomial.natDegree_map]
    _ ≤ Module.finrank (𝓞 K ⧸ 𝔭) (𝓞 ↥F ⧸ 𝔔) := minpoly.natDegree_le β

/- **GX-3 §3.5 — the bad set is at most the residue
degree.** Each bad value chooses a colliding
embedding; distinct bad values give distinct residue
embeddings, since a residue embedding is injective
and sends both chosen representatives to `θP`.
Budget disclosure (T2 precedent): the two `set_option`
lines below raise only elaboration budgets for this
declaration (quotient-algebra synthesis at the abstract
intermediate field, as in §2.3/§3.3); no statement is
altered. (Plain block comment: a doc comment cannot
precede `set_option … in` at this pin.) -/
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
theorem BSD_GX3_badSet_card_le {F : IntermediateField K L} [NumberField ↥F]
    (h𝔓0 : 𝔓 ≠ ⊥) (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    (θP : 𝓞 L ⧸ 𝔓)
    {𝔔 : Ideal (𝓞 ↥F)} [𝔔.IsMaximal] (h𝔔𝔭 : 𝔔.comap (algebraMap (𝓞 K) (𝓞 ↥F)) = 𝔭)
    (h𝔔0 : 𝔔 ≠ ⊥) :
    (BSD_GX3_badSet θP h𝔔0).card
    ≤ @Module.finrank (𝓞 K ⧸ 𝔭) (𝓞 ↥F ⧸ 𝔔) _ _
        (@Algebra.toModule (𝓞 K ⧸ 𝔭) (𝓞 ↥F ⧸ 𝔔) _ _ (BSD_B4_algebraQuotientOfComapEq h𝔔𝔭)) := by
  haveI : 𝔓.IsMaximal := Ideal.IsPrime.isMaximal inferInstance h𝔓0
  haveI : Finite (𝓞 ↥F ⧸ 𝔔) := BSD_C3Alpha1_finite_quotient h𝔔0
  haveI : Fintype (𝓞 ↥F ⧸ 𝔔) := Fintype.ofFinite _
  letI := BSD_B4_algebraQuotientOfComapEq h𝔔𝔭
  letI := BSD_B4_algebraQuotientOfComapEq h𝔓𝔭
  haveI : Module.Finite (𝓞 K ⧸ 𝔭) (𝓞 ↥F ⧸ 𝔔) :=
    Module.finite_def.2 ⟨Finset.univ, by
      rw [Finset.coe_univ]; exact Submodule.span_univ⟩
  have key : ∀ c : ↥(BSD_GX3_badSet θP h𝔔0), ∃ ρ : ↥F →ₐ[K] L,
      BSD_GX3_embPrime (𝔓 := 𝔓) ρ = 𝔔 ∧ ∀ b : 𝓞 ↥F,
        Ideal.Quotient.mk 𝔔 b = c.1 → Ideal.Quotient.mk 𝔓 (BSD_GX3_intMap ρ b) = θP :=
    fun c => (BSD_GX3_mem_badSet θP h𝔔0).1 c.2
  choose ρc hρc hbad using key
  have hρc' : ∀ c : ↥(BSD_GX3_badSet θP h𝔔0), 𝔓.comap (BSD_GX3_intMap (ρc c)) = 𝔔 :=
    fun c => hρc c
  let Φ : ↥(BSD_GX3_badSet θP h𝔔0) → (𝓞 ↥F ⧸ 𝔔) →ₐ[𝓞 K ⧸ 𝔭] (𝓞 L ⧸ 𝔓) :=
    fun c => BSD_GX3_residueAlgHom (ρc c) (hρc' c) h𝔔𝔭 h𝔓𝔭
  have hΦinj : Function.Injective Φ := by
    intro c c' hcc'
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective c.1
    obtain ⟨b', hb'⟩ := Ideal.Quotient.mk_surjective c'.1
    have e1 : Φ c (Ideal.Quotient.mk 𝔔 b) = θP := by
      show BSD_GX3_residueAlgHom (ρc c) (hρc' c) h𝔔𝔭 h𝔓𝔭 (Ideal.Quotient.mk 𝔔 b) = θP
      rw [BSD_GX3_residueAlgHom_mk]
      exact hbad c b hb
    have e2 : Φ c' (Ideal.Quotient.mk 𝔔 b') = θP := by
      show BSD_GX3_residueAlgHom (ρc c') (hρc' c') h𝔔𝔭 h𝔓𝔭 (Ideal.Quotient.mk 𝔔 b') = θP
      rw [BSD_GX3_residueAlgHom_mk]
      exact hbad c' b' hb'
    have e3 : Φ c (Ideal.Quotient.mk 𝔔 b') = θP := by
      rw [hcc']; exact e2
    have hinj : Function.Injective (Φ c) := RingHom.injective (Φ c).toRingHom
    have hbb : Ideal.Quotient.mk 𝔔 b = Ideal.Quotient.mk 𝔔 b' :=
      hinj (e1.trans e3.symm)
    exact Subtype.ext (hb.symm.trans (hbb.trans hb'))
  calc (BSD_GX3_badSet θP h𝔔0).card = Nat.card ↥(BSD_GX3_badSet θP h𝔔0) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ Nat.card ((𝓞 ↥F ⧸ 𝔔) →ₐ[𝓞 K ⧸ 𝔭] (𝓞 L ⧸ 𝔓)) :=
        Nat.card_le_card_of_injective Φ hΦinj
    _ ≤ @Module.finrank (𝓞 K ⧸ 𝔭) (𝓞 ↥F ⧸ 𝔔) _ _
          (@Algebra.toModule (𝓞 K ⧸ 𝔭) (𝓞 ↥F ⧸ 𝔔) _ _ (BSD_B4_algebraQuotientOfComapEq h𝔔𝔭)) :=
        BSD_GX3_card_algHom_le h𝔓0 h𝔓𝔭 h𝔔𝔭 h𝔔0

/- **GX-3 §3.6 — a good residue exists at every prime
above `𝔭`:** the bad set has at most `f` elements and
the residue field has `q ^ f > f`.
Budget disclosure (T2 precedent): the two `set_option`
lines below raise only elaboration budgets for this
declaration (quotient-algebra synthesis at the abstract
intermediate field, as in §2.3/§3.3); no statement is
altered. (Plain block comment: a doc comment cannot
precede `set_option … in` at this pin.) -/
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
theorem BSD_GX3_exists_not_bad {F : IntermediateField K L} [NumberField ↥F]
    (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥) (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    (θP : 𝓞 L ⧸ 𝔓)
    {𝔔 : Ideal (𝓞 ↥F)} [𝔔.IsMaximal] (h𝔔𝔭 : 𝔔.comap (algebraMap (𝓞 K) (𝓞 ↥F)) = 𝔭)
    (h𝔔0 : 𝔔 ≠ ⊥) :
    ∃ c : 𝓞 ↥F ⧸ 𝔔, c ∉ BSD_GX3_badSet θP h𝔔0 := by
  classical
  haveI : 𝔓.IsMaximal := Ideal.IsPrime.isMaximal inferInstance h𝔓0
  haveI : Finite (𝓞 ↥F ⧸ 𝔔) := BSD_C3Alpha1_finite_quotient h𝔔0
  haveI : Fintype (𝓞 ↥F ⧸ 𝔔) := Fintype.ofFinite _
  haveI : Finite (𝓞 K ⧸ 𝔭) := BSD_B4_finite_quotient h𝔭0
  haveI : Fintype (𝓞 K ⧸ 𝔭) := Fintype.ofFinite _
  letI := BSD_B4_algebraQuotientOfComapEq h𝔔𝔭
  letI := BSD_B4_algebraQuotientOfComapEq h𝔓𝔭
  haveI : Module.Finite (𝓞 K ⧸ 𝔭) (𝓞 ↥F ⧸ 𝔔) :=
    Module.finite_def.2 ⟨Finset.univ, by
      rw [Finset.coe_univ]; exact Submodule.span_univ⟩
  by_contra hcon
  push_neg at hcon
  have huniv : BSD_GX3_badSet θP h𝔔0 = Finset.univ := Finset.eq_univ_of_forall hcon
  have hcard := BSD_GX3_badSet_card_le h𝔓0 h𝔓𝔭 θP h𝔔𝔭 h𝔔0
  rw [huniv, Finset.card_univ] at hcard
  have hq : Fintype.card (𝓞 ↥F ⧸ 𝔔)
      = (Fintype.card (𝓞 K ⧸ 𝔭)) ^ (Module.finrank (𝓞 K ⧸ 𝔭) (𝓞 ↥F ⧸ 𝔔)) :=
    Module.card_eq_pow_finrank
  have hfpos : 0 < Module.finrank (𝓞 K ⧸ 𝔭) (𝓞 ↥F ⧸ 𝔔) :=
    Module.finrank_pos
  have hq2 : 2 ≤ Fintype.card (𝓞 K ⧸ 𝔭) := by
    have hpair : ({0, 1} : Finset (𝓞 K ⧸ 𝔭)).card = 2 :=
      Finset.card_pair zero_ne_one
    calc 2 = ({0, 1} : Finset (𝓞 K ⧸ 𝔭)).card := hpair.symm
      _ ≤ Fintype.card (𝓞 K ⧸ 𝔭) := by
          rw [← Finset.card_univ]
          exact Finset.card_le_card (Finset.subset_univ _)
  have hlt : Module.finrank (𝓞 K ⧸ 𝔭) (𝓞 ↥F ⧸ 𝔔)
      < (Fintype.card (𝓞 K ⧸ 𝔭)) ^ (Module.finrank (𝓞 K ⧸ 𝔭) (𝓞 ↥F ⧸ 𝔔)) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hq2 _)
  rw [hq] at hcard
  exact (lt_irrefl _ (lt_of_lt_of_le hlt hcard)).elim

/-! ### §4. The CRT prescription -/

/- **GX-3 §4 — CRT collision avoidance.** Given `y`
satisfying clause (2) at `𝔓₀F`, there is an `x₀`
congruent to `y` at `𝔓₀F` whose residue at every
other prime `𝔔` above `𝔭` is prescribed to be a good
value (§3.6): for every embedding `ρ` with
`BSD_GX3_embPrime ρ = 𝔔 ≠ 𝔓₀F`, `ρ` does not collide
with the inclusion at `x₀`.
Budget disclosure (T2 precedent): the two `set_option`
lines below raise only elaboration budgets for this
declaration (quotient-algebra synthesis at the abstract
intermediate field, as in §2.3/§3.3); no statement is
altered. (Plain block comment: a doc comment cannot
precede `set_option … in` at this pin.) -/
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
theorem BSD_GX3_crt {F : IntermediateField K L} [NumberField ↥F]
    (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    (y : 𝓞 ↥F)
    (hy2 : @Algebra.adjoin (𝓞 K ⧸ 𝔭)
      (𝓞 ↥F ⧸ 𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) _ _
      (BSD_B4_algebraQuotientOfComapEq (BSD_C3Alpha1_comap_inertiaPrime h𝔓𝔭))
      {Ideal.Quotient.mk _ y} = ⊤) :
    ∃ x₀ : 𝓞 ↥F,
      Ideal.Quotient.mk (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) x₀
        = Ideal.Quotient.mk (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) y ∧
      (∀ 𝔔 : Ideal (𝓞 ↥F), 𝔔 ∈ BSD_T1_primesAbove (L := ↥F) 𝔭 →
        𝔔 ≠ 𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L)) →
        ∀ ρ : ↥F →ₐ[K] L, BSD_GX3_embPrime (𝔓 := 𝔓) ρ = 𝔔 →
          Ideal.Quotient.mk 𝔓 (BSD_GX3_intMap ρ x₀)
            ≠ BSD_C3Alpha1_residueHom F
              (Ideal.Quotient.mk (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) y)) := by
  classical
  haveI : 𝔓.IsMaximal := Ideal.IsPrime.isMaximal inferInstance h𝔓0
  set S := BSD_T1_primesAbove (L := ↥F) 𝔭 with hS
  set θP := BSD_C3Alpha1_residueHom F
    (Ideal.Quotient.mk (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) y) with hθP
  -- the good residue at each prime of `S`, by §3.6
  have good : ∀ 𝔔 : ↥S, ∃ c : 𝓞 ↥F ⧸ 𝔔.1,
      c ∉ BSD_GX3_badSet θP ((BSD_T1_mem_primesAbove inferInstance h𝔭0).1 𝔔.2).2.1 := by
    intro 𝔔
    obtain ⟨hprime, h0, hcomap⟩ := (BSD_T1_mem_primesAbove inferInstance h𝔭0).1 𝔔.2
    haveI : 𝔔.1.IsMaximal := hprime.isMaximal h0
    exact BSD_GX3_exists_not_bad h𝔭0 h𝔓0 h𝔓𝔭 θP hcomap h0
  let gc : ∀ 𝔔 : ↥S, 𝓞 ↥F ⧸ 𝔔.1 := fun 𝔔 => Classical.choose (good 𝔔)
  have hgc : ∀ 𝔔 : ↥S, gc 𝔔 ∉ BSD_GX3_badSet θP
      ((BSD_T1_mem_primesAbove inferInstance h𝔭0).1 𝔔.2).2.1 :=
    fun 𝔔 => Classical.choose_spec (good 𝔔)
  -- a lift of each good residue
  have lift : ∀ 𝔔 : ↥S, ∃ z : 𝓞 ↥F, Ideal.Quotient.mk 𝔔.1 z = gc 𝔔 :=
    fun 𝔔 => Ideal.Quotient.mk_surjective _
  let gz : ∀ 𝔔 : ↥S, 𝓞 ↥F := fun 𝔔 => Classical.choose (lift 𝔔)
  have hgz : ∀ 𝔔 : ↥S, Ideal.Quotient.mk 𝔔.1 (gz 𝔔) = gc 𝔔 :=
    fun 𝔔 => Classical.choose_spec (lift 𝔔)
  -- pairwise coprimality on `S`
  have hpair : Pairwise fun i j : ↥S =>
      IsCoprime (i : Ideal (𝓞 ↥F)) (j : Ideal (𝓞 ↥F)) := by
    intro i j hij
    obtain ⟨hpi, hi0, _⟩ := (BSD_T1_mem_primesAbove inferInstance h𝔭0).1 i.2
    obtain ⟨hpj, hj0, _⟩ := (BSD_T1_mem_primesAbove inferInstance h𝔭0).1 j.2
    exact Ideal.isCoprime_iff_sup_eq.2
      (Ideal.IsMaximal.coprime_of_ne (hpi.isMaximal hi0) (hpj.isMaximal hj0)
        (fun hh => hij (Subtype.ext hh)))
  -- the prescription: `y` at `𝔓₀F`, the good lift elsewhere
  have hP0mem : 𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L)) ∈ S := by
    rw [hS, BSD_T1_mem_primesAbove inferInstance h𝔭0]
    exact ⟨inferInstance, BSD_C3Alpha1_inertiaPrime_ne_bot h𝔭0 h𝔓𝔭,
      BSD_C3Alpha1_comap_inertiaPrime h𝔓𝔭⟩
  let presc : ↥S → 𝓞 ↥F :=
    fun 𝔔 => if 𝔔.1 = 𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L)) then y else gz 𝔔
  obtain ⟨x₀, hx₀⟩ := Ideal.exists_forall_sub_mem_ideal hpair presc
  refine ⟨x₀, ?_, ?_⟩
  · -- congruence at `𝔓₀F`, hence clause (2) transfers
    have h1 := hx₀ ⟨𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L)), hP0mem⟩
    have hpresc : presc ⟨𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L)), hP0mem⟩ = y :=
      dif_pos rfl
    rw [hpresc] at h1
    exact (Ideal.Quotient.eq).2 h1
  · -- cross-prime collision-freeness
    intro 𝔔 h𝔔mem h𝔔ne ρ hρ
    obtain ⟨hprime, h0, hcomap⟩ := (BSD_T1_mem_primesAbove inferInstance h𝔭0).1 h𝔔mem
    haveI : 𝔔.IsMaximal := hprime.isMaximal h0
    set 𝔔e : ↥S := ⟨𝔔, h𝔔mem⟩ with h𝔔e
    have h1 := hx₀ 𝔔e
    have hpresc : presc 𝔔e = gz 𝔔e := dif_neg h𝔔ne
    rw [hpresc] at h1
    -- `x₀` and the good lift agree under `ρ` at `𝔓`
    have hkey : Ideal.Quotient.mk 𝔓 (BSD_GX3_intMap ρ x₀)
        = Ideal.Quotient.mk 𝔓 (BSD_GX3_intMap ρ (gz 𝔔e)) := by
      have hmem : x₀ - gz 𝔔e ∈ 𝔓.comap (BSD_GX3_intMap ρ) := by
        have h' : x₀ - gz 𝔔e ∈ BSD_GX3_embPrime (𝔓 := 𝔓) ρ := by
          rw [hρ]; exact h1
        exact h'
      have hmem2 : BSD_GX3_intMap ρ (x₀ - gz 𝔔e) ∈ 𝔓 := Ideal.mem_comap.mp hmem
      rw [map_sub] at hmem2
      exact (Ideal.Quotient.eq).2 hmem2
    intro hcoll
    -- so the good value at `𝔔` would be bad — contradiction
    apply hgc 𝔔e
    rw [BSD_GX3_mem_badSet]
    refine ⟨ρ, hρ, fun b hb => ?_⟩
    have hbg : b - gz 𝔔e ∈ 𝔔 := by
      have e1 : Ideal.Quotient.mk 𝔔 b = Ideal.Quotient.mk 𝔔 (gz 𝔔e) :=
        hb.trans (hgz 𝔔e).symm
      exact (Ideal.Quotient.eq).1 e1
    have hmem : b - gz 𝔔e ∈ 𝔓.comap (BSD_GX3_intMap ρ) := by
      have h' : b - gz 𝔔e ∈ BSD_GX3_embPrime (𝔓 := 𝔓) ρ := by
        rw [hρ]; exact hbg
      exact h'
    have hmem2 : BSD_GX3_intMap ρ (b - gz 𝔔e) ∈ 𝔓 := Ideal.mem_comap.mp hmem
    rw [map_sub] at hmem2
    have e2 : Ideal.Quotient.mk 𝔓 (BSD_GX3_intMap ρ b)
        = Ideal.Quotient.mk 𝔓 (BSD_GX3_intMap ρ (gz 𝔔e)) :=
      (Ideal.Quotient.eq).2 hmem2
    rw [e2, ← hkey]
    exact hcoll

/-! ### §5. The adjustment at the inertia fixed field -/

/- **GX-3 §5 — the adjustment device, replayed at the
§4 element.** This is C3α-1 §3.2's device
(`BSD_C3Alpha1_adjusted_at_fixedField`) replayed with
its internal residue generator replaced by the §4
element `y` (only `y`'s clause (2) is consumed, exactly
as the device consumes its generator's clause (2));
the produced element is exposed in the form
`x = y + algebraMap (𝓞 K) (𝓞 ↥F₀) t * w` with
`t ∈ 𝔭`, which §6 consumes for the cross-prime
congruences.
Budget disclosure (T2 precedent): the two `set_option`
lines below raise only elaboration budgets for this
declaration; no statement is altered. (Plain block
comment: a doc comment cannot precede `set_option … in`
at this pin.) -/
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
theorem BSD_GX3_adjust (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    (y : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
    (hy2 : @Algebra.adjoin (𝓞 K ⧸ 𝔭)
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) ⧸
        𝔓.comap (algebraMap
          (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L)))
      _ _
      (BSD_B4_algebraQuotientOfComapEq (BSD_C3Alpha1_comap_inertiaPrime h𝔓𝔭))
      {Ideal.Quotient.mk _ y} = ⊤) :
    ∃ x : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)),
      ∃ t : 𝓞 K, t ∈ 𝔭 ∧
        ∃ w : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)),
          x = y + algebraMap (𝓞 K)
              (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) t * w ∧
            Algebra.adjoin K
                {algebraMap
                  (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
                  ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) x} = ⊤ ∧
              @Algebra.adjoin (𝓞 K ⧸ 𝔭)
                (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) ⧸
                  𝔓.comap (algebraMap
                    (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L)))
                _ _
                (BSD_B4_algebraQuotientOfComapEq (BSD_C3Alpha1_comap_inertiaPrime h𝔓𝔭))
                {Ideal.Quotient.mk _ x} = ⊤ := by
  haveI : NumberField ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) :=
    { to_charZero := inferInstance,
      to_finiteDimensional := FiniteDimensional.trans ℚ K _ }
  haveI : IsScalarTower (𝓞 K)
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
      (𝓞 L) :=
    IsScalarTower.of_algebraMap_eq (fun x => by
      apply Subtype.ext
      show algebraMap ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L
          (algebraMap K ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 0)) (x : K))
        = algebraMap K L (x : K)
      rw [← IsScalarTower.algebraMap_apply K
        ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L])
  haveI : IsScalarTower (𝓞 K)
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) L :=
    IsScalarTower.of_algebraMap_eq (fun x => by
      have e1 : algebraMap (𝓞 K) L x = ((algebraMap (𝓞 K) (𝓞 L) x : 𝓞 L) : L) :=
        IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L x
      have e2 : algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) L
            (algebraMap (𝓞 K)
              (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) x)
          = ((algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
              (𝓞 L) (algebraMap (𝓞 K)
                (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) x) : 𝓞 L) : L) :=
        IsScalarTower.algebraMap_apply
          (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L) L _
      rw [e1, e2, ← IsScalarTower.algebraMap_apply (𝓞 K)
        (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L)])
  obtain ⟨w, hw⟩ := BSD_C3Alpha1_integral_primitive_element (K := K) (𝔓 := 𝔓)
  have hwF : IntermediateField.adjoin K
      {algebraMap ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L
        ((w : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) :
          ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))}
      = BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0) :=
    (BSD_C3Alpha1_adjoin_top_iff (isIntegral_of_noetherian inferInstance _)).mp hw
  have hfix : IntermediateField.fixingSubgroup
      (BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))
      = BSD_C2_ramificationGroup (K := K) 𝔓 0 :=
    IntermediateField.fixingSubgroup_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)
  have hwL : ∀ σ : L ≃ₐ[K] L, σ ∉ BSD_C2_ramificationGroup (K := K) 𝔓 0 →
      σ (algebraMap ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L
        ((w : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) :
          ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))))
      ≠ algebraMap ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L
        ((w : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) :
          ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) := by
    intro σ hσ hfixσ
    apply hσ
    have hσmem : σ ∈ IntermediateField.fixingSubgroup
        (IntermediateField.adjoin K
          {algebraMap ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L
            ((w : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) :
              ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))}) := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro u hu
      refine IntermediateField.adjoin_induction K (motive := fun u _ => σ u = u)
        ?_ ?_ ?_ ?_ ?_ hu
      · intro x hx
        simp only [Set.mem_singleton_iff] at hx
        rw [hx]
        exact hfixσ
      · intro r
        exact AlgEquiv.commutes σ r
      · intro x y _ _ hx hy
        rw [map_add, hx, hy]
      · intro x _ hx
        rw [map_inv₀, hx]
      · intro x y _ _ hx hy
        rw [map_mul, hx, hy]
    rw [hwF, hfix] at hσmem
    exact hσmem
  obtain ⟨a₀, ha₀mem, ha₀ne⟩ : ∃ a₀ ∈ 𝔭, a₀ ≠ 0 := by
    by_contra h
    push_neg at h
    exact h𝔭0 (le_antisymm (fun x hx => Ideal.mem_bot.mpr (h x hx)) bot_le)
  have hcast : Function.Injective fun n : ℕ => ((n : 𝓞 K)) * a₀ := by
    intro n m h
    have h' : ((n : 𝓞 K)) * a₀ = ((m : 𝓞 K)) * a₀ := h
    have h2 : (n : 𝓞 K) = (m : 𝓞 K) := by
      by_contra hne
      have hne0 : ((n : 𝓞 K) - (m : 𝓞 K)) * a₀ ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr hne) ha₀ne
      apply hne0
      rw [sub_mul, h', sub_self]
    exact Nat.cast_inj.mp h2
  have hSinf : (algebraMap (𝓞 K) L '' {t : 𝓞 K | t ∈ 𝔭}).Infinite := by
    have hsub : Set.range (fun n : ℕ => ((n : 𝓞 K)) * a₀) ⊆ {t : 𝓞 K | t ∈ 𝔭} := by
      rintro t ⟨n, rfl⟩
      exact 𝔭.mul_mem_left ((n : 𝓞 K)) ha₀mem
    have hinj : Function.Injective (algebraMap (𝓞 K) L) := by
      have e : ∀ a : 𝓞 K, algebraMap (𝓞 K) L a
          = ((algebraMap (𝓞 K) (𝓞 L) a : 𝓞 L) : L) :=
        fun a => IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L a
      intro a b hab
      rw [e a, e b] at hab
      exact (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L)) (Subtype.ext hab)
    have hInf : (algebraMap (𝓞 K) L '' Set.range (fun n : ℕ => ((n : 𝓞 K)) * a₀)).Infinite := by
      rw [← Set.range_comp]
      exact Set.infinite_range_of_injective (Function.Injective.comp hinj hcast)
    exact hInf.mono (Set.image_mono hsub)
  set Bad : Finset L := (Finset.univ.filter fun σ : L ≃ₐ[K] L =>
    σ ∉ BSD_C2_ramificationGroup (K := K) 𝔓 0).image
    (fun σ => (algebraMap ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L
        ((y : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) :
          ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
      - σ (algebraMap ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L
        ((y : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) :
          ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))))
      / (σ (algebraMap ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L
        ((w : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) :
          ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))))
      - algebraMap ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L
        ((w : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) :
          ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))))) with hBad
  obtain ⟨tL, htLmem, htLbad⟩ := hSinf.exists_notMem_finset Bad
  obtain ⟨t, ht𝔭, rfl⟩ := htLmem
  set x : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) :=
    y + algebraMap (𝓞 K) (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) t * w
    with hxdef
  have hres : Ideal.Quotient.mk
        (𝔓.comap (algebraMap
          (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) x
      = Ideal.Quotient.mk
        (𝔓.comap (algebraMap
          (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) y := by
    have hmem : algebraMap (𝓞 K)
          (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) t * w
        ∈ 𝔓.comap (algebraMap
          (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L)) := by
      apply Ideal.mul_mem_right
      rw [Ideal.mem_comap, ← IsScalarTower.algebraMap_apply (𝓞 K)
        (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L)]
      have ht2 : t ∈ 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) := h𝔓𝔭.symm ▸ ht𝔭
      exact Ideal.mem_comap.mp ht2
    rw [hxdef, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hmem, add_zero]
  have hxL : algebraMap ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L
        ((x : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) :
          ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
      = algebraMap ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L
          ((y : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) :
            ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
        + algebraMap (𝓞 K) L t
          * algebraMap ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L
            ((w : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) :
              ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) := by
    have e1 : ∀ z : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)),
        algebraMap ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L
          ((z : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) :
            ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
        = algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) L z := by
      intro z
      rw [NumberField.RingOfIntegers.coe_eq_algebraMap,
        ← IsScalarTower.algebraMap_apply
          (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
          ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L]
    rw [e1 x, e1 y, e1 w, hxdef, map_add, map_mul,
      ← IsScalarTower.algebraMap_apply (𝓞 K)
        (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) L]
  have hfield : IntermediateField.adjoin K
      {algebraMap ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L
        ((x : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) :
          ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))}
      = BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0) := by
    apply BSD_C3Alpha1_adjoin_eq_fixedField
    intro σ hσ
    by_contra hcon
    have htL : σ (algebraMap (𝓞 K) L t) = algebraMap (𝓞 K) L t := by
      rw [IsScalarTower.algebraMap_apply (𝓞 K) K L]
      exact AlgEquiv.commutes σ _
    rw [hxL, map_add, map_mul, htL] at hσ
    have hne : σ (algebraMap ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L
          ((w : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) :
            ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))))
        - algebraMap ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L
          ((w : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) :
            ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) ≠ 0 :=
      sub_ne_zero.mpr (hwL σ hcon)
    have hbad : algebraMap (𝓞 K) L t
        = (algebraMap ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L
            ((y : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) :
              ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
          - σ (algebraMap ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L
            ((y : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) :
              ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))))
          / (σ (algebraMap ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L
            ((w : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) :
              ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))))
          - algebraMap ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L
            ((w : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) :
              ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))) := by
      rw [eq_div_iff hne]
      linear_combination hσ
    have hmemBad : algebraMap (𝓞 K) L t ∈ Bad := by
      rw [hBad]
      exact Finset.mem_image.mpr ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hcon⟩, hbad.symm⟩
    exact htLbad hmemBad
  refine ⟨x, t, ht𝔭, w, hxdef, ?_, ?_⟩
  · exact (BSD_C3Alpha1_adjoin_top_iff (isIntegral_of_noetherian inferInstance _)).mpr hfield
  · rw [hres]
    exact hy2

/-! ### §6. Clause (3): no collision at the adjusted element -/

/- **GX-3 §6 — clause (3) at the adjusted element.**
A collision `ρ ≠ F₀.val` at `x` (GX-2's identity)
puts `ρ`'s prime `𝔔` above `𝔭`; cross-prime
(`𝔔 ≠ 𝔓₀F`) it contradicts §4's prescription, since
`x ≡ x₀` at every prime above `𝔭`; same-prime
(`𝔔 = 𝔓₀F`) the residue embedding of `ρ` agrees with
the inclusion's on the generator `mk 𝔓₀F x`, hence
everywhere (§3.3), so `ρ` differs from the inclusion
by an element of `𝔓` on every integral element;
extending `ρ` to a `K`-automorphism of `L` and
correcting it by Galois transitivity at `𝔓₀F` (C2d §2)
puts the extension in the inertia group `G₀`, which
fixes `F₀` pointwise — so `ρ` was the inclusion.
Budget disclosure (T2 precedent): the two `set_option`
lines below raise only elaboration budgets for this
declaration; no statement is altered. (Plain block
comment: a doc comment cannot precede `set_option … in`
at this pin.) -/
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
theorem BSD_GX3_clause3 (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    [NumberField ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))]
    (y x₀ : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
    (hx₀mk : Ideal.Quotient.mk
        (𝔓.comap (algebraMap
          (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) x₀
      = Ideal.Quotient.mk
        (𝔓.comap (algebraMap
          (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) y)
    (hx₀cross : ∀ 𝔔 : Ideal
        (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))),
      𝔔 ∈ BSD_T1_primesAbove (L := ↥(BSD_C2Gen_fixedField
        (BSD_C2_ramificationGroup (K := K) 𝔓 0))) 𝔭 →
      𝔔 ≠ 𝔓.comap (algebraMap
        (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L)) →
      ∀ ρ : ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) →ₐ[K] L,
        BSD_GX3_embPrime (𝔓 := 𝔓) ρ = 𝔔 →
          Ideal.Quotient.mk 𝔓 (BSD_GX3_intMap ρ x₀)
            ≠ BSD_C3Alpha1_residueHom
              (BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))
              (Ideal.Quotient.mk (𝔓.comap (algebraMap
                (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
                (𝓞 L))) y))
    (x : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
    (t : 𝓞 K) (ht𝔭 : t ∈ 𝔭)
    (w : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
    (hxform : x = x₀ + algebraMap (𝓞 K)
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) t * w)
    (hx1 : Algebra.adjoin K
      {algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
        ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) x} = ⊤)
    (hx2 : @Algebra.adjoin (𝓞 K ⧸ 𝔭)
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) ⧸
        𝔓.comap (algebraMap
          (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L)))
      _ _
      (BSD_B4_algebraQuotientOfComapEq (BSD_C3Alpha1_comap_inertiaPrime h𝔓𝔭))
      {Ideal.Quotient.mk _ x} = ⊤) :
    Polynomial.aeval x (Polynomial.derivative (minpoly (𝓞 K) x)) ∉
      𝔓.comap (algebraMap
        (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L)) := by
  haveI : NumberField ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) :=
    { to_charZero := inferInstance,
      to_finiteDimensional := FiniteDimensional.trans ℚ K _ }
  haveI : 𝔓.IsMaximal := Ideal.IsPrime.isMaximal inferInstance h𝔓0
  intro hcon
  obtain ⟨ρ, hρne, z, hz, hz𝔓⟩ :=
    (BSD_GX2_collision_identity h𝔭0 h𝔓0 h𝔓𝔭 x hx1).1 hcon
  -- `x ≡ x₀` at every prime of `𝓞 ↥F₀` above `𝔭`
  have hdiff : ∀ 𝔔 : Ideal
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))),
      𝔔.comap (algebraMap (𝓞 K)
        (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))) = 𝔭 →
      x - x₀ ∈ 𝔔 := by
    intro 𝔔 h𝔔
    have hterm : algebraMap (𝓞 K)
          (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) t * w ∈ 𝔔 := by
      apply Ideal.mul_mem_right
      have ht2 : t ∈ 𝔔.comap (algebraMap (𝓞 K)
          (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))) :=
        h𝔔.symm ▸ ht𝔭
      exact Ideal.mem_comap.mp ht2
    have hxx : x - x₀ = algebraMap (𝓞 K)
        (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) t * w := by
      rw [hxform]
      exact add_sub_cancel_left _ _
    rwa [hxx]
  have hP0comap : (𝔓.comap (algebraMap
        (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))).comap
        (algebraMap (𝓞 K)
          (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))) = 𝔭 := by
    rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq (𝓞 K)
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L)]
    exact h𝔓𝔭
  have hmk0 : Ideal.Quotient.mk
        (𝔓.comap (algebraMap
          (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) x
      = Ideal.Quotient.mk
        (𝔓.comap (algebraMap
          (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) y := by
    have h1 : x - x₀ ∈ 𝔓.comap (algebraMap
        (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L)) :=
      hdiff _ hP0comap
    have h2 : Ideal.Quotient.mk
          (𝔓.comap (algebraMap
            (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) x
        = Ideal.Quotient.mk
          (𝔓.comap (algebraMap
            (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) x₀ :=
      (Ideal.Quotient.eq).2 h1
    rw [h2]
    exact hx₀mk
  have h𝔔mem : BSD_GX3_embPrime (𝔓 := 𝔓) ρ ∈ BSD_T1_primesAbove
      (L := ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) 𝔭 :=
    BSD_GX3_embPrime_mem_primesAbove h𝔭0 h𝔓𝔭 ρ
  have h𝔔𝔭 : (BSD_GX3_embPrime (𝔓 := 𝔓) ρ).comap (algebraMap (𝓞 K)
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))) = 𝔭 :=
    BSD_GX3_embPrime_comap h𝔓𝔭 ρ
  -- the collision gives `ρ(x) ≡ x` at `𝔓` through `z`
  have hd : BSD_GX3_intMap ρ x
      - BSD_GX3_intMap
        ((BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)).val) x = z := by
    apply Subtype.ext
    show ρ ((x : ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))))
        - ((x : ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) : L)
      = (z : L)
    exact hz.symm
  have hmk : Ideal.Quotient.mk 𝔓 (BSD_GX3_intMap ρ x)
      = BSD_C3Alpha1_residueHom
        (BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))
        (Ideal.Quotient.mk (𝔓.comap (algebraMap
          (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) x) := by
    have e1 : Ideal.Quotient.mk 𝔓 (BSD_GX3_intMap ρ x)
        = Ideal.Quotient.mk 𝔓 (BSD_GX3_intMap
          ((BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)).val) x) :=
      (Ideal.Quotient.eq).2 (hd ▸ hz𝔓)
    rw [e1, BSD_GX3_intMap_val]
    exact (BSD_C3Alpha1_residueHom_mk x).symm
  by_cases hcase : BSD_GX3_embPrime (𝔓 := 𝔓) ρ
      = 𝔓.comap (algebraMap
        (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))
  · -- SAME-PRIME CASE
    have hP0max : (𝔓.comap (algebraMap
        (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
        (𝓞 L))).IsMaximal :=
      Ideal.IsPrime.isMaximal inferInstance
        (BSD_C3Alpha1_inertiaPrime_ne_bot h𝔭0 h𝔓𝔭)
    haveI : (𝔓.comap (algebraMap
        (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
        (𝓞 L))).IsMaximal := hP0max
    letI : Algebra (𝓞 K ⧸ 𝔭)
        (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) ⧸
          𝔓.comap (algebraMap
            (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) :=
      BSD_B4_algebraQuotientOfComapEq (BSD_C3Alpha1_comap_inertiaPrime h𝔓𝔭)
    -- clause (2) in intermediate-field form at `mk x`
    have hβ : @IntermediateField.adjoin (𝓞 K ⧸ 𝔭) _
        (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) ⧸
          𝔓.comap (algebraMap
            (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) _
        (BSD_B4_algebraQuotientOfComapEq (BSD_C3Alpha1_comap_inertiaPrime h𝔓𝔭))
        {Ideal.Quotient.mk _ x} = ⊤ := by
      haveI : Finite (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) ⧸
          𝔓.comap (algebraMap
            (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) :=
        BSD_C3Alpha1_finite_quotient (BSD_C3Alpha1_inertiaPrime_ne_bot h𝔭0 h𝔓𝔭)
      haveI : Fintype (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) ⧸
          𝔓.comap (algebraMap
            (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) :=
        Fintype.ofFinite _
      haveI : Module.Finite (𝓞 K ⧸ 𝔭)
          (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) ⧸
            𝔓.comap (algebraMap
              (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) :=
        Module.finite_def.2 ⟨Finset.univ, by
          rw [Finset.coe_univ]
          exact Submodule.span_univ⟩
      have hint : IsIntegral (𝓞 K ⧸ 𝔭) (Ideal.Quotient.mk
          (𝔓.comap (algebraMap
            (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) x) :=
        IsIntegral.of_finite (𝓞 K ⧸ 𝔭) _
      have hsub : (IntermediateField.adjoin (𝓞 K ⧸ 𝔭)
          {Ideal.Quotient.mk (𝔓.comap (algebraMap
            (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
            (𝓞 L))) x}).toSubalgebra
        = Algebra.adjoin (𝓞 K ⧸ 𝔭)
          {Ideal.Quotient.mk (𝔓.comap (algebraMap
            (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
            (𝓞 L))) x} :=
        IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic
      have htop : (IntermediateField.adjoin (𝓞 K ⧸ 𝔭)
          {Ideal.Quotient.mk (𝔓.comap (algebraMap
            (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
            (𝓞 L))) x}).toSubalgebra = ⊤ := by
        rw [hsub]
        exact hx2
      apply top_unique
      intro u _
      have hmem : u ∈ (IntermediateField.adjoin (𝓞 K ⧸ 𝔭)
          {Ideal.Quotient.mk (𝔓.comap (algebraMap
            (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
            (𝓞 L))) x}).toSubalgebra := by
        rw [htop]
        trivial
      exact hmem
    -- the two residue embeddings agree at the generator, hence everywhere
    have h𝔔eq : 𝔓.comap (BSD_GX3_intMap ρ)
        = 𝔓.comap (algebraMap
          (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L)) :=
      hcase
    have hval : 𝔓.comap (BSD_GX3_intMap
          ((BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)).val))
        = 𝔓.comap (algebraMap
          (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L)) := by
      rw [BSD_GX3_intMap_val]
    have hφψ : BSD_GX3_residueAlgHom ρ h𝔔eq
          (BSD_C3Alpha1_comap_inertiaPrime h𝔓𝔭) h𝔓𝔭
        = BSD_GX3_residueAlgHom
          ((BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)).val) hval
          (BSD_C3Alpha1_comap_inertiaPrime h𝔓𝔭) h𝔓𝔭 := by
      apply BSD_GX3_algHom_ext_primitive h𝔓0 h𝔓𝔭
        (BSD_C3Alpha1_comap_inertiaPrime h𝔓𝔭) hβ
      rw [BSD_GX3_residueAlgHom_mk, BSD_GX3_residueAlgHom_mk]
      have e2 : Ideal.Quotient.mk 𝔓 (BSD_GX3_intMap
            ((BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)).val) x)
          = BSD_C3Alpha1_residueHom
            (BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))
            (Ideal.Quotient.mk (𝔓.comap (algebraMap
              (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
              (𝓞 L))) x) := by
        rw [BSD_GX3_intMap_val]
        exact (BSD_C3Alpha1_residueHom_mk x).symm
      rw [e2]
      exact hmk
    have hstar : ∀ b : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)),
        BSD_GX3_intMap ρ b
          - BSD_GX3_intMap
            ((BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)).val) b ∈ 𝔓 := by
      intro b
      have e : BSD_GX3_residueAlgHom ρ h𝔔eq
            (BSD_C3Alpha1_comap_inertiaPrime h𝔓𝔭) h𝔓𝔭
            (Ideal.Quotient.mk (𝔓.comap (algebraMap
              (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
              (𝓞 L))) b)
          = BSD_GX3_residueAlgHom
            ((BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)).val) hval
            (BSD_C3Alpha1_comap_inertiaPrime h𝔓𝔭) h𝔓𝔭
            (Ideal.Quotient.mk (𝔓.comap (algebraMap
              (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
              (𝓞 L))) b) := by
        rw [hφψ]
      rw [BSD_GX3_residueAlgHom_mk, BSD_GX3_residueAlgHom_mk] at e
      exact (Ideal.Quotient.eq).1 e
    -- extend `ρ` to a `K`-automorphism of `L`
    have hzalg : IsAlgebraic K ((x : 𝓞 ↥(BSD_C2Gen_fixedField
        (BSD_C2_ramificationGroup (K := K) 𝔓 0))) :
        ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) :=
      (isAlgebraic_iff_isIntegral).2 (isIntegral_of_noetherian inferInstance _)
    have hinj : Function.Injective (algebraMap
        ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L) :=
      fun a b hab => Subtype.ext hab
    obtain ⟨σ, hσ⟩ : ∃ σ : L ≃ₐ[K] L,
        σ (algebraMap ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L
          ((x : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) :
            ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))))
          = ρ ((x : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) :
            ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) := by
      apply minpoly.exists_algEquiv_of_root'
      · -- the generator's image is algebraic over `K`
        obtain ⟨p, hp0, hp⟩ := hzalg
        refine ⟨p, hp0, ?_⟩
        rw [Polynomial.aeval_algebraMap_apply, hp, map_zero]
      · -- `ρ` of the generator is a root of its minimal polynomial
        rw [minpoly.algebraMap_eq hinj, Polynomial.aeval_algHom_apply, minpoly.aeval,
          map_zero]
    have hx1' : Algebra.adjoin K
        {((x : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) :
          ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))} = ⊤ := by
      rw [NumberField.RingOfIntegers.coe_eq_algebraMap]
      exact hx1
    have hσρ : ∀ v : ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)),
        σ (algebraMap ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L v)
          = ρ v := by
      intro v
      have hv : v ∈ Algebra.adjoin K
          {((x : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) :
            ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))} := by
        rw [hx1']
        trivial
      refine Algebra.adjoin_induction (p := fun v _ => σ (algebraMap
          ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L v)
          = ρ v) ?_ ?_ ?_ ?_ hv
      · intro u hu
        rw [Set.mem_singleton_iff] at hu
        rw [hu]
        exact hσ
      · intro r
        rw [← IsScalarTower.algebraMap_apply K
          ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L,
          AlgEquiv.commutes, AlgHom.commutes]
      · intro a b _ _ ha hb
        rw [map_add, map_add, map_add, ha, hb]
      · intro a b _ _ ha hb
        rw [map_mul, map_mul, map_mul, ha, hb]
    -- the correction prime and the correcting automorphism
    set Pt := Ideal.map (BSD_C2_restrictRingEquiv σ⁻¹) 𝔓 with hPt
    have hs : (BSD_C2_restrictRingEquiv σ⁻¹).symm = BSD_C2_restrictRingEquiv σ := by
      apply RingEquiv.ext
      intro a
      apply (EquivLike.injective (BSD_C2_restrictRingEquiv σ⁻¹))
      show BSD_C2_restrictRingEquiv σ⁻¹
          ((BSD_C2_restrictRingEquiv σ⁻¹).symm a)
        = BSD_C2_restrictRingEquiv σ⁻¹ (BSD_C2_restrictRingEquiv σ a)
      rw [RingEquiv.apply_symm_apply]
      exact ((by simpa using BSD_C2_restrict_apply_inv_apply σ⁻¹ a :
        BSD_C2_restrictRingEquiv σ⁻¹ (BSD_C2_restrictRingEquiv σ a) = a)).symm
    have helem : ∀ b : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)),
        BSD_C2_restrictRingEquiv σ (algebraMap
          (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L) b)
          = BSD_GX3_intMap ρ b := by
      intro b
      apply Subtype.ext
      calc ((BSD_C2_restrictRingEquiv σ (algebraMap
            (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L) b) : 𝓞 L) : L)
          = σ ((algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
              (𝓞 L) b : 𝓞 L) : L) := BSD_C2_restrictRingEquiv_coe σ _
        _ = σ (algebraMap ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L
            ((b : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) :
              ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))) := by
            congr 1
        _ = ρ ((b : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) :
            ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) := hσρ _
        _ = ((BSD_GX3_intMap ρ b : 𝓞 L) : L) := (BSD_GX3_intMap_apply_coe ρ b).symm
    have hPt_comap : Pt.comap (algebraMap
          (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))
        = 𝔓.comap (algebraMap
          (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L)) := by
      apply Ideal.ext
      intro b
      simp only [Ideal.mem_comap]
      rw [hPt]
      constructor
      · intro hb
        obtain ⟨d, hd, hde⟩ := (Ideal.mem_map_iff_of_surjective _
          (BSD_C2_restrictRingEquiv σ⁻¹).surjective).1 hb
        have h1 : BSD_C2_restrictRingEquiv σ (algebraMap
            (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L) b)
            ∈ 𝔓 := by
          rw [← hde]
          rwa [BSD_C2_restrict_apply_inv_apply]
        rw [helem] at h1
        have h3 : b ∈ BSD_GX3_embPrime (𝔓 := 𝔓) ρ := Ideal.mem_comap.2 h1
        rw [hcase] at h3
        exact Ideal.mem_comap.1 h3
      · intro hb
        have h3 : b ∈ BSD_GX3_embPrime (𝔓 := 𝔓) ρ := by
          have hb0 : b ∈ 𝔓.comap (algebraMap
              (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
              (𝓞 L)) := Ideal.mem_comap.2 hb
          rwa [← hcase] at hb0
        have h1 : BSD_GX3_intMap ρ b ∈ 𝔓 := Ideal.mem_comap.1 h3
        rw [← helem] at h1
        exact (Ideal.mem_map_iff_of_surjective _
          (BSD_C2_restrictRingEquiv σ⁻¹).surjective).2
          ⟨BSD_C2_restrictRingEquiv σ (algebraMap
            (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
            (𝓞 L) b), h1, by
            have h4 : BSD_C2_restrictRingEquiv σ⁻¹
                (BSD_C2_restrictRingEquiv σ (algebraMap
                  (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
                  (𝓞 L) b))
              = algebraMap
                (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
                (𝓞 L) b := by
              simpa using BSD_C2_restrict_apply_inv_apply σ⁻¹
                (algebraMap
                  (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
                  (𝓞 L) b)
            exact h4⟩
    have hPt_mem : Pt ∈ BSD_T1_primesAbove (L := L)
        (𝔓.comap (algebraMap
          (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) := by
      rw [BSD_T1_mem_primesAbove hP0max (BSD_C3Alpha1_inertiaPrime_ne_bot h𝔭0 h𝔓𝔭)]
      refine ⟨?_, ?_, hPt_comap⟩
      · have hcomapform : Pt = 𝔓.comap (BSD_C2_restrictRingEquiv σ) := by
          rw [hPt]
          show Ideal.map ((BSD_C2_restrictRingEquiv σ⁻¹ : 𝓞 L ≃+* 𝓞 L) : 𝓞 L →+* 𝓞 L) 𝔓
            = 𝔓.comap (BSD_C2_restrictRingEquiv σ)
          rw [Ideal.map_comap_of_equiv, hs]
        rw [hcomapform]
        exact inferInstance
      · intro hbot
        apply h𝔓0
        have h1 : Ideal.map (BSD_C2_restrictRingEquiv σ) Pt = ⊥ := by
          rw [hbot]
          exact Ideal.map_bot
        rw [hPt] at h1
        have h2 : Ideal.map (BSD_C2_restrictRingEquiv σ)
            (Ideal.map (BSD_C2_restrictRingEquiv σ⁻¹) 𝔓) = 𝔓 :=
          BSD_C2_map_restrict_inv_map_restrict σ 𝔓
        rw [h1] at h2
        exact h2.symm
    have h𝔓_mem : 𝔓 ∈ BSD_T1_primesAbove (L := L)
        (𝔓.comap (algebraMap
          (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) := by
      rw [BSD_T1_mem_primesAbove hP0max (BSD_C3Alpha1_inertiaPrime_ne_bot h𝔭0 h𝔓𝔭)]
      exact ⟨inferInstance, h𝔓0, rfl⟩
    obtain ⟨τ, hτ⟩ := BSD_C2_exists_map_restrict_eq hP0max
      (BSD_C3Alpha1_inertiaPrime_ne_bot h𝔭0 h𝔓𝔭) h𝔓_mem hPt_mem
    -- `τ` as a `K`-automorphism; it fixes `F₀` pointwise
    let τK : L ≃ₐ[K] L := AlgEquiv.ofRingEquiv
      ((fun r => by
        have e : algebraMap K L r = algebraMap
            ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L
            (algebraMap K ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) r) :=
          IsScalarTower.algebraMap_apply K
            ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L r
        rw [e]
        exact AlgEquiv.commutes τ _) :
        ∀ r : K, τ.toRingEquiv (algebraMap K L r) = algebraMap K L r)
    have hτK_apply : ∀ v : L, τK v = τ v := fun v => rfl
    have hrestr : BSD_C2_restrictRingEquiv (K := K) τK
        = BSD_C2_restrictRingEquiv (K := ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0))) τ := by
      apply RingEquiv.ext
      intro a
      apply Subtype.ext
      show τK (a : L) = τ (a : L)
      exact hτK_apply a
    set σ₁ : L ≃ₐ[K] L := σ * τK with hσ₁
    have hσ₁map : Ideal.map (BSD_C2_restrictRingEquiv σ₁) 𝔓 = 𝔓 := by
      have key : Ideal.map (BSD_C2_restrictRingEquiv (σ * τK)) 𝔓
          = Ideal.map (BSD_C2_restrictRingEquiv σ)
            (Ideal.map (BSD_C2_restrictRingEquiv τK) 𝔓) := by
        rw [map_mul]
        show Ideal.map ((BSD_C2_restrictRingEquiv σ : 𝓞 L →+* 𝓞 L).comp
          (BSD_C2_restrictRingEquiv τK : 𝓞 L →+* 𝓞 L)) 𝔓 = _
        rw [← Ideal.map_map]
        rfl
      rw [hσ₁, key, hrestr, hτ]
      exact BSD_C2_map_restrict_inv_map_restrict σ 𝔓
    have hσ₁F : ∀ v : ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)),
        σ₁ (algebraMap ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L v)
          = ρ v := by
      intro v
      have e1 : σ₁ (algebraMap
            ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L v)
          = σ (algebraMap ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L v) := by
        show σ (τK (algebraMap
            ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L v))
          = σ (algebraMap ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L v)
        rw [hτK_apply]
        congr 1
        exact AlgEquiv.commutes τ v
      rw [e1]
      exact hσρ v
    -- `σ₁` lies in the inertia group
    have hσ₁mem : σ₁ ∈ BSD_C2_ramificationGroup (K := K) 𝔓 0 := by
      apply (BSD_C2_mem_ramificationGroup (K := K) σ₁ 𝔓 0).2
      intro a
      obtain ⟨b, hb⟩ := BSD_GX1_residue_surjective (K := K) h𝔓0 (Ideal.Quotient.mk 𝔓 a)
      have hbmem : a - BSD_C2Gen_ringOfIntegersMap
          (BSD_C2_ramificationGroup (K := K) 𝔓 0) b ∈ 𝔓 :=
        (Ideal.Quotient.eq).1 hb.symm
      have hring : BSD_C2Gen_ringOfIntegersMap
            (BSD_C2_ramificationGroup (K := K) 𝔓 0) b
          = BSD_GX3_intMap
            ((BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)).val) b := by
        apply Subtype.ext
        show algebraMap ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L
            ((b : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) :
              ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
          = ((BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)).val)
            ((b : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) :
              ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
        rfl
      rw [hring] at hbmem
      have ht1 : BSD_C2_restrictRingEquiv σ₁ a
          - BSD_C2_restrictRingEquiv σ₁ (BSD_GX3_intMap
            ((BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)).val) b) ∈ 𝔓 := by
        have hmem : BSD_C2_restrictRingEquiv σ₁ (a - BSD_GX3_intMap
              ((BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)).val) b)
            ∈ Ideal.map (BSD_C2_restrictRingEquiv σ₁) 𝔓 :=
          Ideal.mem_map_of_mem _ hbmem
        rw [hσ₁map] at hmem
        rwa [map_sub] at hmem
      have ht2 : BSD_C2_restrictRingEquiv σ₁ (BSD_GX3_intMap
            ((BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)).val) b)
          - BSD_GX3_intMap
            ((BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)).val) b ∈ 𝔓 := by
        have helem2 : BSD_C2_restrictRingEquiv σ₁ (BSD_GX3_intMap
              ((BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)).val) b)
            = BSD_GX3_intMap ρ b := by
          apply Subtype.ext
          show σ₁ (algebraMap
              ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L
              ((b : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) :
                ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))))
            = ρ ((b : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) :
              ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
          exact hσ₁F _
        rw [helem2]
        exact hstar b
      have ht3 : BSD_GX3_intMap
            ((BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)).val) b
          - a ∈ 𝔓 := by
        have hneg : BSD_GX3_intMap
              ((BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)).val) b
            - a = -(a - BSD_GX3_intMap
              ((BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)).val) b) := by
          ring
        rw [hneg]
        exact neg_mem hbmem
      have hsum : BSD_C2_restrictRingEquiv σ₁ a - a
          = (BSD_C2_restrictRingEquiv σ₁ a
              - BSD_C2_restrictRingEquiv σ₁ (BSD_GX3_intMap
                ((BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)).val) b))
            + (BSD_C2_restrictRingEquiv σ₁ (BSD_GX3_intMap
                ((BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)).val) b)
              - BSD_GX3_intMap
                ((BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)).val) b)
            + (BSD_GX3_intMap
                ((BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)).val) b
              - a) := by
        abel
      rw [hsum]
      simpa using add_mem (add_mem ht1 ht2) ht3
    -- inertia fixes `F₀`, so `ρ` was the inclusion
    have hfix : IntermediateField.fixingSubgroup
        (BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))
        = BSD_C2_ramificationGroup (K := K) 𝔓 0 :=
      IntermediateField.fixingSubgroup_fixedField _
    have hσ₁fix : σ₁ ∈ IntermediateField.fixingSubgroup
        (BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) :=
      hfix.symm ▸ hσ₁mem
    have hfixpt : ∀ v : ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)),
        σ₁ (algebraMap ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L v)
          = algebraMap ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L v :=
      fun v => (IntermediateField.mem_fixingSubgroup_iff _ σ₁).1 hσ₁fix _
        (by exact v.2)
    exact hρne (AlgHom.ext fun v => (hσ₁F v).symm.trans (hfixpt v))
  · -- CROSS-PRIME CASE
    have hmkx0 : Ideal.Quotient.mk 𝔓 (BSD_GX3_intMap ρ x)
        = Ideal.Quotient.mk 𝔓 (BSD_GX3_intMap ρ x₀) := by
      have h1 : x - x₀ ∈ BSD_GX3_embPrime (𝔓 := 𝔓) ρ := hdiff _ h𝔔𝔭
      have h2 : BSD_GX3_intMap ρ (x - x₀) ∈ 𝔓 := Ideal.mem_comap.1 h1
      rw [map_sub] at h2
      exact (Ideal.Quotient.eq).2 h2
    have hne := hx₀cross _ h𝔔mem hcase ρ rfl
    exact hne (by rw [← hmkx0, hmk, hmk0])

/-! ### §7. The good-x existential (GX-3 deliverable) -/

/- **GX-3 — the good-x existential** (GOODX-SCOPING-
2026-12-15 §1, frozen): there is an element `x` of
`𝓞 ↥F₀`, `F₀` the inertia fixed field, satisfying
(1) primitivity over `K`, (2) residue generation at
`𝔓₀F`, and (3) the derivative evaluation
`f′(x) ∉ 𝔓₀F` for `f = minpoly (𝓞 K) x`. Assembly:
GX-1 §2.1's element supplies clause (2) at `𝔓₀F`;
§4 prescribes good residues at the other primes above
`𝔭` by CRT; §5 adjusts by an element of `𝔭` to gain
clause (1) without moving any residue above `𝔭`;
§6 discharges clause (3).
Budget disclosure (T2 precedent): the two `set_option`
lines below raise only elaboration budgets for this
declaration; no statement is altered. (Plain block
comment: a doc comment cannot precede `set_option … in`
at this pin.) -/
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
theorem BSD_GX3_good_x (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) :
    ∃ x : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)),
      Algebra.adjoin K
          {algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
            ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) x} = ⊤ ∧
        @Algebra.adjoin (𝓞 K ⧸ 𝔭)
          (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) ⧸
            𝔓.comap (algebraMap
              (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L)))
          _ _
          (BSD_B4_algebraQuotientOfComapEq (BSD_C3Alpha1_comap_inertiaPrime h𝔓𝔭))
          {Ideal.Quotient.mk _ x} = ⊤ ∧
        Polynomial.aeval x (Polynomial.derivative (minpoly (𝓞 K) x)) ∉
          𝔓.comap (algebraMap
            (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L)) := by
  haveI : NumberField ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) :=
    { to_charZero := inferInstance,
      to_finiteDimensional := FiniteDimensional.trans ℚ K _ }
  obtain ⟨y₁, _hy₁1, hy₁2⟩ := BSD_GX1_adjusted_at_fixedField h𝔭0 h𝔓0 h𝔓𝔭
  obtain ⟨x₀, hx₀mk, hx₀cross⟩ := BSD_GX3_crt h𝔭0 h𝔓0 h𝔓𝔭 y₁ hy₁2
  have hx₀2 : @Algebra.adjoin (𝓞 K ⧸ 𝔭)
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) ⧸
        𝔓.comap (algebraMap
          (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L)))
      _ _
      (BSD_B4_algebraQuotientOfComapEq (BSD_C3Alpha1_comap_inertiaPrime h𝔓𝔭))
      {Ideal.Quotient.mk _ x₀} = ⊤ := by
    rw [hx₀mk]
    exact hy₁2
  obtain ⟨x, t, ht𝔭, w, hxform, hx1, hx2⟩ := BSD_GX3_adjust h𝔭0 h𝔓0 h𝔓𝔭 x₀ hx₀2
  exact ⟨x, hx1, hx2,
    BSD_GX3_clause3 h𝔭0 h𝔓0 h𝔓𝔭 y₁ x₀ hx₀mk hx₀cross x t ht𝔭 w hxform hx1 hx2⟩

end Towers.BSD
