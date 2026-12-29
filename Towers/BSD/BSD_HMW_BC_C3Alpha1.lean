import Mathlib
import Towers.BSD.BSD_HMW_BC_A2
import Towers.BSD.BSD_HMW_BC_B4
import Towers.BSD.BSD_HMW_BC_C2c
import Towers.BSD.BSD_HMW_BC_C2Gen
import Towers.BSD.BSD_HMW_BC_C2d

/-!
# BSD_HMW_BC_C3Alpha1 — (α) sub-programme, sub-brick 1 of 4:
# the adjusted primitive element

PIN: build-head tree, Lean / Mathlib **v4.12.0**. Imports:
Mathlib, A2 (ring-of-integers plumbing), B4 (the §0.3 quotient
algebra form, finite-quotient bricks), C2c (the ramification
filtration (D4)), C2gen (the fixed field, (G1) residue
surjectivity), C2d (the fixed-field ring-of-integers map
identification).

## Frozen deliverable (C3ALPHA-SCOPING-2026-12-15, §3, C3α-1)

Over an abstract intermediate field `F = F₀` (the inertia fixed
field, carried as the hypothesis `hF`, the C3 draft's pattern),
with `𝔓₀F := 𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))` the prime of
`𝓞 ↥F` below `𝔓`:

`∃ x : 𝓞 ↥F, Algebra.adjoin K {(algebraMap (𝓞 ↥F) ↥F) x} = ⊤
  ∧ Algebra.adjoin (𝓞 K ⧸ 𝔭) {Ideal.Quotient.mk 𝔓₀F x} = ⊤`

the second adjoin under B4 §0.3's quotient algebra
(`BSD_B4_algebraQuotientOfComapEq`, the form B4 §7 consumes
residues in). Contents: an integral primitive element of
`↥F/K` (the pin's primitive element theorem + denominator
clearing, §2); a residue generator at `𝔓₀F` (C2gen's (G1)
residue surjectivity + the degree-1 residue identification,
§1); and the scalar-line adjustment `y + t • w` with
`t ∈ 𝔭` fixing the residue and avoiding the finite
embedding-ratio bad set over the Galois group of `L/K`
(§3) — the relativised primitivity avoidance the pin keeps
`private` inside its primitive element theorem, built here
in-house.

This is sub-brick 1 of 4 of the (α) sub-programme. It makes
no (c)-level and no C3-level claim: C3α-2 (local
monogenicity), C3α-3 (derivative evaluation), C3α-4 ((α)
assembly) and the C3 re-fire remain.

## Caveats carried forward (printed, not absorbed)

* The instance-binder caveat from L1/T4/B4 stands: L3 still
  owes the A3-basis localised algebra package. This module
  does not consume it; the localised algebra packages it
  needs over the intermediate field are installed locally
  from A2's landed plumbing (the three
  `attribute [local instance]` lines after the namespace
  opening), as in C1/B4/C3-draft.
* Budget: any `set_option` lines are disclosed at their
  sites under the T2 precedent. The file also installs
  `attribute [local instance] Ideal.Quotient.field`
  (B4/C2d/C3-draft precedent, disclosed here).
PORT NOTE (Route 1 S9, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim.
Repairs: (1) `NoZeroSMulDivisors.algebraMap_injective` ->
`FaithfulSMul.algebraMap_injective` (2 sites); (2)
`IntermediateField.adjoin_simple_toSubalgebra_of_integral` ->
`IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic`, the
integrality hypotheses passed via `.isAlgebraic` (3 sites); (3) two
singleton-set literals rewrapped (the line break moved before the
`{`): at this pin a line break directly after `algebraMap` inside
`{ ... }` fails to parse (`expected '|'`); (4)
`IntermediateField.adjoin_induction` in its new form: explicit field
argument, `motive` in place of `p`, membership arguments added, the
`neg` case dropped (subsumed at this pin) — cases mem / algebraMap /
add / inv / mul; (5) `Set.Infinite.exists_not_mem_finset` ->
`Set.Infinite.exists_notMem_finset`; (6) one local
`IsScalarTower ℤ (𝓞 K) ↥(BSD_C2Gen_fixedField
(BSD_C2_ramificationGroup 𝔓 0))` instance supplied inside
`BSD_C3Alpha1_integral_primitive_element` via
`IsScalarTower.of_algebraMap_eq` (no longer synthesised at this
pin). Original header above carried verbatim.
-/

namespace Towers.BSD

open scoped NumberField nonZeroDivisors Pointwise Classical

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L] [IsGalois K L]
variable {𝔭 : Ideal (𝓞 K)} [𝔭.IsMaximal] {𝔓 : Ideal (𝓞 L)} [𝔓.IsPrime]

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

/-! ### §0. Context lemmas over an abstract intermediate field -/

/-- **C3α-1 §0.1 — the prime below `𝔓` in `𝓞 ↥F` lies over
`𝔭`.** Comap is transitive along the scalar tower
`𝓞 K → 𝓞 ↥F → 𝓞 L`, and `𝔓` lies over `𝔭` by `h𝔓𝔭`. -/
theorem BSD_C3Alpha1_comap_inertiaPrime {F : IntermediateField K L}
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) :
    (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))).comap (algebraMap (𝓞 K) (𝓞 ↥F)) = 𝔭 := by
  rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq (𝓞 K) (𝓞 ↥F) (𝓞 L)]
  exact h𝔓𝔭

/-- **C3α-1 §0.2 — the prime below `𝔓` in `𝓞 ↥F` is
nonzero.** Its comap to `𝓞 K` is `𝔭 ≠ ⊥` (§0.1), while the
comap of `⊥` under the injective `𝓞 K → 𝓞 ↥F` is `⊥`. -/
theorem BSD_C3Alpha1_inertiaPrime_ne_bot {F : IntermediateField K L} [NumberField ↥F]
    (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) :
    𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L)) ≠ ⊥ := by
  have hinj : Function.Injective (algebraMap (𝓞 K) (𝓞 ↥F)) :=
    FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 ↥F)
  intro h
  have hcomap : (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))).comap
      (algebraMap (𝓞 K) (𝓞 ↥F)) = ⊥ := by
    rw [h]
    ext x
    simp only [Ideal.mem_comap, Ideal.mem_bot]
    exact ⟨fun hx => hinj (by rw [hx]; exact (map_zero _).symm),
      fun hx => by rw [hx]; exact map_zero _⟩
  rw [BSD_C3Alpha1_comap_inertiaPrime h𝔓𝔭] at hcomap
  exact h𝔭0 hcomap

/-- **C3α-1 §0.3 — residue rings of an intermediate number
field are finite.** B4 §7.0's `absNorm` argument
(`BSD_B4_finite_quotient_K`), at the abstract intermediate
field `↥F`. -/
theorem BSD_C3Alpha1_finite_quotient {F : IntermediateField K L} [NumberField ↥F]
    {J : Ideal (𝓞 ↥F)} (hJ : J ≠ ⊥) : Finite (𝓞 ↥F ⧸ J) := by
  have hnorm0 : Ideal.absNorm J ≠ 0 :=
    fun hh => hJ (Ideal.absNorm_eq_zero_iff.1 hh)
  have hmem : ((Ideal.absNorm J : ℕ) : 𝓞 ↥F) ∈ J := Ideal.absNorm_mem J
  have hcard : Nat.card
      (𝓞 ↥F ⧸ Ideal.span {((Ideal.absNorm J : ℕ) : 𝓞 ↥F)}) ≠ 0 := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
      Ideal.absNorm_span_singleton]
    exact Int.natAbs_ne_zero.2 (Algebra.norm_ne_zero_iff.2
      (Nat.cast_ne_zero.2 hnorm0))
  have hfin1 : Finite
      (𝓞 ↥F ⧸ Ideal.span {((Ideal.absNorm J : ℕ) : 𝓞 ↥F)}) :=
    Nat.finite_of_card_ne_zero hcard
  let f : (𝓞 ↥F ⧸ Ideal.span {((Ideal.absNorm J : ℕ) : 𝓞 ↥F)})
      → (𝓞 ↥F ⧸ J) :=
    Ideal.Quotient.lift _ (Ideal.Quotient.mk J) (by
      intro a ha
      rw [Ideal.mem_span_singleton] at ha
      obtain ⟨c, rfl⟩ := ha
      rw [Ideal.Quotient.eq_zero_iff_mem, mul_comm]
      show c • ((Ideal.absNorm J : ℕ) : 𝓞 ↥F) ∈ J
      exact J.smul_mem _ hmem)
  refine Finite.of_surjective f fun y => ?_
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨Ideal.Quotient.mk _ r, Ideal.Quotient.lift_mk _ _ _⟩

/-- **C3α-1 §0.4 — integrality descends from `𝓞 K` to `K`.**
The `𝓞 K`-minimal polynomial of `z`, mapped along
`algebraMap (𝓞 K) K`, is a monic annihilating polynomial
over `K`. -/
theorem BSD_C3Alpha1_isIntegral_K {F : IntermediateField K L} {z : ↥F}
    (h : IsIntegral (𝓞 K) z) : IsIntegral K z :=
  ⟨(minpoly (𝓞 K) z).map (algebraMap (𝓞 K) K),
    (minpoly.monic h).map _,
    (Polynomial.aeval_map_algebraMap (A := K) z (minpoly (𝓞 K) z)).trans
      (minpoly.aeval (𝓞 K) z)⟩

/-- **C3α-1 §0.5 — the residue map at the prime below `𝔓`.**
The canonical ring hom `𝓞 ↥F ⧸ 𝔓₀F →+* 𝓞 L ⧸ 𝔓` induced
by `algebraMap (𝓞 ↥F) (𝓞 L)` (the `algebraMap` form of
C2gen's `BSD_C2Gen_residueMap`). -/
noncomputable def BSD_C3Alpha1_residueHom (F : IntermediateField K L) :
    (𝓞 ↥F ⧸ 𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) →+* (𝓞 L ⧸ 𝔓) :=
  Ideal.Quotient.lift _
    ((Ideal.Quotient.mk 𝔓).comp (algebraMap (𝓞 ↥F) (𝓞 L)))
    (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx)

/-- **C3α-1 §0.5 — the residue map on representatives.** -/
theorem BSD_C3Alpha1_residueHom_mk {F : IntermediateField K L} (b : 𝓞 ↥F) :
    BSD_C3Alpha1_residueHom F (Ideal.Quotient.mk _ b)
      = Ideal.Quotient.mk 𝔓 (algebraMap (𝓞 ↥F) (𝓞 L) b) :=
  Ideal.Quotient.lift_mk _ _ _

/- **C3α-1 §0.6 — the residue map is injective.** A ring
hom out of the field `𝓞 ↥F ⧸ 𝔓₀F` (`𝔓₀F` is maximal by
§0.2) into a nontrivial ring is injective.
Budget disclosure (T2 precedent): the two `set_option`
lines below raise only elaboration budgets for this
declaration (quotient-field instance synthesis at the
abstract intermediate field); no statement is altered. -/
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
theorem BSD_C3Alpha1_residueHom_injective {F : IntermediateField K L}
    [NumberField ↥F] (h𝔭0 : 𝔭 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) :
    Function.Injective (BSD_C3Alpha1_residueHom F :
      (𝓞 ↥F ⧸ 𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) →+* (𝓞 L ⧸ 𝔓)) := by
  haveI : (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))).IsMaximal :=
    Ideal.IsPrime.isMaximal inferInstance
      (BSD_C3Alpha1_inertiaPrime_ne_bot h𝔭0 h𝔓𝔭)
  exact RingHom.injective _

/-! ### §1. The residue generator at `F₀` -/

/- **C3α-1 §1 — the residue generator.** Some `y : 𝓞 ↥F₀`
has its residue class at `𝔓₀F₀` generating the residue
extension `κ(𝔓₀F₀)` over `κ(𝔭)` (the adjoin in B4 §0.3's
quotient-algebra form at the pair `(K, ↥F₀)`). Proof: the
residue field `κ(𝔓)` is finite over `κ(𝔭)`, so it has a
primitive element `ᾱ`; `ᾱ` lifts to `𝓞 ↥F₀` by C2gen's (G1)
residue surjectivity ((D4) at `i = 0`: `G₀` acts trivially
on residues); the lift's residue generates `κ(𝔓₀F₀)`
because the residue map `κ(𝔓₀F₀) → κ(𝔓)` is a `κ(𝔭)`-algebra
isomorphism onto its (generating) image — it is injective
(§0.6) and `κ(𝔓₀F₀) ⊆ κ(𝔓)` has the same generator.
Budget disclosure (T2 precedent): the two `set_option`
lines below raise only elaboration budgets for this
declaration; no statement is altered. -/
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
theorem BSD_C3Alpha1_residue_generator (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) :
    ∃ y : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)),
      @Algebra.adjoin (𝓞 K ⧸ 𝔭)
        (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) ⧸
          𝔓.comap (algebraMap
            (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L)))
        _ _
        (BSD_B4_algebraQuotientOfComapEq (BSD_C3Alpha1_comap_inertiaPrime h𝔓𝔭))
        {Ideal.Quotient.mk _ y} = ⊤ := by
  haveI : NumberField ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) :=
    { to_charZero := inferInstance,
      to_finiteDimensional := FiniteDimensional.trans ℚ K _ }
  haveI : Fact (𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) := ⟨h𝔓𝔭⟩
  haveI : Fact ((𝔓.comap (algebraMap
        (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))).comap
      (algebraMap (𝓞 K)
        (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))) = 𝔭) :=
    ⟨BSD_C3Alpha1_comap_inertiaPrime h𝔓𝔭⟩
  haveI : 𝔓.IsMaximal := Ideal.IsPrime.isMaximal inferInstance h𝔓0
  haveI : Finite (𝓞 L ⧸ 𝔓) := BSD_B4_finite_quotient h𝔓0
  haveI : Finite (𝓞 K ⧸ 𝔭) := BSD_B4_finite_quotient_K h𝔭0
  haveI : Finite (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) ⧸
      𝔓.comap (algebraMap
        (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) :=
    BSD_C3Alpha1_finite_quotient (BSD_C3Alpha1_inertiaPrime_ne_bot h𝔭0 h𝔓𝔭)
  haveI : Module.Finite (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) :=
    Module.Finite.of_restrictScalars_finite ℤ _ _
  obtain ⟨ᾱ, hᾱ⟩ := Field.exists_primitive_element_of_finite_bot (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓)
  have hH𝔓 : ∀ σ ∈ BSD_C2_ramificationGroup (K := K) 𝔓 0, ∀ x : 𝓞 L,
      BSD_C2_restrictRingEquiv σ x - x ∈ 𝔓 := by
    intro σ hσ x
    have h := (BSD_C2_mem_ramificationGroup σ 𝔓 0).mp hσ x
    simpa using h
  obtain ⟨y, hy⟩ := BSD_C2Gen_residue_surjective _ 𝔓 h𝔓0 hH𝔓 ᾱ
  have hy' : Ideal.Quotient.mk 𝔓
      (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
        (𝓞 L) y) = ᾱ := by
    have h := hy
    rw [BSD_C2d_ringOfIntegersMap_fixedField] at h
    exact h
  refine ⟨y, ?_⟩
  have hψy : BSD_C3Alpha1_residueHom
        (BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))
      (Ideal.Quotient.mk _ y) = ᾱ := by
    rw [BSD_C3Alpha1_residueHom_mk]
    exact hy'
  have hcomm : ∀ r : 𝓞 K ⧸ 𝔭,
      BSD_C3Alpha1_residueHom
          (BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))
        (algebraMap (𝓞 K ⧸ 𝔭)
          (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) ⧸
            𝔓.comap (algebraMap
              (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) r)
        = algebraMap (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) r := by
    intro r
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective r
    show BSD_C3Alpha1_residueHom
        (BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))
        (@algebraMap (𝓞 K ⧸ 𝔭)
          (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) ⧸
            𝔓.comap (algebraMap
              (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L)))
          _ _
          (BSD_B4_algebraQuotientOfComapEq (BSD_C3Alpha1_comap_inertiaPrime h𝔓𝔭))
          (Ideal.Quotient.mk 𝔭 t))
        = @algebraMap (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) _ _
          (BSD_B4_algebraQuotientOfComapEq h𝔓𝔭) (Ideal.Quotient.mk 𝔭 t)
    rw [BSD_B4_algebraMap_quotient_mk (BSD_C3Alpha1_comap_inertiaPrime h𝔓𝔭),
      BSD_C3Alpha1_residueHom_mk, BSD_B4_algebraMap_quotient_mk h𝔓𝔭,
      IsScalarTower.algebraMap_eq (𝓞 K)
        (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L),
      RingHom.comp_apply]
  have hψinj : Function.Injective (BSD_C3Alpha1_residueHom
      (BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) :=
    BSD_C3Alpha1_residueHom_injective h𝔭0 h𝔓𝔭
  have hᾱint : IsIntegral (𝓞 K ⧸ 𝔭) ᾱ := isIntegral_of_noetherian inferInstance ᾱ
  have htop : Algebra.adjoin (𝓞 K ⧸ 𝔭) {ᾱ} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hᾱint.isAlgebraic, hᾱ,
      IntermediateField.top_toSubalgebra]
  have hkey : ∀ p : Polynomial (𝓞 K ⧸ 𝔭),
      BSD_C3Alpha1_residueHom
          (BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))
        (Polynomial.aeval (Ideal.Quotient.mk _ y) p)
        = Polynomial.aeval ᾱ p := by
    intro p
    simp only [Polynomial.aeval_def]
    rw [Polynomial.hom_eval₂, hψy]
    congr 1
    exact RingHom.ext hcomm
  rw [eq_top_iff]
  intro z _
  obtain ⟨p, hp⟩ : BSD_C3Alpha1_residueHom
        (BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) z
      ∈ (Polynomial.aeval (R := 𝓞 K ⧸ 𝔭) ᾱ).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval, htop]
    exact Algebra.mem_top
  have hz : z = Polynomial.aeval (Ideal.Quotient.mk _ y) p :=
    hψinj (hp.symm.trans (hkey p).symm)
  rw [hz, Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨p, rfl⟩

/-! ### §2. Primitivity over `K` -/

/- **C3α-1 §2.1 — denominator clearing.** For every
`θ : ↥F` some nonzero `a : 𝓞 K` has `a • θ` integral over
`𝓞 K`. Proof: clear the denominators of the coefficients
of `θ`'s minimal polynomial over `K` (the pin's
`IsLocalization.exist_integer_multiples` at
`nonZeroDivisors (𝓞 K)`), giving `c i : 𝓞 K` above
`(b) • p.coeff i`; with `n = p.natDegree` and `a = c n`
(a product of the nonzero `(b : K)` with the leading
coefficient), the scaled polynomial
`X ^ n + ∑ i < n, C (a ^ (n - 1 - i) * c i) * X ^ i` over
`𝓞 K` is monic and annihilates `a • θ`: its evaluation is
`a ^ (n - 1)` times the cleared relation `∑ (c i) θ ^ i`,
which is `(b)` times `aeval θ p = 0`.
Budget disclosure (T2 precedent): the two `set_option`
lines below raise only elaboration budgets for this
declaration; no statement is altered. -/
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
theorem BSD_C3Alpha1_exists_integral_multiple {F : IntermediateField K L} [NumberField ↥F]
    (θ : ↥F) :
    ∃ a : 𝓞 K, a ≠ 0 ∧
      IsIntegral (𝓞 K) (algebraMap K ↥F (algebraMap (𝓞 K) K a) * θ) := by
  have hInt : IsIntegral K θ := isIntegral_of_noetherian inferInstance θ
  set p : Polynomial K := minpoly K θ with hp
  have hp0 : p ≠ 0 := minpoly.ne_zero hInt
  have hpθ : Polynomial.aeval θ p = 0 := minpoly.aeval K θ
  set n := p.natDegree with hn
  have hn1 : 1 ≤ n := by
    by_contra hlt
    push_neg at hlt
    have hn0 : n = 0 := Nat.lt_one_iff.mp hlt
    have hc0 : p.coeff 0 ≠ 0 := by
      intro hc
      apply hp0
      rw [Polynomial.eq_C_of_natDegree_eq_zero hn0, hc, Polynomial.C_0]
    rw [Polynomial.eq_C_of_natDegree_eq_zero hn0, Polynomial.aeval_C] at hpθ
    exact hc0 ((RingHom.injective (algebraMap K ↥F)) (by rw [hpθ, map_zero]))
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (M := nonZeroDivisors (𝓞 K))
    (Finset.range (n + 1)) (fun i => p.coeff i)
  have key : ∀ i, ∃ a : 𝓞 K, i ∈ Finset.range (n + 1) →
      algebraMap (𝓞 K) K a = ((b : 𝓞 K) : K) * p.coeff i := by
    intro i
    by_cases hi : i ∈ Finset.range (n + 1)
    · obtain ⟨a, ha⟩ := hb i hi
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose c hc using key
  have hbK : ((b : 𝓞 K) : K) ≠ 0 := by
    have hb0 : (b : 𝓞 K) ≠ 0 := by
      have h := b.2
      rwa [mem_nonZeroDivisors_iff_ne_zero] at h
    exact fun h => hb0 (Subtype.ext (by simpa using h))
  have hγ : ((c n : 𝓞 K) : K) ≠ 0 := by
    have hcn := hc n (Finset.mem_range.mpr (Nat.lt_succ_self n))
    have hlead : p.coeff n ≠ 0 := by
      have h : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
      rw [hn]
      exact h
    have e : ((c n : 𝓞 K) : K) = ((b : 𝓞 K) : K) * p.coeff n := hcn
    rw [e]
    exact mul_ne_zero hbK hlead
  have hγ0 : c n ≠ 0 := fun h => hγ (by simp [h])
  have hS : ∑ i ∈ Finset.range (n + 1),
      algebraMap K ↥F ((c i : 𝓞 K) : K) * θ ^ i = 0 := by
    have h2 : (∑ i ∈ Finset.range (n + 1),
          algebraMap K ↥F ((c i : 𝓞 K) : K) * θ ^ i)
        = algebraMap K ↥F ((b : 𝓞 K) : K) * (Polynomial.aeval θ p) := by
      rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hci := hc i hi
      rw [Algebra.smul_def, ← mul_assoc, ← map_mul]
      congr 1
      exact congrArg (algebraMap K ↥F) hci
    rw [h2, hpθ, mul_zero]
  refine ⟨c n, hγ0, ?_⟩
  set m : Polynomial (𝓞 K) := Polynomial.X ^ n +
    ∑ i ∈ Finset.range n, Polynomial.C (c n ^ (n - 1 - i) * c i) * Polynomial.X ^ i with hm
  have hmonic : m.Monic := by
    rw [hm]
    apply Polynomial.monic_X_pow_add
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine lt_of_le_of_lt (Finset.sup_le (a := ((n - 1 : ℕ) : WithBot ℕ)) fun i hi => ?_) ?_
    · exact (Polynomial.degree_C_mul_X_pow_le i _).trans
        (by exact_mod_cast Nat.le_pred_of_lt (Finset.mem_range.mp hi))
    · exact_mod_cast Nat.pred_lt (show n ≠ 0 from Nat.pos_iff_ne_zero.mp hn1)
  refine ⟨m, hmonic, ?_⟩
  have hw : ∀ i ∈ Finset.range n,
      algebraMap (𝓞 K) ↥F (c n ^ (n - 1 - i) * c i)
          * (algebraMap K ↥F (algebraMap (𝓞 K) K (c n)) * θ) ^ i
        = algebraMap K ↥F ((c n : 𝓞 K) : K) ^ (n - 1)
          * (algebraMap K ↥F ((c i : 𝓞 K) : K) * θ ^ i) := by
    intro i hi
    have hi' : i ≤ n - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hi)
    have e1 : algebraMap (𝓞 K) ↥F (c n ^ (n - 1 - i) * c i)
        = algebraMap K ↥F ((c n : 𝓞 K) : K) ^ (n - 1 - i)
          * algebraMap K ↥F ((c i : 𝓞 K) : K) := by
      rw [map_mul, map_pow, IsScalarTower.algebraMap_eq (𝓞 K) K ↥F,
        RingHom.comp_apply, RingHom.comp_apply]
    have e2 : algebraMap K ↥F ((c n : 𝓞 K) : K) ^ (n - 1 - i)
          * algebraMap K ↥F ((c n : 𝓞 K) : K) ^ i
        = algebraMap K ↥F ((c n : 𝓞 K) : K) ^ (n - 1) := by
      rw [← pow_add, Nat.sub_add_cancel hi']
    rw [e1, mul_pow]
    calc algebraMap K ↥F ((c n : 𝓞 K) : K) ^ (n - 1 - i)
            * algebraMap K ↥F ((c i : 𝓞 K) : K)
            * (algebraMap K ↥F ((c n : 𝓞 K) : K) ^ i * θ ^ i)
        = (algebraMap K ↥F ((c n : 𝓞 K) : K) ^ (n - 1 - i)
            * algebraMap K ↥F ((c n : 𝓞 K) : K) ^ i)
            * (algebraMap K ↥F ((c i : 𝓞 K) : K) * θ ^ i) := by ring
      _ = algebraMap K ↥F ((c n : 𝓞 K) : K) ^ (n - 1)
            * (algebraMap K ↥F ((c i : 𝓞 K) : K) * θ ^ i) := by rw [e2]
  have hterm : ∀ i ∈ Finset.range n,
      Polynomial.aeval (algebraMap K ↥F (algebraMap (𝓞 K) K (c n)) * θ)
          (Polynomial.C (c n ^ (n - 1 - i) * c i) * Polynomial.X ^ i)
        = algebraMap K ↥F ((c n : 𝓞 K) : K) ^ (n - 1)
          * (algebraMap K ↥F ((c i : 𝓞 K) : K) * θ ^ i) := by
    intro i hi
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    exact hw i hi
  have hwn : (algebraMap K ↥F (algebraMap (𝓞 K) K (c n)) * θ) ^ n
      = algebraMap K ↥F ((c n : 𝓞 K) : K) ^ (n - 1)
        * (algebraMap K ↥F ((c n : 𝓞 K) : K) * θ ^ n) := by
    have e : algebraMap K ↥F ((c n : 𝓞 K) : K) ^ n
        = algebraMap K ↥F ((c n : 𝓞 K) : K) ^ (n - 1)
          * algebraMap K ↥F ((c n : 𝓞 K) : K) := by
      have h := pow_succ (algebraMap K ↥F ((c n : 𝓞 K) : K)) (n - 1)
      rwa [Nat.sub_add_cancel hn1] at h
    rw [mul_pow, e]
    ring
  show Polynomial.aeval (algebraMap K ↥F (algebraMap (𝓞 K) K (c n)) * θ) m = 0
  rw [hm, map_add, map_sum, Finset.sum_congr rfl hterm, map_pow, Polynomial.aeval_X,
    hwn, ← Finset.mul_sum, ← mul_add,
    add_comm (algebraMap K ↥F ((c n : 𝓞 K) : K) * θ ^ n), ← Finset.sum_range_succ,
    hS, mul_zero]

/-- **C3α-1 §2.2 — the primitivity criterion at `F₀`.** An
element `z : ↥F₀` whose only `K`-automorphism fixers in
`L ≃ₐ[K] L` lie in `G₀` generates `F₀` over `K`: the
fixing subgroup of `K⟮z⟯` is contained in `G₀`, and the
Galois correspondence (`IntermediateField.le_iff_le` +
`fixingSubgroup_fixedField`) turns that into
`F₀ ≤ K⟮z⟯`. -/
theorem BSD_C3Alpha1_adjoin_eq_fixedField
    {z : ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))}
    (hz : ∀ σ : L ≃ₐ[K] L, σ (algebraMap
        ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L z)
        = algebraMap ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L z
      → σ ∈ BSD_C2_ramificationGroup (K := K) 𝔓 0) :
    IntermediateField.adjoin K
        {algebraMap ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L z}
      = BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0) := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    intro w hw
    simp only [Set.mem_singleton_iff] at hw
    rw [hw]
    exact z.2
  · have hfix : IntermediateField.fixingSubgroup
        (BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))
        = BSD_C2_ramificationGroup (K := K) 𝔓 0 :=
      IntermediateField.fixingSubgroup_fixedField
        (BSD_C2_ramificationGroup (K := K) 𝔓 0)
    rw [← IsGalois.fixedField_fixingSubgroup (IntermediateField.adjoin K
        {algebraMap ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L z}),
      IntermediateField.le_iff_le, hfix]
    intro σ hσ
    apply hz σ
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ _
      (IntermediateField.subset_adjoin K _ (Set.mem_singleton _))

/-- **C3α-1 §2.3 — transport between the integral and field
adjoins.** For an integral `z : ↥F`, the `K`-adjoin of
`(z : ↥F)` in `↥F` is `⊤` iff the `K`-adjoin of its image
in `L` is `F`: the two are related by
`IntermediateField.adjoin_map` along `F.val`, and
`E.map F.val = F` iff `E = ⊤` since `F.val` is the subtype
inclusion. -/
theorem BSD_C3Alpha1_adjoin_top_iff {F : IntermediateField K L} [NumberField ↥F]
    {z : 𝓞 ↥F} (hz : IsIntegral K (z : ↥F)) :
    Algebra.adjoin K {(z : ↥F)} = ⊤ ↔
      IntermediateField.adjoin K {algebraMap ↥F L (z : ↥F)} = F := by
  have hmap : (IntermediateField.adjoin K {(z : ↥F)}).map F.val
      = IntermediateField.adjoin K {algebraMap ↥F L (z : ↥F)} := by
    rw [IntermediateField.adjoin_map]
    simp [Set.image_singleton]
  have hsub : (IntermediateField.adjoin K {(z : ↥F)}).toSubalgebra
      = Algebra.adjoin K {(z : ↥F)} :=
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hz.isAlgebraic
  have hmem : ∀ w : L, w ∈ (IntermediateField.adjoin K {(z : ↥F)}).map F.val ↔
      ∃ x ∈ IntermediateField.adjoin K {(z : ↥F)}, (x : L) = w := by
    intro w
    constructor
    · intro hw
      change w ∈ (IntermediateField.adjoin K {(z : ↥F)}).toSubalgebra.map F.val at hw
      obtain ⟨x, hx, hxy⟩ := Subalgebra.mem_map.mp hw
      exact ⟨x, hx, hxy⟩
    · rintro ⟨x, hx, rfl⟩
      change (x : L) ∈ (IntermediateField.adjoin K {(z : ↥F)}).toSubalgebra.map F.val
      exact Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩
  constructor
  · intro h
    have hE : IntermediateField.adjoin K {(z : ↥F)} = ⊤ := by
      apply IntermediateField.toSubalgebra_injective
      rw [hsub, h, IntermediateField.top_toSubalgebra]
    have htopmap : (⊤ : IntermediateField K ↥F).map F.val = F := by
      apply le_antisymm
      · intro w hw
        change w ∈ (⊤ : IntermediateField K ↥F).toSubalgebra.map F.val at hw
        obtain ⟨x, -, hxy⟩ := Subalgebra.mem_map.mp hw
        rw [← hxy]
        exact x.2
      · intro w hw
        change w ∈ (⊤ : IntermediateField K ↥F).toSubalgebra.map F.val
        exact Subalgebra.mem_map.mpr ⟨⟨w, hw⟩, Algebra.mem_top, rfl⟩
    rw [← hmap, hE]
    exact htopmap
  · intro h
    rw [← hmap] at h
    rw [← hsub, eq_top_iff]
    intro y _
    have hyF : algebraMap ↥F L (y : ↥F)
        ∈ (IntermediateField.adjoin K {(z : ↥F)}).map F.val := by
      rw [h]
      exact y.2
    obtain ⟨x, hx, hxy⟩ := (hmem _).mp hyF
    have hxy' : x = y := Subtype.ext hxy
    rw [← hxy']
    exact hx

/-! ### §3. The adjustment -/

/- **C3α-1 §3.1 — an integral primitive element.** Some
`w : 𝓞 ↥F₀` generates `↥F₀` over `K`: take a field
primitive element (the pin's primitive element theorem;
`↥F₀/K` is separable) and clear its denominators by §2.1;
scaling by a nonzero element of `K` does not change the
adjoin. The cleared element is integral over `𝓞 K`, hence
over `ℤ` (`isIntegral_trans`, every element of `𝓞 K` being
integral over `ℤ`), so it is an element of `𝓞 ↥F₀`.
Budget disclosure (T2 precedent): the two `set_option`
lines below raise only elaboration budgets for this
declaration; no statement is altered. -/
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
theorem BSD_C3Alpha1_integral_primitive_element :
    ∃ w : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)),
      Algebra.adjoin K
        {algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
          ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) w} = ⊤ := by
  haveI : NumberField ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) :=
    { to_charZero := inferInstance,
      to_finiteDimensional := FiniteDimensional.trans ℚ K _ }
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element K
    ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))
  obtain ⟨a, ha0, hint⟩ := BSD_C3Alpha1_exists_integral_multiple θ
  have haK : algebraMap (𝓞 K) K a ≠ 0 := by
    intro h
    exact ha0 (Subtype.ext h)
  have hc : algebraMap K ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))
        (algebraMap (𝓞 K) K a) ≠ 0 :=
    (map_ne_zero_iff _ (RingHom.injective _)).mpr haK
  haveI : IsScalarTower ℤ (𝓞 K)
      ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) :=
    IsScalarTower.of_algebraMap_eq (fun x => by simp)
  refine ⟨⟨algebraMap K ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))
    (algebraMap (𝓞 K) K a) * θ, by
    rw [mem_integralClosure_iff]
    exact isIntegral_trans _ hint⟩, ?_⟩
  show Algebra.adjoin K
    {algebraMap K ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))
      (algebraMap (𝓞 K) K a) * θ} = ⊤
  have hθint : IsIntegral K θ := isIntegral_of_noetherian inferInstance θ
  have htop : Algebra.adjoin K {θ} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hθint.isAlgebraic, hθ,
      IntermediateField.top_toSubalgebra]
  have hmem : θ ∈ Algebra.adjoin K
      {algebraMap K ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))
        (algebraMap (𝓞 K) K a) * θ} := by
    have h1 : algebraMap K ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))
          (algebraMap (𝓞 K) K a) * θ ∈ Algebra.adjoin K
        {algebraMap K ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))
          (algebraMap (𝓞 K) K a) * θ} :=
      Algebra.subset_adjoin (Set.mem_singleton _)
    have h2 : (algebraMap K ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))
          (algebraMap (𝓞 K) K a))⁻¹ ∈ Algebra.adjoin K
        {algebraMap K ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))
          (algebraMap (𝓞 K) K a) * θ} := by
      have e : (algebraMap K ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))
            (algebraMap (𝓞 K) K a))⁻¹
          = algebraMap K ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))
            ((algebraMap (𝓞 K) K a)⁻¹) := by
        rw [map_inv₀]
      rw [e]
      exact Subalgebra.algebraMap_mem _ _
    have h3 := Subalgebra.mul_mem _ h2 h1
    rwa [inv_mul_cancel_left₀ hc] at h3
  apply le_antisymm
  · exact le_top
  · rw [← htop, Algebra.adjoin_le_iff]
    exact Set.singleton_subset_iff.mpr hmem

/- **C3α-1 §3.2 — the adjustment at `F₀`.** With `y` the
residue generator of §1 and `w` the integral primitive
element of §3.1, the adjusted element is
`x = y + algebraMap (𝓞 K) (𝓞 ↥F₀) t * w` for a scalar
`t ∈ 𝔭` chosen below. The scalar term lies in `𝔓₀F₀`
(`t ∈ 𝔭` and §0.1), so `x` and `y` have the same residue
and the residue generation of §1 persists. In `L`, with
`tL = algebraMap (𝓞 K) L t`, `x` maps to
`yL + tL * wL`; an automorphism `σ ∉ G₀` moves `wL`
(§2.2's criterion read through §3.1's generation: `σ`
fixing `wL` lies in the fixing subgroup of `K⟮wL⟯ = F₀`,
which is `G₀`), and `σ` fixing `xL` would force
`tL = (yL - σ yL) / (σ wL - wL)`. There are finitely many
such bad values (one per `σ ∉ G₀` in the finite group
`L ≃ₐ[K] L`), while `𝔭` is infinite (it contains the
distinct multiples `n • a₀` of any nonzero `a₀ ∈ 𝔭`, and
`algebraMap (𝓞 K) L` is injective), so `t` can be chosen
in `𝔭` with `tL` avoiding every bad value; §2.2's
criterion then gives `K⟮xL⟯ = F₀`, and §2.3 transports
back to `Algebra.adjoin K {x} = ⊤`.
Budget disclosure (T2 precedent): the two `set_option`
lines below raise only elaboration budgets for this
declaration; no statement is altered. -/
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
theorem BSD_C3Alpha1_adjusted_at_fixedField (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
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
  obtain ⟨y, hy⟩ := BSD_C3Alpha1_residue_generator h𝔭0 h𝔓0 h𝔓𝔭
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
  refine ⟨x, ?_, ?_⟩
  · exact (BSD_C3Alpha1_adjoin_top_iff (isIntegral_of_noetherian inferInstance _)).mpr hfield
  · rw [hres]
    exact hy

/- **C3α-1 headline — the adjusted primitive element (the
frozen deliverable, C3ALPHA-SCOPING-2026-12-15 §3).** Over
the abstract intermediate field `F` with `hF : F = F₀`,
transport of §3.2 along `hF`. The second adjoin is B4
§0.3's quotient algebra form at the prime
`𝔓₀F = 𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))` below `𝔓`.
Budget disclosure (T2 precedent): the two `set_option`
lines below raise only elaboration budgets for this
declaration; no statement is altered. -/
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
theorem BSD_C3Alpha1_adjusted_primitive_element {F : IntermediateField K L} [NumberField ↥F]
    (hF : F = BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))
    (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) :
    ∃ x : 𝓞 ↥F,
      Algebra.adjoin K {(algebraMap (𝓞 ↥F) ↥F) x} = ⊤ ∧
        @Algebra.adjoin (𝓞 K ⧸ 𝔭)
          (𝓞 ↥F ⧸ 𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) _ _
          (BSD_B4_algebraQuotientOfComapEq (BSD_C3Alpha1_comap_inertiaPrime h𝔓𝔭))
          {Ideal.Quotient.mk _ x} = ⊤ := by
  subst hF
  exact BSD_C3Alpha1_adjusted_at_fixedField h𝔭0 h𝔓0 h𝔓𝔭

end Towers.BSD
