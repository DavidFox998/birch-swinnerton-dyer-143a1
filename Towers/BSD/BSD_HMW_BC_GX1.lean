import Mathlib
import Towers.BSD.BSD_HMW_BC_A2
import Towers.BSD.BSD_HMW_BC_B4
import Towers.BSD.BSD_HMW_BC_C2c
import Towers.BSD.BSD_HMW_BC_C2Gen
import Towers.BSD.BSD_HMW_BC_C2d
import Towers.BSD.BSD_HMW_BC_C3Alpha1

/-!
# BSD_HMW_BC_GX1 — good-x construction, brick GX-1 of 5:
# landed inputs assembly

Fired by David's word 2026-12-15 16:11 PST. Contents are
exactly the frozen GX-1 deliverables of
`GOODX-SCOPING-2026-12-15.md` §4:

* **§1** — draft §1's `e(𝔓₀F | 𝔭) = 1` **landed**: the
  inertia prime of the fixed field `F₀` is unramified over
  `𝔭`. The statement and proof are carried verbatim from
  the gated C3α-2a draft (`57b51929…`, banked at
  `c3alpha/BSD_HMW_BC_C3Alpha2a_DRAFT.lean`, which stays
  banked history, untracked, byte-untouched); only the
  theorem name is GX-1's.
* **§2** — the `(K, ↥F)` residue package cited in one
  place, at `F₀ = BSD_C2Gen_fixedField
  (BSD_C2_ramificationGroup 𝔓 0)`: C3α-1's residue
  generator (`BSD_GX1_adjusted_at_fixedField`), B4 §7
  separability at `(K, ↥F₀)`
  (`BSD_GX1_residue_separable`), and C2gen (G1)
  (`BSD_GX1_residue_surjective`). Each is a direct
  citation of the landed theorem, restated at the fixed
  field so GX-2..GX-5 import one module.

No (α)-level and no (c)-level claim is made here: this is
the inputs assembly, brick 1 of 5 of the good-x
construction.

PIN: build-head tree, Lean / Mathlib **v4.12.0**.

## Caveats carried forward (printed, not absorbed)

* The instance-binder caveat from L1/T4/B4 stands: L3 still
  owes the A3-basis localised algebra package. This module
  does not consume it; the localised algebra packages it
  needs over the intermediate field are installed locally
  from A2's landed plumbing (the three
  `attribute [local instance]` lines after the namespace
  opening), as in C1/B4/C3α-1 and the draft.
* Budget: two budget-only `set_option` pairs
  (synthInstance.maxHeartbeats 400000 /
  maxHeartbeats 1600000) stand before §2.1 and §2.2,
  disclosed at their sites under the T2 precedent; they
  raise only elaboration budgets, no statement is altered.
  The
  file also installs `attribute [local instance]
  Ideal.Quotient.field` (B4/C2d/C3α-1 precedent, disclosed
  here).
PORT NOTE (Route 1 S10, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim
except the pin's renamed-definition name forms in (1) (same
content, B4/C2d precedent). Repairs: (1)
`Ideal.ramificationIdx (algebraMap R S) p P` ->
`Ideal.ramificationIdx' p P` (13 sites, statements included)
and the `inertiaDeg` analogue (2 sites); (2)
`FiniteDimensional.finrank` -> `Module.finrank` (2 sites);
(3) `Ideal.sum_ramification_inertia` now sums over
`IsDedekindDomain.primesOverFinset`: converted to
`BSD_T1_primesAbove` by a membership ext (`hfin`, C2d (8)
precedent) before the singleton rewrite; (4) `hf2` closes
through `Ideal.inertiaDeg'_eq_inertiaDeg` (C2d precedent),
since `BSD_C2Gen_inertiaDeg_eq_one` is stated at this pin
with `Ideal.inertiaDeg`. Original header above carried
verbatim.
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

/-! ### §1. The inertia prime is unramified: `e(𝔓₀F | 𝔭) = 1`

The arithmetic is C2d §6's, reassembled: `|G₀| = e(𝔓 | 𝔭)`
(C2c/C2d (L7), landed as `BSD_C2_card_ramificationGroup_zero`),
`|G₀| = [L : F₀]` (`BSD_C2d_card_fixedField`), the tower
identity `e(𝔓 | 𝔭) = e(𝔓 | 𝔓₀F) * e(𝔓₀F | 𝔭)` (factorisation
multiplicativity, as in C2d's proof), and
`e(𝔓 | 𝔓₀F) * f(𝔓 | 𝔓₀F) = [L : F₀]` with `f(𝔓 | 𝔓₀F) = 1`
(the pin's `Ideal.sum_ramification_inertia` over the
singleton `BSD_C2d_primesAbove_fixedField`, plus C2gen's
inertia-degree corollary). Cancellation gives
`e(𝔓₀F | 𝔭) = 1`. -/

/-- **GX-1 §1 — the prime of `𝓞 ↥F₀` below `𝔓` is
unramified over `𝔭`:** the ramification index of
`𝔓₀F := 𝔓.comap (algebraMap (𝓞 ↥F₀) (𝓞 L))` over `𝔭`,
where `F₀` is the inertia fixed field, equals `1`.
(Carried verbatim from the gated C3α-2a draft §1.) -/
theorem BSD_GX1_ramificationIdx_inertiaPrime_eq_one
    (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) :
    Ideal.ramificationIdx'
      𝔭 (𝔓.comap (algebraMap
        (𝓞 ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) = 1 := by
  classical
  haveI : NumberField ↥(BSD_C2Gen_fixedField
      (BSD_C2_ramificationGroup (K := K) 𝔓 0)) :=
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
  have hF0 : 𝔓.comap (algebraMap
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
      (𝓞 L)) ≠ ⊥ :=
    BSD_C2d_comap_fixedField_ne_bot h𝔭0 h𝔓𝔭
  have hFmax : (𝔓.comap (algebraMap
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
      (𝓞 L))).IsMaximal :=
    (inferInstance : (𝔓.comap (algebraMap
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
      (𝓞 L))).IsPrime).isMaximal hF0
  -- `|G₀| = e(𝔓 | 𝔭)` (landed (L7)) and `|G₀| = [L : F₀]`.
  have hcard : Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0)
      = Ideal.ramificationIdx' 𝔭 𝔓 :=
    BSD_C2_card_ramificationGroup_zero h𝔭0 h𝔓0 h𝔓𝔭
  have hF0card : Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0)
      = Module.finrank
          ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))
          L :=
    BSD_C2d_card_fixedField
  -- The fixed-field count `[L : F₀] = e₂ * f₂` (C2d §6 (ii)).
  have hsumF : Module.finrank
        ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L
      = Ideal.ramificationIdx'
          (𝔓.comap (algebraMap
            (𝓞 ↥(BSD_C2Gen_fixedField
              (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) 𝔓
        * Ideal.inertiaDeg'
            (𝔓.comap (algebraMap
              (𝓞 ↥(BSD_C2Gen_fixedField
                (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) 𝔓 := by
    haveI : IsIntegralClosure (𝓞 L)
        (𝓞 ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0))) L :=
      IsIntegralClosure.tower_top (R := ℤ)
    haveI : IsScalarTower
        (𝓞 ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L) L :=
      BSD_A2_isScalarTower_ringOfIntegers
    haveI : IsNoetherian
        (𝓞 ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L) :=
      IsIntegralClosure.isNoetherian
        (𝓞 ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
        ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))
        L (𝓞 L)
    have h := Ideal.sum_ramification_inertia
      ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L
      (R := 𝓞 ↥(BSD_C2Gen_fixedField
        (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
      (S := 𝓞 L)
      (p := 𝔓.comap (algebraMap
        (𝓞 ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) hF0
    have hfin : IsDedekindDomain.primesOverFinset
          (𝔓.comap (algebraMap
            (𝓞 ↥(BSD_C2Gen_fixedField
              (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) (𝓞 L)
        = BSD_T1_primesAbove
            (𝔓.comap (algebraMap
              (𝓞 ↥(BSD_C2Gen_fixedField
                (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) := by
      ext 𝔔
      rw [IsDedekindDomain.mem_primesOverFinset_iff hF0]
      constructor
      · intro h𝔔
        exact (BSD_T1_mem_primesAbove hFmax hF0).mpr
          ⟨h𝔔.1, Ideal.ne_bot_of_mem_primesOver hF0 h𝔔, h𝔔.2.over.symm⟩
      · intro h𝔔
        obtain ⟨h1, h2, h3⟩ := (BSD_T1_mem_primesAbove hFmax hF0).mp h𝔔
        exact ⟨h1, ⟨h3.symm⟩⟩
    rw [hfin,
      BSD_C2d_primesAbove_fixedField h𝔭0 h𝔓0 h𝔓𝔭,
      Finset.sum_singleton] at h
    exact h.symm
  have hf2 : Ideal.inertiaDeg'
        (𝔓.comap (algebraMap
          (𝓞 ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) 𝔓
      = 1 := by
    haveI : (𝔓.comap (BSD_C2Gen_ringOfIntegersMap
        (BSD_C2_ramificationGroup (K := K) 𝔓 0))).IsMaximal := by
      rw [BSD_C2d_ringOfIntegersMap_fixedField]
      exact hFmax
    have h := BSD_C2Gen_inertiaDeg_eq_one
      (BSD_C2_ramificationGroup (K := K) 𝔓 0) 𝔓 h𝔓0 (fun σ hσ x => by
        have hmem : ∀ x : 𝓞 L,
            BSD_C2_restrictRingEquiv σ x - x ∈ 𝔓 ^ (0 + 1) :=
          (BSD_C2_mem_ramificationGroup σ 𝔓 0).mp hσ
        simpa using hmem x)
    haveI : 𝔓.IsMaximal := Ideal.IsPrime.isMaximal inferInstance h𝔓0
    haveI := hFmax
    exact (Ideal.inertiaDeg'_eq_inertiaDeg
      (𝔓.comap (algebraMap
        (𝓞 ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) 𝔓).trans h
  -- Hence `e₂ = |G₀|`.
  have he2 : Ideal.ramificationIdx'
        (𝔓.comap (algebraMap
          (𝓞 ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) 𝔓
      = Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) := by
    rw [hf2, mul_one] at hsumF
    rw [← hsumF, ← hF0card]
  -- The tower identity `e = e₂ * e₁` and `e₁ ≥ 1` (C2d §6 (iii)).
  have hcomapK : (𝔓.comap (algebraMap
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
      (𝓞 L))).comap (algebraMap (𝓞 K)
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))))
      = 𝔭 := by
    rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq (𝓞 K)
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
      (𝓞 L)]
    exact h𝔓𝔭
  have he1 : 1 ≤ Ideal.ramificationIdx'
      𝔭 (𝔓.comap (algebraMap
        (𝓞 ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) := by
    have hne : 𝔭.map (algebraMap (𝓞 K)
        (𝓞 ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0)))) ≠ 0 := by
      have h0 := BSD_T1_map_ne_bot (K := K)
        (L := ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0))) h𝔭0
      simpa only [Ideal.zero_eq_bot] using h0
    have hmem : (𝔓.comap (algebraMap
        (𝓞 ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L)))
        ∈ UniqueFactorizationMonoid.normalizedFactors
          (𝔭.map (algebraMap (𝓞 K)
            (𝓞 ↥(BSD_C2Gen_fixedField
              (BSD_C2_ramificationGroup (K := K) 𝔓 0))))) := by
      rw [UniqueFactorizationMonoid.mem_normalizedFactors_iff hne]
      refine ⟨Ideal.prime_of_isPrime hF0 hFmax.isPrime, ?_⟩
      rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap, hcomapK]
    rw [BSD_B4_ramificationIdx_eq_factorization h𝔭0 hFmax.isPrime hF0,
      factorization_eq_count]
    exact Multiset.count_pos.mpr hmem
  have htower : Ideal.ramificationIdx' 𝔭 𝔓
      = Ideal.ramificationIdx'
          (𝔓.comap (algebraMap
            (𝓞 ↥(BSD_C2Gen_fixedField
              (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) 𝔓
        * Ideal.ramificationIdx' 𝔭
            (𝔓.comap (algebraMap
              (𝓞 ↥(BSD_C2Gen_fixedField
                (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) := by
    have hmap : (𝔭.map (algebraMap (𝓞 K)
        (𝓞 ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0))))).map
        (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))
      = 𝔭.map (algebraMap (𝓞 K) (𝓞 L)) := by
      rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq (𝓞 K)
        (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
        (𝓞 L)]
    have h1 := BSD_C2d_factorization_map (K' := ↥(BSD_C2Gen_fixedField
        (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (L' := L)
      (I := 𝔭.map (algebraMap (𝓞 K)
        (𝓞 ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0)))))
      (BSD_T1_map_ne_bot h𝔭0) inferInstance h𝔓0 hF0
    rw [hmap, ← BSD_B4_ramificationIdx_eq_factorization h𝔭0 inferInstance
      h𝔓0, ← BSD_B4_ramificationIdx_eq_factorization h𝔭0 hFmax.isPrime
      hF0] at h1
    exact h1
  -- Cancellation: `e₂ * e₁ = e = |G₀| = e₂` with `e₂ ≥ 1`.
  have hcardpos : 0 < Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) :=
    Nat.card_pos
  have he2pos : 0 < Ideal.ramificationIdx' (𝔓.comap (algebraMap
        (𝓞 ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) 𝔓 := by
    rw [he2]; exact hcardpos
  apply Nat.mul_left_cancel he2pos
  calc Ideal.ramificationIdx'
          (𝔓.comap (algebraMap
            (𝓞 ↥(BSD_C2Gen_fixedField
              (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) 𝔓
        * Ideal.ramificationIdx' 𝔭
            (𝔓.comap (algebraMap
              (𝓞 ↥(BSD_C2Gen_fixedField
                (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L)))
      = Ideal.ramificationIdx' 𝔭 𝔓 := htower.symm
    _ = Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) := hcard.symm
    _ = Ideal.ramificationIdx'
          (𝔓.comap (algebraMap
            (𝓞 ↥(BSD_C2Gen_fixedField
              (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) 𝔓
        * 1 := by rw [he2, mul_one]

/-! ### §2. The `(K, ↥F₀)` residue package, cited in one place

The three landed residue inputs at the inertia fixed field
`F₀`, restated so GX-2..GX-5 cite one module: C3α-1's
adjusted primitive element (primitivity + residue
generation for *some* `x` — no goodness is inherited from
it, per the scoping's rule), B4 §7.1's separability of the
residue extension at `(K, ↥F₀)`, and C2gen's (G1) residue
surjectivity at `H = G₀`. -/

/- **GX-1 §2.1 — C3α-1's residue generator at the fixed
field, cited:** some `x : 𝓞 ↥F₀` is primitive over `K` and
its residue generates the residue extension at `𝔓₀F`. This
is `BSD_C3Alpha1_adjusted_at_fixedField` verbatim; the
good `x` of GX-3 is a new choice, not this one.
Budget disclosure (T2 precedent): the two `set_option`
lines below raise only elaboration budgets for this
declaration (the same pair C3α-1 carries before the
theorem cited); no statement is altered. -/
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
theorem BSD_GX1_adjusted_at_fixedField (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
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
          {Ideal.Quotient.mk _ x} = ⊤ :=
  BSD_C3Alpha1_adjusted_at_fixedField h𝔭0 h𝔓0 h𝔓𝔭

/- **GX-1 §2.2 — B4 §7 separability at `(K, ↥F₀)`,
cited:** the residue extension `𝓞 ↥F₀ ⧸ 𝔓₀F` over
`𝓞 K ⧸ 𝔭` (quotient algebra of B4 §0.3) is separable.
This is `BSD_B4_residue_separable` at the fixed field.
Budget disclosure (T2 precedent): the two `set_option`
lines below raise only elaboration budgets for this
declaration; no statement is altered. -/
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
theorem BSD_GX1_residue_separable (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) :
    @Algebra.IsSeparable (𝓞 K ⧸ 𝔭)
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) ⧸
        𝔓.comap (algebraMap
          (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L)))
      _ _
      (BSD_B4_algebraQuotientOfComapEq (by
        haveI : NumberField ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 0)) :=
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
        rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq (𝓞 K)
          (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
          (𝓞 L)]
        exact h𝔓𝔭)) := by
  haveI : NumberField ↥(BSD_C2Gen_fixedField
      (BSD_C2_ramificationGroup (K := K) 𝔓 0)) :=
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
  have hF0 : 𝔓.comap (algebraMap
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
      (𝓞 L)) ≠ ⊥ :=
    BSD_C2d_comap_fixedField_ne_bot h𝔭0 h𝔓𝔭
  have hcomapK : (𝔓.comap (algebraMap
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
      (𝓞 L))).comap (algebraMap (𝓞 K)
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))))
      = 𝔭 := by
    rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq (𝓞 K)
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
      (𝓞 L)]
    exact h𝔓𝔭
  exact BSD_B4_residue_separable 𝔭 h𝔭0 inferInstance hF0 hcomapK

/-- **GX-1 §2.3 — C2gen (G1) at `H = G₀`, cited:** the
residue map from `𝓞 ↥F₀` onto `𝓞 L ⧸ 𝔓` is surjective.
This is `BSD_C2Gen_residue_surjective` at the inertia
group; its fixed-field hypothesis is membership in
`G₀ = BSD_C2_ramificationGroup 𝔓 0` itself. -/
theorem BSD_GX1_residue_surjective (h𝔓0 : 𝔓 ≠ ⊥) :
    Function.Surjective fun b : 𝓞 ↥(BSD_C2Gen_fixedField
        (BSD_C2_ramificationGroup (K := K) 𝔓 0)) =>
      Ideal.Quotient.mk 𝔓 (BSD_C2Gen_ringOfIntegersMap
        (BSD_C2_ramificationGroup (K := K) 𝔓 0) b) :=
  BSD_C2Gen_residue_surjective (BSD_C2_ramificationGroup (K := K) 𝔓 0) 𝔓
    h𝔓0 (fun σ hσ x => by
      have hmem : ∀ x : 𝓞 L,
          BSD_C2_restrictRingEquiv σ x - x ∈ 𝔓 ^ (0 + 1) :=
        (BSD_C2_mem_ramificationGroup σ 𝔓 0).mp hσ
      simpa using hmem x)

end Towers.BSD
