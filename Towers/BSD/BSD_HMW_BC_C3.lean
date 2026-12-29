import Mathlib
import Towers.BSD.BSD_HMW_BC_C1
import Towers.BSD.BSD_HMW_BC_C2d
import Towers.BSD.BSD_HMW_BC_GX5

/-!
# BSD_HMW_BC_C3 — (c) programme Stage C3: Hilbert's different formula

PIN: build-head tree, Lean / Mathlib **v4.12.0**. Imports: Mathlib,
`Towers.BSD.BSD_HMW_BC_C1` (landed — the different tower identity),
`Towers.BSD.BSD_HMW_BC_C2d` (landed — C2's cardinals (L7) and
quotient injections (L8)) and `Towers.BSD.BSD_HMW_BC_GX5`
(landed — (α), the unramified half, via the good-x construction
GX-1…GX-5 with the C3α-2 package beneath it); C2a (D1)/(D2),
C2b (D3) + the bridge
(L1), C2c (D4), (L2)–(L5), (L6′), the generation brick C2gen
((G1)–(G3)), the trace decomposition theory T1–T4, B4's
separability package and B5's assembly of (b) come in transitively.

## Frozen target (BC-PROGRAMME-SCOPING-2026-12-11, C3 stage;
## C2-SCOPING-2026-12-14, §2, the form C3 was frozen to consume)

In the Galois case, for a prime `𝔓 ≠ ⊥` of `𝓞 L` above a maximal
prime `𝔭 ≠ ⊥` of `𝓞 K`, the exponent of `𝔓` in the different is
the sum over the ramification filtration steps of
`(|G_i| − 1)`:

`factorization (differentIdeal (𝓞 K) (𝓞 L)) 𝔓
  = ∑ i ∈ Finset.range N, (Nat.card (BSD_C2_ramificationGroup 𝔓 i) − 1)`

for any `N` with `BSD_C2_ramificationGroup 𝔓 N = ⊥` (the terms
vanish past `N` by (L4) antitonicity; consumers obtain `N` from
(L5), `BSD_C2_exists_ramificationGroup_eq_bot`). This is the
scoping's `∑ i, (|G_i| − 1)` written with its finite support, the
form the brief for this fire fixed. The proof's spine is the
equivalent double count
`∑_{σ ∈ G₀, σ ≠ 1} v_𝔓(σπ − π)` (§3), transported through the
inertia fixed field `F₀` (§§1–2, §4) and the conductor formula
at `F₀` (§5); the exponent at the prime of `F₀` below `𝔓`
vanishes (§6), which is the unramified half of the formula over
the tower `K ⊆ F₀ ⊆ L` read through C1's tower identity.

C3 is one stage of (c). It makes no (c)-level claim: C4-wild
and C5 remain.

## Status (completed 2026-12-16, on the C3 re-fire)

§§0–4.4 are carried verbatim from the gated draft of
2026-12-15 (banked as `BSD_HMW_BC_C3_DRAFT.lean` in the c3/
bank; the 2026-12-15 fire STOPPED at the honest-stop gate
because (α) did not exist — see the STOPPED record in the
c3/ bank): §§0–3 (the two ramification indices at `F₀`, the
tower factorisation, the survival count and the double
count), §4.1 (the extended prime `𝔓₀F` is `𝔓 ^ e(𝔓 | 𝔓₀F)`),
§4.2 (the conductor at `F₀` is prime to `𝔓`), §4.3 (a
uniformizer at `𝔓` generates `L` over `F₀`), §4.4 = (β)
(the `F₀`-half of the formula: the exponent of `𝔓` in the
different of `L/F₀` is the filtration sum). (α) — the
exponent of `𝔓₀F` in the different of `F₀/K` vanishes, the
unramified half — has since landed as `BSD_GX5_alpha`
(GX-5, on the good-x construction GX-1…GX-5 and the C3α-2
package). §5 of this file is the headline assembly priced
in the STOPPED record: §2 at `F := F₀` + (β) +
`e(𝔓 | 𝔓₀F)` × (α), the last term vanishing by (α).
`BSD_C3_hilbert_different_formula` (§5) states the frozen
headline above, verbatim.

## Caveats carried forward (printed, not absorbed)

* The instance-binder caveat from L1/T4/B4 stands: L3 still owes
  the A3-basis localised algebra package. This module does not
  consume it; the localised algebra packages it needs over the
  inertia fixed field are installed locally from A2's landed
  plumbing, as in C1/B4 (the three `attribute [local instance]`
  lines after the namespace opening), and the intermediate-field
  sections are stated over an abstract `F : IntermediateField K L`
  carrying `[NumberField ↥F]` as a variable instance — at this
  pin there is no `NumberField ↥F` instance for intermediate
  fields, and C2d's `haveI` pattern does not reach statements.
* Budget: no `set_option` lines are used in §§0–3. Any later
  section that needs one discloses it at its site under the T2
  precedent. The file also installs
  `attribute [local instance] Ideal.Quotient.field` (B4/C2d
  precedent, disclosed here).
PORT NOTE (Route 1 S12, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim
except the pin's renamed-definition name forms in (1), (2)
(same content, B4/C2d precedent). Repairs: (1)
`Ideal.ramificationIdx (algebraMap R S) p P` ->
`Ideal.ramificationIdx' p P` and the `inertiaDeg` analogue
(31 + 5 sites, statements included); (2)
`FiniteDimensional.finrank` -> `Module.finrank` (8 sites);
(3) `Finset.filter_card_add_filter_neg_card_eq_card` ->
`Finset.card_filter_add_card_filter_not`;
(4) `IntermediateField.adjoin_simple_toSubalgebra_of_integral`
-> `IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic`
with `hIntF.isAlgebraic`; (5) `Ideal.sum_ramification_inertia`
now sums over `IsDedekindDomain.primesOverFinset`: converted
to `BSD_T1_primesAbove` by a membership ext at both sites
(C2d precedent), and `BSD_C2Gen_inertiaDeg_eq_one` is stated
at this pin with `Ideal.inertiaDeg`, so `hf2` (§1a) closes
through `Ideal.inertiaDeg'_eq_inertiaDeg` (C2d precedent);
(6) five multiline singleton `Ideal.span {…}` terms joined
onto one line each (the pin's parser rejects the multiline
form, TAIL3 precedent); (7) the `Submodule.span_induction`
call in §4.2 reordered to the pin's argument order
(membership proof last, add/smul cases take the membership
proofs as extra binders, C1 precedent); (8) the
`Finset.induction` insert case in §4.4 binds its four
arguments by name at this pin (`insert σ s hσ ih`, no
`rename_i`). Original header above carried verbatim.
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

/-! ### §0. The inertia fixed field and the prime below `𝔓`

Throughout, `F₀` denotes the inertia fixed field
`BSD_C2Gen_fixedField (BSD_C2_ramificationGroup 𝔓 0)` (written
out in full, as in C2d §6) and `𝔓₀` the prime of `𝓞 F₀` below
`𝔓`, i.e. `𝔓.comap (algebraMap (𝓞 F₀) (𝓞 L))`. -/

/-- **C3 §0 — the prime below `𝔓` in the inertia fixed field is
nonzero** (C2d §6's comap computation, restated as a standalone
fact for this module's sections). -/
theorem BSD_C3_inertiaPrime_ne_bot (h𝔭0 : 𝔭 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) :
    𝔓.comap (algebraMap
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
      (𝓞 L)) ≠ ⊥ :=
  BSD_C2d_comap_fixedField_ne_bot h𝔭0 h𝔓𝔭

/-! ### §1. The two ramification indices over `F₀`

The fundamental identity over `F₀` at its unique prime above
`𝔭` (C2d: `BSD_C2d_primesAbove_fixedField`), the residue degree
`1` over the inertia fixed field (C2gen (G1)) and the
fixed-field count (C2d: `BSD_C2d_card_fixedField`) give
`e(𝔓 | 𝔓₀) = |G₀|`; the tower identity `e = e(𝔓 | 𝔓₀) ·
e(𝔓₀ | 𝔭)` (C2d §6, from `BSD_C2d_factorization_map`) and
(L7)'s `|G₀| = e` then force `e(𝔓₀ | 𝔭) = 1`: the prime below
`𝔓` is unramified over `𝔭`. -/

/-- **C3 §1a — `e(𝔓 | 𝔓₀) = |G₀|`:** over the inertia fixed
field, the ramification index of the unique prime above `𝔭`
is the cardinal of the inertia group. -/
theorem BSD_C3_ramificationIdx_inertia (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) :
    Ideal.ramificationIdx' (𝔓.comap (algebraMap
        (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
        (𝓞 L))) 𝔓
      = Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) := by
  classical
  haveI : NumberField ↥(BSD_C2Gen_fixedField
      (BSD_C2_ramificationGroup (K := K) 𝔓 0)) :=
    { to_charZero := inferInstance,
      to_finiteDimensional := FiniteDimensional.trans ℚ K _ }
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
  haveI : IsIntegralClosure (𝓞 L)
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
      L :=
    IsIntegralClosure.tower_top (R := ℤ)
  haveI : IsScalarTower
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
      (𝓞 L) L :=
    BSD_A2_isScalarTower_ringOfIntegers
  haveI : IsNoetherian
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
      (𝓞 L) :=
    IsIntegralClosure.isNoetherian
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
      ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))
      L (𝓞 L)
  have h := Ideal.sum_ramification_inertia
    ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L
    (R := 𝓞 ↥(BSD_C2Gen_fixedField
      (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
    (S := 𝓞 L)
    (p := 𝔓.comap (algebraMap
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
      (𝓞 L))) hF0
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
  have hf2 : Ideal.inertiaDeg' (𝔓.comap (algebraMap
        (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
        (𝓞 L))) 𝔓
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
  rw [hf2, mul_one] at h
  rw [h]
  exact BSD_C2d_card_fixedField.symm

/-- **C3 §1b — `e(𝔓₀ | 𝔭) = 1`:** the prime of the inertia
fixed field below `𝔓` is unramified over `𝔭`. From the tower
identity `e = e(𝔓 | 𝔓₀) · e(𝔓₀ | 𝔭)` (C2d §6), (L7)'s
`|G₀| = e` and §1a's `e(𝔓 | 𝔓₀) = |G₀|`, cancelling the
positive factor `|G₀|`. -/
theorem BSD_C3_ramificationIdx_below_inertia (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) :
    Ideal.ramificationIdx' 𝔭 (𝔓.comap (algebraMap
        (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
        (𝓞 L)))
      = 1 := by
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
  have htower : Ideal.ramificationIdx' 𝔭 𝔓
      = Ideal.ramificationIdx' (𝔓.comap (algebraMap
            (𝓞 ↥(BSD_C2Gen_fixedField
              (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) 𝔓
        * Ideal.ramificationIdx' 𝔭 (𝔓.comap (algebraMap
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
  have hL7 : Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0)
      = Ideal.ramificationIdx' 𝔭 𝔓 :=
    BSD_C2_card_ramificationGroup_zero h𝔭0 h𝔓0 h𝔓𝔭
  have h1a := BSD_C3_ramificationIdx_inertia h𝔭0 h𝔓0 h𝔓𝔭
  have hpos : 0 < Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) :=
    Nat.card_pos
  have hmul : Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0)
        * Ideal.ramificationIdx' 𝔭 (𝔓.comap (algebraMap
              (𝓞 ↥(BSD_C2Gen_fixedField
                (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L)))
      = Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) * 1 := by
    rw [mul_one, ← h1a]
    exact htower.symm.trans (hL7.symm.trans h1a.symm)
  exact Nat.mul_left_cancel hpos hmul

/-! ### §2. The tower decomposition of the goal

C1's tower identity for `K ⊆ F₀ ⊆ L`, read at `𝔓`:
factorisation is additive over the product, and the factor
coming from `F₀` is `e(𝔓 | 𝔓₀)` times the exponent of the
lower different at `𝔓₀` (C2d's factorisation multiplicativity).
So the headline splits into the `F₀`-exponent (§5) and the
lower exponent at `𝔓₀` (§6), the latter multiplied by
`e(𝔓 | 𝔓₀) = |G₀|` (§1a). -/

/-- **C3 §2 — the tower decomposition:** for an intermediate
field `F` of `L/K`, the exponent of `𝔓` in the different of
`L/K` is the exponent over `F` plus `e(𝔓 | 𝔓_F)` times the
exponent of `𝔓_F` in the different of `F/K`, where `𝔓_F` is
the prime of `𝓞 F` below `𝔓`. C1's tower identity read at
`𝔓`: factorisation is additive over the product, and the
extended factor is computed by C2d's factorisation
multiplicativity. Stated over an abstract `F` carrying
`[NumberField ↥F]` as a variable instance (see the header's
caveat note); §7 applies it at the inertia fixed field. -/
theorem BSD_C3_factorization_different_tower {F : IntermediateField K L}
    [NumberField ↥F] (h𝔓0 : 𝔓 ≠ ⊥)
    (hF0 : 𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L)) ≠ ⊥) :
    factorization (differentIdeal (𝓞 K) (𝓞 L)) 𝔓
      = factorization (differentIdeal (𝓞 ↥F) (𝓞 L)) 𝔓
        + Ideal.ramificationIdx' (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) 𝔓
          * factorization (differentIdeal (𝓞 K) (𝓞 ↥F))
              (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) := by
  classical
  have htower := BSD_C1_differentIdeal_tower (K := K) (L := ↥F) (M := L)
  have hfac := BSD_C2d_factorization_map (K' := ↥F) (L' := L)
    (I := differentIdeal (𝓞 K) (𝓞 ↥F))
    (BSD_C1_differentIdeal_ne_bot) inferInstance h𝔓0 hF0
  have hne1 : differentIdeal (𝓞 ↥F) (𝓞 L) ≠ 0 := by
    have h := BSD_C1_differentIdeal_ne_bot (K := ↥F) (L := L)
    simpa only [Ideal.zero_eq_bot] using h
  have hne2 : (differentIdeal (𝓞 K) (𝓞 ↥F)).map
      (algebraMap (𝓞 ↥F) (𝓞 L)) ≠ 0 := by
    have h := BSD_C1_map_differentIdeal_ne_bot (K := K) (L := ↥F) (M := L)
    simpa only [Ideal.zero_eq_bot] using h
  calc factorization (differentIdeal (𝓞 K) (𝓞 L)) 𝔓
      = factorization (differentIdeal (𝓞 ↥F) (𝓞 L)
          * (differentIdeal (𝓞 K) (𝓞 ↥F)).map
              (algebraMap (𝓞 ↥F) (𝓞 L))) 𝔓 := by
        rw [htower]
    _ = factorization (differentIdeal (𝓞 ↥F) (𝓞 L)) 𝔓
          + factorization ((differentIdeal (𝓞 K) (𝓞 ↥F)).map
              (algebraMap (𝓞 ↥F) (𝓞 L))) 𝔓 := by
        rw [factorization_mul hne1 hne2, Finsupp.add_apply]
    _ = _ := by
        congr 1

/-! ### §3. The double count

For a uniformizer `π` at `𝔓` and `σ ∈ G₀`, Serre's form of the
uniformizer test (L6′) says `σ ∈ G_i` exactly when
`σπ − π ∈ 𝔓 ^ (i + 1)`, i.e. exactly for
`i + 1 ≤ v_𝔓(σπ − π)`. Counting the pairs `(i, σ)` with
`i < N`, `σ ∈ G_i`, `σ ≠ 1` in the two orders gives the
identity of this section; the count for a fixed `σ ≠ 1` is
`v_𝔓(σπ − π)` (which is `≤ N` since `G_N = ⊥`). -/

/-- **C3 §3.1 — the membership bridge:** for `x ≠ 0` in
`𝓞 L`, membership in a power of `𝔓` is the factorisation
bound on the principal ideal. -/
theorem BSD_C3_mem_pow_iff_factorization (h𝔓0 : 𝔓 ≠ ⊥) {x : 𝓞 L}
    (hx : x ≠ 0) (n : ℕ) :
    x ∈ 𝔓 ^ n ↔ n ≤ factorization (Ideal.span {x}) 𝔓 := by
  classical
  have hspan : Ideal.span {x} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact hx
  constructor
  · intro hmem
    have hdvd : 𝔓 ^ n ∣ Ideal.span {x} :=
      Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
    have hle := BSD_B4_factorization_le_of_dvd (BSD_B4_pow_ne_bot h𝔓0 n)
      hspan hdvd 𝔓
    rwa [BSD_B4_factorization_pow_apply,
      BSD_B4_factorization_self inferInstance h𝔓0, mul_one] at hle
  · intro hle
    have hdvd : 𝔓 ^ n ∣ Ideal.span {x} := by
      apply BSD_B4_dvd_of_factorization_le (BSD_B4_pow_ne_bot h𝔓0 n) hspan
      intro 𝔔
      by_cases h𝔔 : 𝔔 = 𝔓
      · subst h𝔔
        rwa [BSD_B4_factorization_pow_apply,
          BSD_B4_factorization_self inferInstance h𝔓0, mul_one]
      · have h0 : factorization 𝔓 𝔔 = 0 :=
          BSD_B4_factorization_eq_zero_of_ne inferInstance h𝔓0 h𝔔
        rw [BSD_B4_factorization_pow_apply, h0, mul_zero]
        exact Nat.zero_le _
    exact (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hdvd)

/-- **C3 §3.2 — the survival count:** for `σ ∈ G₀`, `σ ≠ 1`
and a uniformizer `π` at `𝔓`, the number of filtration steps
`i < N` (with `G_N = ⊥`) at which `σ` survives is
`v_𝔓(σπ − π)`. -/
theorem BSD_C3_survival_count (h𝔓0 : 𝔓 ≠ ⊥) {π : 𝓞 L}
    (hπ : factorization (Ideal.span {π}) 𝔓 = 1) {N : ℕ}
    (hN : BSD_C2_ramificationGroup (K := K) 𝔓 N = ⊥)
    {σ : L ≃ₐ[K] L} (hσ0 : σ ∈ BSD_C2_ramificationGroup (K := K) 𝔓 0)
    (hσ1 : σ ≠ 1) :
    (Finset.range N).filter
        (fun i => σ ∈ BSD_C2_ramificationGroup (K := K) 𝔓 i)
      = Finset.range
          (factorization (Ideal.span {BSD_C2_restrictRingEquiv σ π - π}) 𝔓) := by
  classical
  have hx : BSD_C2_restrictRingEquiv σ π - π ≠ 0 := by
    intro h0
    have hmem : ∀ i : ℕ, σ ∈ BSD_C2_ramificationGroup (K := K) 𝔓 i := by
      intro i
      apply BSD_C2_mem_ramificationGroup_of_uniformizer_sub_mem 𝔓 h𝔓0 hπ hσ0
      rw [h0]
      exact Ideal.zero_mem _
    have hbot := hmem N
    rw [hN] at hbot
    exact hσ1 (Subgroup.mem_bot.mp hbot)
  have hbridge : ∀ i : ℕ, σ ∈ BSD_C2_ramificationGroup (K := K) 𝔓 i
      ↔ i + 1 ≤ factorization
          (Ideal.span {BSD_C2_restrictRingEquiv σ π - π}) 𝔓 := by
    intro i
    rw [BSD_C2_mem_ramificationGroup_iff_uniformizer_sub_mem 𝔓 h𝔓0 hπ hσ0,
      BSD_C3_mem_pow_iff_factorization h𝔓0 hx]
  have hvN : factorization (Ideal.span {BSD_C2_restrictRingEquiv σ π - π}) 𝔓
      ≤ N := by
    by_contra hgt
    push_neg at hgt
    have hmemN : σ ∈ BSD_C2_ramificationGroup (K := K) 𝔓 N :=
      (hbridge N).mpr (by omega)
    rw [hN] at hmemN
    exact hσ1 (Subgroup.mem_bot.mp hmemN)
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hiN, hi⟩
    have := (hbridge i).mp hi
    omega
  · intro hi
    exact ⟨by omega, (hbridge i).mpr (by omega)⟩

/-- **C3 §3.3 — the double count:** the filtration sum is the
sum over the nontrivial elements of `G₀` of `v_𝔓(σπ − π)`. -/
theorem BSD_C3_double_count (h𝔓0 : 𝔓 ≠ ⊥) {π : 𝓞 L}
    (hπ : factorization (Ideal.span {π}) 𝔓 = 1) {N : ℕ}
    (hN : BSD_C2_ramificationGroup (K := K) 𝔓 N = ⊥) :
    ∑ i ∈ Finset.range N,
        (Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 i) - 1)
      = ∑ σ ∈ Finset.univ.filter
          (fun σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) => σ ≠ 1),
        factorization (Ideal.span {BSD_C2_restrictRingEquiv σ.1 π - π}) 𝔓 := by
  classical
  -- Step 1: each term `|G_i| − 1` counts the pairs at step `i`.
  have hterm : ∀ i : ℕ,
      (Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 i) - 1)
        = (Finset.univ.filter
            (fun σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) =>
              σ ≠ 1 ∧ σ.1 ∈ BSD_C2_ramificationGroup (K := K) 𝔓 i)).card := by
    intro i
    have hle : BSD_C2_ramificationGroup (K := K) 𝔓 i
        ≤ BSD_C2_ramificationGroup (K := K) 𝔓 0 :=
      BSD_C2_ramificationGroup_antitone 𝔓 (Nat.zero_le i)
    have e1 : (Finset.univ.filter
          (fun σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) =>
            σ ≠ 1 ∧ σ.1 ∈ BSD_C2_ramificationGroup (K := K) 𝔓 i)).card
        = (Finset.univ.filter
            (fun σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 i) =>
              σ ≠ 1)).card := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      apply Fintype.card_congr
      exact {
        toFun := fun σ => ⟨⟨σ.1.1, σ.2.2⟩, by
          intro h
          apply σ.2.1
          apply Subtype.ext
          have h2 := congrArg Subtype.val h
          exact h2⟩
        invFun := fun τ => ⟨⟨τ.1.1, hle τ.1.2⟩, by
          refine ⟨?_, τ.1.2⟩
          intro h
          apply τ.2
          apply Subtype.ext
          have h2 := congrArg Subtype.val h
          exact h2⟩
        left_inv := fun σ => rfl
        right_inv := fun τ => rfl }
    have e3 : (Finset.univ.filter
          (fun σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 i) => ¬ σ ≠ 1))
        = {1} := by
      ext σ
      simp [Finset.mem_filter, not_not]
    have e2 : (Finset.univ.filter
          (fun σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 i) =>
            σ ≠ 1)).card + 1
        = Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 i) := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ :
          Finset ↥(BSD_C2_ramificationGroup (K := K) 𝔓 i)))
        (p := fun σ => σ ≠ 1)
      rw [e3, Finset.card_singleton, Finset.card_univ,
        ← Nat.card_eq_fintype_card] at h
      exact h
    rw [e1]
    omega
  -- Step 2: expand both sides to indicator sums and swap.
  calc ∑ i ∈ Finset.range N,
          (Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 i) - 1)
      = ∑ i ∈ Finset.range N, ∑ σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0),
          (if σ ≠ 1 ∧ σ.1 ∈ BSD_C2_ramificationGroup (K := K) 𝔓 i
            then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hterm i, ← Finset.sum_filter, Finset.card_eq_sum_ones]
    _ = ∑ σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0),
          ∑ i ∈ Finset.range N,
          (if σ ≠ 1 ∧ σ.1 ∈ BSD_C2_ramificationGroup (K := K) 𝔓 i
            then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ σ ∈ Finset.univ.filter
          (fun σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) => σ ≠ 1),
          factorization
            (Ideal.span {BSD_C2_restrictRingEquiv σ.1 π - π}) 𝔓 := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro σ _
        by_cases hσ1 : σ = 1
        · rw [if_neg (not_not_intro hσ1)]
          apply Finset.sum_eq_zero
          intro i _
          exact if_neg (fun h => (not_not_intro hσ1) h.1)
        · have hσ1' : σ.1 ≠ 1 := fun h => hσ1 (Subtype.ext h)
          rw [if_pos hσ1]
          have hsum : ∑ i ∈ Finset.range N,
              (if σ ≠ 1 ∧ σ.1 ∈ BSD_C2_ramificationGroup (K := K) 𝔓 i
                then 1 else 0)
            = ((Finset.range N).filter
                (fun i => σ.1 ∈ BSD_C2_ramificationGroup (K := K) 𝔓 i)).card := by
            have e1 : ((Finset.range N).filter
                  (fun i => σ.1 ∈ BSD_C2_ramificationGroup (K := K) 𝔓 i)).card
                = ∑ i ∈ Finset.range N,
                    (if σ.1 ∈ BSD_C2_ramificationGroup (K := K) 𝔓 i
                      then 1 else 0) := by
              rw [Finset.card_eq_sum_ones, Finset.sum_filter]
            rw [e1]
            apply Finset.sum_congr rfl
            intro i _
            by_cases hi : σ.1 ∈ BSD_C2_ramificationGroup (K := K) 𝔓 i
            · rw [if_pos ⟨hσ1, hi⟩, if_pos hi]
            · rw [if_neg (fun h => hi h.2), if_neg hi]
          rw [hsum, BSD_C3_survival_count h𝔓0 hπ hN σ.2 hσ1',
            Finset.card_range]

/-! ### §4. The `F₀`-half of the formula

The exponent of `𝔓` in the different of `L/F₀` is computed by
the conductor formula at a uniformizer `π` of `𝔓` (§§4.2–4.4):
the conductor contributes exponent `0` at `𝔓` (§4.2, the
determinant trick fed by C2gen's generation (G2) at the
exponent `e(𝔓 | 𝔓₀)`), and `f′(π)` contributes the double
count of §3 (§4.4), once `π` generates `L` over `F₀` (§4.3).
The bridge between the two is the ideal identity of §4.1:
the extension of `𝔓₀` to `𝓞 L` is exactly `𝔓 ^ e(𝔓 | 𝔓₀)`. -/


/-- **C3 §4.1 — the extended prime below `𝔓`:** the extension
of the prime `𝔓₀F` below `𝔓` to `𝓞 L` is `𝔓 ^ e(𝔓 | 𝔓₀F)`.
By factorisation extensionality: at `𝔓` both sides have
exponent `e(𝔓 | 𝔓₀F)` (C2d's factorisation multiplicativity
and B4's self-factorisation); at any other prime both
vanish — a prime dividing the extension lies over `𝔓₀F`
(its comap is a prime above the maximal `𝔓₀F`, hence equal
to it), and `𝔓` is the only prime above `𝔓₀F` (the
hypothesis `hsingle`, discharged from C2d's singleton at
the inertia fixed field by the consumer). Stated over the
abstract intermediate field `F`: at this pin, types
spelling out the fixed field inline make factorisation
unification time out, so the fixed-field identifications
enter only as hypotheses. -/
theorem BSD_C3_map_inertiaPrime {F : IntermediateField K L} [NumberField ↥F]
    (h𝔓0 : 𝔓 ≠ ⊥) (hF0 : 𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L)) ≠ ⊥)
    (hsingle : BSD_T1_primesAbove (K := ↥F) (L := L)
      (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) = {𝔓}) :
    (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))).map (algebraMap (𝓞 ↥F) (𝓞 L))
    = 𝔓 ^ Ideal.ramificationIdx' (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) 𝔓 := by
  classical
  have hFmax : (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))).IsMaximal :=
    (inferInstance : (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))).IsPrime).isMaximal hF0
  have hH1 : ∀ (I : Ideal (𝓞 L)) (hI : I ≠ ⊥) (𝔔 : Ideal (𝓞 L)),
      factorization I 𝔔 ≠ 0 → 𝔔.IsPrime ∧ 𝔔 ≠ ⊥ ∧ 𝔔 ∣ I := by
    intro I hI 𝔔 hne
    have hmem : 𝔔 ∈ UniqueFactorizationMonoid.normalizedFactors I := by
      rw [← Multiset.count_pos, ← factorization_eq_count]
      exact Nat.pos_of_ne_zero hne
    obtain ⟨hprime, hdvd⟩ := (UniqueFactorizationMonoid.mem_normalizedFactors_iff
      (show I ≠ 0 by simpa only [Ideal.zero_eq_bot] using hI)).mp hmem
    refine ⟨Ideal.isPrime_of_prime hprime, fun h => hprime.ne_zero ?_, hdvd⟩
    rw [h]
    rfl
  have hfact : factorization ((𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))).map
        (algebraMap (𝓞 ↥F) (𝓞 L)))
      = factorization (𝔓 ^ Ideal.ramificationIdx' (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) 𝔓) := by
    ext 𝔔
    by_cases h𝔔𝔓 : 𝔔 = 𝔓
    · rw [h𝔔𝔓]
      rw [BSD_C2d_factorization_map (K' := ↥F) (L' := L)
        (I := 𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L)))
        hF0 inferInstance h𝔓0 hF0,
        BSD_B4_factorization_self inferInstance hF0, mul_one,
        BSD_B4_factorization_pow_apply,
        BSD_B4_factorization_self inferInstance h𝔓0, mul_one]
    · have hR : factorization (𝔓 ^ Ideal.ramificationIdx' (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) 𝔓) 𝔔 = 0 := by
        rw [BSD_B4_factorization_pow_apply]
        by_cases h𝔔0 : factorization 𝔓 𝔔 = 0
        · rw [h𝔔0, mul_zero]
        · obtain ⟨h𝔔prime, h𝔔0', hdvd⟩ := hH1 𝔓 h𝔓0 𝔔 h𝔔0
          have hle : 𝔓 ≤ 𝔔 := Ideal.dvd_iff_le.mp hdvd
          have h𝔓max : 𝔓.IsMaximal := (inferInstance : 𝔓.IsPrime).isMaximal h𝔓0
          have heq : 𝔔 = 𝔓 := (h𝔓max.eq_of_le h𝔔prime.ne_top hle).symm
          exact absurd heq h𝔔𝔓
      have hL : factorization ((𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))).map
            (algebraMap (𝓞 ↥F) (𝓞 L))) 𝔔 = 0 := by
        by_cases h0 : factorization ((𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))).map
              (algebraMap (𝓞 ↥F) (𝓞 L))) 𝔔 = 0
        · exact h0
        · obtain ⟨h𝔔prime, h𝔔0', hdvd⟩ := hH1 _ (BSD_T1_map_ne_bot hF0) 𝔔 h0
          have hle : 𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))
              ≤ 𝔔.comap (algebraMap (𝓞 ↥F) (𝓞 L)) :=
            Ideal.map_le_iff_le_comap.mp (Ideal.dvd_iff_le.mp hdvd)
          have hcomapPrime : (𝔔.comap (algebraMap (𝓞 ↥F) (𝓞 L))).IsPrime :=
            h𝔔prime.comap _
          have hcomapNeTop : 𝔔.comap (algebraMap (𝓞 ↥F) (𝓞 L)) ≠ ⊤ := by
            intro htop
            have h1 : (1 : 𝓞 L) ∈ 𝔔 := by
              have hmem : (1 : 𝓞 ↥F)
                    ∈ 𝔔.comap (algebraMap (𝓞 ↥F) (𝓞 L)) :=
                  htop ▸ Submodule.mem_top
              simpa using hmem
            exact h𝔔prime.ne_top ((Ideal.eq_top_iff_one 𝔔).mpr h1)
          have hcomapEq : 𝔔.comap (algebraMap (𝓞 ↥F) (𝓞 L))
              = 𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L)) :=
            (hFmax.eq_of_le hcomapNeTop hle).symm
          have hmem : 𝔔 ∈ BSD_T1_primesAbove (K := ↥F) (L := L)
              (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) :=
            (BSD_T1_mem_primesAbove hFmax hF0).mpr ⟨h𝔔prime, h𝔔0', hcomapEq⟩
          rw [hsingle] at hmem
          exact absurd (Finset.mem_singleton.mp hmem) h𝔔𝔓
      rw [hL, hR]
  calc (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))).map (algebraMap (𝓞 ↥F) (𝓞 L))
      = (factorization ((𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))).map
          (algebraMap (𝓞 ↥F) (𝓞 L)))).prod (fun 𝔔 n => 𝔔 ^ n) :=
        (BSD_T4_factorization_prod_K _ (BSD_T1_map_ne_bot hF0)).symm
    _ = (factorization (𝔓 ^ Ideal.ramificationIdx' (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) 𝔓)).prod
          (fun 𝔔 n => 𝔔 ^ n) := by
        rw [hfact]
    _ = 𝔓 ^ Ideal.ramificationIdx' (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) 𝔓 :=
        BSD_T4_factorization_prod_K _ (BSD_B4_pow_ne_bot h𝔓0 _)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **C3 §4.3 — a uniformizer generates `L` over `F`:**
`Algebra.adjoin ↥F {(π : L)} = ⊤` for `π` a uniformizer at
`𝔓`. Degree count over the adjunction field `M`: the prime
`𝔓_M` of `M` below `𝔓` has `e(𝔓 | 𝔓_M) = 1` (factorisation
multiplicativity at the principal ideals, C2d), hence
`e(𝔓_M | 𝔓₀F) = e(𝔓 | 𝔓₀F)` (the tower identity again),
while `∑_{𝔔 | 𝔓₀F} e(𝔔) f(𝔔) = [M : F]` (the pin's
ramification–inertia sum) bounds `[M : F] ≥ e(𝔓_M | 𝔓₀F)`;
and `e(𝔓 | 𝔓₀F) = [L : F]` (§1a with C2d's fixed-field
cardinal, transported along `hF`). So `[M : F] = [L : F]`
and `M = ⊤`. The two `set_option` lines above are
budget-only (T2/C2d precedent): the factorisation
unifications over the adjunction field are expensive at
this pin. -/
theorem BSD_C3_adjoin_uniformizer_eq_top {F : IntermediateField K L} [NumberField ↥F]
    (hF : F = BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))
    (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    (hF0 : 𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L)) ≠ ⊥)
    (π : 𝓞 L) (hπ : factorization (Ideal.span {π}) 𝔓 = 1) :
    Algebra.adjoin ↥F {(π : L)} = ⊤ := by
  classical
  have hπ0 : π ≠ 0 := BSD_B4_ne_zero_of_factorization_span_eq_one hπ
  have hIntZ : IsIntegral ℤ (π : L) := π.2
  obtain ⟨p, hpm, hp0⟩ := hIntZ
  have hIntF : IsIntegral ↥F (π : L) := by
    refine ⟨p.map (algebraMap ℤ ↥F), hpm.map _, ?_⟩
    rw [Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq ℤ ↥F L]
    exact hp0
  obtain ⟨M, hMdef⟩ : ∃ M : IntermediateField ↥F L,
      M = IntermediateField.adjoin ↥F {(π : L)} := ⟨_, rfl⟩
  haveI : NumberField ↥M :=
    { to_charZero := inferInstance,
      to_finiteDimensional := FiniteDimensional.trans ℚ ↥F _ }
  haveI : IsNoetherian (𝓞 ↥F) (𝓞 ↥M) :=
    IsIntegralClosure.isNoetherian (𝓞 ↥F) ↥F ↥M (𝓞 ↥M)
  have hπmem : (π : L) ∈ M := by
    rw [hMdef]
    exact IntermediateField.subset_adjoin ↥F {(π : L)} (Set.mem_singleton _)
  have hIntM : IsIntegral ℤ (⟨(π : L), hπmem⟩ : ↥M) := by
    refine ⟨p, hpm, ?_⟩
    have hinj : Function.Injective (algebraMap ↥M L) := RingHom.injective _
    have h0 : (algebraMap ↥M L)
        (Polynomial.eval₂ (algebraMap ℤ ↥M) ⟨(π : L), hπmem⟩ p) = 0 := by
      rw [Polynomial.hom_eval₂, ← IsScalarTower.algebraMap_eq ℤ ↥M L]
      exact hp0
    have h1 : (algebraMap ↥M L)
          (Polynomial.eval₂ (algebraMap ℤ ↥M) ⟨(π : L), hπmem⟩ p)
        = (algebraMap ↥M L) 0 := by
      rw [map_zero]
      exact h0
    exact hinj h1
  have hval : ∀ y : 𝓞 ↥M, ((algebraMap (𝓞 ↥M) (𝓞 L) y : 𝓞 L) : L)
      = algebraMap ↥M L (y : ↥M) := by
    intro y
    simp only [NumberField.RingOfIntegers.coe_eq_algebraMap,
      ← IsScalarTower.algebraMap_apply]
  obtain ⟨πM, hπM⟩ : ∃ πM : 𝓞 ↥M, algebraMap (𝓞 ↥M) (𝓞 L) πM = π := by
    refine ⟨⟨⟨(π : L), hπmem⟩, hIntM⟩, ?_⟩
    apply Subtype.ext
    exact (hval ⟨⟨(π : L), hπmem⟩, hIntM⟩).trans (by rfl)
  have hπM0 : πM ≠ 0 := by
    intro h
    apply hπ0
    rw [← hπM, h, map_zero]
  have htow : algebraMap (𝓞 ↥F) (𝓞 L)
      = (algebraMap (𝓞 ↥M) (𝓞 L)).comp (algebraMap (𝓞 ↥F) (𝓞 ↥M)) :=
    IsScalarTower.algebraMap_eq (𝓞 ↥F) (𝓞 ↥M) (𝓞 L)
  have hcomapM : (𝔓.comap (algebraMap (𝓞 ↥M) (𝓞 L))).comap (algebraMap (𝓞 ↥F) (𝓞 ↥M))
      = 𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L)) := by
    rw [Ideal.comap_comap, ← htow]
  have hinjFM : Function.Injective (algebraMap (𝓞 ↥F) (𝓞 ↥M)) := by
    intro x y hxy
    have key : ∀ z : 𝓞 ↥F, algebraMap ↥F ↥M (z : ↥F)
        = ((algebraMap (𝓞 ↥F) (𝓞 ↥M) z : 𝓞 ↥M) : ↥M) := by
      intro z
      simp only [NumberField.RingOfIntegers.coe_eq_algebraMap,
        ← IsScalarTower.algebraMap_apply]
    have h1 : algebraMap ↥F ↥M (x : ↥F) = algebraMap ↥F ↥M (y : ↥F) := by
      rw [key x, key y, hxy]
    exact Subtype.ext ((algebraMap ↥F ↥M).injective h1)
  have hM0 : 𝔓.comap (algebraMap (𝓞 ↥M) (𝓞 L)) ≠ ⊥ := by
    intro hbot
    obtain ⟨y, hy, hy0⟩ : ∃ y ∈ 𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L)), y ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      apply hF0
      ext z
      rw [Ideal.mem_bot]
      exact ⟨fun hz => hcon z hz, fun hz => by rw [hz]; exact Submodule.zero_mem _⟩
    have hymem : algebraMap (𝓞 ↥F) (𝓞 ↥M) y
        ∈ 𝔓.comap (algebraMap (𝓞 ↥M) (𝓞 L)) := by
      rw [Ideal.mem_comap]
      have : algebraMap (𝓞 ↥M) (𝓞 L) (algebraMap (𝓞 ↥F) (𝓞 ↥M) y)
          = algebraMap (𝓞 ↥F) (𝓞 L) y := by
        rw [htow]
        rfl
      rw [this]
      exact hy
    have hyne : algebraMap (𝓞 ↥F) (𝓞 ↥M) y ≠ 0 :=
      fun h => hy0 (hinjFM (by rw [map_zero]; exact h))
    rw [hbot] at hymem
    exact hyne (Ideal.mem_bot.mp hymem)
  have hMmax : (𝔓.comap (algebraMap (𝓞 ↥M) (𝓞 L))).IsMaximal :=
    (inferInstance : (𝔓.comap (algebraMap (𝓞 ↥M) (𝓞 L))).IsPrime).isMaximal hM0
  have he1 : Ideal.ramificationIdx' (𝔓.comap (algebraMap (𝓞 ↥M) (𝓞 L))) 𝔓 = 1 := by
    have hfac : factorization ((Ideal.span {πM}).map (algebraMap (𝓞 ↥M) (𝓞 L))) 𝔓
        = Ideal.ramificationIdx' (𝔓.comap (algebraMap (𝓞 ↥M) (𝓞 L))) 𝔓
          * factorization (Ideal.span {πM})
            (𝔓.comap (algebraMap (𝓞 ↥M) (𝓞 L))) :=
      BSD_C2d_factorization_map (by
        rw [Ne, Ideal.span_singleton_eq_bot]
        exact hπM0) inferInstance h𝔓0 hM0
    rw [Ideal.map_span, Set.image_singleton, hπM, hπ] at hfac
    have hge : 1 ≤ factorization (Ideal.span {πM})
        (𝔓.comap (algebraMap (𝓞 ↥M) (𝓞 L))) := by
      have hdvd : (𝔓.comap (algebraMap (𝓞 ↥M) (𝓞 L))) ^ 1
          ∣ Ideal.span {πM} := by
        rw [Ideal.dvd_iff_le, pow_one]
        rw [Ideal.span_singleton_le_iff_mem]
        rw [Ideal.mem_comap, hπM]
        have hπmem𝔓 : π ∈ 𝔓 := by
          simpa using (BSD_C3_mem_pow_iff_factorization h𝔓0 hπ0 1).mpr hπ.ge
        exact hπmem𝔓
      have h := BSD_B4_factorization_le_of_dvd (BSD_B4_pow_ne_bot hM0 1) (by
          rw [Ne, Ideal.span_singleton_eq_bot]
          exact hπM0) hdvd (𝔓.comap (algebraMap (𝓞 ↥M) (𝓞 L)))
      rwa [BSD_B4_factorization_pow_apply,
        BSD_B4_factorization_self inferInstance hM0, mul_one] at h
    have hpos : 1 ≤ Ideal.ramificationIdx' (𝔓.comap (algebraMap (𝓞 ↥M) (𝓞 L))) 𝔓 := by
      rw [BSD_B4_ramificationIdx_eq_factorization hM0 inferInstance h𝔓0]
      have hdvd : 𝔓 ^ 1 ∣ (𝔓.comap (algebraMap (𝓞 ↥M) (𝓞 L))).map
          (algebraMap (𝓞 ↥M) (𝓞 L)) := by
        rw [Ideal.dvd_iff_le, pow_one]
        exact Ideal.map_comap_le
      have h := BSD_B4_factorization_le_of_dvd (BSD_B4_pow_ne_bot h𝔓0 1)
        (BSD_T1_map_ne_bot hM0) hdvd 𝔓
      rwa [BSD_B4_factorization_pow_apply,
        BSD_B4_factorization_self inferInstance h𝔓0, mul_one] at h
    exact Nat.dvd_one.mp ⟨_, hfac⟩

  have hFmax : (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))).IsMaximal :=
    (inferInstance : (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))).IsPrime).isMaximal hF0
  have he2 : Ideal.ramificationIdx' (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥M) (𝓞 L)))
      = Ideal.ramificationIdx' (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) 𝔓 := by
    have step1 : factorization ((𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))).map
          (algebraMap (𝓞 ↥F) (𝓞 ↥M))) (𝔓.comap (algebraMap (𝓞 ↥M) (𝓞 L)))
        = Ideal.ramificationIdx' (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥M) (𝓞 L))) := by
      have h := BSD_C2d_factorization_map (K' := ↥F) (L' := ↥M)
        (I := 𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) hF0 inferInstance hM0
        (by rw [hcomapM]; exact hF0)
      rwa [hcomapM, BSD_B4_factorization_self inferInstance hF0, mul_one] at h
    have step2 : factorization (((𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))).map
          (algebraMap (𝓞 ↥F) (𝓞 ↥M))).map (algebraMap (𝓞 ↥M) (𝓞 L))) 𝔓
        = factorization ((𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))).map
            (algebraMap (𝓞 ↥F) (𝓞 ↥M))) (𝔓.comap (algebraMap (𝓞 ↥M) (𝓞 L))) := by
      have h := BSD_C2d_factorization_map (K' := ↥M) (L' := L)
        (I := (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))).map (algebraMap (𝓞 ↥F) (𝓞 ↥M)))
        (BSD_T1_map_ne_bot hF0) inferInstance h𝔓0 hM0
      rwa [he1, one_mul] at h
    have step3 : ((𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))).map
          (algebraMap (𝓞 ↥F) (𝓞 ↥M))).map (algebraMap (𝓞 ↥M) (𝓞 L))
        = (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))).map (algebraMap (𝓞 ↥F) (𝓞 L)) := by
      rw [Ideal.map_map, ← htow]
    have step4 : factorization ((𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))).map
          (algebraMap (𝓞 ↥F) (𝓞 L))) 𝔓
        = Ideal.ramificationIdx' (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) 𝔓 := by
      have h := BSD_C2d_factorization_map (K' := ↥F) (L' := L)
        (I := 𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) hF0 inferInstance h𝔓0 hF0
      rwa [BSD_B4_factorization_self inferInstance hF0, mul_one] at h
    rw [← step1, ← step2, step3]
    exact step4
  have heF : Ideal.ramificationIdx' (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) 𝔓
      = Module.finrank ↥F L := by
    rw [hF]
    haveI : NumberField ↥(BSD_C2Gen_fixedField
        (BSD_C2_ramificationGroup (K := K) 𝔓 0)) :=
      { to_charZero := inferInstance,
        to_finiteDimensional := FiniteDimensional.trans ℚ K _ }
    exact (BSD_C3_ramificationIdx_inertia h𝔭0 h𝔓0 h𝔓𝔭).trans
      BSD_C2d_card_fixedField
  haveI := hFmax
  have hsum := Ideal.sum_ramification_inertia ↥F ↥M
    (R := 𝓞 ↥F) (S := 𝓞 ↥M) (p := 𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) hF0
  have hfin : IsDedekindDomain.primesOverFinset
        (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) (𝓞 ↥M)
      = BSD_T1_primesAbove (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) := by
    ext 𝔔
    rw [IsDedekindDomain.mem_primesOverFinset_iff hF0]
    constructor
    · intro h𝔔
      exact (BSD_T1_mem_primesAbove hFmax hF0).mpr
        ⟨h𝔔.1, Ideal.ne_bot_of_mem_primesOver hF0 h𝔔, h𝔔.2.over.symm⟩
    · intro h𝔔
      obtain ⟨h1, h2, h3⟩ := (BSD_T1_mem_primesAbove hFmax hF0).mp h𝔔
      exact ⟨h1, ⟨h3.symm⟩⟩
  rw [hfin] at hsum
  have hmemM : 𝔓.comap (algebraMap (𝓞 ↥M) (𝓞 L))
      ∈ BSD_T1_primesAbove (K := ↥F) (L := ↥M)
        (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) :=
    (BSD_T1_mem_primesAbove hFmax hF0).mpr ⟨inferInstance, hM0, hcomapM⟩
  haveI : Fact ((𝔓.comap (algebraMap (𝓞 ↥M) (𝓞 L))).comap
      (algebraMap (𝓞 ↥F) (𝓞 ↥M)) = 𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) :=
    ⟨hcomapM⟩
  have hfpos : 0 < Ideal.inertiaDeg' (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥M) (𝓞 L))) :=
    BSD_C2d_inertiaDeg_pos hM0
  have hle1 : Ideal.ramificationIdx' (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥M) (𝓞 L)))
      ≤ Module.finrank ↥F ↥M := by
    have hterm : Ideal.ramificationIdx' (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥M) (𝓞 L)))
        ≤ Ideal.ramificationIdx' (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥M) (𝓞 L)))
          * Ideal.inertiaDeg' (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥M) (𝓞 L))) :=
      calc Ideal.ramificationIdx' (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥M) (𝓞 L)))
          = Ideal.ramificationIdx' (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥M) (𝓞 L)))
            * 1 := (mul_one _).symm
        _ ≤ Ideal.ramificationIdx' (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥M) (𝓞 L)))
            * Ideal.inertiaDeg' (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥M) (𝓞 L))) :=
            Nat.mul_le_mul_left _ hfpos
    rw [← hsum]
    exact le_trans hterm (Finset.single_le_sum
      (f := fun 𝔔 : Ideal (𝓞 ↥M) => Ideal.ramificationIdx' (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) 𝔔
        * Ideal.inertiaDeg' (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) 𝔔)
      (fun 𝔔 _ => Nat.zero_le _) hmemM)
  have hle2 : Module.finrank ↥F ↥M ≤ Module.finrank ↥F L :=
    Submodule.finrank_le (Subalgebra.toSubmodule M.toSubalgebra)
  have hfin : Module.finrank ↥F ↥M = Module.finrank ↥F L :=
    le_antisymm hle2 (by rw [← heF, ← he2]; exact hle1)
  have hMtop : M = ⊤ := by
    have hsub : Subalgebra.toSubmodule M.toSubalgebra = ⊤ :=
      Submodule.eq_top_of_finrank_eq hfin
    have htop : (⊤ : IntermediateField ↥F L) ≤ M := by
      intro x _
      have hx : x ∈ Subalgebra.toSubmodule M.toSubalgebra := by
        rw [hsub]
        exact Submodule.mem_top
      exact hx
    exact top_unique htop
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hIntF.isAlgebraic, ← hMdef, hMtop,
    IntermediateField.top_toSubalgebra]

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **C3 §4.2 — the conductor is prime to `𝔓` over `F`:**
for a uniformizer `π` at `𝔓`, the conductor of `𝓞 F[π]` in
`𝓞 L` has factorisation `0` at `𝔓`. Determinant trick
(Nakayama, the pin's
`Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul`)
on the quotient `𝓞 L ⧸ 𝓞 F[π]`: C2gen's generation (G2) at
the exponent `e(𝔓 | 𝔓₀F)` writes every `z : 𝓞 L` as an
element of `𝓞 F[π]` plus an error in `𝔓 ^ e(𝔓 | 𝔓₀F)`,
which is `𝔓₀F` extended (§4.1); so the quotient's top
submodule satisfies `N ≤ 𝔓₀F • N`, and Nakayama gives
`r₀ ∈ 𝓞 F` with `r₀ - 1 ∈ 𝔓₀F` annihilating the quotient.
Its image `r` lies in the conductor and outside `𝔓`
(since `r₀ ∉ 𝔓₀F` would force `1 ∈ 𝔓₀F`), so `𝔓` does not
divide the conductor. The two `set_option` lines above
are budget-only (T2/C2d precedent): the span induction and
factorisation unifications over the intermediate field
are expensive at this pin. -/
theorem BSD_C3_conductor_factorization_eq_zero {F : IntermediateField K L}
    [NumberField ↥F]
    (hF : F = BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))
    (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    (hF0 : 𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L)) ≠ ⊥)
    (hsingle : BSD_T1_primesAbove (K := ↥F) (L := L)
      (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) = {𝔓})
    (π : 𝓞 L) (hπ : factorization (Ideal.span {π}) 𝔓 = 1) :
    factorization (conductor (𝓞 ↥F) π) 𝔓 = 0 := by
  classical
  have hmap : (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))).map (algebraMap (𝓞 ↥F) (𝓞 L))
      = 𝔓 ^ Ideal.ramificationIdx' (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) 𝔓 :=
    BSD_C3_map_inertiaPrime h𝔓0 hF0 hsingle
  have he2pos : 1 ≤ Ideal.ramificationIdx' (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) 𝔓 := by
    rw [BSD_B4_ramificationIdx_eq_factorization hF0 inferInstance h𝔓0]
    have hdvd : 𝔓 ^ 1 ∣ (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))).map
        (algebraMap (𝓞 ↥F) (𝓞 L)) := by
      rw [Ideal.dvd_iff_le, pow_one]
      exact Ideal.map_comap_le
    have h := BSD_B4_factorization_le_of_dvd (BSD_B4_pow_ne_bot h𝔓0 1)
      (BSD_T1_map_ne_bot hF0) hdvd 𝔓
    rwa [BSD_B4_factorization_pow_apply,
      BSD_B4_factorization_self inferInstance h𝔓0, mul_one] at h
  have hgen : ∀ (i : ℕ) (x : 𝓞 L), ∃ P : Polynomial (𝓞 ↥F),
      Polynomial.eval₂ (algebraMap (𝓞 ↥F) (𝓞 L)) π P - x
        ∈ 𝔓 ^ (i + 1) := by
    rw [hF]
    haveI : NumberField ↥(BSD_C2Gen_fixedField
        (BSD_C2_ramificationGroup (K := K) 𝔓 0)) :=
      { to_charZero := inferInstance,
        to_finiteDimensional := FiniteDimensional.trans ℚ K _ }
    intro i x
    obtain ⟨P, hP⟩ := BSD_C2Gen_generation (BSD_C2_ramificationGroup (K := K) 𝔓 0)
      𝔓 h𝔓0 (fun σ hσ x => by
        have hmem : ∀ x : 𝓞 L, BSD_C2_restrictRingEquiv σ x - x ∈ 𝔓 ^ (0 + 1) :=
          (BSD_C2_mem_ramificationGroup σ 𝔓 0).mp hσ
        simpa using hmem x) hπ i x
    refine ⟨P, ?_⟩
    rwa [BSD_C2d_ringOfIntegersMap_fixedField] at hP
  have hgen' : ∀ x : 𝓞 L, ∃ P : Polynomial (𝓞 ↥F),
      Polynomial.eval₂ (algebraMap (𝓞 ↥F) (𝓞 L)) π P - x
        ∈ (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))).map
          (algebraMap (𝓞 ↥F) (𝓞 L)) := by
    intro x
    obtain ⟨P, hP⟩ := hgen (Ideal.ramificationIdx' (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) 𝔓 - 1) x
    refine ⟨P, ?_⟩
    rw [Nat.sub_add_cancel he2pos] at hP
    rwa [← hmap] at hP
  haveI : IsNoetherian (𝓞 ↥F) (𝓞 L) :=
    IsIntegralClosure.isNoetherian (𝓞 ↥F) ↥F L (𝓞 L)
  have hFG : ((⊤ : Submodule (𝓞 ↥F) (𝓞 L)).map
      (Submodule.mkQ (Subalgebra.toSubmodule (Algebra.adjoin (𝓞 ↥F) {π})))).FG :=
    (isNoetherian_def.mp inferInstance ⊤).map _
  have hmemN : ∀ x : 𝓞 L,
      (Submodule.mkQ (Subalgebra.toSubmodule (Algebra.adjoin (𝓞 ↥F) {π}))) x
        ∈ (⊤ : Submodule (𝓞 ↥F) (𝓞 L)).map
          (Submodule.mkQ (Subalgebra.toSubmodule (Algebra.adjoin (𝓞 ↥F) {π}))) :=
    fun x => Submodule.mem_map.mpr ⟨x, Submodule.mem_top, rfl⟩
  have hspan : ∀ w ∈ (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))).map
        (algebraMap (𝓞 ↥F) (𝓞 L)),
      ∀ d : 𝓞 L, (Submodule.mkQ (Subalgebra.toSubmodule (Algebra.adjoin (𝓞 ↥F) {π}))) (d * w)
        ∈ 𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L)) •
          ((⊤ : Submodule (𝓞 ↥F) (𝓞 L)).map
            (Submodule.mkQ (Subalgebra.toSubmodule (Algebra.adjoin (𝓞 ↥F) {π})))) := by
    intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · intro z hz d
      obtain ⟨c, hc, rfl⟩ := hz
      have e1 : d * (algebraMap (𝓞 ↥F) (𝓞 L)) c
          = c • d := by
        rw [Algebra.smul_def, mul_comm]
      rw [e1, map_smul]
      exact Submodule.smul_mem_smul hc (hmemN d)
    · intro d
      rw [mul_zero, map_zero]
      exact Submodule.zero_mem _
    · intro x y _ _ hx hy d
      rw [mul_add, map_add]
      exact add_mem (hx d) (hy d)
    · intro a x _ hx d
      have e1 : d * (a • x) = (d * a) * x := by
        rw [smul_eq_mul, mul_assoc]
      rw [e1]
      exact hx (d * a)
  have hin : (⊤ : Submodule (𝓞 ↥F) (𝓞 L)).map
        (Submodule.mkQ (Subalgebra.toSubmodule (Algebra.adjoin (𝓞 ↥F) {π})))
      ≤ 𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L)) •
          ((⊤ : Submodule (𝓞 ↥F) (𝓞 L)).map
            (Submodule.mkQ (Subalgebra.toSubmodule (Algebra.adjoin (𝓞 ↥F) {π})))) := by
    rw [Submodule.map_le_iff_le_comap]
    intro z _
    rw [Submodule.mem_comap]
    obtain ⟨P, hP⟩ := hgen' z
    have h0 : (Submodule.mkQ (Subalgebra.toSubmodule (Algebra.adjoin (𝓞 ↥F) {π})))
        (Polynomial.eval₂ (algebraMap (𝓞 ↥F) (𝓞 L)) π P) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        ← Polynomial.aeval_def, Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨P, rfl⟩
    have hz : z = Polynomial.eval₂ (algebraMap (𝓞 ↥F) (𝓞 L)) π P
        - (Polynomial.eval₂ (algebraMap (𝓞 ↥F) (𝓞 L)) π P - z) :=
      (sub_sub_self _ _).symm
    rw [hz, map_sub, h0, zero_sub]
    have h1 := hspan _ hP 1
    rw [one_mul] at h1
    exact neg_mem h1
  obtain ⟨r₀, hr₀, hkill⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
      (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L)))
      ((⊤ : Submodule (𝓞 ↥F) (𝓞 L)).map
        (Submodule.mkQ (Subalgebra.toSubmodule (Algebra.adjoin (𝓞 ↥F) {π}))))
      hFG hin
  have hrcond : algebraMap (𝓞 ↥F) (𝓞 L) r₀ ∈ conductor (𝓞 ↥F) π := by
    rw [mem_conductor_iff]
    intro b
    have h0 : (Submodule.mkQ (Subalgebra.toSubmodule (Algebra.adjoin (𝓞 ↥F) {π})))
        (algebraMap (𝓞 ↥F) (𝓞 L) r₀ * b) = 0 := by
      have e1 : algebraMap (𝓞 ↥F) (𝓞 L) r₀ * b = r₀ • b :=
        (Algebra.smul_def r₀ b).symm
      rw [e1, map_smul]
      exact hkill _ (hmemN b)
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    exact h0
  have hr𝔓 : algebraMap (𝓞 ↥F) (𝓞 L) r₀ ∉ 𝔓 := by
    intro hr
    have hr₀mem : r₀ ∈ 𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L)) := by
      rw [Ideal.mem_comap]
      exact hr
    have h2 : r₀ - (r₀ - 1) = (1 : 𝓞 ↥F) := sub_sub_self r₀ 1
    have h1 : (1 : 𝓞 ↥F) ∈ 𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L)) :=
      h2 ▸ sub_mem hr₀mem hr₀
    have h1L : (1 : 𝓞 L) ∈ 𝔓 := by
      have h3 : algebraMap (𝓞 ↥F) (𝓞 L) (1 : 𝓞 ↥F) ∈ 𝔓 := h1
      rwa [map_one] at h3
    exact (inferInstance : 𝔓.IsPrime).ne_top ((Ideal.eq_top_iff_one 𝔓).mpr h1L)
  have hr0 : algebraMap (𝓞 ↥F) (𝓞 L) r₀ ≠ 0 :=
    fun h => hr𝔓 (h ▸ Submodule.zero_mem _)
  have hcond0 : conductor (𝓞 ↥F) π ≠ ⊥ := by
    intro hbot
    apply hr0
    have h4 : algebraMap (𝓞 ↥F) (𝓞 L) r₀ ∈ (⊥ : Ideal (𝓞 L)) := hbot ▸ hrcond
    exact Ideal.mem_bot.mp h4
  by_contra hne
  have hle : conductor (𝓞 ↥F) π ≤ 𝔓 :=
    BSD_B4_le_of_factorization_ne_zero hcond0 hne
  exact hr𝔓 (hle hrcond)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **C3 §4.4 — the `F`-half of the formula (β):** the
exponent of `𝔓` in the different of `L/F` is the filtration
sum. The conductor formula at a uniformizer `π` (the pin's
`conductor_mul_differentIdeal`, fed by §4.3's generation
statement) splits the exponent into the conductor part
(§4.2: zero) and the derivative part; the derivative of
the minimal polynomial of `π` over `F` is the product of
the `π - σπ` over `σ ∈ G₀`, `σ ≠ 1` (the minimal
polynomial is the `G₀`-orbit polynomial: it is monic, has
`π` as a root, and has degree `[L : F] = |G₀|` by §4.3 and
C2d's fixed-field cardinal), and §3.3's double count
finishes. The two `set_option` lines above are
budget-only (T2/C2d precedent): the orbit-product and
conductor unifications over the intermediate field are
expensive at this pin. -/
theorem BSD_C3_different_factorization_over_inertia {F : IntermediateField K L}
    [NumberField ↥F]
    (hF : F = BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))
    (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    {N : ℕ} (hN : BSD_C2_ramificationGroup (K := K) 𝔓 N = ⊥) :
    factorization (differentIdeal (𝓞 ↥F) (𝓞 L)) 𝔓
      = ∑ i ∈ Finset.range N,
          (Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 i) - 1) := by
  classical
  obtain ⟨π, -, hπ⟩ := BSD_B4_exists_uniformiser inferInstance h𝔓0
  have hF0 : 𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L)) ≠ ⊥ := by
    haveI : NumberField ↥(BSD_C2Gen_fixedField
        (BSD_C2_ramificationGroup (K := K) 𝔓 0)) :=
      { to_charZero := inferInstance,
        to_finiteDimensional := FiniteDimensional.trans ℚ K _ }
    rw [hF]
    exact BSD_C2d_comap_fixedField_ne_bot h𝔭0 h𝔓𝔭
  have hsingle : BSD_T1_primesAbove (K := ↥F) (L := L)
      (𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) = {𝔓} := by
    haveI : NumberField ↥(BSD_C2Gen_fixedField
        (BSD_C2_ramificationGroup (K := K) 𝔓 0)) :=
      { to_charZero := inferInstance,
        to_finiteDimensional := FiniteDimensional.trans ℚ K _ }
    rw [hF]
    exact BSD_C2d_primesAbove_fixedField h𝔭0 h𝔓0 h𝔓𝔭
  have hπ0 : π ≠ 0 := BSD_B4_ne_zero_of_factorization_span_eq_one hπ
  have hIntZ : IsIntegral ℤ (π : L) := π.2
  obtain ⟨p, hpm, hp0⟩ := hIntZ
  have hIntF : IsIntegral ↥F (π : L) := by
    refine ⟨p.map (algebraMap ℤ ↥F), hpm.map _, ?_⟩
    rw [Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq ℤ ↥F L]
    exact hp0
  have hminpoly : minpoly ↥F (π : L)
      = (minpoly (𝓞 ↥F) π).map (algebraMap (𝓞 ↥F) ↥F) :=
    minpoly.isIntegrallyClosed_eq_field_fractions (K := ↥F) (L := L)
      (IsIntegralClosure.isIntegral (𝓞 ↥F) L π)
  have hcard : Module.finrank ↥F L
      = Fintype.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) := by
    haveI : NumberField ↥(BSD_C2Gen_fixedField
        (BSD_C2_ramificationGroup (K := K) 𝔓 0)) :=
      { to_charZero := inferInstance,
        to_finiteDimensional := FiniteDimensional.trans ℚ K _ }
    rw [hF]
    exact BSD_C2d_card_fixedField.symm.trans Nat.card_eq_fintype_card
  have htop : IntermediateField.adjoin ↥F {(π : L)} = ⊤ := by
    apply IntermediateField.toSubalgebra_injective
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hIntF.isAlgebraic,
      BSD_C3_adjoin_uniformizer_eq_top hF h𝔭0 h𝔓0 h𝔓𝔭 hF0 π hπ,
      IntermediateField.top_toSubalgebra]
  have hdeg : (minpoly ↥F (π : L)).natDegree
      = Module.finrank ↥F L :=
    (Field.primitive_element_iff_minpoly_natDegree_eq ↥F (π : L)).mp htop
  have hsum : ∑ σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0),
        (Polynomial.X - Polynomial.C (σ.1 (π : L))).natDegree
      = Fintype.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) := by
    rw [Finset.sum_const_nat (fun σ _ => Polynomial.natDegree_eq_of_degree_eq_some
      (Polynomial.degree_X_sub_C (σ.1 (π : L)))), Finset.card_univ]
    exact mul_one _
  have hPorbDeg : (∏ σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0),
        (Polynomial.X - Polynomial.C (σ.1 (π : L)))).natDegree
      ≤ (minpoly ↥F (π : L)).natDegree := by
    rw [hdeg, hcard, ← hsum]
    exact Polynomial.natDegree_prod_le _ _

  have hQdeg : (∏ σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0),
        (Polynomial.X - Polynomial.C (σ.1 (π : L)))).natDegree
      = Fintype.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) := by
    rw [Polynomial.natDegree_prod Finset.univ
      (fun σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) =>
        Polynomial.X - Polynomial.C (σ.1 (π : L)))
      (fun σ _ => Polynomial.X_sub_C_ne_zero _)]
    exact hsum
  have hroot : ∀ σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0),
      Polynomial.IsRoot ((minpoly ↥F (π : L)).map (algebraMap ↥F L))
        (σ.1 (π : L)) := by
    intro σ
    have hcomp : (σ.1 : L ≃ₐ[K] L).toRingEquiv.toRingHom.comp (algebraMap ↥F L)
        = algebraMap ↥F L := by
      apply RingHom.ext
      intro y
      have hy : (algebraMap ↥F L) y
          ∈ BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0) := by
        rw [← hF]
        exact y.2
      have hfix : ∀ τ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0),
          τ • (algebraMap ↥F L) y = (algebraMap ↥F L) y := hy
      exact hfix ⟨σ.1, σ.2⟩
    have hσ : ∀ q : Polynomial (↥F), Polynomial.eval₂ (algebraMap ↥F L) (σ.1 (π : L)) q
        = σ.1 (Polynomial.eval₂ (algebraMap ↥F L) (π : L) q) := by
      intro q
      have h := Polynomial.hom_eval₂ q (algebraMap ↥F L)
        (σ.1 : L ≃ₐ[K] L).toRingEquiv.toRingHom (π : L)
      rw [hcomp] at h
      exact h.symm
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, hσ, ← Polynomial.aeval_def,
      minpoly.aeval, map_zero]
  have hdistinct : ∀ σ τ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0), σ ≠ τ →
      σ.1 (π : L) ≠ τ.1 (π : L) := by
    intro σ τ hστ hEq
    have hρ : (τ⁻¹ * σ).1 (π : L) = (π : L) := by
      have e1 : (τ⁻¹ * σ).1 (π : L) = (τ.1)⁻¹ (σ.1 (π : L)) := by
        have e0 : (τ⁻¹ * σ).1 = (τ.1)⁻¹ * σ.1 := by
          rw [Subgroup.coe_mul, Subgroup.coe_inv]
        rw [e0, AlgEquiv.mul_apply]
      rw [e1, hEq]
      exact AlgEquiv.symm_apply_apply τ.1 (π : L)
    have hρπ : BSD_C2_restrictRingEquiv (τ⁻¹ * σ).1 π - π = 0 := by
      have e2 : BSD_C2_restrictRingEquiv (τ⁻¹ * σ).1 π = π := by
        apply Subtype.ext
        exact (BSD_C2_restrictRingEquiv_coe (τ⁻¹ * σ).1 π).trans hρ
      rw [e2, sub_self]
    have hρN : (τ⁻¹ * σ).1 ∈ BSD_C2_ramificationGroup (K := K) 𝔓 N := by
      rw [BSD_C2_mem_ramificationGroup_iff_uniformizer_sub_mem 𝔓 h𝔓0 hπ
        (τ⁻¹ * σ).2, hρπ]
      exact Submodule.zero_mem _
    rw [hN] at hρN
    have hρ1 : (τ⁻¹ * σ).1 = 1 := Subgroup.mem_bot.mp hρN
    have h1 : τ⁻¹ * σ = 1 := Subtype.ext hρ1
    exact hστ (inv_mul_eq_one.mp h1).symm
  have hcop : ∀ σ τ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0), σ ≠ τ →
      IsCoprime (Polynomial.X - Polynomial.C (σ.1 (π : L)))
        (Polynomial.X - Polynomial.C (τ.1 (π : L))) := by
    intro σ τ hστ
    rw [(Polynomial.prime_X_sub_C _).coprime_iff_not_dvd,
      Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero.mpr (hdistinct σ τ hστ)
  have hdvd : (∏ σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0),
        (Polynomial.X - Polynomial.C (σ.1 (π : L))))
      ∣ (minpoly ↥F (π : L)).map (algebraMap ↥F L) := by
    refine Finset.prod_dvd_of_coprime (fun σ _ τ _ hστ => hcop σ τ hστ)
      (fun σ _ => ?_)
    rw [Polynomial.dvd_iff_isRoot]
    exact hroot σ
  have hPQ : (minpoly ↥F (π : L)).map (algebraMap ↥F L)
      = ∏ σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0),
          (Polynomial.X - Polynomial.C (σ.1 (π : L))) := by
    have e1 : ((minpoly ↥F (π : L)).map (algebraMap ↥F L)).natDegree
        = (∏ σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0),
            (Polynomial.X - Polynomial.C (σ.1 (π : L)))).natDegree := by
      rw [Polynomial.natDegree_map, hdeg, hcard, hQdeg]
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (Polynomial.monic_prod_of_monic _ _
        (fun σ _ => Polynomial.monic_X_sub_C _))
      ((minpoly.monic hIntF).map _) hdvd e1.le)
  have hsplit : (∏ σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0),
        (Polynomial.X - Polynomial.C (σ.1 (π : L))))
      = (Polynomial.X - Polynomial.C (π : L)) * ∏ σ ∈ Finset.univ.filter
          (fun σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) => σ ≠ 1),
          (Polynomial.X - Polynomial.C (σ.1 (π : L))) := by
    have h1 : (Finset.univ.filter
          (fun σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) => σ ≠ 1))
        = Finset.univ.erase 1 := Finset.filter_ne' Finset.univ 1
    rw [h1, ← Finset.mul_prod_erase Finset.univ
      (fun σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) =>
        Polynomial.X - Polynomial.C (σ.1 (π : L)))
      (Finset.mem_univ 1)]
    congr 1
  have hderiv : Polynomial.aeval (π : L)
        (Polynomial.derivative (minpoly ↥F (π : L)))
      = ∏ σ ∈ Finset.univ.filter
          (fun σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) => σ ≠ 1),
          ((π : L) - σ.1 (π : L)) := by
    have hQ : Polynomial.aeval (π : L) (∏ σ ∈ Finset.univ.filter
          (fun σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) => σ ≠ 1),
          (Polynomial.X - Polynomial.C (σ.1 (π : L))))
        = ∏ σ ∈ Finset.univ.filter
            (fun σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) => σ ≠ 1),
            ((π : L) - σ.1 (π : L)) := by
      rw [map_prod]
      apply Finset.prod_congr rfl
      intro σ _
      simp [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    have hfac0 : Polynomial.aeval (π : L)
        (Polynomial.X - Polynomial.C (π : L)) = 0 := by
      simp [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    have e1 : Polynomial.aeval (π : L) (Polynomial.derivative
          ((minpoly ↥F (π : L)).map (algebraMap ↥F L)))
        = Polynomial.aeval (π : L)
            (Polynomial.derivative (minpoly ↥F (π : L))) := by
      rw [Polynomial.aeval_def, Polynomial.derivative_map, Polynomial.eval₂_map,
        ← IsScalarTower.algebraMap_eq ↥F L L, ← Polynomial.aeval_def]
    rw [← e1, hPQ, hsplit, Polynomial.derivative_mul,
      Polynomial.derivative_X_sub_C, map_add, map_mul, map_mul, hQ, hfac0,
      map_one, one_mul, zero_mul, add_zero]

  have hcast : ((Polynomial.aeval π (Polynomial.derivative (minpoly (𝓞 ↥F) π)) : 𝓞 L) : L)
      = ∏ σ ∈ Finset.univ.filter
          (fun σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) => σ ≠ 1),
          ((π : L) - σ.1 (π : L)) := by
    have e1 : algebraMap (𝓞 L) L
          (Polynomial.aeval π (Polynomial.derivative (minpoly (𝓞 ↥F) π)))
        = Polynomial.aeval (algebraMap (𝓞 L) L π)
            ((Polynomial.derivative (minpoly (𝓞 ↥F) π)).map
              (algebraMap (𝓞 ↥F) ↥F)) :=
      Polynomial.map_aeval_eq_aeval_map
        ((IsScalarTower.algebraMap_eq (𝓞 ↥F) ↥F L).symm.trans
          (IsScalarTower.algebraMap_eq (𝓞 ↥F) (𝓞 L) L)) _ _
    have e2 : Polynomial.aeval (algebraMap (𝓞 L) L π)
          ((Polynomial.derivative (minpoly (𝓞 ↥F) π)).map
            (algebraMap (𝓞 ↥F) ↥F))
        = Polynomial.aeval (algebraMap (𝓞 L) L π)
            (Polynomial.derivative (minpoly ↥F (π : L))) := by
      rw [← Polynomial.derivative_map, ← hminpoly]
    exact e1.trans (e2.trans hderiv)
  have hcastR : ((∏ σ ∈ Finset.univ.filter
        (fun σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) => σ ≠ 1),
        (π - BSD_C2_restrictRingEquiv σ.1 π) : 𝓞 L) : L)
      = ∏ σ ∈ Finset.univ.filter
          (fun σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) => σ ≠ 1),
          ((π : L) - σ.1 (π : L)) := by
    show algebraMap (𝓞 L) L (∏ σ ∈ Finset.univ.filter
          (fun σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) => σ ≠ 1),
          (π - BSD_C2_restrictRingEquiv σ.1 π))
        = ∏ σ ∈ Finset.univ.filter
            (fun σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) => σ ≠ 1),
            ((π : L) - σ.1 (π : L))
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro σ _
    show algebraMap (𝓞 L) L (π - BSD_C2_restrictRingEquiv σ.1 π)
        = (π : L) - σ.1 (π : L)
    rw [map_sub]
    rfl
  have hspanEq : Ideal.span {Polynomial.aeval π (Polynomial.derivative (minpoly (𝓞 ↥F) π))}
      = Ideal.span {∏ σ ∈ Finset.univ.filter (fun σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) => σ ≠ 1), (π - BSD_C2_restrictRingEquiv σ.1 π)} := by
    have h : Polynomial.aeval π (Polynomial.derivative (minpoly (𝓞 ↥F) π))
        = ∏ σ ∈ Finset.univ.filter
            (fun σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) => σ ≠ 1),
            (π - BSD_C2_restrictRingEquiv σ.1 π) :=
      Subtype.ext (hcast.trans hcastR.symm)
    rw [h]
  have hne : Polynomial.aeval π (Polynomial.derivative (minpoly (𝓞 ↥F) π))
      ≠ 0 := by
    intro h0
    have h1 : ((Polynomial.aeval π
        (Polynomial.derivative (minpoly (𝓞 ↥F) π)) : 𝓞 L) : L) = 0 := by
      rw [h0]
      rfl
    rw [hcast] at h1
    obtain ⟨σ, hσ, hσ0⟩ := Finset.prod_eq_zero_iff.mp h1
    rw [Finset.mem_filter] at hσ
    have h2 : σ.1 (π : L) = (π : L) := (sub_eq_zero.mp hσ0).symm
    have h3 : BSD_C2_restrictRingEquiv σ.1 π = π := by
      apply Subtype.ext
      exact (BSD_C2_restrictRingEquiv_coe σ.1 π).trans h2
    have h4 : BSD_C2_restrictRingEquiv σ.1 π - π = 0 := by rw [h3, sub_self]
    have h5 : σ.1 ∈ BSD_C2_ramificationGroup (K := K) 𝔓 N := by
      rw [BSD_C2_mem_ramificationGroup_iff_uniformizer_sub_mem 𝔓 h𝔓0 hπ σ.2, h4]
      exact Submodule.zero_mem _
    rw [hN] at h5
    exact hσ.2 (Subtype.ext (Subgroup.mem_bot.mp h5))
  have hcf : (conductor (𝓞 ↥F) π) * differentIdeal (𝓞 ↥F) (𝓞 L)
      = Ideal.span {Polynomial.aeval π (Polynomial.derivative (minpoly (𝓞 ↥F) π))} :=
    conductor_mul_differentIdeal (𝓞 ↥F) ↥F L π
      (BSD_C3_adjoin_uniformizer_eq_top hF h𝔭0 h𝔓0 h𝔓𝔭 hF0 π hπ)
  have hc0 : conductor (𝓞 ↥F) π ≠ ⊥ := by
    intro hbot
    have h6 : (conductor (𝓞 ↥F) π) * differentIdeal (𝓞 ↥F) (𝓞 L) = ⊥ := by
      rw [hbot]
      simp
    rw [hcf, Ideal.span_singleton_eq_bot] at h6
    exact hne h6
  have hfact : factorization ((conductor (𝓞 ↥F) π)
        * differentIdeal (𝓞 ↥F) (𝓞 L)) 𝔓
      = factorization (differentIdeal (𝓞 ↥F) (𝓞 L)) 𝔓 := by
    have h2 : factorization ((conductor (𝓞 ↥F) π)
          * differentIdeal (𝓞 ↥F) (𝓞 L)) 𝔓
        = factorization (conductor (𝓞 ↥F) π) 𝔓
          + factorization (differentIdeal (𝓞 ↥F) (𝓞 L)) 𝔓 := by
      rw [factorization_mul (by simpa only [Ideal.zero_eq_bot] using hc0)
        (by simpa only [Ideal.zero_eq_bot] using BSD_C1_differentIdeal_ne_bot),
        Finsupp.add_apply]
    rw [BSD_C3_conductor_factorization_eq_zero hF h𝔭0 h𝔓0 h𝔓𝔭 hF0 hsingle π hπ,
      zero_add] at h2
    exact h2
  have hfactProd : factorization (Ideal.span {∏ σ ∈ Finset.univ.filter (fun σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) => σ ≠ 1), (π - BSD_C2_restrictRingEquiv σ.1 π)}) 𝔓
      = ∑ σ ∈ Finset.univ.filter
          (fun σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) => σ ≠ 1),
          factorization (Ideal.span {π - BSD_C2_restrictRingEquiv σ.1 π}) 𝔓 := by
    have hspanProd : ∀ (s : Finset ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0))
        (a : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) → 𝓞 L),
        Ideal.span {∏ σ ∈ s, a σ} = ∏ σ ∈ s, Ideal.span {a σ} := by
      intro s a
      induction s using Finset.induction with
      | empty => simp
      | insert σ s hσ ih =>
        rw [Finset.prod_insert hσ, Finset.prod_insert hσ,
          ← Ideal.span_singleton_mul_span_singleton, ih]
    rw [hspanProd]
    refine BSD_B4_factorization_prod_apply _ _ 𝔓 (fun σ hσ => ?_)
    rw [Finset.mem_filter] at hσ
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    have hne' : BSD_C2_restrictRingEquiv σ.1 π - π ≠ 0 := by
      intro h0
      have hσN : σ.1 ∈ BSD_C2_ramificationGroup (K := K) 𝔓 N := by
        rw [BSD_C2_mem_ramificationGroup_iff_uniformizer_sub_mem 𝔓 h𝔓0 hπ σ.2, h0]
        exact Submodule.zero_mem _
      rw [hN] at hσN
      exact hσ.2 (Subtype.ext (Subgroup.mem_bot.mp hσN))
    have e : π - BSD_C2_restrictRingEquiv σ.1 π
        = -(BSD_C2_restrictRingEquiv σ.1 π - π) := (neg_sub _ _).symm
    rw [e]
    exact neg_ne_zero.mpr hne'
  have hfactSign : ∀ σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0),
      factorization (Ideal.span {π - BSD_C2_restrictRingEquiv σ.1 π}) 𝔓
        = factorization (Ideal.span {BSD_C2_restrictRingEquiv σ.1 π - π}) 𝔓 := by
    intro σ
    have e : π - BSD_C2_restrictRingEquiv σ.1 π
        = -(BSD_C2_restrictRingEquiv σ.1 π - π) := (neg_sub _ _).symm
    rw [e, Ideal.span_singleton_neg]
  calc factorization (differentIdeal (𝓞 ↥F) (𝓞 L)) 𝔓
      = factorization (Ideal.span {Polynomial.aeval π (Polynomial.derivative (minpoly (𝓞 ↥F) π))}) 𝔓 := by
        rw [← hfact, hcf]
    _ = factorization (Ideal.span {∏ σ ∈ Finset.univ.filter (fun σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) => σ ≠ 1), (π - BSD_C2_restrictRingEquiv σ.1 π)}) 𝔓 := by
        rw [hspanEq]
    _ = ∑ σ ∈ Finset.univ.filter
            (fun σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) => σ ≠ 1),
            factorization (Ideal.span {π - BSD_C2_restrictRingEquiv σ.1 π}) 𝔓 :=
        hfactProd
    _ = ∑ σ ∈ Finset.univ.filter
            (fun σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) => σ ≠ 1),
            factorization (Ideal.span {BSD_C2_restrictRingEquiv σ.1 π - π}) 𝔓 :=
        Finset.sum_congr rfl (fun σ _ => hfactSign σ)
    _ = ∑ i ∈ Finset.range N,
            (Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 i) - 1) :=
        (BSD_C3_double_count h𝔓0 hπ hN).symm

/-! ### §5. The headline assembly

The calculation priced in the STOPPED record of 2026-12-15:
§2 at `F := F₀`, plus (β) (§4.4), plus `e(𝔓 | 𝔓₀F)` (§1a)
times (α). (α) is landed: `BSD_GX5_alpha` (GX-5) gives the
exponent of `𝔓₀F` in the different of `F₀/K` as `0`, so the
tower term vanishes whatever `e(𝔓 | 𝔓₀F)` is, and the
headline is what (β) leaves. No `set_option` lines are used
in this section. -/

/-- **C3 §5 — Hilbert's different formula (the headline):**
in the Galois case, for `𝔓 ≠ ⊥` above the maximal `𝔭 ≠ ⊥`,
the exponent of `𝔓` in the different of `L/K` is the sum
over the ramification filtration steps of `(|G_i| − 1)`,
for any `N` with `G_N = ⊥`. -/
theorem BSD_C3_hilbert_different_formula (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    {N : ℕ} (hN : BSD_C2_ramificationGroup (K := K) 𝔓 N = ⊥) :
    factorization (differentIdeal (𝓞 K) (𝓞 L)) 𝔓
      = ∑ i ∈ Finset.range N,
          (Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 i) - 1) := by
  classical
  haveI : NumberField ↥(BSD_C2Gen_fixedField
      (BSD_C2_ramificationGroup (K := K) 𝔓 0)) :=
    { to_charZero := inferInstance,
      to_finiteDimensional := FiniteDimensional.trans ℚ K _ }
  have hF0 : 𝔓.comap (algebraMap
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
      (𝓞 L)) ≠ ⊥ :=
    BSD_C3_inertiaPrime_ne_bot h𝔭0 h𝔓𝔭
  have h2 := BSD_C3_factorization_different_tower
    (F := BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))
    h𝔓0 hF0
  have hβ := BSD_C3_different_factorization_over_inertia
    (F := BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))
    rfl h𝔭0 h𝔓0 h𝔓𝔭 hN
  have hα := BSD_GX5_alpha h𝔭0 h𝔓0 h𝔓𝔭
  rw [h2, hβ, hα, mul_zero, add_zero]

end Towers.BSD
