import Mathlib
import Towers.BSD.BSD_HMW_BC_C1
import Towers.BSD.BSD_HMW_BC_TAIL3
import Towers.BSD.BSD_HMW_BC_TAIL4
import Towers.BSD.BSD_HMW_BC_R41
import Towers.BSD.BSD_HMW_BC_R42
import Towers.BSD.BSD_HMW_BC_R43

/-!
# BSD_HMW_BC_R44 — Route 4 repair, brick R4-4 of 5:
# multi-step tower arithmetic

Fired by David's word 2026-12-16 20:08 PST, under
`RULING-ROUTE4-2026-12-16.md`. Contents are exactly the
frozen R4-4 deliverable of
`TAIL5-REPAIR-SCOPING-2026-12-16.md` §5: the (4b)-trio
of TAIL-4 — whose landed forms are tied to the order-`p`
fixed field — re-derived in **general (Galois-free)
tower form** from C1, and iterated over the four-step
inertia chain. The repair scoping's audit (§1) found
the (4b)-trio's content ambient: C1's tower identity
(`BSD_C1_differentIdeal_tower`, 0 `IsGalois` hits) plus
factorisation arithmetic, true at any tower. §1 below
is that re-derivation, for an abstract tower
`A ⊆ B ⊆ C` of number fields with no Galois hypothesis
anywhere:

* (4b-i) `BSD_R44_different_factorization_tower`: the
  different's factorisation splits along the tower.
* `BSD_R44_ramificationIdx_tower`: multiplicativity of
  the ramification index in the tower.
* (4b-ii) `BSD_R44_factorization_span_ramificationIdx`:
  the `s`-arithmetic — the factorisation of the
  principal ideal of the total index splits along the
  tower, through the scaling
  `BSD_R44_factorization_span_algebraMap`.

§2 iterates §1 over the chain
`K ⊆ L^{G₀} ⊆ L^{G₁} ⊆ ↥F ⊆ L` of the Route 4 step
(`↥F` the fixed field of `⟨σ⟩`, `σ` the central
order-`p` element of R4-3), in the forms the TAIL-5
re-fire's telescope consumes:

* `BSD_R44_different_factorization_chain`: the
  four-term expansion of `v_𝔓(diff_{L/K})`.
* `BSD_R44_factorization_span_subPairIdx`: the
  scaling of a sub-pair index,
  `e(L/↥E₂) · s_F = v_𝔓((e_F : 𝓞 L))` in general
  tower form — at the chain this is
  `p · s_F = v_𝔓((e_F : 𝓞 L))` once TAIL-3 evaluates
  the coefficient `e(L/↥F)` to `p`.
* `BSD_R44_factorization_span_chain`: the `s`-split
  `s = v_𝔓(e_t) + v_𝔓(p) + v_𝔓(e_F)` at `𝔓`, with
  `e_t = e(L^{G₁} / L^{G₀})`; the two leg evaluations
  (TAIL-3's `e(L/↥F) = p`, R4-2's `e(L^{G₀}/K) = 1`)
  are carried as named inputs, discharged by the
  consumer at the chain.

PIN: build-head tree, Lean / Mathlib **v4.12.0**.

## Caveats carried forward (printed, not absorbed)

* The instance-binder caveat from L1/T4/B4 stands: L3
  still owes the A3-basis localised algebra package.
  The sub-pair packages at the chain's pairs are
  supplied locally in the proofs below (R4-1's
  inclusion algebra installed by hand; the
  `NumberField` instances of the fixed fields carried
  as binders, the TAIL-3 §3 / R4-2 pattern); the
  abstract pairs of §1 take A2's landed plumbing
  theorems as local instances, C1 §0's pattern. No
  statement depends on the owed package.
* Budget `set_option` lines: two pairs, before
  `BSD_R44_different_factorization_chain` and
  `BSD_R44_factorization_span_chain` (T2 precedent);
  they raise only elaboration budgets, no statement
  is altered.
* Measured elaboration constraint at this pin: a
  `factorization` over the ring of integers of a
  concrete fixed field
  `𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup 𝔓 i))`
  does not elaborate (the `DecidableEq (Ideal _)`
  search stalls on the concrete term; probed during
  this build). The chain theorems are therefore
  stated over variable intermediate fields — the
  scoping's general tower form — and the TAIL-5
  re-fire instantiates them at the chain. The
  sub-pair different is carried by
  `BSD_R44_differentIdeal_subPair` (R4-2's
  def-carrier pattern), and the ramification-group
  terms in concrete positions carry R4-1/R4-2's
  `(K := K)` annotation, which the elaboration of
  these statements requires.

No (TAIL)-level or (c)-level claim is made: this is
brick R4-4 of 5 of the Route 4 repair. `BSD_TAIL_bound`
and `BSD_TAIL_inequality` do NOT land here; they land
verbatim at the TAIL-5 re-fire (R4-5), on David's
separate word.
PORT NOTE (Route 1 S13, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim
except the pin's renamed-definition name forms in (1)–(2)
(same content, TAIL4/C2d precedent). Repairs: (1)
`Ideal.ramificationIdx (algebraMap R S) p P` ->
`Ideal.ramificationIdx' p P` (38 sites, statements included)
and `Ideal.IsDedekindDomain.ramificationIdx_ne_zero` ->
`Ideal.IsDedekindDomain.ramificationIdx'_ne_zero` (5 sites);
(2) sub-pair sites `Ideal.ramificationIdx
(BSD_R42_ringOfIntegersMap h) p P` -> `@Ideal.ramificationIdx'
_ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _
(BSD_R41_algebra h)) p P` (24 sites, statements included) —
the pin's `ramificationIdx'` under the ring-of-integers
algebra of R4-1's inclusion algebra; (3) three multiline
`Ideal.span {…}` singletons joined onto one line each
(TAIL4 precedent); (4) at the three sub-pair
`ramificationIdx'_ne_zero` applications (§3), the proof
installs `letI := BSD_R41_algebra h` and discharges the
`map_le_iff_le_comap` goal by R4-2 §4's own `hmap` step
(`BSD_R42_ringOfIntegersMap h = algebraMap (𝓞 ↥E) (𝓞 ↥F)`
by `ext` + `BSD_R41_algebraMap_apply`) before
`BSD_R42_comap_ringOfIntegersMap`. Original header above
carried verbatim.
-/

open scoped NumberField nonZeroDivisors Pointwise Classical

namespace Towers.BSD

/-! ### §1. The (4b)-trio in general tower form -/

variable {A B C : Type*} [Field A] [Field B] [Field C]
  [NumberField A] [NumberField B] [NumberField C]
  [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
  [IsScalarTower ℚ A B] [IsScalarTower ℚ B C] [IsScalarTower ℚ A C]
  [FiniteDimensional A B] [FiniteDimensional B C]

/- The pin does not synthesise the ring-of-integers
packages of an abstract pair; A2's landed plumbing
theorems supply them, installed here as local
instances — C1 §0's exact pattern. -/
attribute [local instance] BSD_A2_isScalarTower_ringOfIntegers
attribute [local instance] BSD_A2_noZeroSMulDivisors_ringOfIntegers
attribute [local instance] BSD_A2_isIntegralClosure_ringOfIntegers

/-- **R4-4 §1 — the ring-of-integers algebra map of a
general pair is injective** (TAIL-4 §0's proof, at an
abstract pair): its values coerce to the field
embedding, and field embeddings are injective. -/
theorem BSD_R44_algebraMap_injective :
    Function.Injective (algebraMap (𝓞 A) (𝓞 B)) := by
  intro x y h
  apply NumberField.RingOfIntegers.ext
  have h2 : algebraMap A B (x : A) = algebraMap A B (y : A) :=
    congrArg (fun z : 𝓞 B => (z : B)) h
  exact (algebraMap A B).injective h2

/-- **R4-4 §1 — a prime ideal factorises at itself with
exponent `1`** (B4 §2.1's proof, at a general number
field). -/
theorem BSD_R44_factorization_self {I : Ideal (𝓞 A)}
    [I.IsPrime] (hI : I ≠ ⊥) :
    factorization I I = 1 := by
  rw [factorization_eq_count,
    UniqueFactorizationMonoid.normalizedFactors_irreducible
      (UniqueFactorizationMonoid.irreducible_iff_prime.mpr
        (Ideal.prime_of_isPrime hI inferInstance)),
    normalize_eq, Multiset.count_singleton_self]

/-- **R4-4 §1 — the extension of a nonzero prime is
nonzero:** a nonzero `a ∈ 𝔭` maps to a nonzero element
(§1 injectivity) of the extended ideal. -/
theorem BSD_R44_map_prime_ne_bot {𝔭 : Ideal (𝓞 A)}
    (h𝔭0 : 𝔭 ≠ ⊥) :
    𝔭.map (algebraMap (𝓞 A) (𝓞 B)) ≠ ⊥ := by
  obtain ⟨a, ha𝔭, ha0⟩ : ∃ a ∈ 𝔭, a ≠ 0 := by
    by_contra h
    push_neg at h
    exact h𝔭0 ((Submodule.eq_bot_iff _).mpr h)
  intro hmap
  have hmem : algebraMap (𝓞 A) (𝓞 B) a
      ∈ 𝔭.map (algebraMap (𝓞 A) (𝓞 B)) :=
    Ideal.mem_map_of_mem _ ha𝔭
  rw [hmap, Ideal.mem_bot] at hmem
  have h0 : algebraMap (𝓞 A) (𝓞 B) a
      = algebraMap (𝓞 A) (𝓞 B) 0 := by
    rw [hmem, map_zero]
  exact ha0 (BSD_R44_algebraMap_injective h0)

/-- **R4-4 §1 — comaps compose along the tower:** the
prime of `𝓞 A` below `𝔔` is the comap, along
`𝓞 A → 𝓞 B`, of the prime of `𝓞 B` below `𝔔`. -/
theorem BSD_R44_comap_tower {𝔔 : Ideal (𝓞 C)}
    {𝔭 : Ideal (𝓞 A)}
    (h𝔔𝔭 : 𝔔.comap (algebraMap (𝓞 A) (𝓞 C)) = 𝔭) :
    (𝔔.comap (algebraMap (𝓞 B) (𝓞 C))).comap
        (algebraMap (𝓞 A) (𝓞 B)) = 𝔭 := by
  rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq
    (𝓞 A) (𝓞 B) (𝓞 C)]
  exact h𝔔𝔭

/-- **R4-4 §1 (4b-i), general form — the tower identity
read at a prime:** C1's identity at `(A, B, C)` read at
`𝔔` (factorisation additive over the product; the
extended factor computed by C2d's factorisation
multiplicativity). No Galois hypothesis: this is C3
§2's argument with its context discharged — C1 and
C2d §6 are pair-general. -/
theorem BSD_R44_different_factorization_tower
    {𝔔 : Ideal (𝓞 C)} [𝔔.IsPrime] (h𝔔0 : 𝔔 ≠ ⊥)
    (h𝔔B0 : 𝔔.comap (algebraMap (𝓞 B) (𝓞 C)) ≠ ⊥) :
    factorization (differentIdeal (𝓞 A) (𝓞 C)) 𝔔
      = factorization (differentIdeal (𝓞 B) (𝓞 C)) 𝔔
        + Ideal.ramificationIdx' (𝔔.comap (algebraMap (𝓞 B) (𝓞 C))) 𝔔
          * factorization (differentIdeal (𝓞 A) (𝓞 B))
              (𝔔.comap (algebraMap (𝓞 B) (𝓞 C))) := by
  have htower := BSD_C1_differentIdeal_tower (K := A) (L := B) (M := C)
  have hfac := BSD_C2d_factorization_map (K' := B) (L' := C)
    (I := differentIdeal (𝓞 A) (𝓞 B))
    (BSD_C1_differentIdeal_ne_bot) inferInstance h𝔔0 h𝔔B0
  have hne1 : differentIdeal (𝓞 B) (𝓞 C) ≠ 0 := by
    have h := BSD_C1_differentIdeal_ne_bot (K := B) (L := C)
    simpa only [Ideal.zero_eq_bot] using h
  have hne2 : (differentIdeal (𝓞 A) (𝓞 B)).map
      (algebraMap (𝓞 B) (𝓞 C)) ≠ 0 := by
    have h := BSD_C1_map_differentIdeal_ne_bot (K := A) (L := B) (M := C)
    simpa only [Ideal.zero_eq_bot] using h
  calc factorization (differentIdeal (𝓞 A) (𝓞 C)) 𝔔
      = factorization (differentIdeal (𝓞 B) (𝓞 C)
          * (differentIdeal (𝓞 A) (𝓞 B)).map
              (algebraMap (𝓞 B) (𝓞 C))) 𝔔 := by
        rw [htower]
    _ = factorization (differentIdeal (𝓞 B) (𝓞 C)) 𝔔
          + factorization ((differentIdeal (𝓞 A) (𝓞 B)).map
              (algebraMap (𝓞 B) (𝓞 C))) 𝔔 := by
        rw [factorization_mul hne1 hne2, Finsupp.add_apply]
    _ = _ := by
        rw [hfac]

/-- **R4-4 §1 — tower multiplicativity of the
ramification index, general form:** `e(C/A) = e(C/B) ·
e(B/A)` at the primes below `𝔔`, from C2d's
factorisation-of-extension at the three pairs
(TAIL-4 §4's pattern, at an abstract tower). -/
theorem BSD_R44_ramificationIdx_tower
    {𝔭 : Ideal (𝓞 A)} [𝔭.IsMaximal] {𝔔 : Ideal (𝓞 C)}
    [𝔔.IsPrime] (h𝔭0 : 𝔭 ≠ ⊥) (h𝔔0 : 𝔔 ≠ ⊥)
    (h𝔔B0 : 𝔔.comap (algebraMap (𝓞 B) (𝓞 C)) ≠ ⊥)
    (h𝔔𝔭 : 𝔔.comap (algebraMap (𝓞 A) (𝓞 C)) = 𝔭) :
    Ideal.ramificationIdx' 𝔭 𝔔
      = Ideal.ramificationIdx' (𝔔.comap (algebraMap (𝓞 B) (𝓞 C))) 𝔔
        * Ideal.ramificationIdx' 𝔭 (𝔔.comap (algebraMap (𝓞 B) (𝓞 C))) := by
  classical
  have hcomap : (𝔔.comap (algebraMap (𝓞 B) (𝓞 C))).comap
        (algebraMap (𝓞 A) (𝓞 B)) = 𝔭 :=
    BSD_R44_comap_tower h𝔔𝔭
  have hmap := BSD_R44_map_prime_ne_bot (B := B) h𝔭0
  have step1 : factorization (𝔭.map (algebraMap (𝓞 A) (𝓞 C))) 𝔔
      = Ideal.ramificationIdx' 𝔭 𝔔 := by
    have h := BSD_C2d_factorization_map (K' := A) (L' := C)
      (I := 𝔭) h𝔭0 inferInstance h𝔔0
      (by rw [h𝔔𝔭]; exact h𝔭0)
    rwa [h𝔔𝔭, BSD_R44_factorization_self h𝔭0, mul_one] at h
  have step3 : factorization (𝔭.map (algebraMap (𝓞 A) (𝓞 B)))
        (𝔔.comap (algebraMap (𝓞 B) (𝓞 C)))
      = Ideal.ramificationIdx' 𝔭 (𝔔.comap (algebraMap (𝓞 B) (𝓞 C))) := by
    have h := BSD_C2d_factorization_map (K' := A) (L' := B)
      (I := 𝔭) h𝔭0 inferInstance h𝔔B0
      (by rw [hcomap]; exact h𝔭0)
    rwa [hcomap, BSD_R44_factorization_self h𝔭0, mul_one] at h
  have step2 : factorization ((𝔭.map (algebraMap (𝓞 A) (𝓞 B))).map
        (algebraMap (𝓞 B) (𝓞 C))) 𝔔
      = Ideal.ramificationIdx' (𝔔.comap (algebraMap (𝓞 B) (𝓞 C))) 𝔔
        * factorization (𝔭.map (algebraMap (𝓞 A) (𝓞 B)))
            (𝔔.comap (algebraMap (𝓞 B) (𝓞 C))) := by
    have h := BSD_C2d_factorization_map (K' := B) (L' := C)
      (I := 𝔭.map (algebraMap (𝓞 A) (𝓞 B))) hmap inferInstance
      h𝔔0 h𝔔B0
    exact h
  have hmapmap : (𝔭.map (algebraMap (𝓞 A) (𝓞 B))).map
        (algebraMap (𝓞 B) (𝓞 C))
      = 𝔭.map (algebraMap (𝓞 A) (𝓞 C)) := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq
      (𝓞 A) (𝓞 B) (𝓞 C)]
  rw [← step1, ← hmapmap, step2, step3]

/-- **R4-4 §1 — the scaling:** the factorisation at
`𝔔` of a principal ideal extended from `𝓞 A` is the
ramification index over the comap times the
factorisation of the principal ideal at the comap
(C2d's factorisation-of-extension at a principal
ideal; TAIL-4's (3c) step in general form). -/
theorem BSD_R44_factorization_span_algebraMap
    (a : 𝓞 A) (ha : a ≠ 0) {𝔔 : Ideal (𝓞 C)} [𝔔.IsPrime]
    (h𝔔0 : 𝔔 ≠ ⊥)
    (h𝔔A0 : 𝔔.comap (algebraMap (𝓞 A) (𝓞 C)) ≠ ⊥) :
    factorization (Ideal.span {algebraMap (𝓞 A) (𝓞 C) a}) 𝔔
      = Ideal.ramificationIdx' (𝔔.comap (algebraMap (𝓞 A) (𝓞 C))) 𝔔
        * factorization (Ideal.span {a})
            (𝔔.comap (algebraMap (𝓞 A) (𝓞 C))) := by
  have h := BSD_C2d_factorization_map (K' := A) (L' := C)
    (I := Ideal.span {a})
    (Ideal.span_singleton_eq_bot.not.mpr ha) inferInstance h𝔔0 h𝔔A0
  rwa [Ideal.map_span, Set.image_singleton] at h

/-- **R4-4 §1 (4b-ii), general form — the
`s`-arithmetic:** the factorisation at `𝔔` of the
principal ideal generated by the total index
`e(C/A)`, split along `e(C/A) = e(C/B) · e(B/A)`: the
top factor stays at `𝔔`, and the bottom factor —
extended to `𝓞 C` — contributes the top index times
its factorisation at the comap prime (TAIL-4 §4's
argument, at an abstract tower). -/
theorem BSD_R44_factorization_span_ramificationIdx
    {𝔭 : Ideal (𝓞 A)} [𝔭.IsMaximal] {𝔔 : Ideal (𝓞 C)}
    [𝔔.IsPrime] (h𝔭0 : 𝔭 ≠ ⊥) (h𝔔0 : 𝔔 ≠ ⊥)
    (h𝔔B0 : 𝔔.comap (algebraMap (𝓞 B) (𝓞 C)) ≠ ⊥)
    (h𝔔𝔭 : 𝔔.comap (algebraMap (𝓞 A) (𝓞 C)) = 𝔭) :
    factorization (Ideal.span
        {(Ideal.ramificationIdx' 𝔭 𝔔
          : 𝓞 C)}) 𝔔
      = factorization (Ideal.span
            {(Ideal.ramificationIdx' (𝔔.comap (algebraMap (𝓞 B) (𝓞 C))) 𝔔
              : 𝓞 C)}) 𝔔
          + Ideal.ramificationIdx' (𝔔.comap (algebraMap (𝓞 B) (𝓞 C))) 𝔔
            * factorization (Ideal.span
                {(Ideal.ramificationIdx' 𝔭 (𝔔.comap (algebraMap (𝓞 B) (𝓞 C)))
                  : 𝓞 B)})
                (𝔔.comap (algebraMap (𝓞 B) (𝓞 C))) := by
  classical
  have hcomap : (𝔔.comap (algebraMap (𝓞 B) (𝓞 C))).comap
        (algebraMap (𝓞 A) (𝓞 B)) = 𝔭 :=
    BSD_R44_comap_tower h𝔔𝔭
  have heBA : Ideal.ramificationIdx' 𝔭 (𝔔.comap (algebraMap (𝓞 B) (𝓞 C))) ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero
      (BSD_R44_map_prime_ne_bot (B := B) h𝔭0) inferInstance
      (Ideal.map_le_iff_le_comap.mpr (by rw [hcomap]))
  have heCB : Ideal.ramificationIdx' (𝔔.comap (algebraMap (𝓞 B) (𝓞 C))) 𝔔 ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero
      (BSD_R44_map_prime_ne_bot (A := B) (B := C) h𝔔B0)
      inferInstance
      (Ideal.map_le_iff_le_comap.mpr le_rfl)
  have hA : Ideal.span {(Ideal.ramificationIdx' (𝔔.comap (algebraMap (𝓞 B) (𝓞 C))) 𝔔 : 𝓞 C)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr heCB
  have hB : Ideal.span {algebraMap (𝓞 B) (𝓞 C) (Ideal.ramificationIdx' 𝔭 (𝔔.comap (algebraMap (𝓞 B) (𝓞 C))) : 𝓞 B)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    intro h
    have h0 : (Ideal.ramificationIdx' 𝔭 (𝔔.comap (algebraMap (𝓞 B) (𝓞 C))) : 𝓞 B) = 0 :=
      BSD_R44_algebraMap_injective (A := B) (B := C)
        (show algebraMap (𝓞 B) (𝓞 C)
            (Ideal.ramificationIdx' 𝔭 (𝔔.comap (algebraMap (𝓞 B) (𝓞 C))) : 𝓞 B)
          = algebraMap (𝓞 B) (𝓞 C) 0 by rw [h, map_zero])
    exact Nat.cast_ne_zero.mpr heBA h0
  calc factorization (Ideal.span
          {(Ideal.ramificationIdx' 𝔭 𝔔
            : 𝓞 C)}) 𝔔
      = factorization (Ideal.span
            {(Ideal.ramificationIdx' (𝔔.comap (algebraMap (𝓞 B) (𝓞 C))) 𝔔 : 𝓞 C)}
            * Ideal.span {algebraMap (𝓞 B) (𝓞 C) (Ideal.ramificationIdx' 𝔭 (𝔔.comap (algebraMap (𝓞 B) (𝓞 C))) : 𝓞 B)}) 𝔔 := by
        rw [BSD_R44_ramificationIdx_tower h𝔭0 h𝔔0 h𝔔B0 h𝔔𝔭,
          Nat.cast_mul,
          ← map_natCast (algebraMap (𝓞 B) (𝓞 C))
            (Ideal.ramificationIdx' 𝔭 (𝔔.comap (algebraMap (𝓞 B) (𝓞 C)))),
          ← Ideal.span_singleton_mul_span_singleton]
    _ = factorization (Ideal.span
            {(Ideal.ramificationIdx' (𝔔.comap (algebraMap (𝓞 B) (𝓞 C))) 𝔔
              : 𝓞 C)}) 𝔔
          + factorization (Ideal.span {algebraMap (𝓞 B) (𝓞 C) (Ideal.ramificationIdx' 𝔭 (𝔔.comap (algebraMap (𝓞 B) (𝓞 C))) : 𝓞 B)}) 𝔔 := by
        rw [factorization_mul hA hB, Finsupp.add_apply]
    _ = _ := by
        rw [BSD_R44_factorization_span_algebraMap
          (A := B) (C := C)
          (Ideal.ramificationIdx' 𝔭 (𝔔.comap (algebraMap (𝓞 B) (𝓞 C))) : 𝓞 B)
          (Nat.cast_ne_zero.mpr heBA) h𝔔0 h𝔔B0]

/-! ### §2. Iteration over the inertia chain -/

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L] [IsGalois K L]
variable {𝔭 : Ideal (𝓞 K)} [𝔭.IsMaximal] {𝔓 : Ideal (𝓞 L)} [𝔓.IsPrime]

/-- **R4-4 §2 — the sub-pair different, as a carrier:**
for `E ≤ F` intermediate fields of `L/K`, the
different of the pair `(↥E, ↥F)` under R4-1's inclusion
algebra. A definition, not an instance: at this pin
there is no `Algebra ↥E ↥F` instance and the
`differentIdeal` of the pair cannot even be stated
without naming the algebra (R4-1's finding; the
statement-level typeclass search times out). The
carrier pattern is R4-2's, whose
`BSD_R42_ringOfIntegersMap` carries the sub-pair map
the same way. Proofs unfold the carrier under
`letI := BSD_R41_algebra h`, where the ambient
`differentIdeal (𝓞 ↥E) (𝓞 ↥F)` is the same term. -/
noncomputable def BSD_R44_differentIdeal_subPair
    {E F : IntermediateField K L} [NumberField ↥E] [NumberField ↥F]
    (h : E ≤ F) : Ideal (𝓞 ↥F) :=
  letI := BSD_R41_algebra h
  letI : IsScalarTower ℚ ↥E ↥F :=
    IsScalarTower.of_algebraMap_eq (BSD_R41_algebraMap_ℚ h)
  differentIdeal (𝓞 ↥E) (𝓞 ↥F)

/-- **R4-4 §2 — the extension of the prime below `𝔓`
along a sub-pair map is nonzero:** the prime of
`𝓞 ↥E` below `𝔓` is nonzero (TAIL-4's discharge), and
the sub-pair map is injective (R4-2 §4), so a nonzero
element of it extends to a nonzero element. -/
theorem BSD_R44_map_prime_ne_bot_ringOfIntegersMap
    {E F : IntermediateField K L} (h : E ≤ F) (h𝔓0 : 𝔓 ≠ ⊥) :
    (𝔓.comap (algebraMap (𝓞 ↥E) (𝓞 L))).map
        (BSD_R42_ringOfIntegersMap h) ≠ ⊥ := by
  have hne : 𝔓.comap (algebraMap (𝓞 ↥E) (𝓞 L)) ≠ ⊥ :=
    BSD_TAIL4_comap_ne_bot h𝔓0
  obtain ⟨a, ha𝔭, ha0⟩ : ∃ a ∈ 𝔓.comap (algebraMap (𝓞 ↥E) (𝓞 L)),
      a ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hne ((Submodule.eq_bot_iff _).mpr hcon)
  intro hmap
  have hmem : BSD_R42_ringOfIntegersMap h a
      ∈ (𝔓.comap (algebraMap (𝓞 ↥E) (𝓞 L))).map
          (BSD_R42_ringOfIntegersMap h) :=
    Ideal.mem_map_of_mem _ ha𝔭
  rw [hmap, Ideal.mem_bot] at hmem
  have h0 : BSD_R42_ringOfIntegersMap h a
      = BSD_R42_ringOfIntegersMap h 0 := by
    rw [hmem, map_zero]
  exact ha0 (BSD_R42_ringOfIntegersMap_injective h h0)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **R4-4 §2 — the four-term expansion of
`v_𝔓(diff_{L/K})` along a three-step tower**
`K ⊆ ↥E₀ ⊆ ↥E₁ ⊆ ↥E₂ ⊆ L` of intermediate fields:
§1's (4b-i) applied at the three successive triples
`(K, ↥E₂, L)`, `(K, ↥E₁, ↥E₂)`, `(K, ↥E₀, ↥E₁)`. The
coefficients are the successive top-leg indices:
`e(L/↥E₂)`, `e(↥E₂/↥E₁)` and `e(↥E₁/↥E₀)` (the last
two along R4-2's sub-pair maps). Stated for variable
fields: at this pin a `factorization` over
`𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))`
does not elaborate (the `DecidableEq (Ideal _)` search
stalls on the concrete fixed-field term — probed and
measured during this build), so the inertia chain
itself is instantiated by the consumer: the TAIL-5
re-fire applies this at `E₀ = L^{G₀}`, `E₁ = L^{G₁}`,
`E₂ = ↥F` with `h₀₁ = BSD_R41_chain_inertia` and
`h₁₂ = BSD_R41_chain_zpowers hσ`. No leg is evaluated
here — the evaluations are R4-2's and TAIL-3's. -/
theorem BSD_R44_different_factorization_chain
    {E₀ E₁ E₂ : IntermediateField K L}
    [NumberField ↥E₀] [NumberField ↥E₁] [NumberField ↥E₂]
    (h₀₁ : E₀ ≤ E₁) (h₁₂ : E₁ ≤ E₂) (h𝔓0 : 𝔓 ≠ ⊥) :
    factorization (differentIdeal (𝓞 K) (𝓞 L)) 𝔓
      = factorization (differentIdeal (𝓞 ↥E₂) (𝓞 L)) 𝔓
        + Ideal.ramificationIdx' (𝔓.comap (algebraMap (𝓞 ↥E₂) (𝓞 L))) 𝔓
          * factorization (BSD_R44_differentIdeal_subPair h₁₂)
              (𝔓.comap (algebraMap (𝓞 ↥E₂) (𝓞 L)))
        + Ideal.ramificationIdx' (𝔓.comap (algebraMap (𝓞 ↥E₂) (𝓞 L))) 𝔓
          * @Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra h₁₂)) (𝔓.comap (algebraMap (𝓞 ↥E₁) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥E₂) (𝓞 L)))
          * factorization (BSD_R44_differentIdeal_subPair h₀₁)
              (𝔓.comap (algebraMap (𝓞 ↥E₁) (𝓞 L)))
        + Ideal.ramificationIdx' (𝔓.comap (algebraMap (𝓞 ↥E₂) (𝓞 L))) 𝔓
          * @Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra h₁₂)) (𝔓.comap (algebraMap (𝓞 ↥E₁) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥E₂) (𝓞 L)))
          * @Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra h₀₁)) (𝔓.comap (algebraMap (𝓞 ↥E₀) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥E₁) (𝓞 L)))
          * factorization (differentIdeal (𝓞 K) (𝓞 ↥E₀))
              (𝔓.comap (algebraMap (𝓞 ↥E₀) (𝓞 L))) := by
  classical
  have hne₂ : 𝔓.comap (algebraMap (𝓞 ↥E₂) (𝓞 L)) ≠ ⊥ :=
    BSD_TAIL4_comap_ne_bot h𝔓0
  have hne₁ : 𝔓.comap (algebraMap (𝓞 ↥E₁) (𝓞 L)) ≠ ⊥ :=
    BSD_TAIL4_comap_ne_bot h𝔓0
  have hne₀ : 𝔓.comap (algebraMap (𝓞 ↥E₀) (𝓞 L)) ≠ ⊥ :=
    BSD_TAIL4_comap_ne_bot h𝔓0
  have split1 := BSD_R44_different_factorization_tower
    (A := K) (B := ↥E₂) (C := L) h𝔓0 hne₂
  have split2 : factorization (differentIdeal (𝓞 K) (𝓞 ↥E₂))
        (𝔓.comap (algebraMap (𝓞 ↥E₂) (𝓞 L)))
      = factorization (BSD_R44_differentIdeal_subPair h₁₂)
          (𝔓.comap (algebraMap (𝓞 ↥E₂) (𝓞 L)))
        + @Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra h₁₂)) (𝔓.comap (algebraMap (𝓞 ↥E₁) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥E₂) (𝓞 L)))
          * factorization (differentIdeal (𝓞 K) (𝓞 ↥E₁))
              (𝔓.comap (algebraMap (𝓞 ↥E₁) (𝓞 L))) := by
    letI := BSD_R41_algebra h₁₂
    haveI : IsScalarTower ℚ ↥E₁ ↥E₂ :=
      IsScalarTower.of_algebraMap_eq (BSD_R41_algebraMap_ℚ h₁₂)
    haveI : IsScalarTower K ↥E₁ ↥E₂ :=
      IsScalarTower.of_algebraMap_eq (BSD_R41_algebraMap_K h₁₂)
    haveI : FiniteDimensional ↥E₁ ↥E₂ :=
      FiniteDimensional.of_injective
        ({ toFun := fun x => (x : L),
           map_add' := fun x y => rfl,
           map_smul' := fun r x => rfl } : ↥E₂ →ₗ[↥E₁] L)
        (fun x y hxy => Subtype.ext hxy)
    have hmap : BSD_R42_ringOfIntegersMap h₁₂
        = algebraMap (𝓞 ↥E₁) (𝓞 ↥E₂) := by
      ext x
      have h1 : ((BSD_R42_ringOfIntegersMap h₁₂ x : ↥E₂) : L)
          = ((x : ↥E₁) : L) := rfl
      have h2 : ((algebraMap (𝓞 ↥E₁) (𝓞 ↥E₂) x : ↥E₂) : L)
          = ((algebraMap ↥E₁ ↥E₂ (x : ↥E₁) : ↥E₂) : L) := rfl
      rw [h1, h2, BSD_R41_algebraMap_apply]
    have h := BSD_R44_different_factorization_tower
      (A := K) (B := ↥E₁) (C := ↥E₂) hne₂ (by
        rw [← hmap, BSD_R42_comap_ringOfIntegersMap]
        exact hne₁)
    rw [← hmap, BSD_R42_comap_ringOfIntegersMap] at h
    exact h
  have split3 : factorization (differentIdeal (𝓞 K) (𝓞 ↥E₁))
        (𝔓.comap (algebraMap (𝓞 ↥E₁) (𝓞 L)))
      = factorization (BSD_R44_differentIdeal_subPair h₀₁)
          (𝔓.comap (algebraMap (𝓞 ↥E₁) (𝓞 L)))
        + @Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra h₀₁)) (𝔓.comap (algebraMap (𝓞 ↥E₀) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥E₁) (𝓞 L)))
          * factorization (differentIdeal (𝓞 K) (𝓞 ↥E₀))
              (𝔓.comap (algebraMap (𝓞 ↥E₀) (𝓞 L))) := by
    letI := BSD_R41_algebra h₀₁
    haveI : IsScalarTower ℚ ↥E₀ ↥E₁ :=
      IsScalarTower.of_algebraMap_eq (BSD_R41_algebraMap_ℚ h₀₁)
    haveI : IsScalarTower K ↥E₀ ↥E₁ :=
      IsScalarTower.of_algebraMap_eq (BSD_R41_algebraMap_K h₀₁)
    haveI : FiniteDimensional ↥E₀ ↥E₁ :=
      FiniteDimensional.of_injective
        ({ toFun := fun x => (x : L),
           map_add' := fun x y => rfl,
           map_smul' := fun r x => rfl } : ↥E₁ →ₗ[↥E₀] L)
        (fun x y hxy => Subtype.ext hxy)
    have hmap : BSD_R42_ringOfIntegersMap h₀₁
        = algebraMap (𝓞 ↥E₀) (𝓞 ↥E₁) := by
      ext x
      have h1 : ((BSD_R42_ringOfIntegersMap h₀₁ x : ↥E₁) : L)
          = ((x : ↥E₀) : L) := rfl
      have h2 : ((algebraMap (𝓞 ↥E₀) (𝓞 ↥E₁) x : ↥E₁) : L)
          = ((algebraMap ↥E₀ ↥E₁ (x : ↥E₀) : ↥E₁) : L) := rfl
      rw [h1, h2, BSD_R41_algebraMap_apply]
    have h := BSD_R44_different_factorization_tower
      (A := K) (B := ↥E₀) (C := ↥E₁) hne₁ (by
        rw [← hmap, BSD_R42_comap_ringOfIntegersMap]
        exact hne₀)
    rw [← hmap, BSD_R42_comap_ringOfIntegersMap] at h
    exact h
  rw [split1, split2, split3]
  ring

/-- **R4-4 §2 — the scaling of a sub-pair index:**
for `E₁ ≤ E₂` intermediate fields, the `𝔓`-adic
factorisation of the span of the sub-pair index
`e(↥E₂/↥E₁)` (read in `𝓞 L`) is the top-leg index
`e(L/↥E₂)` times the factorisation of the same index
read in `𝓞 ↥E₂` — §1's scaling at the pair
`(↥E₂, L)`. At the chain this is
`p · s_F = v_𝔓((e_F : 𝓞 L))` once TAIL-3 evaluates
`e(L/↥F) = p` (the TAIL-5 re-fire's consumption). -/
theorem BSD_R44_factorization_span_subPairIdx
    {E₁ E₂ : IntermediateField K L}
    [NumberField ↥E₁] [NumberField ↥E₂]
    (h : E₁ ≤ E₂) (h𝔓0 : 𝔓 ≠ ⊥) :
    factorization (Ideal.span
        {(@Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra h)) (𝔓.comap (algebraMap (𝓞 ↥E₁) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥E₂) (𝓞 L))) : 𝓞 L)}) 𝔓
      = Ideal.ramificationIdx' (𝔓.comap (algebraMap (𝓞 ↥E₂) (𝓞 L))) 𝔓
        * factorization (Ideal.span
            {(@Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra h)) (𝔓.comap (algebraMap (𝓞 ↥E₁) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥E₂) (𝓞 L))) : 𝓞 ↥E₂)})
            (𝔓.comap (algebraMap (𝓞 ↥E₂) (𝓞 L))) := by
  classical
  have hne₂ : 𝔓.comap (algebraMap (𝓞 ↥E₂) (𝓞 L)) ≠ ⊥ :=
    BSD_TAIL4_comap_ne_bot h𝔓0
  letI := BSD_R41_algebra h
  have he : @Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra h)) (𝔓.comap (algebraMap (𝓞 ↥E₁) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥E₂) (𝓞 L))) ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero
      (BSD_R44_map_prime_ne_bot_ringOfIntegersMap h h𝔓0)
      inferInstance
      (Ideal.map_le_iff_le_comap.mpr (by
        have hmap : BSD_R42_ringOfIntegersMap h
            = algebraMap (𝓞 ↥E₁) (𝓞 ↥E₂) := by
          ext x
          have h1 : ((BSD_R42_ringOfIntegersMap h x : ↥E₂) : L)
              = ((x : ↥E₁) : L) := rfl
          have h2 : ((algebraMap (𝓞 ↥E₁) (𝓞 ↥E₂) x : ↥E₂) : L)
              = ((algebraMap ↥E₁ ↥E₂ (x : ↥E₁) : ↥E₂) : L) := rfl
          rw [h1, h2, BSD_R41_algebraMap_apply]
        rw [← hmap, BSD_R42_comap_ringOfIntegersMap]))
  have hcast : (@Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra h)) (𝔓.comap (algebraMap (𝓞 ↥E₁) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥E₂) (𝓞 L))) : 𝓞 L)
      = algebraMap (𝓞 ↥E₂) (𝓞 L)
          (@Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra h)) (𝔓.comap (algebraMap (𝓞 ↥E₁) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥E₂) (𝓞 L))) : 𝓞 ↥E₂) :=
    (map_natCast _ _).symm
  rw [hcast]
  exact BSD_R44_factorization_span_algebraMap (A := ↥E₂) (C := L)
    _ (Nat.cast_ne_zero.mpr he) h𝔓0 hne₂

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **R4-4 §2 — the `s`-split over a three-step
tower:** for `K ⊆ ↥E₀ ⊆ ↥E₁ ⊆ ↥E₂ ⊆ L` with the two
leg evaluations as named inputs — the top leg
`he₂ : e(L/↥E₂) = ringChar (𝓞 L ⧸ 𝔓)` and the bottom
leg `he₀ : e(↥E₀/K) = 1` — the full index splits:
`s = v_𝔓((e : 𝓞 L)) = v_𝔓((e₀₁ : 𝓞 L)) + v_𝔓((p : 𝓞 L))
+ v_𝔓((e₁₂ : 𝓞 L))`, where `e₀₁ = e(↥E₁/↥E₀)` and
`e₁₂ = e(↥E₂/↥E₁)` are the sub-pair indices and
`p = ringChar (𝓞 L ⧸ 𝔓)`. The proof is §1's index
tower law at the three triples plus the span split
of the product `e = e₀₁ * p * e₁₂`. Stated with the
evaluations as inputs for the same measured reason
as the chain expansion (the concrete fixed-field
statement does not elaborate at this pin); at the
inertia chain the inputs are discharged by the
consumer: `he₂` by TAIL-3's
`BSD_TAIL3_ramificationIdx_fixedField_eq` at the
order-`p` element, `he₀` by R4-2's
`BSD_R42_ramificationIdx_bottom_eq_one`, and
`hE₁`/`hE₂` by TAIL-4's `BSD_TAIL4_comap_fixedField`.
The middle summand `v_𝔓((p : 𝓞 L))` is what TAIL-3's
jump estimate bounds. -/
theorem BSD_R44_factorization_span_chain
    {E₀ E₁ E₂ : IntermediateField K L}
    [NumberField ↥E₀] [NumberField ↥E₁] [NumberField ↥E₂]
    (h₀₁ : E₀ ≤ E₁) (h₁₂ : E₁ ≤ E₂)
    (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    (hE₁ : (𝔓.comap (algebraMap (𝓞 ↥E₁) (𝓞 L))).comap
      (algebraMap (𝓞 K) (𝓞 ↥E₁)) = 𝔭)
    (hE₂ : (𝔓.comap (algebraMap (𝓞 ↥E₂) (𝓞 L))).comap
      (algebraMap (𝓞 K) (𝓞 ↥E₂)) = 𝔭)
    (he₂ : Ideal.ramificationIdx' (𝔓.comap (algebraMap (𝓞 ↥E₂) (𝓞 L))) 𝔓
      = ringChar (𝓞 L ⧸ 𝔓))
    (he₀ : Ideal.ramificationIdx' 𝔭 (𝔓.comap (algebraMap (𝓞 ↥E₀) (𝓞 L))) = 1) :
    factorization (Ideal.span
        {(Ideal.ramificationIdx' 𝔭 𝔓
          : 𝓞 L)}) 𝔓
      = factorization (Ideal.span
          {(@Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra h₀₁)) (𝔓.comap (algebraMap (𝓞 ↥E₀) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥E₁) (𝓞 L))) : 𝓞 L)}) 𝔓
        + factorization (Ideal.span
            {(ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L)}) 𝔓
        + factorization (Ideal.span
            {(@Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra h₁₂)) (𝔓.comap (algebraMap (𝓞 ↥E₁) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥E₂) (𝓞 L))) : 𝓞 L)}) 𝔓 := by
  classical
  have hne₁ : 𝔓.comap (algebraMap (𝓞 ↥E₁) (𝓞 L)) ≠ ⊥ :=
    BSD_TAIL4_comap_ne_bot h𝔓0
  have hne₂ : 𝔓.comap (algebraMap (𝓞 ↥E₂) (𝓞 L)) ≠ ⊥ :=
    BSD_TAIL4_comap_ne_bot h𝔓0
  letI := BSD_R41_algebra h₀₁
  have het : @Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra h₀₁)) (𝔓.comap (algebraMap (𝓞 ↥E₀) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥E₁) (𝓞 L))) ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero
      (BSD_R44_map_prime_ne_bot_ringOfIntegersMap h₀₁ h𝔓0)
      inferInstance
      (Ideal.map_le_iff_le_comap.mpr (by
        have hmap : BSD_R42_ringOfIntegersMap h₀₁
            = algebraMap (𝓞 ↥E₀) (𝓞 ↥E₁) := by
          ext x
          have h1 : ((BSD_R42_ringOfIntegersMap h₀₁ x : ↥E₁) : L)
              = ((x : ↥E₀) : L) := rfl
          have h2 : ((algebraMap (𝓞 ↥E₀) (𝓞 ↥E₁) x : ↥E₁) : L)
              = ((algebraMap ↥E₀ ↥E₁ (x : ↥E₀) : ↥E₁) : L) := rfl
          rw [h1, h2, BSD_R41_algebraMap_apply]
        rw [← hmap, BSD_R42_comap_ringOfIntegersMap]))
  letI := BSD_R41_algebra h₁₂
  have heF : @Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra h₁₂)) (𝔓.comap (algebraMap (𝓞 ↥E₁) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥E₂) (𝓞 L))) ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero
      (BSD_R44_map_prime_ne_bot_ringOfIntegersMap h₁₂ h𝔓0)
      inferInstance
      (Ideal.map_le_iff_le_comap.mpr (by
        have hmap : BSD_R42_ringOfIntegersMap h₁₂
            = algebraMap (𝓞 ↥E₁) (𝓞 ↥E₂) := by
          ext x
          have h1 : ((BSD_R42_ringOfIntegersMap h₁₂ x : ↥E₂) : L)
              = ((x : ↥E₁) : L) := rfl
          have h2 : ((algebraMap (𝓞 ↥E₁) (𝓞 ↥E₂) x : ↥E₂) : L)
              = ((algebraMap ↥E₁ ↥E₂ (x : ↥E₁) : ↥E₂) : L) := rfl
          rw [h1, h2, BSD_R41_algebraMap_apply]
        rw [← hmap, BSD_R42_comap_ringOfIntegersMap]))
  have hp : ringChar (𝓞 L ⧸ 𝔓) ≠ 0 :=
    (BSD_TAIL2_residue_char_prime h𝔓0).pos.ne'
  have t1 := BSD_R44_ramificationIdx_tower (A := K) (B := ↥E₂)
    (C := L) h𝔭0 h𝔓0 hne₂ h𝔓𝔭
  have t2 : Ideal.ramificationIdx' 𝔭 (𝔓.comap (algebraMap (𝓞 ↥E₂) (𝓞 L)))
      = @Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra h₁₂)) (𝔓.comap (algebraMap (𝓞 ↥E₁) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥E₂) (𝓞 L)))
        * Ideal.ramificationIdx' 𝔭 (𝔓.comap (algebraMap (𝓞 ↥E₁) (𝓞 L))) := by
    letI := BSD_R41_algebra h₁₂
    haveI : IsScalarTower ℚ ↥E₁ ↥E₂ :=
      IsScalarTower.of_algebraMap_eq (BSD_R41_algebraMap_ℚ h₁₂)
    haveI : IsScalarTower K ↥E₁ ↥E₂ :=
      IsScalarTower.of_algebraMap_eq (BSD_R41_algebraMap_K h₁₂)
    haveI : FiniteDimensional ↥E₁ ↥E₂ :=
      FiniteDimensional.of_injective
        ({ toFun := fun x => (x : L),
           map_add' := fun x y => rfl,
           map_smul' := fun r x => rfl } : ↥E₂ →ₗ[↥E₁] L)
        (fun x y hxy => Subtype.ext hxy)
    have hmap : BSD_R42_ringOfIntegersMap h₁₂
        = algebraMap (𝓞 ↥E₁) (𝓞 ↥E₂) := by
      ext x
      have h1 : ((BSD_R42_ringOfIntegersMap h₁₂ x : ↥E₂) : L)
          = ((x : ↥E₁) : L) := rfl
      have h2 : ((algebraMap (𝓞 ↥E₁) (𝓞 ↥E₂) x : ↥E₂) : L)
          = ((algebraMap ↥E₁ ↥E₂ (x : ↥E₁) : ↥E₂) : L) := rfl
      rw [h1, h2, BSD_R41_algebraMap_apply]
    have h := BSD_R44_ramificationIdx_tower (A := K) (B := ↥E₁)
      (C := ↥E₂) h𝔭0 hne₂ (by
        rw [← hmap, BSD_R42_comap_ringOfIntegersMap]
        exact hne₁) hE₂
    rw [← hmap, BSD_R42_comap_ringOfIntegersMap] at h
    exact h
  have t3 : Ideal.ramificationIdx' 𝔭 (𝔓.comap (algebraMap (𝓞 ↥E₁) (𝓞 L)))
      = @Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra h₀₁)) (𝔓.comap (algebraMap (𝓞 ↥E₀) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥E₁) (𝓞 L)))
        * Ideal.ramificationIdx' 𝔭 (𝔓.comap (algebraMap (𝓞 ↥E₀) (𝓞 L))) := by
    letI := BSD_R41_algebra h₀₁
    haveI : IsScalarTower ℚ ↥E₀ ↥E₁ :=
      IsScalarTower.of_algebraMap_eq (BSD_R41_algebraMap_ℚ h₀₁)
    haveI : IsScalarTower K ↥E₀ ↥E₁ :=
      IsScalarTower.of_algebraMap_eq (BSD_R41_algebraMap_K h₀₁)
    haveI : FiniteDimensional ↥E₀ ↥E₁ :=
      FiniteDimensional.of_injective
        ({ toFun := fun x => (x : L),
           map_add' := fun x y => rfl,
           map_smul' := fun r x => rfl } : ↥E₁ →ₗ[↥E₀] L)
        (fun x y hxy => Subtype.ext hxy)
    have hmap : BSD_R42_ringOfIntegersMap h₀₁
        = algebraMap (𝓞 ↥E₀) (𝓞 ↥E₁) := by
      ext x
      have h1 : ((BSD_R42_ringOfIntegersMap h₀₁ x : ↥E₁) : L)
          = ((x : ↥E₀) : L) := rfl
      have h2 : ((algebraMap (𝓞 ↥E₀) (𝓞 ↥E₁) x : ↥E₁) : L)
          = ((algebraMap ↥E₀ ↥E₁ (x : ↥E₀) : ↥E₁) : L) := rfl
      rw [h1, h2, BSD_R41_algebraMap_apply]
    have h := BSD_R44_ramificationIdx_tower (A := K) (B := ↥E₀)
      (C := ↥E₁) h𝔭0 hne₁ (by
        rw [← hmap, BSD_R42_comap_ringOfIntegersMap]
        exact BSD_TAIL4_comap_ne_bot h𝔓0) hE₁
    rw [← hmap, BSD_R42_comap_ringOfIntegersMap] at h
    exact h
  have eprod : Ideal.ramificationIdx' 𝔭 𝔓
      = @Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra h₀₁)) (𝔓.comap (algebraMap (𝓞 ↥E₀) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥E₁) (𝓞 L)))
        * ringChar (𝓞 L ⧸ 𝔓)
        * @Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra h₁₂)) (𝔓.comap (algebraMap (𝓞 ↥E₁) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥E₂) (𝓞 L))) := by
    rw [t1, t2, t3, he₂, he₀]
    ring
  calc factorization (Ideal.span
          {(Ideal.ramificationIdx' 𝔭 𝔓
            : 𝓞 L)}) 𝔓
      = factorization (Ideal.span
            {(@Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra h₀₁)) (𝔓.comap (algebraMap (𝓞 ↥E₀) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥E₁) (𝓞 L))) : 𝓞 L)}
            * Ideal.span {(ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L)}
            * Ideal.span
              {(@Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra h₁₂)) (𝔓.comap (algebraMap (𝓞 ↥E₁) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥E₂) (𝓞 L)))
                : 𝓞 L)}) 𝔓 := by
        rw [eprod, Nat.cast_mul, Nat.cast_mul,
          ← Ideal.span_singleton_mul_span_singleton,
          ← Ideal.span_singleton_mul_span_singleton]
    _ = factorization (Ideal.span
            {(@Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra h₀₁)) (𝔓.comap (algebraMap (𝓞 ↥E₀) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥E₁) (𝓞 L))) : 𝓞 L)}) 𝔓
          + factorization (Ideal.span
              {(ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L)}) 𝔓
          + factorization (Ideal.span
              {(@Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra h₁₂)) (𝔓.comap (algebraMap (𝓞 ↥E₁) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥E₂) (𝓞 L)))
                : 𝓞 L)}) 𝔓 := by
        have hA : Ideal.span
              {(@Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra h₀₁)) (𝔓.comap (algebraMap (𝓞 ↥E₀) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥E₁) (𝓞 L))) : 𝓞 L)} ≠ 0 :=
          Ideal.span_singleton_eq_bot.not.mpr
            (Nat.cast_ne_zero.mpr het)
        have hB : Ideal.span {(ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L)} ≠ 0 :=
          Ideal.span_singleton_eq_bot.not.mpr
            (Nat.cast_ne_zero.mpr hp)
        have hC : Ideal.span
              {(@Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra h₁₂)) (𝔓.comap (algebraMap (𝓞 ↥E₁) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥E₂) (𝓞 L)))
                : 𝓞 L)} ≠ 0 :=
          Ideal.span_singleton_eq_bot.not.mpr
            (Nat.cast_ne_zero.mpr heF)
        rw [factorization_mul (mul_ne_zero hA hB) hC,
          factorization_mul hA hB, Finsupp.add_apply,
          Finsupp.add_apply]

end Towers.BSD
