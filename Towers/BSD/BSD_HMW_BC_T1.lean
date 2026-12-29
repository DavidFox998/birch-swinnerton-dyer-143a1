import Mathlib
import Towers.BSD.BSD_HMW_BC_A1
import Towers.BSD.BSD_HMW_BC_A2
import Towers.BSD.BSD_HMW_BC_A3
import Towers.BSD.BSD_HMW_BC_B1

/-!
# BSD_HMW_BC_T1 — (b) programme theory build, brick T1: primes-above grouping

Programme fire: David's word 2026-12-12 10:19 PST (FIRE — BEGIN
TRACE DECOMPOSITION THEORY BUILD), brick T1 of four, under the
(b)+(c) programme's founding scoping
`BC-PROGRAMME-SCOPING-2026-12-11.md` (16df2993…) and the two
bridge-stop records `RECORD-B2-2026-12-12.md` (d2d29085…) and
`RECORD-B3-2026-12-12.md` (c46379e2…). Pin v4.12.0, build-head
tree. This module is banked in the programme's bank first and
landed byte-identical; no landed file is edited by it.

## What T1 is

LANGUAGE ONLY — no trace statement is made in this file. The two
bridge stops (B2, B3) measured that the pin carries no language
to index the primes above a prime or to group embeddings by
them (B2 absence 2: no `primesAbove` / `primesOver` /
`factorsAbove` language anywhere in Mathlib at this pin). T1
builds exactly that language, in the form T2 consumes:

1. **Primes above `𝔭`.** For `𝔭 : Ideal (𝓞 K)`,
   `BSD_T1_primesAbove 𝔭` is the finset of prime ideals of
   `𝓞 L` lying over `𝔭`, constructed as the finset of
   normalised factors of the extended ideal
   `𝔭.map (algebraMap (𝓞 K) (𝓞 L))`. Membership is
   characterised (`BSD_T1_mem_primesAbove`): for `𝔭` maximal
   and nonzero, `𝔓 ∈ BSD_T1_primesAbove 𝔭` iff `𝔓` is prime,
   `𝔓 ≠ ⊥`, and `𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭`.
   Finiteness is by construction (a `Finset`).

2. **The embedding restriction.** Embeddings are taken into
   the algebraic closure `Ω = AlgebraicClosure L` (the same
   target as the pin's `trace_eq_sum_embeddings`). Each
   `σ : L →ₐ[K] Ω` restricts to a ring hom
   `BSD_T1_embMap σ : 𝓞 L →+* ↥(integralClosure (𝓞 K) Ω)` —
   integrality of `σ x` over `𝓞 K` for `x : 𝓞 L` is
   `BSD_T1_isIntegral_emb`, proved from A2's integral-closure
   package by transporting the witnessing polynomial along
   `σ` (the polynomial is fixed by `σ` coefficientwise, since
   `σ` is a `K`-algebra map and the coefficients lie in
   `𝓞 K ⊆ K`).

3. **The induced prime and the grouping.** A prime `𝔍` of
   `↥(integralClosure (𝓞 K) Ω)` lying over `𝔭` exists
   (`BSD_T1_exists_prime_above`, the pin's lying-over theorem
   for integral extensions). Given such an `𝔍`, each embedding
   induces a prime of `𝓞 L`,
   `BSD_T1_inducedPrime σ 𝔍 = 𝔍.comap (BSD_T1_embMap σ)`,
   which is prime, nonzero, lies over `𝔭`, and hence lies in
   `BSD_T1_primesAbove 𝔭` (`BSD_T1_inducedPrime_mem`). The
   grouping is the fibre decomposition of the embedding set
   under `σ ↦ BSD_T1_inducedPrime σ 𝔍`: the fibre finset
   `BSD_T1_fiber 𝔭 𝔍 𝔓`, and the partition of any sum over all
   embeddings into the sum over primes above `𝔭` of sums over
   fibres (`BSD_T1_sum_fiberwise`) — the exact form in which
   T2 groups `trace_eq_sum_embeddings`. Membership in the
   induced prime is the defining relation
   `x ∈ BSD_T1_inducedPrime σ 𝔍 ↔ BSD_T1_embMap σ x ∈ 𝔍`
   (`BSD_T1_mem_inducedPrime`): the reduction of `σ x` mod `𝔍`
   depends only on `x` mod `𝔓` for `𝔓` the induced prime.

The grouping depends on the chosen `𝔍` above `𝔭`, as in the
classical construction; `𝔍` is carried as data (with its
prime/lying-over hypotheses) by every statement that uses it.

## What T1 is not

No trace is mentioned. No different, no relNorm, no
factorisation exponent is computed. B1's prime-local identity
is not proved here and is not claimed anywhere in the theory
build: it stands only when T1–T4 all stand and B4 + B5
assemble, on David's later fires. No `axiom`, no `opaque`, no
`sorry`, no `native_decide` in this file. `DecidableEq` on
ideals is taken from `Classical` throughout (the pin's
`factorization` / `normalizedFactors` language needs it; B1's
landed statements carry it as a polymorphic instance argument
and are instantiated here with the classical instance).

BSD: OPEN (Clay). Classical trio. No Clay claim.

PORT NOTE (Route 1 S3, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim.
Repairs: (1) `NoZeroSMulDivisors.algebraMap_injective` ->
`FaithfulSMul.algebraMap_injective` (three call sites). No other
change. Original header above carried verbatim.
-/

namespace Towers.BSD

open scoped NumberField Classical

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] BSD_A2_isScalarTower_ringOfIntegers
attribute [local instance] BSD_A2_noZeroSMulDivisors_ringOfIntegers
attribute [local instance] BSD_A2_isIntegralClosure_ringOfIntegers

/-! ### §1. The primes above `𝔭` -/

/-- **T1 §1 — the primes above `𝔭`.** The finset of prime
ideals of `𝓞 L` lying over `𝔭 : Ideal (𝓞 K)`, constructed as
the finset of normalised factors of the extended ideal
`𝔭.map (algebraMap (𝓞 K) (𝓞 L))`. This is the pin's own
factorisation language (the same multiset the pin's
`Ideal.Factors` API ranges over in `RamificationInertia.lean`),
packaged as a `Finset` of ideals of `𝓞 L`. -/
noncomputable def BSD_T1_primesAbove (𝔭 : Ideal (𝓞 K)) : Finset (Ideal (𝓞 L)) :=
  (UniqueFactorizationMonoid.normalizedFactors
    (𝔭.map (algebraMap (𝓞 K) (𝓞 L)))).toFinset

/-- **T1 §1 — the extended ideal is nonzero** for `𝔭 ≠ ⊥`:
the algebra map `𝓞 K → 𝓞 L` is injective. -/
theorem BSD_T1_map_ne_bot {𝔭 : Ideal (𝓞 K)} (h𝔭 : 𝔭 ≠ ⊥) :
    𝔭.map (algebraMap (𝓞 K) (𝓞 L)) ≠ ⊥ := by
  rw [Ne, Ideal.map_eq_bot_iff_le_ker,
    (RingHom.injective_iff_ker_eq_bot _).mp
      (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L)), le_bot_iff]
  exact h𝔭

/-- **T1 §1 — membership in the primes above `𝔭`.** For `𝔭`
maximal and nonzero, the primes above `𝔭` are exactly the
prime ideals `𝔓 ≠ ⊥` of `𝓞 L` whose comap is `𝔭`. -/
theorem BSD_T1_mem_primesAbove {𝔭 : Ideal (𝓞 K)} (h𝔭 : 𝔭.IsMaximal)
    (h𝔭0 : 𝔭 ≠ ⊥) {𝔓 : Ideal (𝓞 L)} :
    𝔓 ∈ BSD_T1_primesAbove 𝔭 ↔
      𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧ 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭 := by
  have hmap : 𝔭.map (algebraMap (𝓞 K) (𝓞 L)) ≠ 0 := by
    have h : 𝔭.map (algebraMap (𝓞 K) (𝓞 L)) ≠ ⊥ := BSD_T1_map_ne_bot h𝔭0
    simpa only [Ideal.zero_eq_bot] using h
  constructor
  · intro h
    rw [BSD_T1_primesAbove, Multiset.mem_toFinset,
      UniqueFactorizationMonoid.mem_normalizedFactors_iff hmap] at h
    obtain ⟨hprime, hdvd⟩ := h
    refine ⟨Ideal.isPrime_of_prime hprime, ?_, ?_⟩
    · intro hbot
      exact hprime.ne_zero (by rw [hbot]; rfl)
    · -- comap 𝔓 = 𝔭: 𝔭 ≤ comap 𝔓 from 𝔓 ∣ map 𝔭; comap 𝔓
      -- is prime, hence ≠ ⊤, and 𝔭 is maximal.
      have hle : 𝔭 ≤ 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) := by
        rw [← Ideal.map_le_iff_le_comap]
        exact Ideal.dvd_iff_le.mp hdvd
      have hne_top : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) ≠ ⊤ := by
        intro htop
        have h1 : (1 : 𝓞 K) ∈ 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) := by
          rw [htop]; exact trivial
        rw [Ideal.mem_comap, map_one] at h1
        exact (Ideal.isPrime_of_prime hprime).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
      exact (h𝔭.eq_of_le hne_top hle).symm
  · rintro ⟨hprime, hne, hcomap⟩
    rw [BSD_T1_primesAbove, Multiset.mem_toFinset,
      UniqueFactorizationMonoid.mem_normalizedFactors_iff hmap]
    refine ⟨?_, ?_⟩
    · -- 𝔓 prime as a monoid prime: in a Dedekind domain a
      -- prime ideal that is nonzero is a prime element.
      exact Ideal.prime_of_isPrime hne hprime
    · -- 𝔓 ∣ map 𝔭: map 𝔭 ≤ 𝔓 since 𝔭 ≤ comap 𝔓 = 𝔭.
      apply Ideal.dvd_iff_le.mpr
      rw [Ideal.map_le_iff_le_comap, hcomap]

/-- **T1 §1 — members of the primes above a maximal `𝔭` are
maximal** (prime and nonzero in a Dedekind domain). -/
theorem BSD_T1_isMaximal_of_mem_primesAbove {𝔭 : Ideal (𝓞 K)}
    (h𝔭 : 𝔭.IsMaximal) (h𝔭0 : 𝔭 ≠ ⊥) {𝔓 : Ideal (𝓞 L)}
    (h : 𝔓 ∈ BSD_T1_primesAbove 𝔭) : 𝔓.IsMaximal :=
  ((BSD_T1_mem_primesAbove h𝔭 h𝔭0).mp h).1.isMaximal
    ((BSD_T1_mem_primesAbove h𝔭 h𝔭0).mp h).2.1

/-! ### §2. The embedding restriction to the ring of integers of `Ω` -/

/-- **T1 §2 — integrality of an embedding's values.** For
`σ : L →ₐ[K] AlgebraicClosure L` and `x : 𝓞 L`, the value
`σ x` is integral over `𝓞 K`: the monic polynomial over
`𝓞 K` witnessing integrality of `x` (A2's integral-closure
package) is fixed by `σ`, since `σ` is a `K`-algebra map and
its coefficients map along `𝓞 K → K`. -/
theorem BSD_T1_isIntegral_emb (σ : L →ₐ[K] AlgebraicClosure L) (x : 𝓞 L) :
    IsIntegral (𝓞 K) (σ (x : L)) := by
  obtain ⟨p, hpmonic, hp0⟩ := IsIntegralClosure.isIntegral (𝓞 K) L x
  refine ⟨p, hpmonic, ?_⟩
  have hcomp : (σ.toRingHom.comp (algebraMap (𝓞 L) L)).comp (algebraMap (𝓞 K) (𝓞 L))
      = algebraMap (𝓞 K) (AlgebraicClosure L) := by
    rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq (𝓞 K) (𝓞 L) L]
    ext z
    show σ (algebraMap (𝓞 K) L z) = algebraMap (𝓞 K) (AlgebraicClosure L) z
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K L z, AlgHom.commutes,
      IsScalarTower.algebraMap_apply (𝓞 K) K (AlgebraicClosure L) z]
  have h2 : (σ.toRingHom.comp (algebraMap (𝓞 L) L))
        (Polynomial.eval₂ (algebraMap (𝓞 K) (𝓞 L)) x p)
      = Polynomial.eval₂ (algebraMap (𝓞 K) (AlgebraicClosure L)) (σ (x : L)) p := by
    rw [Polynomial.hom_eval₂, hcomp]
    congr 1
  rw [hp0, map_zero] at h2
  exact h2.symm

/-- **T1 §2 — the embedding restriction.** `σ : L →ₐ[K] Ω`
restricts to a ring hom `𝓞 L →+* ↥(integralClosure (𝓞 K) Ω)`. -/
noncomputable def BSD_T1_embMap (σ : L →ₐ[K] AlgebraicClosure L) :
    𝓞 L →+* ↥(integralClosure (𝓞 K) (AlgebraicClosure L)) where
  toFun x := ⟨σ (x : L), BSD_T1_isIntegral_emb σ x⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' := by
    intro x y
    apply Subtype.ext
    simp [map_mul]
  map_zero' := by
    apply Subtype.ext
    simp
  map_add' := by
    intro x y
    apply Subtype.ext
    simp [map_add]

/-- **T1 §2 — the restriction coerces back to `σ`.** -/
theorem BSD_T1_embMap_apply (σ : L →ₐ[K] AlgebraicClosure L) (x : 𝓞 L) :
    (BSD_T1_embMap σ x : AlgebraicClosure L) = σ (x : L) := rfl

/-- **T1 §2 — the restriction is an `𝓞 K`-algebra map** on
values coming from `𝓞 K`. -/
theorem BSD_T1_embMap_algebraMap (σ : L →ₐ[K] AlgebraicClosure L) (a : 𝓞 K) :
    BSD_T1_embMap σ (algebraMap (𝓞 K) (𝓞 L) a)
      = algebraMap (𝓞 K) ↥(integralClosure (𝓞 K) (AlgebraicClosure L)) a := by
  apply Subtype.ext
  simp only [BSD_T1_embMap_apply, Subalgebra.coe_algebraMap,
    NumberField.RingOfIntegers.coe_eq_algebraMap,
    ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L a,
    IsScalarTower.algebraMap_apply (𝓞 K) K L a, AlgHom.commutes σ,
    IsScalarTower.algebraMap_apply (𝓞 K) K (AlgebraicClosure L) a]

/-! ### §3. The induced prime -/

/-- **T1 §3 — a prime of `𝓞 Ω` above `𝔭` exists** (lying
over for the integral extension `𝓞 K ⊆ ↥(integralClosure
(𝓞 K) Ω)`, the pin's `Ideal.exists_ideal_over_prime_of_isIntegral`). -/
theorem BSD_T1_exists_prime_above (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] :
    ∃ 𝔍 : Ideal ↥(integralClosure (𝓞 K) (AlgebraicClosure L)),
      𝔍.IsPrime ∧
        𝔍.comap (algebraMap (𝓞 K)
          ↥(integralClosure (𝓞 K) (AlgebraicClosure L))) = 𝔭 := by
  have hinjK : Function.Injective (algebraMap (𝓞 K) K) :=
    IsIntegralClosure.algebraMap_injective (𝓞 K) ℤ K
  have hinjΩ : Function.Injective (algebraMap K (AlgebraicClosure L)) :=
    FaithfulSMul.algebraMap_injective K (AlgebraicClosure L)
  have hinjOK : Function.Injective (algebraMap (𝓞 K) (AlgebraicClosure L)) := by
    have hcomp : (algebraMap K (AlgebraicClosure L)).comp (algebraMap (𝓞 K) K)
        = algebraMap (𝓞 K) (AlgebraicClosure L) :=
      IsScalarTower.algebraMap_eq (𝓞 K) K _
    rw [← hcomp]
    exact hinjΩ.comp hinjK
  have hinjS : Function.Injective
      (algebraMap (𝓞 K) ↥(integralClosure (𝓞 K) (AlgebraicClosure L))) := by
    intro a b hab
    apply hinjOK
    rw [IsScalarTower.algebraMap_apply (𝓞 K)
        ↥(integralClosure (𝓞 K) (AlgebraicClosure L)) (AlgebraicClosure L) a,
      IsScalarTower.algebraMap_apply (𝓞 K)
        ↥(integralClosure (𝓞 K) (AlgebraicClosure L)) (AlgebraicClosure L) b, hab]
  have hIP : (⊥ : Ideal ↥(integralClosure (𝓞 K) (AlgebraicClosure L))).comap
      (algebraMap (𝓞 K) ↥(integralClosure (𝓞 K) (AlgebraicClosure L))) ≤ 𝔭 := by
    intro x hx
    rw [Ideal.mem_comap, Ideal.mem_bot] at hx
    have hx0 : x = 0 := hinjS (show
      algebraMap (𝓞 K) ↥(integralClosure (𝓞 K) (AlgebraicClosure L)) x
        = algebraMap (𝓞 K) ↥(integralClosure (𝓞 K) (AlgebraicClosure L)) 0 by
      rw [hx, map_zero])
    rw [hx0]
    exact Ideal.zero_mem 𝔭
  obtain ⟨𝔍, -, hprime, hcomap⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral 𝔭 _ hIP
  exact ⟨𝔍, hprime, hcomap⟩

/-- **T1 §3 — the induced prime.** For `𝔍` a prime of
`↥(integralClosure (𝓞 K) Ω)`, the prime of `𝓞 L` induced by
the embedding `σ` is the comap of `𝔍` along the restriction. -/
noncomputable def BSD_T1_inducedPrime (σ : L →ₐ[K] AlgebraicClosure L)
    (𝔍 : Ideal ↥(integralClosure (𝓞 K) (AlgebraicClosure L))) : Ideal (𝓞 L) :=
  𝔍.comap (BSD_T1_embMap σ)

/-- **T1 §3 — membership in the induced prime** is the
defining relation: `x ∈ 𝔍.comap (embMap σ)` iff the
restricted value lies in `𝔍`. -/
theorem BSD_T1_mem_inducedPrime (σ : L →ₐ[K] AlgebraicClosure L)
    (𝔍 : Ideal ↥(integralClosure (𝓞 K) (AlgebraicClosure L))) (x : 𝓞 L) :
    x ∈ BSD_T1_inducedPrime σ 𝔍 ↔ BSD_T1_embMap σ x ∈ 𝔍 :=
  Ideal.mem_comap

/-- **T1 §3 — algebra-map values in the induced prime** read
back through `𝔍`'s comap to `𝓞 K`. -/
theorem BSD_T1_mem_inducedPrime_algebraMap (σ : L →ₐ[K] AlgebraicClosure L)
    (𝔍 : Ideal ↥(integralClosure (𝓞 K) (AlgebraicClosure L))) (a : 𝓞 K) :
    algebraMap (𝓞 K) (𝓞 L) a ∈ BSD_T1_inducedPrime σ 𝔍 ↔
      a ∈ 𝔍.comap (algebraMap (𝓞 K)
        ↥(integralClosure (𝓞 K) (AlgebraicClosure L))) := by
  rw [BSD_T1_mem_inducedPrime, BSD_T1_embMap_algebraMap]
  exact Ideal.mem_comap

/-- **T1 §3 — the induced prime is prime.** -/
theorem BSD_T1_inducedPrime_isPrime (σ : L →ₐ[K] AlgebraicClosure L)
    {𝔍 : Ideal ↥(integralClosure (𝓞 K) (AlgebraicClosure L))}
    (h𝔍 : 𝔍.IsPrime) : (BSD_T1_inducedPrime σ 𝔍).IsPrime :=
  h𝔍.comap (BSD_T1_embMap σ)

/-- **T1 §3 — the induced prime is nonzero** when `𝔍` lies
over a nonzero `𝔭`: any nonzero `a ∈ 𝔭` maps to a nonzero
element of the induced prime. -/
theorem BSD_T1_inducedPrime_ne_bot (σ : L →ₐ[K] AlgebraicClosure L)
    {𝔭 : Ideal (𝓞 K)} (h𝔭0 : 𝔭 ≠ ⊥)
    {𝔍 : Ideal ↥(integralClosure (𝓞 K) (AlgebraicClosure L))}
    (h𝔍o : 𝔍.comap (algebraMap (𝓞 K)
      ↥(integralClosure (𝓞 K) (AlgebraicClosure L))) = 𝔭) :
    BSD_T1_inducedPrime σ 𝔍 ≠ ⊥ := by
  obtain ⟨a, ha𝔭, ha0⟩ : ∃ a ∈ 𝔭, a ≠ 0 := by
    by_contra h
    push_neg at h
    exact h𝔭0 ((Submodule.eq_bot_iff 𝔭).mpr (fun x hx => h x hx))
  intro hbot
  have hmem : algebraMap (𝓞 K) (𝓞 L) a ∈ BSD_T1_inducedPrime σ 𝔍 :=
    (BSD_T1_mem_inducedPrime_algebraMap σ 𝔍 a).mpr (h𝔍o ▸ ha𝔭)
  rw [hbot, Ideal.mem_bot] at hmem
  exact ha0 (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L)
    (show algebraMap (𝓞 K) (𝓞 L) a = algebraMap (𝓞 K) (𝓞 L) 0 by
      rw [hmem, map_zero]))

/-- **T1 §3 — the induced prime lies over `𝔭`.** -/
theorem BSD_T1_inducedPrime_comap (σ : L →ₐ[K] AlgebraicClosure L)
    {𝔭 : Ideal (𝓞 K)}
    {𝔍 : Ideal ↥(integralClosure (𝓞 K) (AlgebraicClosure L))}
    (h𝔍o : 𝔍.comap (algebraMap (𝓞 K)
      ↥(integralClosure (𝓞 K) (AlgebraicClosure L))) = 𝔭) :
    (BSD_T1_inducedPrime σ 𝔍).comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭 := by
  have hcomp : (BSD_T1_embMap σ).comp (algebraMap (𝓞 K) (𝓞 L))
      = algebraMap (𝓞 K) ↥(integralClosure (𝓞 K) (AlgebraicClosure L)) :=
    RingHom.ext fun a => BSD_T1_embMap_algebraMap σ a
  rw [BSD_T1_inducedPrime, Ideal.comap_comap, hcomp]
  exact h𝔍o

/-- **T1 §3 — the induced prime is one of the primes above
`𝔭`** (the grouping lands in the T1 §1 finset). -/
theorem BSD_T1_inducedPrime_mem {𝔭 : Ideal (𝓞 K)} (h𝔭 : 𝔭.IsMaximal)
    (h𝔭0 : 𝔭 ≠ ⊥) (σ : L →ₐ[K] AlgebraicClosure L)
    {𝔍 : Ideal ↥(integralClosure (𝓞 K) (AlgebraicClosure L))}
    (h𝔍 : 𝔍.IsPrime)
    (h𝔍o : 𝔍.comap (algebraMap (𝓞 K)
      ↥(integralClosure (𝓞 K) (AlgebraicClosure L))) = 𝔭) :
    BSD_T1_inducedPrime σ 𝔍 ∈ BSD_T1_primesAbove 𝔭 :=
  (BSD_T1_mem_primesAbove h𝔭 h𝔭0).mpr
    ⟨BSD_T1_inducedPrime_isPrime σ h𝔍, BSD_T1_inducedPrime_ne_bot σ h𝔭0 h𝔍o,
      BSD_T1_inducedPrime_comap σ h𝔍o⟩

/-! ### §4. The grouping: fibres and the sum partition -/

/-- **T1 §4 — the fibre of the grouping over `𝔓`:** the
embeddings whose induced prime is `𝔓`. -/
noncomputable def BSD_T1_fiber (𝔭 : Ideal (𝓞 K))
    (𝔍 : Ideal ↥(integralClosure (𝓞 K) (AlgebraicClosure L))) (𝔓 : Ideal (𝓞 L)) :
    Finset (L →ₐ[K] AlgebraicClosure L) :=
  Finset.univ.filter (fun σ => BSD_T1_inducedPrime σ 𝔍 = 𝔓)

/-- **T1 §4 — membership in a fibre.** -/
theorem BSD_T1_mem_fiber {𝔭 : Ideal (𝓞 K)}
    {𝔍 : Ideal ↥(integralClosure (𝓞 K) (AlgebraicClosure L))} {𝔓 : Ideal (𝓞 L)}
    {σ : L →ₐ[K] AlgebraicClosure L} :
    σ ∈ BSD_T1_fiber 𝔭 𝔍 𝔓 ↔ BSD_T1_inducedPrime σ 𝔍 = 𝔓 := by
  rw [BSD_T1_fiber, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ σ, h⟩⟩

/-- **T1 §4 — the grouping partition of a sum.** Any sum over
all embeddings `L →ₐ[K] Ω` splits as the sum over the primes
above `𝔭` of the sums over the fibres — the form in which T2
groups `trace_eq_sum_embeddings`. -/
theorem BSD_T1_sum_fiberwise {M : Type*} [AddCommMonoid M] {𝔭 : Ideal (𝓞 K)}
    (h𝔭 : 𝔭.IsMaximal) (h𝔭0 : 𝔭 ≠ ⊥)
    (𝔍 : Ideal ↥(integralClosure (𝓞 K) (AlgebraicClosure L))) (h𝔍 : 𝔍.IsPrime)
    (h𝔍o : 𝔍.comap (algebraMap (𝓞 K)
      ↥(integralClosure (𝓞 K) (AlgebraicClosure L))) = 𝔭)
    (F : (L →ₐ[K] AlgebraicClosure L) → M) :
    ∑ σ, F σ = ∑ 𝔓 ∈ BSD_T1_primesAbove 𝔭, ∑ σ ∈ BSD_T1_fiber 𝔭 𝔍 𝔓, F σ :=
  (Finset.sum_fiberwise_of_maps_to
    (fun σ _ => BSD_T1_inducedPrime_mem h𝔭 h𝔭0 σ h𝔍 h𝔍o) F).symm

end Towers.BSD
