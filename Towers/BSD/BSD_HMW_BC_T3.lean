/-
Copyright (c) 2026 David Fox / Entangled Technologies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

**BSD hMW programme, (b) theory build, brick T3 — the
localised different.**

Route 1 of the Hermite (a)–(d) programme (David's ruling
2026-12-11 18:20 PST), theory build fired 2026-12-12 10:19
PST. B2 and B3 both stopped (records banked): B3's
completed-extension route is absent at this pin and is NOT
substituted here. What this brick builds instead is the
bridge from the global different to B1's prime-local identity
that does exist at the pin: the different ideal, extended
along the localisation map at a prime `𝔓` of `𝓞 L`, is
exactly the power of the extended prime `𝔓` given by the
different's factorisation exponent at `𝔓`. The localised
different in this file is the EXTENDED ideal
`(differentIdeal (𝓞 K) (𝓞 L)).map (algebraMap (𝓞 L)
(Localization.AtPrime 𝔓))` — no localised-differentIdeal
construction is introduced, and no completion machinery
appears anywhere in the file.

§1 is the factorisation product identity the pin does not
carry ready-made: for a nonzero ideal `I` of `𝓞 L`,
`(factorization I).prod (fun 𝔓 n => 𝔓 ^ n) = I`, assembled
from the multiset form of `factorization` and
`UniqueFactorizationMonoid.prod_normalizedFactors`. §2–§3
are the working lemmas: extension of ideals commutes with
finite products, and the extension of a prime `𝔔 ≠ 𝔓` at
`𝔓` is the top ideal (a member of `𝔔` outside `𝔓` becomes a
unit at `𝔓`). §4 is the headline identity; §5 is the
B4-consumable corollary reading the different's exponent at
`𝔓` off the localised different: the exponent is zero iff
the localised different is the whole local ring.

Statements follow B1's package conventions: the extension
data is `(c, hc, hspan)` as in A3/B1 (the package is consumed
only through B1 §0.3, the different's nonvanishing), and
factorisation is the root-level `UniqueFactorizationMonoid`
factorisation of the ideal monoid, with `DecidableEq` on
ideals taken from the classical instance (`open scoped
Classical`, the T1/T2 convention in this theory build).

What T3 is not: it does not prove B1's prime-local identity
(that stands only when T1–T4 all stand and B4 + B5 assemble,
on David's later fires); it does not build B3's
completed-extension algebra (a separate programme if ever
built, not smuggled in); it does not re-scope H3's
consumption form (Route 3 held). No `axiom`, no `opaque`, no
`sorry`, no `native_decide` in this file.

PORT NOTE (Route 1 S3, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim.
Repairs: (1) `Basis` -> `Module.Basis` in the two `(c : Basis
κ K L)` binder types (Basis moved into the Module namespace at
this pin); (2) `UniqueFactorizationMonoid.normalizedFactors_prod`
-> `UniqueFactorizationMonoid.prod_normalizedFactors`; (3) the
`Finset.induction` insert case at this pin binds the element and
the finset before the non-membership proof — the case pattern is
extended to `insert _ _ ha ih`; (4) `Finsupp.not_mem_support_iff`
-> `Finsupp.notMem_support_iff`; (5) `pow_succ` at this pin gives
the `X ^ m * X` form, so `Ideal.mul_le_left` is replaced by
`Ideal.mul_le_right` with `I`/`J` explicit (the pin's
`IsTwoSided` instance arguments do not synthesise from the
un-unified goal); (6) `LocalRing.maximalIdeal.isMaximal` ->
`(inferInstance : (IsLocalRing.maximalIdeal _).IsMaximal)` (the
local-ring namespace is `IsLocalRing` at this pin and maximality
of the maximal ideal is an instance). Original header above
carried verbatim.
-/

import Mathlib
import Towers.BSD.BSD_HMW_BC_B1

open scoped NumberField Classical

namespace Towers.BSD

variable {K L : Type*} [Field K] [Field L] [NumberField K]
  [NumberField L] [Algebra K L] [IsScalarTower ℚ K L]
  [FiniteDimensional K L] {κ : Type*} [Fintype κ]

attribute [local instance] BSD_A2_isScalarTower_ringOfIntegers
attribute [local instance] BSD_A2_noZeroSMulDivisors_ringOfIntegers
attribute [local instance] BSD_A2_isIntegralClosure_ringOfIntegers

/-- **T3 §1 — the factorisation product identity.** For a
nonzero ideal `I` of `𝓞 L`, the product of its prime powers,
taken with the factorisation exponents, is `I` itself. The
pin carries `factorization` as a `Finsupp` but not this
identity; the proof unfolds it to the multiset of normalised
factors (`Multiset.prod_multiset_map_count`), then closes by
`UniqueFactorizationMonoid.prod_normalizedFactors` and
divisibility in both directions (`Ideal.dvd_iff_le`). -/
theorem BSD_T3_factorization_prod (I : Ideal (𝓞 L)) (hI : I ≠ ⊥) :
    (factorization I).prod (fun 𝔓 n => 𝔓 ^ n) = I := by
  have hI0 : I ≠ 0 := by
    simpa only [Ideal.zero_eq_bot] using hI
  have h1 : (factorization I).prod (fun 𝔓 n => 𝔓 ^ n)
      = (UniqueFactorizationMonoid.normalizedFactors I).prod := by
    show ∏ 𝔓 ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset,
          𝔓 ^ (UniqueFactorizationMonoid.normalizedFactors I).count 𝔓
        = (UniqueFactorizationMonoid.normalizedFactors I).prod
    have h2 := Finset.prod_multiset_map_count
      (UniqueFactorizationMonoid.normalizedFactors I)
      (fun 𝔓 : Ideal (𝓞 L) => 𝔓)
    rw [Multiset.map_id'] at h2
    exact h2.symm
  rw [h1]
  have hassoc : Associated
      (UniqueFactorizationMonoid.normalizedFactors I).prod I :=
    UniqueFactorizationMonoid.prod_normalizedFactors hI0
  apply le_antisymm
  · exact Ideal.dvd_iff_le.mp hassoc.symm.dvd
  · exact Ideal.dvd_iff_le.mp hassoc.dvd

/-- **T3 §2 — extension of ideals commutes with finite
products.** For any ring hom `f` out of `𝓞 L`, the extension
of a finite product of ideals is the product of the
extensions. (The pin carries `Ideal.map_mul` and
`Ideal.map_pow` but no product form; this is the induction.) -/
theorem BSD_T3_ideal_map_prod {S : Type*} [CommRing S]
    {ι : Type*} (s : Finset ι) (g : ι → Ideal (𝓞 L))
    (f : 𝓞 L →+* S) :
    (∏ i ∈ s, g i).map f = ∏ i ∈ s, (g i).map f := by
  classical
  induction s using Finset.induction with
  | empty =>
      rw [Finset.prod_empty, Finset.prod_empty, Ideal.one_eq_top,
        Ideal.map_top, Ideal.one_eq_top]
  | insert _ _ ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Ideal.map_mul, ih]

/-- **T3 §3 — a different prime extends to the top ideal.**
If `𝔔 ≠ 𝔓` are primes of `𝓞 L` with `𝔔 ≠ ⊥`, some member of
`𝔔` lies outside `𝔓` (else `𝔔 ≤ 𝔓`, forcing equality by
maximality); that member's image at `𝔓` is a unit, so the
extension of `𝔔` at `𝔓` is the whole local ring. -/
theorem BSD_T3_map_eq_top_of_ne {𝔓 𝔔 : Ideal (𝓞 L)}
    (h𝔓 : 𝔓.IsPrime) (h𝔔 : 𝔔.IsPrime) (h𝔔0 : 𝔔 ≠ ⊥)
    (hne : 𝔔 ≠ 𝔓) :
    𝔔.map (algebraMap (𝓞 L) (Localization.AtPrime 𝔓)) = ⊤ := by
  have hmax : 𝔔.IsMaximal := h𝔔.isMaximal h𝔔0
  have hnotle : ¬ 𝔔 ≤ 𝔓 := fun hle =>
    hne (hmax.eq_of_le h𝔓.ne_top hle)
  obtain ⟨x, hx𝔔, hx𝔓⟩ : ∃ x ∈ 𝔔, x ∉ 𝔓 := by
    by_contra hcon
    push_neg at hcon
    exact hnotle hcon
  have hunit : IsUnit
      (algebraMap (𝓞 L) (Localization.AtPrime 𝔓) x) :=
    IsLocalization.map_units (Localization.AtPrime 𝔓)
      (⟨x, hx𝔓⟩ : 𝔓.primeCompl)
  rw [Ideal.eq_top_iff_one _]
  obtain ⟨y, hy⟩ := hunit.exists_right_inv
  rw [← hy]
  exact (𝔔.map (algebraMap (𝓞 L)
    (Localization.AtPrime 𝔓))).mul_mem_right y
    (Ideal.mem_map_of_mem _ hx𝔔)

/-- **T3 §4 — the localised different (headline).** The
extension of the different ideal at a prime `𝔓 ≠ ⊥` of
`𝓞 L` is the `factorization`-exponent power of the extended
prime: every other prime factor of the different extends to
the top ideal (§3) and drops out of the product (§1 split by
`Finset.prod_eq_single`). -/
theorem BSD_T3_map_differentIdeal (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K))
    {𝔓 : Ideal (𝓞 L)} (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥) :
    (differentIdeal (𝓞 K) (𝓞 L)).map
        (algebraMap (𝓞 L) (Localization.AtPrime 𝔓))
      = (𝔓.map (algebraMap (𝓞 L) (Localization.AtPrime 𝔓)))
          ^ (factorization (differentIdeal (𝓞 K) (𝓞 L)) 𝔓) := by
  classical
  have hD0 : differentIdeal (𝓞 K) (𝓞 L) ≠ ⊥ :=
    BSD_B1_differentIdeal_ne_bot c hc hspan
  have key : (differentIdeal (𝓞 K) (𝓞 L)).map
        (algebraMap (𝓞 L) (Localization.AtPrime 𝔓))
      = (factorization (differentIdeal (𝓞 K) (𝓞 L))).prod
          (fun 𝔔 n => (𝔔.map
            (algebraMap (𝓞 L) (Localization.AtPrime 𝔓))) ^ n) := by
    conv_lhs => rw [← BSD_T3_factorization_prod
      (differentIdeal (𝓞 K) (𝓞 L)) hD0]
    show (∏ 𝔔 ∈ (factorization (differentIdeal (𝓞 K) (𝓞 L))).support,
          (𝔔 ^ (factorization (differentIdeal (𝓞 K) (𝓞 L)) 𝔔))).map
          (algebraMap (𝓞 L) (Localization.AtPrime 𝔓))
        = ∏ 𝔔 ∈ (factorization (differentIdeal (𝓞 K) (𝓞 L))).support,
          (𝔔.map (algebraMap (𝓞 L) (Localization.AtPrime 𝔓)))
            ^ (factorization (differentIdeal (𝓞 K) (𝓞 L)) 𝔔)
    rw [BSD_T3_ideal_map_prod]
    exact Finset.prod_congr rfl
      (fun 𝔔 _ => by rw [Ideal.map_pow])
  rw [key]
  show ∏ 𝔔 ∈ (factorization (differentIdeal (𝓞 K) (𝓞 L))).support,
        (𝔔.map (algebraMap (𝓞 L) (Localization.AtPrime 𝔓)))
          ^ (factorization (differentIdeal (𝓞 K) (𝓞 L)) 𝔔)
      = (𝔓.map (algebraMap (𝓞 L) (Localization.AtPrime 𝔓)))
          ^ (factorization (differentIdeal (𝓞 K) (𝓞 L)) 𝔓)
  refine Finset.prod_eq_single 𝔓 ?_ ?_
  · intro 𝔔 h𝔔supp h𝔔ne
    have hmem : 𝔔 ∈ UniqueFactorizationMonoid.normalizedFactors
        (differentIdeal (𝓞 K) (𝓞 L)) := by
      have hpos : 0 < factorization
          (differentIdeal (𝓞 K) (𝓞 L)) 𝔔 := by
        rw [Finsupp.mem_support_iff] at h𝔔supp
        exact Nat.pos_of_ne_zero h𝔔supp
      rw [factorization_eq_count] at hpos
      exact Multiset.count_pos.mp hpos
    have hirr : Irreducible 𝔔 :=
      UniqueFactorizationMonoid.irreducible_of_normalized_factor
        𝔔 hmem
    have hprime : Prime 𝔔 :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
    have h𝔔prime : 𝔔.IsPrime := Ideal.isPrime_of_prime hprime
    have h𝔔0 : 𝔔 ≠ ⊥ := by
      have h0 : 𝔔 ≠ 0 := hprime.ne_zero
      rwa [Ideal.zero_eq_bot] at h0
    rw [BSD_T3_map_eq_top_of_ne h𝔓 h𝔔prime h𝔔0 h𝔔ne,
      ← Ideal.one_eq_top, one_pow]
  · intro h𝔓supp
    rw [Finsupp.notMem_support_iff.mp h𝔓supp, pow_zero]

/-- **T3 §5 — the different's exponent at `𝔓`, read through
the localised different (B4's consumable form).** The
factorisation exponent of the different at `𝔓` is zero iff
the localised different is the whole local ring: forward by
§4 with `pow_zero`; reverse because a positive power of the
extended prime equal to `⊤` forces the extended prime itself
to be `⊤`, contradicting
`Localization.AtPrime.map_eq_maximalIdeal`. -/
theorem BSD_T3_factorization_differentIdeal_eq_zero_iff
    (c : Module.Basis κ K L) (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K))
    {𝔓 : Ideal (𝓞 L)} (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥) :
    factorization (differentIdeal (𝓞 K) (𝓞 L)) 𝔓 = 0 ↔
      (differentIdeal (𝓞 K) (𝓞 L)).map
          (algebraMap (𝓞 L) (Localization.AtPrime 𝔓)) = ⊤ := by
  classical
  haveI := h𝔓
  rw [BSD_T3_map_differentIdeal c hc hspan h𝔓 h𝔓0]
  constructor
  · intro h
    rw [h, pow_zero]
    exact Ideal.one_eq_top
  · intro h
    by_contra hn
    have hn1 : 1 ≤ factorization (differentIdeal (𝓞 K) (𝓞 L)) 𝔓 :=
      Nat.pos_of_ne_zero hn
    have hle : (𝔓.map (algebraMap (𝓞 L)
          (Localization.AtPrime 𝔓)))
          ^ (factorization (differentIdeal (𝓞 K) (𝓞 L)) 𝔓)
        ≤ 𝔓.map (algebraMap (𝓞 L) (Localization.AtPrime 𝔓)) := by
      obtain ⟨m, hm⟩ : ∃ m, factorization
          (differentIdeal (𝓞 K) (𝓞 L)) 𝔓 = m + 1 :=
        ⟨_, (Nat.sub_add_cancel hn1).symm⟩
      rw [hm, pow_succ]
      exact Ideal.mul_le_right (I := (𝔓.map (algebraMap (𝓞 L) (Localization.AtPrime 𝔓))) ^ m) (J := 𝔓.map (algebraMap (𝓞 L) (Localization.AtPrime 𝔓)))
    have htop : 𝔓.map (algebraMap (𝓞 L)
        (Localization.AtPrime 𝔓)) = ⊤ :=
      le_antisymm le_top (h ▸ hle)
    rw [Localization.AtPrime.map_eq_maximalIdeal] at htop
    exact Ideal.IsMaximal.ne_top
      (inferInstance : (IsLocalRing.maximalIdeal _).IsMaximal) htop

end Towers.BSD
