/-
Copyright (c) 2026 David Fox / Entangled Technologies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

**BSD hMW programme, (b) local-norm programme, brick L2 — the
absNorm / relNorm comparison (reordered first brick).**

David's ruling 2026-12-12 12:38 PST: the local-norm programme
reorders — L2 leads, L1 assembles from its gated draft after.
L1 stopped at its seam (record
`localnorm/l1/STOPPED-L1-RECORD-2026-12-12.md`): its
valuation-of-a-norm heart factors through the comparison

  `Nat.card (A ⧸ Ideal.relNorm A J) = Nat.card (B ⧸ J)`,

equivalently `Ideal.absNorm (Ideal.relNorm R I) =
Ideal.absNorm I`, and that comparison exists in NO form at
pin v4.12.0 (`relNorm` occurs nowhere in Mathlib outside
`RingTheory/Ideal/Norm.lean`; zero `absNorm/cardQuot ↔
relNorm/spanNorm` lemmas). This brick builds the comparison
as theory in its own right. It does not reach into L1's
valuation assembly, and it does not borrow L3's A3-basis
algebra package.

Proof shape (§0–§3). §0 is the factorisation formula for
`absNorm` over a general Dedekind domain (the pin carries
`cardQuot_mul_of_coprime` and `cardQuot_pow_of_prime` but
not the assembled product formula). §1 is the divisibility:
`absNorm (relNorm I) ∣ (Algebra.norm ℤ x).natAbs` for every
`x ∈ I`, from `Ideal.norm_mem_relNorm`, the pin's
`absNorm_span_singleton` in both rings, and norm
transitivity in the tower `ℚ ⊆ K ⊆ L`. §2 is the gcd step:
if `d ∣ (norm ℤ x).natAbs` for every `x ∈ I` then
`d ∣ absNorm I` — proved prime-by-prime in `ℕ`, choosing
`x ∈ I` whose principal ideal has the same factorisation
exponents as `I` at the finitely many primes of `T =
supp(I) ∪ supp(ℓS)` (the approximation lemma §2a, built by
CRT/Bezout over prime powers), and reading the `ℓ`-adic
valuation of both sides off §0. §3 assembles: for `0 ≠ x ∈ I`
write `span{x} = I * J`; the principal case
(`relNorm_singleton` + `absNorm_span_singleton` + norm
transitivity) gives `absNorm (relNorm I) * absNorm (relNorm
J) = absNorm I * absNorm J`, and §1+§2 give
`absNorm (relNorm I) ∣ absNorm I` and
`absNorm (relNorm J) ∣ absNorm J`; positive integers with
equal products and componentwise divisibility are equal.

The headline statements are `BSD_L2_absNorm_relNorm` and
its cardinal form `BSD_L2_card_relNorm`. B1's prime-local
identity is NOT claimed here: it stands only when the prime
case, T4, B4 and B5 all stand, on David's fires. Route 3
(re-scoping H3) remains held. No `axiom`, no `opaque`, no
`sorry`, no `native_decide` in this file.
PORT NOTE (Route 1 S4, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim.
Repairs: (1) `UniqueFactorizationMonoid.normalizedFactors_prod` ->
`UniqueFactorizationMonoid.prod_normalizedFactors`; (2)
`Finset.induction_on`'s named motive argument is `motive`, not
`p`, at this pin (two call sites); (3) the `IsLocalization'`
structure fields are unprimed at this pin: `map_units'` ->
`map_units`, `surj'` -> `surj`; (4) `Ideal.absNorm_apply` now
carries an `[Infinite S]` hypothesis — supplied in
`BSD_L2_absNorm_factorization` by `Module.Free.infinite ℤ S`
from the file's own `[Module.Free ℤ S]`/`[Nontrivial S]`
package; (5) in `BSD_L2_norm_natAbs`, `Algebra.coe_norm_int`
is the RingOfIntegers form at this pin, so the h3/h4/h5 chain
is replaced by the two `coe_norm_int` rewrites, a defeq `show`
restating the cast goal in `algebraMap` form, and the original
`← h2` / `Algebra.norm_norm` finish; (6)
`Ideal.relNorm_singleton` is stated with `Algebra.intNorm` at
this pin — `Algebra.intNorm_eq_norm` is inserted in
`BSD_L2_absNorm_relNorm_span` before `BSD_L2_norm_natAbs`;
(7) `Multiset.count_eq_zero_of_not_mem` ->
`Multiset.count_eq_zero_of_notMem`; (8)
`Finsupp.finset_sum_apply` -> `Finset.sum_apply'`; (9)
`FiniteDimensional.finrank` -> `Module.finrank`,
`FiniteDimensional.finrank_eq_card_basis` ->
`Module.finrank_eq_card_basis`, `FiniteDimensional.finrank_pos`
-> `Module.finrank_pos`; (10)
`Nat.factorization_prod_pow_eq_self` ->
`Nat.prod_factorization_pow_eq_self` and
`Nat.factorization_eq_zero_of_non_prime` ->
`Nat.factorization_eq_zero_of_not_prime`. Original header
above carried verbatim.
-/

import Mathlib
import Towers.BSD.BSD_HMW_BC_T3

open scoped NumberField Classical

namespace Towers.BSD

/-- **L2 §0a — the factorisation product identity over a
general Dedekind domain** (T3 §1's proof with the base ring
generic; the pin carries `factorization` as a `Finsupp` but
not this identity). -/
theorem BSD_L2_factorization_prod {S : Type*} [CommRing S]
    [IsDedekindDomain S] (J : Ideal S) (hJ : J ≠ ⊥) :
    (factorization J).prod (fun 𝔮 n => 𝔮 ^ n) = J := by
  have hJ0 : J ≠ 0 := by
    simpa only [Ideal.zero_eq_bot] using hJ
  have h1 : (factorization J).prod (fun 𝔮 n => 𝔮 ^ n)
      = (UniqueFactorizationMonoid.normalizedFactors J).prod := by
    show ∏ 𝔓 ∈ (UniqueFactorizationMonoid.normalizedFactors J).toFinset,
          𝔓 ^ (UniqueFactorizationMonoid.normalizedFactors J).count 𝔓
        = (UniqueFactorizationMonoid.normalizedFactors J).prod
    have h2 := Finset.prod_multiset_map_count
      (UniqueFactorizationMonoid.normalizedFactors J)
      (fun 𝔓 : Ideal S => 𝔓)
    rw [Multiset.map_id'] at h2
    exact h2.symm
  rw [h1]
  have hassoc : Associated
      (UniqueFactorizationMonoid.normalizedFactors J).prod J :=
    UniqueFactorizationMonoid.prod_normalizedFactors hJ0
  apply le_antisymm
  · exact Ideal.dvd_iff_le.mp hassoc.symm.dvd
  · exact Ideal.dvd_iff_le.mp hassoc.dvd

/-- **L2 §0b — a prime ideal containing a product of two
ideals contains one of them** (the ideal-level prime
property, from the element-level definition). -/
theorem BSD_L2_isPrime_le_of_mul_le {S : Type*} [CommRing S]
    {I J 𝔪 : Ideal S} (h𝔪 : 𝔪.IsPrime) (h : I * J ≤ 𝔪) :
    I ≤ 𝔪 ∨ J ≤ 𝔪 := by
  by_cases hI : I ≤ 𝔪
  · exact Or.inl hI
  · refine Or.inr (fun y hy => ?_)
    obtain ⟨x, hx, hx𝔪⟩ : ∃ x ∈ I, x ∉ 𝔪 := by
      by_contra hc
      push_neg at hc
      exact hI (fun z hz => hc z hz)
    have hxy : x * y ∈ 𝔪 := h (Ideal.mul_mem_mul hx hy)
    exact (h𝔪.mem_or_mem hxy).resolve_left hx𝔪

/-- **L2 §0c — a prime ideal containing a finite product of
ideals contains one of the factors.** -/
theorem BSD_L2_isPrime_le_of_prod_le {S : Type*} [CommRing S]
    {ι : Type*} (s : Finset ι) (g : ι → Ideal S)
    {𝔪 : Ideal S} (h𝔪 : 𝔪.IsPrime)
    (h : ∏ i ∈ s, g i ≤ 𝔪) : ∃ i ∈ s, g i ≤ 𝔪 := by
  classical
  refine Finset.induction_on s
    (motive := fun s => (∏ i ∈ s, g i) ≤ 𝔪 → ∃ i ∈ s, g i ≤ 𝔪) ?_ ?_ h
  · intro h
    rw [Finset.prod_empty, Ideal.one_eq_top] at h
    exact (h𝔪.ne_top (eq_top_iff.mpr h)).elim
  · intro a s ha ih h
    rw [Finset.prod_insert ha] at h
    rcases BSD_L2_isPrime_le_of_mul_le h𝔪 h with hcase | hcase
    · exact ⟨a, Finset.mem_insert_self a _, hcase⟩
    · obtain ⟨i, hi, hle⟩ := ih hcase
      exact ⟨i, Finset.mem_insert_of_mem hi, hle⟩

/-- **L2 §0d — `cardQuot` of a finite product of prime
powers of distinct primes.** -/
theorem BSD_L2_cardQuot_prod {S : Type*} [CommRing S]
    [Nontrivial S] [IsDedekindDomain S] [Module.Free ℤ S]
    (s : Finset (Ideal S)) (f : Ideal S → ℕ)
    (hf : ∀ 𝔮 ∈ s, 𝔮.IsPrime ∧ 𝔮 ≠ ⊥ ∧ 0 < f 𝔮) :
    Submodule.cardQuot (∏ 𝔮 ∈ s, 𝔮 ^ (f 𝔮))
      = ∏ 𝔮 ∈ s, (Submodule.cardQuot 𝔮) ^ (f 𝔮) := by
  classical
  refine Finset.induction_on s
    (motive := fun s => (∀ 𝔮 ∈ s, 𝔮.IsPrime ∧ 𝔮 ≠ ⊥ ∧ 0 < f 𝔮) →
      Submodule.cardQuot (∏ 𝔮 ∈ s, 𝔮 ^ (f 𝔮))
        = ∏ 𝔮 ∈ s, (Submodule.cardQuot 𝔮) ^ (f 𝔮)) ?_ ?_ hf
  · intro _
    simp
  · intro a s ha ih hf
    have hf' : ∀ 𝔮 ∈ s, 𝔮.IsPrime ∧ 𝔮 ≠ ⊥ ∧ 0 < f 𝔮 :=
      fun 𝔮 h𝔮 => hf 𝔮 (Finset.mem_insert_of_mem h𝔮)
    have hfa := hf a (Finset.mem_insert_self a s)
    haveI : a.IsPrime := hfa.1
    have hcop : IsCoprime (a ^ (f a)) (∏ 𝔮 ∈ s, 𝔮 ^ (f 𝔮)) := by
      rw [Ideal.isCoprime_iff_sup_eq]
      by_contra hne
      obtain ⟨𝔪, h𝔪max, hle⟩ := Ideal.exists_le_maximal _ hne
      have h𝔪prime : 𝔪.IsPrime := h𝔪max.isPrime
      have h1 : a ^ (f a) ≤ 𝔪 := le_trans le_sup_left hle
      have h2 : ∏ 𝔮 ∈ s, 𝔮 ^ (f 𝔮) ≤ 𝔪 := le_trans le_sup_right hle
      have h𝔪0 : 𝔪 ≠ ⊥ := by
        intro hbot
        obtain ⟨x, hxa, hxbot⟩ := SetLike.exists_of_lt
          (lt_of_le_of_ne bot_le hfa.2.1.symm : (⊥ : Ideal S) < a)
        have hx0 : x ≠ 0 := by simpa using hxbot
        have hmem : x ^ (f a) ∈ a ^ (f a) := Ideal.pow_mem_pow hxa _
        rw [hbot] at h1
        have hxp : x ^ (f a) = 0 := Ideal.mem_bot.mp (h1 hmem)
        exact hx0 ((pow_eq_zero_iff
          (Nat.pos_iff_ne_zero.mp hfa.2.2)).mp hxp)
      have h𝔪Prime : Prime 𝔪 := Ideal.prime_of_isPrime h𝔪0 h𝔪prime
      have hdvd : 𝔪 ∣ a := h𝔪Prime.dvd_of_dvd_pow
        (Ideal.dvd_iff_le.mpr h1)
      have haeq : a = 𝔪 :=
        hfa.1.isMaximal hfa.2.1 |>.eq_of_le h𝔪max.ne_top
          (Ideal.dvd_iff_le.mp hdvd)
      obtain ⟨𝔮, h𝔮s, h𝔮le⟩ :=
        BSD_L2_isPrime_le_of_prod_le s (fun 𝔮 => 𝔮 ^ (f 𝔮)) h𝔪prime h2
      have h𝔮f := hf 𝔮 (Finset.mem_insert_of_mem h𝔮s)
      have hdvd𝔮 : 𝔪 ∣ 𝔮 := h𝔪Prime.dvd_of_dvd_pow
        (Ideal.dvd_iff_le.mpr h𝔮le)
      have h𝔮eq : 𝔮 = 𝔪 :=
        h𝔮f.1.isMaximal h𝔮f.2.1 |>.eq_of_le h𝔪max.ne_top
          (Ideal.dvd_iff_le.mp hdvd𝔮)
      have hmems : a ∈ s := by
        rw [haeq, ← h𝔮eq]
        exact h𝔮s
      exact ha hmems
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      cardQuot_mul_of_coprime hcop,
      cardQuot_pow_of_prime hfa.2.1, ih hf']

/-- **L2 §0e — the factorisation formula for `absNorm`.**
For a nonzero ideal `J` of a Dedekind domain free over `ℤ`,
`absNorm J` is the product over the factorisation support
of the prime norms raised to the factorisation exponents.
Assembled from §0a and §0d; the pin carries the coprime and
prime-power multiplicativity of `cardQuot` but not this
formula. -/
theorem BSD_L2_absNorm_factorization {S : Type*} [CommRing S]
    [Nontrivial S] [IsDedekindDomain S] [Module.Free ℤ S]
    (J : Ideal S) (hJ : J ≠ ⊥) :
    Ideal.absNorm J
      = ∏ 𝔮 ∈ (factorization J).support,
          (Ideal.absNorm 𝔮) ^ (factorization J 𝔮) := by
  haveI : Infinite S := Module.Free.infinite ℤ S
  have hsupp : ∀ 𝔮 ∈ (factorization J).support,
      𝔮.IsPrime ∧ 𝔮 ≠ ⊥ ∧ 0 < factorization J 𝔮 := by
    intro 𝔮 h𝔮
    have hpos : 0 < factorization J 𝔮 := by
      rw [Finsupp.mem_support_iff] at h𝔮
      exact Nat.pos_of_ne_zero h𝔮
    have hmem : 𝔮 ∈ UniqueFactorizationMonoid.normalizedFactors J := by
      rw [factorization_eq_count] at hpos
      exact Multiset.count_pos.mp hpos
    have hirr : Irreducible 𝔮 :=
      UniqueFactorizationMonoid.irreducible_of_normalized_factor 𝔮 hmem
    have hprime : Prime 𝔮 :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
    refine ⟨Ideal.isPrime_of_prime hprime, ?_, hpos⟩
    have h0 : 𝔮 ≠ 0 := hprime.ne_zero
    rwa [Ideal.zero_eq_bot] at h0
  calc Ideal.absNorm J = Submodule.cardQuot J := Ideal.absNorm_apply J
    _ = Submodule.cardQuot ((factorization J).prod (fun 𝔮 n => 𝔮 ^ n)) := by
        rw [BSD_L2_factorization_prod J hJ]
    _ = ∏ 𝔮 ∈ (factorization J).support,
          (Submodule.cardQuot 𝔮) ^ (factorization J 𝔮) := by
        rw [Finsupp.prod]
        exact BSD_L2_cardQuot_prod (factorization J).support
          (fun 𝔮 => factorization J 𝔮) hsupp
    _ = ∏ 𝔮 ∈ (factorization J).support,
          (Ideal.absNorm 𝔮) ^ (factorization J 𝔮) :=
        Finset.prod_congr rfl (fun 𝔮 _ => by rw [Ideal.absNorm_apply])


section Comparison

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L]

attribute [local instance] BSD_A2_isScalarTower_ringOfIntegers
attribute [local instance] BSD_A2_noZeroSMulDivisors_ringOfIntegers
attribute [local instance] BSD_A2_isIntegralClosure_ringOfIntegers

/-- **L2 §1a — the denominator trick.** A nonzero element of
`𝓞 L` divides, inside `𝓞 L`, a nonzero element of the base
ring `𝓞 K`: expanding `aeval b (minpoly (𝓞 K) b) = 0`, the
constant coefficient of the minpoly is (up to sign) such an
element, and it is nonzero because the constant coefficient
of the field minpoly of a nonzero element is nonzero
(`minpoly.coeff_zero_ne_zero`), the two minpolys being
identified by `minpoly.isIntegrallyClosed_eq_field_fractions`. -/
theorem BSD_L2_dvd_base (b : 𝓞 L) (hb : b ≠ 0) :
    ∃ (n : 𝓞 K) (m : 𝓞 L), n ≠ 0 ∧ algebraMap (𝓞 K) (𝓞 L) n = b * m := by
  have hbint : IsIntegral (𝓞 K) b := IsIntegralClosure.isIntegral (𝓞 K) L b
  have hbL : (b : L) ≠ 0 := fun h => hb (Subtype.eq h)
  have hc0 : (minpoly (𝓞 K) b).coeff 0 ≠ 0 := by
    have h1 : (minpoly K (b : L)).coeff 0 ≠ 0 :=
      minpoly.coeff_zero_ne_zero (isIntegral_of_noetherian inferInstance _) hbL
    have h2 : minpoly K (b : L)
        = (minpoly (𝓞 K) b).map (algebraMap (𝓞 K) K) :=
      minpoly.isIntegrallyClosed_eq_field_fractions K L hbint
    rw [h2, Polynomial.coeff_map] at h1
    exact fun h => h1 (by rw [h, map_zero])
  have haeval : Polynomial.aeval b (minpoly (𝓞 K) b) = 0 :=
    minpoly.aeval (𝓞 K) b
  rw [Polynomial.aeval_eq_sum_range (p := minpoly (𝓞 K) b)] at haeval
  have hsplit : (∑ i ∈ Finset.range ((minpoly (𝓞 K) b).natDegree + 1),
        (minpoly (𝓞 K) b).coeff i • b ^ i)
      = algebraMap (𝓞 K) (𝓞 L) ((minpoly (𝓞 K) b).coeff 0)
        + b * ∑ i ∈ Finset.range (minpoly (𝓞 K) b).natDegree,
            (minpoly (𝓞 K) b).coeff (i + 1) • b ^ i := by
    rw [Finset.sum_range_succ', add_comm]
    congr 1
    · simp [Algebra.smul_def]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ', Algebra.smul_def, Algebra.smul_def]
      ring
  rw [hsplit] at haeval
  refine ⟨-(minpoly (𝓞 K) b).coeff 0,
    ∑ i ∈ Finset.range (minpoly (𝓞 K) b).natDegree,
      (minpoly (𝓞 K) b).coeff (i + 1) • b ^ i,
    fun h => hc0 (neg_eq_zero.1 h), ?_⟩
  rw [map_neg]
  linear_combination -haeval

/-- **L2 §1b — `L` is the localisation of `𝓞 L` at the base
denominators.** The submonoid is the image of the nonzero
elements of `𝓞 K`; units and the kernel condition are
immediate (fraction fields), and surjectivity is the
denominator trick §1a applied to a denominator in `𝓞 L`
taken from the fraction-field presentation of an arbitrary
element of `L`. This is a plain theorem, consumed through
`haveI` at the points of use; it is not registered as a
global instance. -/
theorem BSD_L2_isLocalization :
    IsLocalization (Algebra.algebraMapSubmonoid (𝓞 L)
      (nonZeroDivisors (𝓞 K))) L where
  map_units := by
    rintro ⟨y, hy⟩
    obtain ⟨n, hn, hny⟩ := Submonoid.mem_map.1 hy
    show IsUnit (algebraMap (𝓞 L) L y)
    rw [← hny, ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L]
    refine isUnit_iff_ne_zero.2 fun h => ?_
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K L] at h
    have h0 : algebraMap (𝓞 K) K n = 0 :=
      (algebraMap K L).injective (by rw [h, map_zero])
    exact (nonZeroDivisors.ne_zero hn)
      ((IsFractionRing.injective (𝓞 K) K) (by rw [h0, map_zero]))
  surj := by
    intro z
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 L)) z
    obtain ⟨n, m, hn, hnm⟩ := BSD_L2_dvd_base (K := K) (b : 𝓞 L)
      (nonZeroDivisors.ne_zero b.2)
    refine ⟨⟨a * m, ⟨algebraMap (𝓞 K) (𝓞 L) n,
      Algebra.mem_algebraMapSubmonoid_of_mem ⟨n,
        mem_nonZeroDivisors_iff_ne_zero.2 hn⟩⟩⟩, ?_⟩
    show z * algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) n)
        = algebraMap (𝓞 L) L (a * m)
    rw [hnm]
    simp only [map_mul]
    rw [← mul_assoc, hab]
  exists_of_eq := by
    intro x y h
    have hxy : x = y := (IsFractionRing.injective (𝓞 L) L) h
    exact ⟨1, by simp [hxy]⟩

/-- **L2 §1c — norm transitivity at the level of `ℤ`.** For
`x : 𝓞 L`, the `ℤ`-norm of the relative norm equals the
`ℤ`-norm: cast to `ℚ`, use `Algebra.coe_norm_int` at both
levels, the localisation identity of §1b
(`Algebra.norm_localization`) to identify
`(norm (𝓞 K) x : K)` with the field norm of `(x : L)`, and
field norm transitivity in the tower `ℚ ⊆ K ⊆ L`
(`Algebra.norm_norm`). -/
theorem BSD_L2_norm_natAbs [Module.Free (𝓞 K) (𝓞 L)]
    [Module.Finite (𝓞 K) (𝓞 L)] (x : 𝓞 L) :
    (Algebra.norm ℤ (Algebra.norm (𝓞 K) x)).natAbs
      = (Algebra.norm ℤ x).natAbs := by
  haveI := BSD_L2_isLocalization (K := K) (L := L)
  have h2 : Algebra.norm K (algebraMap (𝓞 L) L x)
      = algebraMap (𝓞 K) K (Algebra.norm (𝓞 K) x) :=
    Algebra.norm_localization (𝓞 K) (nonZeroDivisors (𝓞 K)) x
  have h5 : (Algebra.norm ℤ (Algebra.norm (𝓞 K) x) : ℚ)
      = (Algebra.norm ℤ x : ℚ) := by
    rw [Algebra.coe_norm_int, Algebra.coe_norm_int]
    show Algebra.norm ℚ (algebraMap (𝓞 K) K (Algebra.norm (𝓞 K) x))
        = Algebra.norm ℚ (algebraMap (𝓞 L) L x)
    rw [← h2, Algebra.norm_norm]
  rw [Int.cast_injective h5]

/-- **L2 §1 — the divisibility.** For every `x ∈ I`, the
absolute norm of the relative norm divides the `ℤ`-norm of
`x`: the principal ideal generated by the relative norm of
`x` sits inside the relative norm of `I`
(`Ideal.norm_mem_relNorm`), `Ideal.absNorm` is
antitone-divisibility-compatible, the pin's
`Ideal.absNorm_span_singleton` evaluates both principal
absolute norms, and §1c identifies them. -/
theorem BSD_L2_dvd [Module.Free (𝓞 K) (𝓞 L)]
    [Module.Finite (𝓞 K) (𝓞 L)] (I : Ideal (𝓞 L)) (x : 𝓞 L)
    (hx : x ∈ I) :
    Ideal.absNorm (Ideal.relNorm (𝓞 K) I) ∣ (Algebra.norm ℤ x).natAbs := by
  have hle : Ideal.span {Algebra.norm (𝓞 K) x}
      ≤ Ideal.relNorm (𝓞 K) I :=
    Ideal.span_le.2 (Set.singleton_subset_iff.2
      (Ideal.norm_mem_relNorm (𝓞 K) I hx))
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [Ideal.absNorm_span_singleton] at hdvd
  rwa [BSD_L2_norm_natAbs x] at hdvd

/-- **L2 §1e — the principal case.** The comparison holds
for principal ideals, by `Ideal.relNorm_singleton`,
`Ideal.absNorm_span_singleton` on both sides, and §1c. -/
theorem BSD_L2_absNorm_relNorm_span [Module.Free (𝓞 K) (𝓞 L)]
    [Module.Finite (𝓞 K) (𝓞 L)] (x : 𝓞 L) :
    Ideal.absNorm (Ideal.relNorm (𝓞 K) (Ideal.span {x}))
      = Ideal.absNorm (Ideal.span {x}) := by
  rw [Ideal.relNorm_singleton, Ideal.absNorm_span_singleton,
    Ideal.absNorm_span_singleton, Algebra.intNorm_eq_norm,
    BSD_L2_norm_natAbs x]

end Comparison

section DedekindGeneric

variable {S : Type*} [CommRing S] [IsDedekindDomain S]

/-- **L2 §2a.1 — containment is pointwise factorisation
domination** (the B1 §2 pattern, over a general Dedekind
domain): for nonzero ideals, `I ≤ J` iff every factorisation
exponent of `J` is dominated by that of `I`. -/
theorem BSD_L2_le_iff_factorization_le {I J : Ideal S}
    (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    I ≤ J ↔ ∀ 𝔭, factorization J 𝔭 ≤ factorization I 𝔭 := by
  have hI0 : I ≠ 0 := by simpa only [Ideal.zero_eq_bot] using hI
  have hJ0 : J ≠ 0 := by simpa only [Ideal.zero_eq_bot] using hJ
  rw [← Ideal.dvd_iff_le,
    UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      hJ0 hI0,
    Multiset.le_iff_count]
  refine forall_congr' fun 𝔭 => ?_
  simp only [factorization_eq_count]

/-- **L2 §2a.2 — a nonzero factorisation exponent forces
maximality** (the B1 §1 pattern, over a general Dedekind
domain): an ideal occurring in a normalised factorisation is
irreducible, hence prime, hence maximal. -/
theorem BSD_L2_isMaximal_of_factorization_ne_zero {I 𝔭 : Ideal S}
    (h : factorization I 𝔭 ≠ 0) : 𝔭.IsMaximal := by
  have hmem : 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors I := by
    have hpos : 0 < factorization I 𝔭 := Nat.pos_of_ne_zero h
    rw [factorization_eq_count] at hpos
    exact Multiset.count_pos.mp hpos
  have hirr : Irreducible 𝔭 :=
    UniqueFactorizationMonoid.irreducible_of_normalized_factor 𝔭 hmem
  have hprime : Prime 𝔭 :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  have hne : 𝔭 ≠ ⊥ := by
    have h0 : 𝔭 ≠ 0 := hprime.ne_zero
    rwa [Ideal.zero_eq_bot] at h0
  exact (Ideal.isPrime_of_prime hprime).isMaximal hne

/-- **L2 §2a.3 — the factorisation exponent at the bottom
ideal is zero**: the bottom ideal is not irreducible, so it
occurs in no normalised factorisation. -/
theorem BSD_L2_factorization_apply_bot (J : Ideal S) :
    factorization J ⊥ = 0 := by
  rw [← Ideal.zero_eq_bot, factorization_eq_count]
  refine Multiset.count_eq_zero_of_notMem fun hmem => ?_
  exact (UniqueFactorizationMonoid.irreducible_of_normalized_factor
    _ hmem).ne_zero rfl

/-- **L2 §2a.4 — factorisation of a prime power**: the
exponent of `𝔭 ^ n` is `n` at `𝔭` and `0` elsewhere, by the
count form of factorisation, `normalizedFactors_pow`, and
`normalizedFactors_irreducible` (with `normalize 𝔭 = 𝔭` for
ideals). -/
theorem BSD_L2_factorization_prime_pow {𝔭 : Ideal S} (h𝔭 : 𝔭.IsPrime)
    (h𝔭0 : 𝔭 ≠ ⊥) (n : ℕ) (𝔔 : Ideal S) :
    factorization (𝔭 ^ n) 𝔔 = if 𝔔 = 𝔭 then n else 0 := by
  rw [factorization_eq_count,
    UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_irreducible
      (Ideal.prime_of_isPrime h𝔭0 h𝔭).irreducible]
  have hnorm : normalize 𝔭 = 𝔭 := by simp
  rw [hnorm, Multiset.nsmul_singleton, Multiset.count_replicate]
  by_cases h : 𝔔 = 𝔭
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun hh => h hh.symm)]

end DedekindGeneric

section Valuation

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L]

attribute [local instance] BSD_A2_isScalarTower_ringOfIntegers
attribute [local instance] BSD_A2_noZeroSMulDivisors_ringOfIntegers
attribute [local instance] BSD_A2_isIntegralClosure_ringOfIntegers

/-- **L2 §2a.5 — the `ℓ`-adic valuation of an absolute
norm.** From §0's factorisation formula for `absNorm`,
`Nat.factorization_prod`, and `Nat.factorization_pow`: the
exponent of a rational prime `ℓ` in `absNorm J` is the
sum over the prime factors `𝔓` of `J` of the exponent of
`𝔓` in `J` times the exponent of `ℓ` in `absNorm 𝔓`. -/
theorem BSD_L2_factorization_absNorm (J : Ideal (𝓞 L)) (hJ : J ≠ ⊥)
    (ℓ : ℕ) :
    (Ideal.absNorm J).factorization ℓ
      = ∑ 𝔓 ∈ (factorization J).support,
          (factorization J 𝔓) * (Ideal.absNorm 𝔓).factorization ℓ := by
  have hf : ∀ 𝔓 ∈ (factorization J).support,
      (Ideal.absNorm 𝔓) ^ (factorization J 𝔓) ≠ 0 := by
    intro 𝔓 h𝔓
    have hne : factorization J 𝔓 ≠ 0 := Finsupp.mem_support_iff.1 h𝔓
    have h𝔓0 : 𝔓 ≠ ⊥ := fun hh => hne (hh ▸ BSD_L2_factorization_apply_bot J)
    exact pow_ne_zero _ (fun hh => h𝔓0
      (Ideal.absNorm_eq_zero_iff.1 hh))
  rw [BSD_L2_absNorm_factorization J hJ, Nat.factorization_prod hf,
    Finset.sum_apply']
  refine Finset.sum_congr rfl fun 𝔓 _ => ?_
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]

end Valuation


section Approx

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L]

attribute [local instance] BSD_A2_isScalarTower_ringOfIntegers
attribute [local instance] BSD_A2_noZeroSMulDivisors_ringOfIntegers
attribute [local instance] BSD_A2_isIntegralClosure_ringOfIntegers

/-- **L2 §2a.6 — primes above `ℓ`.** If a maximal ideal
`𝔓` of `𝓞 L` has `ℓ ∣ absNorm 𝔓` for a rational prime
`ℓ`, then `(ℓ : 𝓞 L) ∈ 𝔓`: the residue field
`𝓞 L ⧸ 𝔓` is finite (it is a quotient of
`𝓞 L ⧸ (absNorm 𝔓)`, whose cardinality is the absolute
norm of a principal ideal generated by a nonzero element,
hence nonzero), so `FiniteField.card` writes its
cardinality — which is `absNorm 𝔓` — as a power of its
characteristic; `ℓ` dividing that power forces
`ℓ = ringChar`, and `CharP.cast_eq_zero_iff` concludes. -/
theorem BSD_L2_mem_of_dvd_absNorm {𝔓 : Ideal (𝓞 L)} (h𝔓 : 𝔓.IsMaximal)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (h : ℓ ∣ Ideal.absNorm 𝔓) :
    (ℓ : 𝓞 L) ∈ 𝔓 := by
  have h2ne : (2 : 𝓞 L) ≠ 0 := by
    intro h
    have h2 : ((2 : 𝓞 L) : L) = 0 := by rw [h]; simp
    push_cast at h2
    exact two_ne_zero h2
  have h2norm : Algebra.norm ℤ (2 : 𝓞 L)
      = 2 ^ Module.finrank ℤ (𝓞 L) := by
    rw [show (2 : 𝓞 L) = algebraMap ℤ (𝓞 L) (2 : ℤ) by simp,
      Algebra.norm_algebraMap_of_basis (Module.Free.chooseBasis ℤ (𝓞 L)),
      ← Module.finrank_eq_card_basis
        (Module.Free.chooseBasis ℤ (𝓞 L))]
  have h2nu : ¬ IsUnit (2 : 𝓞 L) := by
    intro hu
    obtain ⟨u, hu2⟩ := hu
    have hnormu : Algebra.norm ℤ (2 : 𝓞 L) ∣ 1 :=
      ⟨Algebra.norm ℤ ((u⁻¹ : (𝓞 L)ˣ) : 𝓞 L), by
        rw [← hu2, ← map_mul]
        simp⟩
    have hunit := Int.isUnit_iff.1 (isUnit_of_dvd_one hnormu)
    rw [h2norm] at hunit
    have hge : (2 : ℤ) ≤ 2 ^ Module.finrank ℤ (𝓞 L) := by
      have hfp : 0 < Module.finrank ℤ (𝓞 L) :=
        Module.finrank_pos
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero
        (pos_iff_ne_zero.mp hfp)
      rw [hd, pow_succ]
      have hpos : (0 : ℤ) < 2 ^ d := pow_pos (by norm_num) d
      nlinarith
    rcases hunit with h | h <;> omega
  have h𝔓0 : 𝔓 ≠ ⊥ := by
    have hspan_top : Ideal.span {(2 : 𝓞 L)} ≠ ⊤ := by
      rw [Ne, Ideal.span_singleton_eq_top]; exact h2nu
    have hspan_bot : Ideal.span {(2 : 𝓞 L)} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact h2ne
    intro hbot
    exact hspan_bot
      ((h𝔓.eq_of_le hspan_top (hbot.symm ▸ bot_le)).symm.trans hbot)
  have hnorm0 : Ideal.absNorm 𝔓 ≠ 0 :=
    fun hh => h𝔓0 (Ideal.absNorm_eq_zero_iff.1 hh)
  have hnorm1 : Ideal.absNorm 𝔓 ≠ 1 :=
    fun hh => h𝔓.ne_top (Ideal.absNorm_eq_one_iff.1 hh)
  have hfin : Finite (𝓞 L ⧸ 𝔓) := by
    have hmem : ((Ideal.absNorm 𝔓 : ℕ) : 𝓞 L) ∈ 𝔓 := Ideal.absNorm_mem 𝔓
    have hcard : Nat.card
        (𝓞 L ⧸ Ideal.span {((Ideal.absNorm 𝔓 : ℕ) : 𝓞 L)}) ≠ 0 := by
      rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
        Ideal.absNorm_span_singleton]
      exact Int.natAbs_ne_zero.2 (Algebra.norm_ne_zero_iff.2
        (Nat.cast_ne_zero.2 hnorm0))
    have hfin1 : Finite
        (𝓞 L ⧸ Ideal.span {((Ideal.absNorm 𝔓 : ℕ) : 𝓞 L)}) :=
      Nat.finite_of_card_ne_zero hcard
    let f : (𝓞 L ⧸ Ideal.span {((Ideal.absNorm 𝔓 : ℕ) : 𝓞 L)})
        → (𝓞 L ⧸ 𝔓) :=
      Ideal.Quotient.lift _ (Ideal.Quotient.mk 𝔓) (by
        intro a ha
        rw [Ideal.mem_span_singleton] at ha
        obtain ⟨c, rfl⟩ := ha
        rw [Ideal.Quotient.eq_zero_iff_mem, mul_comm]
        show c • ((Ideal.absNorm 𝔓 : ℕ) : 𝓞 L) ∈ 𝔓
        exact 𝔓.smul_mem _ hmem)
    refine Finite.of_surjective f fun y => ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk _ r, Ideal.Quotient.lift_mk _ _ _⟩
  haveI := hfin
  haveI := Fintype.ofFinite (𝓞 L ⧸ 𝔓)
  haveI := h𝔓.isPrime
  have h10 : (1 : 𝓞 L ⧸ 𝔓) ≠ 0 := by
    intro h01
    have h1 : (Ideal.Quotient.mk 𝔓) (1 : 𝓞 L) = 0 := h01
    rw [Ideal.Quotient.eq_zero_iff_mem] at h1
    exact h𝔓.ne_top (Ideal.eq_top_of_isUnit_mem 𝔓 h1 isUnit_one)
  haveI : Nontrivial (𝓞 L ⧸ 𝔓) := ⟨⟨1, 0, h10⟩⟩
  have hprime : (ringChar (𝓞 L ⧸ 𝔓)).Prime :=
    CharP.char_is_prime (𝓞 L ⧸ 𝔓) _
  haveI : NeZero (ringChar (𝓞 L ⧸ 𝔓)) :=
    ⟨pos_iff_ne_zero.mp hprime.pos⟩
  haveI : Fact (ringChar (𝓞 L ⧸ 𝔓)).Prime := ⟨hprime⟩
  letI : Module (ZMod (ringChar (𝓞 L ⧸ 𝔓))) (𝓞 L ⧸ 𝔓) :=
    { (ZMod.castHom dvd_rfl (𝓞 L ⧸ 𝔓) :
        ZMod (ringChar (𝓞 L ⧸ 𝔓)) →+* _).toModule with }
  obtain ⟨d, hd⟩ := VectorSpace.card_fintype
    (ZMod (ringChar (𝓞 L ⧸ 𝔓))) (𝓞 L ⧸ 𝔓)
  rw [ZMod.card] at hd
  have hcard2 : Ideal.absNorm 𝔓 = ringChar (𝓞 L ⧸ 𝔓) ^ d := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply,
      Nat.card_eq_fintype_card]
    exact hd
  have hℓchar : ℓ = ringChar (𝓞 L ⧸ 𝔓) :=
    (Nat.prime_dvd_prime_iff_eq hℓ hprime).1
      (hℓ.dvd_of_dvd_pow (hcard2 ▸ h))
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, hℓchar]
  exact CharP.cast_eq_zero _ _

end Approx

section ApproxMain

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L]

attribute [local instance] BSD_A2_isScalarTower_ringOfIntegers
attribute [local instance] BSD_A2_noZeroSMulDivisors_ringOfIntegers
attribute [local instance] BSD_A2_isIntegralClosure_ringOfIntegers

set_option maxHeartbeats 1600000 in
/-- **L2 §2a.7 — the approximation element.** For a nonzero,
non-unit ideal `I` of `𝓞 L` and a rational prime `ℓ`, there
is an element `x ∈ I`, `x ≠ 0`, whose principal ideal has
the same factorisation as `I` at every prime dividing `I`,
and vanishing factorisation at every prime dividing the
principal ideal `(ℓ)`. Built by the Chinese remainder
theorem over the finite set `T` of primes dividing `I` or
`(ℓ)`: at each `𝔓 ∈ T` one picks a representative
`a 𝔓 ∈ I` outside `𝔓 ^ (v 𝔓 + 1)` (resp. outside `𝔓`
when `v 𝔓 = 0`), combines them with manually built CRT
idempotents, and reads the factorisation of `(x)` off the
congruences. -/
theorem BSD_L2_approx {I : Ideal (𝓞 L)} (hI0 : I ≠ ⊥) (hI1 : I ≠ ⊤)
    {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ∃ x : 𝓞 L, x ∈ I ∧ x ≠ 0 ∧
      (∀ 𝔓 : Ideal (𝓞 L), factorization I 𝔓 ≠ 0 →
        factorization (Ideal.span {x}) 𝔓 = factorization I 𝔓) ∧
      (∀ 𝔓 : Ideal (𝓞 L),
        factorization (Ideal.span {(ℓ : 𝓞 L)}) 𝔓 ≠ 0 →
        factorization I 𝔓 = 0 →
        factorization (Ideal.span {x}) 𝔓 = 0) := by
  classical
  set A : Finset (Ideal (𝓞 L)) := (factorization I).support with hA
  set B : Finset (Ideal (𝓞 L)) :=
    (factorization (Ideal.span {(ℓ : 𝓞 L)})).support with hB
  set T : Finset (Ideal (𝓞 L)) := A ∪ B with hT
  have hℓ0 : (ℓ : 𝓞 L) ≠ 0 := by
    intro h
    have h2 : ((ℓ : 𝓞 L) : L) = 0 := by rw [h]; simp
    push_cast at h2
    have h3 : ℓ = 0 := Nat.cast_eq_zero.mp h2
    have h4 := hℓ.two_le
    omega
  have hfac_ne : ∀ 𝔓 ∈ A, factorization I 𝔓 ≠ 0 := by
    intro 𝔓 h𝔓
    rwa [hA, Finsupp.mem_support_iff] at h𝔓
  have hfac_neB : ∀ 𝔓 ∈ B,
      factorization (Ideal.span {(ℓ : 𝓞 L)}) 𝔓 ≠ 0 := by
    intro 𝔓 h𝔓
    rwa [hB, Finsupp.mem_support_iff] at h𝔓
  have hmemA : ∀ 𝔓 : Ideal (𝓞 L), factorization I 𝔓 ≠ 0 → 𝔓 ∈ A := by
    intro 𝔓 h𝔓
    rw [hA]
    exact Finsupp.mem_support_iff.mpr h𝔓
  have hmemB : ∀ 𝔓 : Ideal (𝓞 L),
      factorization (Ideal.span {(ℓ : 𝓞 L)}) 𝔓 ≠ 0 → 𝔓 ∈ B := by
    intro 𝔓 h𝔓
    rw [hB]
    exact Finsupp.mem_support_iff.mpr h𝔓
  have hmemT : ∀ 𝔓 : Ideal (𝓞 L), 𝔓 ∈ A → 𝔓 ∈ T := by
    intro 𝔓 h𝔓
    rw [hT]
    exact Finset.mem_union_left B h𝔓
  have hmemT' : ∀ 𝔓 : Ideal (𝓞 L), 𝔓 ∈ B → 𝔓 ∈ T := by
    intro 𝔓 h𝔓
    rw [hT]
    exact Finset.mem_union_right A h𝔓
  have hmax : ∀ 𝔓 ∈ T, 𝔓.IsMaximal := by
    intro 𝔓 h𝔓
    rw [hT, Finset.mem_union] at h𝔓
    rcases h𝔓 with h𝔓 | h𝔓
    · exact BSD_L2_isMaximal_of_factorization_ne_zero (hfac_ne 𝔓 h𝔓)
    · exact BSD_L2_isMaximal_of_factorization_ne_zero (hfac_neB 𝔓 h𝔓)
  have hpow0 : ∀ (𝔔 : Ideal (𝓞 L)) (n : ℕ), 𝔔.IsPrime → 𝔔 ≠ ⊥ →
      n ≠ 0 → 𝔔 ^ n ≠ ⊥ := by
    intro 𝔔 n hQ hQ0 hn hbot
    have h1 : factorization (𝔔 ^ n) 𝔔 = n := by
      rw [BSD_L2_factorization_prime_pow hQ hQ0 n 𝔔, if_pos rfl]
    have h0 : factorization (𝔔 ^ n) 𝔔 = 0 := by
      rw [hbot, ← Ideal.zero_eq_bot,
        factorization_zero, Finsupp.zero_apply]
    omega
  -- representatives: at each `𝔓 ∈ T`, an element of `I`
  -- outside the next power of `𝔓`.
  have key : ∀ 𝔓 : Ideal (𝓞 L), 𝔓 ∈ T →
      ∃ a : 𝓞 L, a ∈ I ∧
        a ∉ 𝔓 ^ (if 𝔓 ∈ A then factorization I 𝔓 + 1 else 1) := by
    intro 𝔓 h𝔓T
    have h𝔓max := hmax 𝔓 h𝔓T
    have h𝔓prime := h𝔓max.isPrime
    have h𝔓0 : 𝔓 ≠ ⊥ := by
      intro hbot
      rw [hT, Finset.mem_union] at h𝔓T
      rcases h𝔓T with h | h
      · exact hfac_ne 𝔓 h (by
          rw [hbot]; exact BSD_L2_factorization_apply_bot I)
      · exact hfac_neB 𝔓 h (by
          rw [hbot]; exact BSD_L2_factorization_apply_bot _)
    have hmpos : 0 < (if 𝔓 ∈ A then factorization I 𝔓 + 1 else 1) := by
      by_cases h : 𝔓 ∈ A
      · rw [if_pos h]; omega
      · rw [if_neg h]; exact Nat.one_pos
    have hlt : factorization I 𝔓
        < (if 𝔓 ∈ A then factorization I 𝔓 + 1 else 1) := by
      by_cases h : 𝔓 ∈ A
      · rw [if_pos h]; exact Nat.lt_succ_self _
      · have hv0 : factorization I 𝔓 = 0 := by
          by_contra hc
          exact h (hmemA 𝔓 hc)
        rw [if_neg h, hv0]; exact Nat.one_pos
    have hnotle : ¬ I ≤ 𝔓 ^ (if 𝔓 ∈ A then factorization I 𝔓 + 1
        else 1) := by
      intro hle
      have hpt := (BSD_L2_le_iff_factorization_le hI0
        (hpow0 𝔓 _ h𝔓prime h𝔓0 hmpos.ne')).mp hle 𝔓
      rw [BSD_L2_factorization_prime_pow h𝔓prime h𝔓0 _ 𝔓,
        if_pos rfl] at hpt
      omega
    by_contra hc
    push_neg at hc
    exact hnotle (by intro a ha; exact hc a ha)
  have hrep : ∀ 𝔓 : ↥T, ∃ a : 𝓞 L, a ∈ I ∧
      a ∉ (𝔓.1) ^ (if 𝔓.1 ∈ A then factorization I 𝔓.1 + 1 else 1) :=
    fun 𝔓 => key 𝔓.1 𝔓.2
  choose a haI han using hrep
  -- CRT idempotents, built by hand from pairwise coprimality.
  have hcop : ∀ i j : ↥T, i ≠ j →
      IsCoprime ((i.1) ^ (if i.1 ∈ A then factorization I i.1 + 1 else 1))
        ((j.1) ^ (if j.1 ∈ A then factorization I j.1 + 1 else 1)) := by
    intro i j hij
    have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
    have hsup : i.1 ⊔ j.1 = ⊤ :=
      (hmax i.1 i.2).coprime_of_ne (hmax j.1 j.2) hne
    exact (Ideal.isCoprime_iff_sup_eq.mpr hsup).pow
  have hE : ∀ i : ↥T, ∃ E : 𝓞 L, ∃ u : 𝓞 L,
      u ∈ (i.1) ^ (if i.1 ∈ A then factorization I i.1 + 1 else 1) ∧
      E ∈ ⨅ j ∈ ({i}ᶜ : Finset ↥T),
        (j.1) ^ (if j.1 ∈ A then factorization I j.1 + 1 else 1) ∧
      u + E = 1 := by
    intro i
    have hcopi : IsCoprime
        ((i.1) ^ (if i.1 ∈ A then factorization I i.1 + 1 else 1))
        (⨅ j ∈ ({i}ᶜ : Finset ↥T),
          (j.1) ^ (if j.1 ∈ A then factorization I j.1 + 1 else 1)) :=
      Ideal.isCoprime_biInf fun j hj => by
        have hjne : j ≠ i := by
          rwa [Finset.mem_compl, Finset.mem_singleton] at hj
        exact hcop i j (Ne.symm hjne)
    obtain ⟨u, hu, E, hE, huv⟩ := Ideal.isCoprime_iff_exists.mp hcopi
    exact ⟨E, u, hu, hE, huv⟩
  choose E u hu hEmem hsum using hE
  have hEvan : ∀ i j : ↥T, i ≠ j →
      E i ∈ (j.1) ^ (if j.1 ∈ A then factorization I j.1 + 1 else 1) := by
    intro i j hij
    have hji : j ∈ ({i}ᶜ : Finset ↥T) := by
      rw [Finset.mem_compl, Finset.mem_singleton]
      exact fun h => hij h.symm
    have hle : (⨅ k ∈ ({i}ᶜ : Finset ↥T),
        (k.1) ^ (if k.1 ∈ A then factorization I k.1 + 1 else 1))
        ≤ (j.1) ^ (if j.1 ∈ A then factorization I j.1 + 1 else 1) :=
      (iInf_le _ j).trans (iInf_le _ hji)
    exact hle (hEmem i)
  set x : 𝓞 L := ∑ i : ↥T, a i * E i with hx_def
  -- the key congruence: `x ≡ a i` modulo the `i`-th power.
  have hcong : ∀ i : ↥T, x - a i ∈
      (i.1) ^ (if i.1 ∈ A then factorization I i.1 + 1 else 1) := by
    intro i
    have hsplit : x = a i * E i
        + ∑ j ∈ Finset.univ.erase i, a j * E j := by
      rw [hx_def]
      exact (Finset.add_sum_erase Finset.univ
        (fun j : ↥T => a j * E j) (Finset.mem_univ i)).symm
    have hdiag : a i * E i - a i ∈
        (i.1) ^ (if i.1 ∈ A then factorization I i.1 + 1 else 1) := by
      have h1mE : (1 : 𝓞 L) - E i ∈
          (i.1) ^ (if i.1 ∈ A then factorization I i.1 + 1 else 1) := by
        have hEq : (1 : 𝓞 L) - E i = u i := by
          have h := hsum i
          rw [← h]
          abel
        rw [hEq]
        exact hu i
      have hmul : a i * ((1 : 𝓞 L) - E i) ∈
          (i.1) ^ (if i.1 ∈ A then factorization I i.1 + 1 else 1) := by
        show a i • ((1 : 𝓞 L) - E i) ∈
          (i.1) ^ (if i.1 ∈ A then factorization I i.1 + 1 else 1)
        exact ((i.1) ^ (if i.1 ∈ A then factorization I i.1 + 1
          else 1)).smul_mem (a i) h1mE
      have hfac : a i * E i - a i = -(a i * ((1 : 𝓞 L) - E i)) := by ring
      rw [hfac]
      exact neg_mem hmul
    have hoff : ∑ j ∈ Finset.univ.erase i, a j * E j ∈
        (i.1) ^ (if i.1 ∈ A then factorization I i.1 + 1 else 1) := by
      refine ((i.1) ^ (if i.1 ∈ A then factorization I i.1 + 1
        else 1)).sum_mem fun j hj => ?_
      have hjne : j ≠ i := (Finset.mem_erase.mp hj).1
      have hEj : E j ∈
          (i.1) ^ (if i.1 ∈ A then factorization I i.1 + 1 else 1) :=
        hEvan j i hjne
      show a j • E j ∈
        (i.1) ^ (if i.1 ∈ A then factorization I i.1 + 1 else 1)
      exact ((i.1) ^ (if i.1 ∈ A then factorization I i.1 + 1
        else 1)).smul_mem (a j) hEj
    rw [hsplit]
    have hcomb : a i * E i + (∑ j ∈ Finset.univ.erase i, a j * E j) - a i
        = (a i * E i - a i) + ∑ j ∈ Finset.univ.erase i, a j * E j := by
      abel
    rw [hcomb]
    exact add_mem hdiag hoff
  have hexpA : ∀ i : ↥T, i.1 ∈ A →
      (i.1) ^ (if i.1 ∈ A then factorization I i.1 + 1 else 1)
        = (i.1) ^ (factorization I i.1 + 1) := by
    intro i hi
    rw [if_pos hi]
  have hexpN : ∀ i : ↥T, i.1 ∉ A →
      (i.1) ^ (if i.1 ∈ A then factorization I i.1 + 1 else 1)
        = i.1 := by
    intro i hi
    rw [if_neg hi, pow_one]
  have hxI : x ∈ I := by
    rw [hx_def]
    refine I.sum_mem fun i _ => ?_
    rw [mul_comm]
    show E i • a i ∈ I
    exact I.smul_mem _ (haI i)
  have hAne : A.Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty] at hc
    have hfact0 : factorization I = 0 := by
      have hsupp : (factorization I).support = ∅ := by
        rw [← hA]; exact hc
      exact Finsupp.support_eq_empty.mp hsupp
    have hIeq : I = ⊤ := by
      have hprod := BSD_L2_factorization_prod I hI0
      rw [hfact0, Finsupp.prod_zero_index] at hprod
      exact hprod.symm.trans Ideal.one_eq_top
    exact hI1 hIeq
  obtain ⟨𝔓₀, h𝔓₀A⟩ := hAne
  have hx0 : x ≠ 0 := by
    intro hx
    have hT₀ : 𝔓₀ ∈ T := hmemT 𝔓₀ h𝔓₀A
    have hcong0 := hcong ⟨𝔓₀, hT₀⟩
    rw [hexpA ⟨𝔓₀, hT₀⟩ h𝔓₀A] at hcong0
    have han0 := han ⟨𝔓₀, hT₀⟩
    rw [hexpA ⟨𝔓₀, hT₀⟩ h𝔓₀A] at han0
    apply han0
    have hEq : a ⟨𝔓₀, hT₀⟩ = -(x - a ⟨𝔓₀, hT₀⟩) := by
      rw [hx]; simp
    rw [hEq]
    exact neg_mem hcong0
  refine ⟨x, hxI, hx0, ?_, ?_⟩
  · -- (R1): the factorisation at primes dividing `I`.
    intro 𝔓 hv
    have h𝔓A : 𝔓 ∈ A := hmemA 𝔓 hv
    have h𝔓T : 𝔓 ∈ T := hmemT 𝔓 h𝔓A
    have h𝔓max : 𝔓.IsMaximal :=
      BSD_L2_isMaximal_of_factorization_ne_zero hv
    have h𝔓prime : 𝔓.IsPrime := h𝔓max.isPrime
    have h𝔓0 : 𝔓 ≠ ⊥ := by
      intro hbot
      exact hv (by rw [hbot]; exact BSD_L2_factorization_apply_bot I)
    have hspanx0 : Ideal.span {x} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact hx0
    have hILe : I ≤ 𝔓 ^ (factorization I 𝔓) := by
      rw [BSD_L2_le_iff_factorization_le hI0
        (hpow0 𝔓 _ h𝔓prime h𝔓0 hv)]
      intro 𝔔
      by_cases h : 𝔔 = 𝔓
      · rw [BSD_L2_factorization_prime_pow h𝔓prime h𝔓0 _ 𝔔, if_pos h, h]
      · rw [BSD_L2_factorization_prime_pow h𝔓prime h𝔓0 _ 𝔔, if_neg h]
        exact Nat.zero_le _
    have hxmem : x ∈ 𝔓 ^ (factorization I 𝔓) := by
      have h1 : a ⟨𝔓, h𝔓T⟩ ∈ 𝔓 ^ (factorization I 𝔓) := hILe (haI ⟨𝔓, h𝔓T⟩)
      have h2 := hcong ⟨𝔓, h𝔓T⟩
      rw [hexpA ⟨𝔓, h𝔓T⟩ h𝔓A] at h2
      have h3 : 𝔓 ^ (factorization I 𝔓 + 1) ≤ 𝔓 ^ (factorization I 𝔓) := by
        rw [BSD_L2_le_iff_factorization_le
          (hpow0 𝔓 _ h𝔓prime h𝔓0 (by omega))
          (hpow0 𝔓 _ h𝔓prime h𝔓0 hv)]
        intro 𝔔
        by_cases h : 𝔔 = 𝔓
        · rw [BSD_L2_factorization_prime_pow h𝔓prime h𝔓0 _ 𝔔,
            BSD_L2_factorization_prime_pow h𝔓prime h𝔓0 _ 𝔔,
            if_pos h, if_pos h]
          exact Nat.le_succ _
        · rw [BSD_L2_factorization_prime_pow h𝔓prime h𝔓0 _ 𝔔,
            BSD_L2_factorization_prime_pow h𝔓prime h𝔓0 _ 𝔔,
            if_neg h, if_neg h]
      have h4 : x - a ⟨𝔓, h𝔓T⟩ ∈ 𝔓 ^ (factorization I 𝔓) := h3 h2
      have h5 : x = a ⟨𝔓, h𝔓T⟩ + (x - a ⟨𝔓, h𝔓T⟩) := by abel
      rw [h5]
      exact add_mem h1 h4
    have hge : factorization I 𝔓 ≤ factorization (Ideal.span {x}) 𝔓 := by
      have hle : Ideal.span {x} ≤ 𝔓 ^ (factorization I 𝔓) :=
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxmem)
      have hpt := (BSD_L2_le_iff_factorization_le hspanx0
        (hpow0 𝔓 _ h𝔓prime h𝔓0 hv)).mp hle 𝔓
      rwa [BSD_L2_factorization_prime_pow h𝔓prime h𝔓0 _ 𝔓,
        if_pos rfl] at hpt
    have hle2 : factorization (Ideal.span {x}) 𝔓
        ≤ factorization I 𝔓 := by
      by_contra hc
      push_neg at hc
      have hle : Ideal.span {x} ≤ 𝔓 ^ (factorization I 𝔓 + 1) := by
        rw [BSD_L2_le_iff_factorization_le hspanx0
          (hpow0 𝔓 _ h𝔓prime h𝔓0 (by omega))]
        intro 𝔔
        by_cases h : 𝔔 = 𝔓
        · rw [BSD_L2_factorization_prime_pow h𝔓prime h𝔓0 _ 𝔔, if_pos h, h]
          exact hc
        · rw [BSD_L2_factorization_prime_pow h𝔓prime h𝔓0 _ 𝔔, if_neg h]
          exact Nat.zero_le _
      have hxmem2 : x ∈ 𝔓 ^ (factorization I 𝔓 + 1) :=
        hle (Ideal.mem_span_singleton_self x)
      have h2 := hcong ⟨𝔓, h𝔓T⟩
      rw [hexpA ⟨𝔓, h𝔓T⟩ h𝔓A] at h2
      have han0 := han ⟨𝔓, h𝔓T⟩
      rw [hexpA ⟨𝔓, h𝔓T⟩ h𝔓A] at han0
      exact han0 (by
        have hEq : a ⟨𝔓, h𝔓T⟩ = x - (x - a ⟨𝔓, h𝔓T⟩) := by abel
        rw [hEq]
        exact sub_mem hxmem2 h2)
    exact le_antisymm hle2 hge
  · -- (R2): vanishing at primes dividing `(ℓ)` but not `I`.
    intro 𝔓 hB hv0
    have h𝔓B : 𝔓 ∈ B := hmemB 𝔓 hB
    have h𝔓T : 𝔓 ∈ T := hmemT' 𝔓 h𝔓B
    have h𝔓nA : 𝔓 ∉ A := by
      intro hA'
      exact (hfac_ne 𝔓 hA') hv0
    have hspanx0 : Ideal.span {x} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact hx0
    have hxnotmem : x ∉ 𝔓 := by
      have h2 := hcong ⟨𝔓, h𝔓T⟩
      rw [hexpN ⟨𝔓, h𝔓T⟩ h𝔓nA] at h2
      have han0 := han ⟨𝔓, h𝔓T⟩
      rw [hexpN ⟨𝔓, h𝔓T⟩ h𝔓nA] at han0
      intro hxmem
      exact han0 (by
        have hEq : a ⟨𝔓, h𝔓T⟩ = x - (x - a ⟨𝔓, h𝔓T⟩) := by abel
        rw [hEq]
        exact sub_mem hxmem h2)
    by_contra hc
    have hmem : 𝔓 ∈ UniqueFactorizationMonoid.normalizedFactors
        (Ideal.span {x}) := by
      have hpos : 0 < factorization (Ideal.span {x}) 𝔓 :=
        Nat.pos_of_ne_zero hc
      rw [factorization_eq_count] at hpos
      exact Multiset.count_pos.mp hpos
    have hle := ((Ideal.mem_normalizedFactors_iff hspanx0).mp hmem).2
    exact hxnotmem (hle (Ideal.mem_span_singleton_self x))
end ApproxMain

section ApproxMain2

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L]

attribute [local instance] BSD_A2_isScalarTower_ringOfIntegers
attribute [local instance] BSD_A2_noZeroSMulDivisors_ringOfIntegers
attribute [local instance] BSD_A2_isIntegralClosure_ringOfIntegers

/-- **L2 §2 — the gcd step.** If an integer `d` divides the
`ℤ`-norm of every element of `I`, then `d ∣ absNorm I`:
compare prime factorisations; at each prime `p`, the
approximation element of §2a.7 has a principal ideal with
the same `p`-adic absolute-norm factorisation as `I`
(§2a.5's formula, with the cross terms killed by (R1),
(R2) and §2a.6), and `p ^ (d.factorization p) ∣ d`
divides its norm. -/
theorem BSD_L2_dvd_absNorm [Module.Free (𝓞 K) (𝓞 L)]
    [Module.Finite (𝓞 K) (𝓞 L)] (d : ℕ) {I : Ideal (𝓞 L)}
    (hd : ∀ x ∈ I, d ∣ (Algebra.norm ℤ x).natAbs) :
    d ∣ Ideal.absNorm I := by
  rcases eq_or_ne I ⊥ with rfl | hI0
  · have h0 : Ideal.absNorm (⊥ : Ideal (𝓞 L)) = 0 :=
      Ideal.absNorm_eq_zero_iff.mpr rfl
    rw [h0]
    exact dvd_zero _
  rcases eq_or_ne I ⊤ with rfl | hI1
  · have h1 := hd 1 (by simp)
    rw [show Ideal.absNorm (⊤ : Ideal (𝓞 L)) = 1 from
      Ideal.absNorm_eq_one_iff.mpr rfl]
    simpa using h1
  have hex : ∃ x ∈ I, x ≠ 0 := by
    by_contra hc
    push_neg at hc
    apply hI0
    apply le_antisymm _ bot_le
    intro x hx
    rw [hc x hx]
    exact Ideal.mem_bot.mpr rfl
  obtain ⟨x0, hx0I, hx0ne⟩ := hex
  have habs0 : Ideal.absNorm I ≠ 0 :=
    fun hh => hI0 (Ideal.absNorm_eq_zero_iff.1 hh)
  rcases eq_or_ne d 0 with rfl | hd0
  · exfalso
    have h := hd x0 hx0I
    rw [zero_dvd_iff] at h
    have hspan0 : Ideal.span {x0} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact hx0ne
    have hne : (Algebra.norm ℤ x0).natAbs ≠ 0 := by
      rw [← Ideal.absNorm_span_singleton, Ne,
        Ideal.absNorm_eq_zero_iff]
      exact hspan0
    exact hne h
  refine (Nat.factorization_le_iff_dvd hd0 habs0).1 fun p => ?_
  by_cases hp : p.Prime
  · obtain ⟨x, hxI, hx0, hR1, hR2⟩ := BSD_L2_approx hI0 hI1 hp
    have hspanx0 : Ideal.span {x} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact hx0
    have hpk : p ^ (d.factorization p) ∣ d := by
      by_cases hk : d.factorization p = 0
      · rw [hk, pow_zero]; exact one_dvd _
      · have h2 : p ^ (d.factorization p)
            ∣ d.factorization.prod (fun q k => q ^ k) := by
          show p ^ (d.factorization p) ∣
            ∏ q ∈ d.factorization.support, q ^ (d.factorization q)
          exact Finset.dvd_prod_of_mem _
            (Finsupp.mem_support_iff.mpr hk)
        rwa [Nat.prod_factorization_pow_eq_self hd0] at h2
    have hdvdx : p ^ (d.factorization p)
        ∣ Ideal.absNorm (Ideal.span {x}) :=
      hpk.trans (by
        have h := hd x hxI
        rwa [← Ideal.absNorm_span_singleton] at h)
    set U : Finset (Ideal (𝓞 L)) := (factorization I).support
      ∪ (factorization (Ideal.span {x})).support with hU
    have hsum : ∀ J : Ideal (𝓞 L), J ≠ ⊥ →
        (factorization J).support ⊆ U →
        (Ideal.absNorm J).factorization p
          = ∑ 𝔓 ∈ U, (factorization J 𝔓)
              * (Ideal.absNorm 𝔓).factorization p := by
      intro J hJ hsub
      rw [BSD_L2_factorization_absNorm J hJ p]
      refine Finset.sum_subset hsub fun 𝔓 _ h𝔓not => ?_
      have hz : factorization J 𝔓 = 0 := by
        by_contra hc
        exact h𝔓not (Finsupp.mem_support_iff.mpr hc)
      rw [hz, zero_mul]
    have hterm : ∀ 𝔓 ∈ U,
        (factorization I 𝔓) * (Ideal.absNorm 𝔓).factorization p
          = (factorization (Ideal.span {x}) 𝔓)
              * (Ideal.absNorm 𝔓).factorization p := by
      intro 𝔓 _
      by_cases hA : 𝔓 ∈ (factorization I).support
      · rw [hR1 𝔓 (Finsupp.mem_support_iff.mp hA)]
      · have hvI : factorization I 𝔓 = 0 := by
          by_contra hc
          exact hA (Finsupp.mem_support_iff.mpr hc)
        rw [hvI, zero_mul]
        by_cases hsp : factorization (Ideal.span {x}) 𝔓 = 0
        · rw [hsp, zero_mul]
        · have hfac0 : (Ideal.absNorm 𝔓).factorization p = 0 := by
            by_contra hfc
            have h𝔓max : 𝔓.IsMaximal :=
              BSD_L2_isMaximal_of_factorization_ne_zero hsp
            have h𝔓0 : 𝔓 ≠ ⊥ := by
              intro hb
              rw [hb] at hsp
              exact hsp (BSD_L2_factorization_apply_bot _)
            have hpdvd : p ∣ Ideal.absNorm 𝔓 := by
              by_contra hnd
              exact hfc (Nat.factorization_eq_zero_of_not_dvd hnd)
            have hmemℓ : (p : 𝓞 L) ∈ 𝔓 :=
              BSD_L2_mem_of_dvd_absNorm h𝔓max hp hpdvd
            have hspanp0 : Ideal.span {(p : 𝓞 L)} ≠ ⊥ := by
              rw [Ne, Ideal.span_singleton_eq_bot]
              intro hzero
              have h2 : ((p : 𝓞 L) : L) = 0 := by rw [hzero]; simp
              push_cast at h2
              have h3 : p = 0 := Nat.cast_eq_zero.mp h2
              have h4 := hp.two_le
              omega
            have h𝔓B : 𝔓 ∈ (factorization
                (Ideal.span {(p : 𝓞 L)})).support := by
              rw [Finsupp.mem_support_iff, factorization_eq_count]
              have hmem : 𝔓 ∈
                  UniqueFactorizationMonoid.normalizedFactors
                    (Ideal.span {(p : 𝓞 L)}) :=
                (Ideal.mem_normalizedFactors_iff hspanp0).mpr
                  ⟨h𝔓max.isPrime, Ideal.span_le.mpr
                    (Set.singleton_subset_iff.mpr hmemℓ)⟩
              exact (Multiset.count_pos.mpr hmem).ne'
            exact hsp (hR2 𝔓 (Finsupp.mem_support_iff.mp h𝔓B) hvI)
          rw [hfac0, mul_zero]
    have heq : (Ideal.absNorm I).factorization p
        = (Ideal.absNorm (Ideal.span {x})).factorization p := by
      rw [hsum I hI0 Finset.subset_union_left,
        hsum (Ideal.span {x}) hspanx0 Finset.subset_union_right]
      exact Finset.sum_congr rfl hterm
    have hge : d.factorization p
        ≤ (Ideal.absNorm (Ideal.span {x})).factorization p :=
      (Nat.Prime.pow_dvd_iff_le_factorization hp (by
        rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hspanx0)).mp hdvdx
    rwa [← heq] at hge
  · rw [Nat.factorization_eq_zero_of_not_prime d hp]
    exact Nat.zero_le _

/-- **L2 §3 — assembly: the comparison.** For every ideal
`I` of `𝓞 L`, the absolute norm of the relative norm is
the absolute norm: `absNorm (relNorm (𝓞 K) I) = absNorm I`,
equivalently `Nat.card (𝓞 K ⧸ relNorm (𝓞 K) I) =
Nat.card (𝓞 L ⧸ I)`. Two-ideals trick: a principal
`span {x} = I * J` with `0 ≠ x ∈ I` has equal products by
the principal case (§1e); §1 gives the divisibility of
each factor's norm, §2 the reverse divisibility, and
positive integers with equal products and componentwise
divisibility are equal. -/
theorem BSD_L2_absNorm_relNorm [Module.Free (𝓞 K) (𝓞 L)]
    [Module.Finite (𝓞 K) (𝓞 L)] (I : Ideal (𝓞 L)) :
    Ideal.absNorm (Ideal.relNorm (𝓞 K) I) = Ideal.absNorm I := by
  rcases eq_or_ne I ⊥ with rfl | hI0
  · have h1 : Ideal.absNorm (⊥ : Ideal (𝓞 K)) = 0 :=
      Ideal.absNorm_eq_zero_iff.mpr rfl
    have h2 : Ideal.absNorm (⊥ : Ideal (𝓞 L)) = 0 :=
      Ideal.absNorm_eq_zero_iff.mpr rfl
    rw [Ideal.relNorm_bot, h1, h2]
  rcases eq_or_ne I ⊤ with rfl | hI1
  · have h1 : Ideal.absNorm (⊤ : Ideal (𝓞 K)) = 1 :=
      Ideal.absNorm_eq_one_iff.mpr rfl
    have h2 : Ideal.absNorm (⊤ : Ideal (𝓞 L)) = 1 :=
      Ideal.absNorm_eq_one_iff.mpr rfl
    rw [Ideal.relNorm_top, h1, h2]
  have hex : ∃ x ∈ I, x ≠ 0 := by
    by_contra hc
    push_neg at hc
    apply hI0
    apply le_antisymm _ bot_le
    intro x hx
    rw [hc x hx]
    exact Ideal.mem_bot.mpr rfl
  obtain ⟨x, hxI, hx0⟩ := hex
  obtain ⟨J, hJ⟩ : I ∣ Ideal.span {x} :=
    Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr
      (Set.singleton_subset_iff.mpr hxI))
  have hJ0 : J ≠ ⊥ := by
    intro hb
    rw [hb, Ideal.mul_bot] at hJ
    exact hx0 (Ideal.span_singleton_eq_bot.mp hJ)
  have hprod : Ideal.absNorm (Ideal.relNorm (𝓞 K) I)
        * Ideal.absNorm (Ideal.relNorm (𝓞 K) J)
      = Ideal.absNorm I * Ideal.absNorm J := by
    have h3 : Ideal.absNorm (Ideal.relNorm (𝓞 K) (Ideal.span {x}))
        = Ideal.absNorm (Ideal.span {x}) :=
      BSD_L2_absNorm_relNorm_span x
    calc Ideal.absNorm (Ideal.relNorm (𝓞 K) I)
          * Ideal.absNorm (Ideal.relNorm (𝓞 K) J)
        = Ideal.absNorm
            (Ideal.relNorm (𝓞 K) I * Ideal.relNorm (𝓞 K) J) :=
          (Ideal.absNorm.map_mul' _ _).symm
      _ = Ideal.absNorm (Ideal.relNorm (𝓞 K) (Ideal.span {x})) := by
          rw [hJ]
          exact congrArg Ideal.absNorm
            ((Ideal.relNorm (𝓞 K)).map_mul' I J).symm
      _ = Ideal.absNorm (Ideal.span {x}) := h3
      _ = Ideal.absNorm (I * J) := by rw [hJ]
      _ = Ideal.absNorm I * Ideal.absNorm J :=
          Ideal.absNorm.map_mul' _ _
  have hdvdI : Ideal.absNorm (Ideal.relNorm (𝓞 K) I)
      ∣ Ideal.absNorm I :=
    BSD_L2_dvd_absNorm (K := K) _
      (fun y hy => BSD_L2_dvd (K := K) I y hy)
  have hdvdJ : Ideal.absNorm (Ideal.relNorm (𝓞 K) J)
      ∣ Ideal.absNorm J :=
    BSD_L2_dvd_absNorm (K := K) _
      (fun y hy => BSD_L2_dvd (K := K) J y hy)
  have hposRI : 0 < Ideal.absNorm (Ideal.relNorm (𝓞 K) I) :=
    Nat.pos_of_ne_zero (fun hh => hI0
      (Ideal.relNorm_eq_bot_iff.1 (Ideal.absNorm_eq_zero_iff.1 hh)))
  have hposRJ : 0 < Ideal.absNorm (Ideal.relNorm (𝓞 K) J) :=
    Nat.pos_of_ne_zero (fun hh => hJ0
      (Ideal.relNorm_eq_bot_iff.1 (Ideal.absNorm_eq_zero_iff.1 hh)))
  obtain ⟨s, hs⟩ := hdvdI
  obtain ⟨t, ht⟩ := hdvdJ
  have hst : s * t = 1 := by
    have he : Ideal.absNorm (Ideal.relNorm (𝓞 K) I)
          * Ideal.absNorm (Ideal.relNorm (𝓞 K) J) * (s * t)
        = Ideal.absNorm (Ideal.relNorm (𝓞 K) I)
          * Ideal.absNorm (Ideal.relNorm (𝓞 K) J) := by
      calc Ideal.absNorm (Ideal.relNorm (𝓞 K) I)
            * Ideal.absNorm (Ideal.relNorm (𝓞 K) J) * (s * t)
          = (Ideal.absNorm (Ideal.relNorm (𝓞 K) I) * s)
            * (Ideal.absNorm (Ideal.relNorm (𝓞 K) J) * t) := by ring
      _ = Ideal.absNorm I * Ideal.absNorm J := by rw [hs, ht]
      _ = Ideal.absNorm (Ideal.relNorm (𝓞 K) I)
            * Ideal.absNorm (Ideal.relNorm (𝓞 K) J) := hprod.symm
    have he2 : (Ideal.absNorm (Ideal.relNorm (𝓞 K) I)
          * Ideal.absNorm (Ideal.relNorm (𝓞 K) J)) * (s * t)
        = (Ideal.absNorm (Ideal.relNorm (𝓞 K) I)
          * Ideal.absNorm (Ideal.relNorm (𝓞 K) J)) * 1 := by
      rw [mul_one]; exact he
    exact Nat.mul_left_cancel (Nat.mul_pos hposRI hposRJ) he2
  have hs1 : s = 1 := Nat.dvd_one.mp ⟨t, hst.symm⟩
  rw [hs, hs1, mul_one]

/-- **L2 headline, cardinal form.** For every ideal `J`
of `𝓞 L`, the quotient by the relative norm has the same
cardinality as the quotient by `J` itself — this is the
form the local-norm prime case (L1 §2d) consumes. -/
theorem BSD_L2_card_relNorm [Module.Free (𝓞 K) (𝓞 L)]
    [Module.Finite (𝓞 K) (𝓞 L)] (J : Ideal (𝓞 L)) :
    Nat.card (𝓞 K ⧸ Ideal.relNorm (𝓞 K) J) = Nat.card (𝓞 L ⧸ J) := by
  rw [← Submodule.cardQuot_apply, ← Submodule.cardQuot_apply,
    ← Ideal.absNorm_apply, ← Ideal.absNorm_apply,
    BSD_L2_absNorm_relNorm J]

end ApproxMain2

end Towers.BSD
