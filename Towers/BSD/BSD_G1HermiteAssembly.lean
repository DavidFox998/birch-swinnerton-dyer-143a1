import Mathlib
import Towers.BSD.BSD_G1Brick1
import Towers.BSD.BSD_HMW_Hermite_H1
import Towers.BSD.BSD_HMW_Hermite_H2
import Towers.BSD.BSD_HMW_BC_D
import Towers.BSD.BSD_HMW_BC_C5
import Towers.BSD.BSD_HMW_BC_B5
import Towers.BSD.BSD_HMW_BC_A4
import Towers.BSD.BSD_HMW_BC_B1
import Towers.BSD.BSD_HMW_CN43

/-!
# BSD_G1HermiteAssembly — FINISH K-14, piece 2: the H3 assembly

Proves the consumer/Galois form socket `BSD_H3_hermite_galois_form`
(G1Brick1): finiteness of the Galois intermediate fields `L` of
`BSD_Kbar43` over `K = BSD_K43` with `finrank ≤ d` unramified
outside `S`.

Route (scoped, attempt 1): H1 (`NumberField.finite_of_discr_bdd`
re-instantiated at `BSD_Kbar43`, the ℚ-view via `restrictScalars`)
fed by a uniform discriminant bound `|discr L| ≤ C(d, S)`:
* H2 tower formula with `discr K = -43`, `finrank ℚ K = 2` (CN43):
  `discr_ℚ L = (discr K)^[L:K] · N_{K/ℚ}(discr_K c)`;
* A3/A4: `|N_{K/ℚ}(discr_K c)| = absNorm (discrIdeal c hc)`, where
  `c` is the relative integral basis from D (𝓞 K is a PID);
* C5 §3 bounds the 𝔭-exponent of `discrIdeal` for `𝔭 ∈ S` by
  per-prime data of `[L:K]` alone; B5 §5b kills it for `𝔭 ∉ S`
  (the socket's unramifiedness hypothesis). The Galois hypothesis
  of the socket is exactly what C5/(c) consumes.

No landed statement is changed; the frozen HERMITE-K is untouched.
-/

namespace Towers.BSD

open scoped NumberField nonZeroDivisors Classical

variable {L : Type*} [Field L] [NumberField L] [Algebra BSD_K43 L]
  [IsScalarTower ℚ BSD_K43 L] [FiniteDimensional BSD_K43 L]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] BSD_A2_isScalarTower_ringOfIntegers
attribute [local instance] BSD_A2_noZeroSMulDivisors_ringOfIntegers
attribute [local instance] BSD_A2_isIntegralClosure_ringOfIntegers

/-- **Assembly package.** From D's relative integral basis of
`𝓞 L` over `𝓞 BSD_K43`, the field basis `c` of `L` over
`BSD_K43` consumed by (a)/(b)/(c), with its integrality and span
package, and the cardinality identification. -/
theorem BSD_H3A_package :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
      (b : Module.Basis κ (𝓞 BSD_K43) (𝓞 L))
      (c : Module.Basis κ BSD_K43 L),
      c = b.localizationLocalization BSD_K43 ((𝓞 BSD_K43)⁰) L ∧
      (∀ i, IsIntegral (𝓞 BSD_K43) (c i)) ∧
      Submodule.span (𝓞 BSD_K43) (Set.range ⇑c) =
        (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 BSD_K43) := by
  classical
  obtain ⟨κ, hκ, ⟨b⟩⟩ := BSD_D_exists_basis (L := L)
  haveI : Fintype κ := hκ
  haveI : IsIntegralClosure (𝓞 L) (𝓞 BSD_K43) L :=
    BSD_A2_isIntegralClosure_ringOfIntegers
  haveI : IsLocalization (Algebra.algebraMapSubmonoid (𝓞 L) ((𝓞 BSD_K43)⁰)) L :=
    IsIntegralClosure.isLocalization_of_isSeparable (𝓞 BSD_K43) BSD_K43 L (𝓞 L)
  refine ⟨κ, hκ, inferInstance, b,
    b.localizationLocalization BSD_K43 ((𝓞 BSD_K43)⁰) L, rfl, ?_, ?_⟩
  · intro i
    rw [Module.Basis.localizationLocalization_apply]
    exact (BSD_A2_isIntegralClosure_ringOfIntegers.isIntegral_iff).mpr ⟨b i, rfl⟩
  · have hspan : Submodule.span (𝓞 BSD_K43)
        (Set.range ⇑(b.localizationLocalization BSD_K43 ((𝓞 BSD_K43)⁰) L)) =
        LinearMap.range (IsScalarTower.toAlgHom (𝓞 BSD_K43) (𝓞 L) L).toLinearMap :=
      Module.Basis.ofIsLocalizedModule_span (R := 𝓞 BSD_K43)
        (Rₛ := BSD_K43) (S := (𝓞 BSD_K43)⁰)
        (f := (IsScalarTower.toAlgHom (𝓞 BSD_K43) (𝓞 L) L).toLinearMap) b
    rw [hspan, Submodule.one_eq_range]
    ext x
    constructor <;> rintro ⟨y, hy⟩ <;> exact ⟨y, hy⟩



/-- **Prime evaluations of `factorization`, generic form** (the
𝓞 K / 𝓞 L instances of B4 §2.1–2.3, reproved ring-generically
here since B4's are stated for `𝓞 L` only). -/
theorem BSD_H3A_factorization_self {R : Type*} [CommRing R] [IsDedekindDomain R]
    {𝔓 : Ideal R} (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥) :
    factorization 𝔓 𝔓 = 1 := by
  rw [factorization_eq_count,
    UniqueFactorizationMonoid.normalizedFactors_irreducible
      (UniqueFactorizationMonoid.irreducible_iff_prime.mpr
        (Ideal.prime_of_isPrime h𝔓0 h𝔓)),
    normalize_eq, Multiset.count_singleton_self]

theorem BSD_H3A_factorization_eq_zero_of_ne {R : Type*} [CommRing R]
    [IsDedekindDomain R] {𝔓 𝔔 : Ideal R} (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥)
    (hne : 𝔔 ≠ 𝔓) : factorization 𝔓 𝔔 = 0 := by
  rw [factorization_eq_count,
    UniqueFactorizationMonoid.normalizedFactors_irreducible
      (UniqueFactorizationMonoid.irreducible_iff_prime.mpr
        (Ideal.prime_of_isPrime h𝔓0 h𝔓)),
    normalize_eq, Multiset.count_singleton, if_neg hne]

theorem BSD_H3A_factorization_eq_zero_of_not_prime {R : Type*} [CommRing R]
    [IsDedekindDomain R] {I : Ideal R} (hI : I ≠ ⊥) {𝔔 : Ideal R}
    (h𝔔 : ¬ Prime 𝔔) : factorization I 𝔔 = 0 := by
  by_contra h
  have hmem : 𝔔 ∈ UniqueFactorizationMonoid.normalizedFactors I := by
    rw [← Multiset.count_pos, ← factorization_eq_count]
    exact Nat.pos_of_ne_zero h
  obtain ⟨hprime, -⟩ := (UniqueFactorizationMonoid.mem_normalizedFactors_iff
    (show I ≠ 0 by simpa only [Ideal.zero_eq_bot] using hI)).mp hmem
  exact h𝔔 hprime

/-- **e and f are at most `[L : K]`.** -/
theorem BSD_H3A_ramificationIdx_le {𝔭 : Ideal (𝓞 BSD_K43)} [𝔭.IsMaximal]
    {𝔓 : Ideal (𝓞 L)} [𝔓.IsPrime] (h𝔓𝔭 : 𝔓.under (𝓞 BSD_K43) = 𝔭) :
    Ideal.ramificationIdx' 𝔭 𝔓 ≤ Module.finrank BSD_K43 L := by
  haveI : 𝔓.LiesOver 𝔭 := ⟨h𝔓𝔭.symm⟩
  haveI : Module.Finite (𝓞 BSD_K43) (𝓞 L) := BSD_D_moduleFinite
  exact Ideal.ramificationIdx_le_finrank (𝓞 L) BSD_K43 L 𝔓

theorem BSD_H3A_inertiaDeg_le {𝔭 : Ideal (𝓞 BSD_K43)} [𝔭.IsMaximal]
    {𝔓 : Ideal (𝓞 L)} [𝔓.IsPrime] (h𝔭0 : 𝔭 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.under (𝓞 BSD_K43) = 𝔭) :
    Ideal.inertiaDeg' 𝔭 𝔓 ≤ Module.finrank BSD_K43 L := by
  haveI : 𝔓.LiesOver 𝔭 := ⟨h𝔓𝔭.symm⟩
  haveI : Module.Finite (𝓞 BSD_K43) (𝓞 L) := BSD_D_moduleFinite
  exact Ideal.inertiaDeg_le_finrank (𝓞 L) BSD_K43 L 𝔓 h𝔭0

/-- **Wild exponent crude bound.** `s ≤ n ^ (2n)` for
`n = [L : K]`: `2 ^ s ≤ absNorm 𝔓 ^ s ∣ absNorm (span {(e : 𝓞 L)})
= e ^ (2n) ≤ n ^ (2n)`. -/
theorem BSD_H3A_s_bound {𝔭 : Ideal (𝓞 BSD_K43)} [𝔭.IsMaximal]
    {𝔓 : Ideal (𝓞 L)} [𝔓.IsPrime] (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 BSD_K43) (𝓞 L)) = 𝔭) :
    factorization (Ideal.span {(Ideal.ramificationIdx' 𝔭 𝔓 : 𝓞 L)}) 𝔓
      ≤ Module.finrank BSD_K43 L ^ (2 * Module.finrank BSD_K43 L) := by
  set n := Module.finrank BSD_K43 L with hn
  set e := Ideal.ramificationIdx' 𝔭 𝔓 with he_def
  set s := factorization (Ideal.span {(e : 𝓞 L)}) 𝔓 with hs_def
  have hunder : 𝔓.under (𝓞 BSD_K43) = 𝔭 := h𝔓𝔭
  have he_le : e ≤ n := BSD_H3A_ramificationIdx_le hunder
  have he0 : e ≠ 0 := by
    have hmap : 𝔭.map (algebraMap (𝓞 BSD_K43) (𝓞 L)) ≠ ⊥ :=
      BSD_T1_map_ne_bot h𝔭0
    have hle : 𝔭.map (algebraMap (𝓞 BSD_K43) (𝓞 L)) ≤ 𝔓 := by
      rw [← h𝔓𝔭]; exact Ideal.map_comap_le
    exact Ideal.IsDedekindDomain.ramificationIdx'_ne_zero hmap inferInstance hle
  have heL0 : (e : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr he0
  have hspan0 : Ideal.span {(e : 𝓞 L)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact heL0
  have hdvd : 𝔓 ^ s ∣ Ideal.span {(e : 𝓞 L)} := by
    rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        (by simpa only [Ideal.zero_eq_bot] using pow_ne_zero s h𝔓0)
        (by simpa only [Ideal.zero_eq_bot] using hspan0),
      Multiset.le_iff_count]
    intro 𝔔
    rw [← factorization_eq_count, ← factorization_eq_count, factorization_pow,
      Finsupp.smul_apply, smul_eq_mul]
    by_cases h𝔔 : 𝔔 = 𝔓
    · subst h𝔔; rw [BSD_H3A_factorization_self inferInstance h𝔓0, mul_one]
    · rw [BSD_H3A_factorization_eq_zero_of_ne inferInstance h𝔓0 h𝔔, mul_zero]
      exact Nat.zero_le _
  have hnorm_dvd : Ideal.absNorm (𝔓 ^ s) ∣
      Ideal.absNorm (Ideal.span {(e : 𝓞 L)}) :=
    Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hdvd)
  have hpow : Ideal.absNorm (𝔓 ^ s) = (Ideal.absNorm 𝔓) ^ s :=
    map_pow Ideal.absNorm 𝔓 s
  have h𝔓norm : 2 ≤ Ideal.absNorm 𝔓 := by
    have h0 : Ideal.absNorm 𝔓 ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]; exact h𝔓0
    have h1 : Ideal.absNorm 𝔓 ≠ 1 := by
      rw [Ne, Ideal.absNorm_eq_one_iff]
      exact (inferInstance : 𝔓.IsPrime).ne_top
    omega
  have hfr : Module.finrank ℚ L = 2 * n := by
    rw [← Module.finrank_mul_finrank ℚ BSD_K43 L, BSD_CN43_finrank]
  have hnorm_span : Ideal.absNorm (Ideal.span {(e : 𝓞 L)}) = e ^ (2 * n) := by
    rw [Ideal.absNorm_span_singleton]
    have hnorm : Algebra.norm ℤ (e : 𝓞 L) = (e : ℤ) ^ (2 * n) := by
      have h1 : (e : 𝓞 L) = algebraMap ℤ (𝓞 L) (e : ℤ) := by push_cast; ring
      rw [h1, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, hfr]
    rw [hnorm, Int.natAbs_pow, Int.natAbs_natCast]
  have h2s : (2 : ℕ) ^ s ≤ (Ideal.absNorm 𝔓) ^ s :=
    Nat.pow_le_pow_left h𝔓norm s
  have hsle : s ≤ (2 : ℕ) ^ s := Nat.lt_two_pow_self.le
  have hpos : 0 < Ideal.absNorm (Ideal.span {(e : 𝓞 L)}) := by
    rw [hnorm_span]
    exact Nat.pow_pos (Nat.pos_of_ne_zero he0)
  have hle : (Ideal.absNorm 𝔓) ^ s ≤ e ^ (2 * n) := by
    rw [← hpow, ← hnorm_span]
    exact Nat.le_of_dvd hpos hnorm_dvd
  exact le_trans hsle (le_trans h2s (le_trans hle
    (Nat.pow_le_pow_left he_le (2 * n))))

/-- **Per-prime bound in `S` (C5 §3 assembled).** The
`𝔭`-exponent of the relative discriminant ideal is at most
`n * (n * (n + n ^ (2n)))`, `n = [L : K]`. -/
theorem BSD_H3A_factorization_discrIdeal_le [IsGalois BSD_K43 L]
    (c : Module.Basis κ BSD_K43 L) (hc : ∀ i, IsIntegral (𝓞 BSD_K43) (c i))
    (hspan : Submodule.span (𝓞 BSD_K43) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 BSD_K43))
    {𝔭 : Ideal (𝓞 BSD_K43)} (h𝔭 : 𝔭.IsPrime) (h𝔭0 : 𝔭 ≠ ⊥) :
    factorization (BSD_A1_discrIdeal c hc) 𝔭 ≤
      Module.finrank BSD_K43 L * (Module.finrank BSD_K43 L *
        (Module.finrank BSD_K43 L +
          Module.finrank BSD_K43 L ^ (2 * Module.finrank BSD_K43 L))) := by
  haveI : 𝔭.IsMaximal := h𝔭.isMaximal h𝔭0
  haveI : Module.Free (𝓞 BSD_K43) (𝓞 L) := BSD_D_moduleFree
  haveI : Module.Finite (𝓞 BSD_K43) (𝓞 L) := BSD_D_moduleFinite
  set n := Module.finrank BSD_K43 L with hn
  refine le_trans (BSD_C5_factorization_discrIdeal_le c hc hspan h𝔭0) ?_
  have hterm : ∀ 𝔓 ∈ BSD_T1_primesAbove 𝔭,
      Ideal.inertiaDeg' 𝔭 𝔓 * ((Ideal.ramificationIdx' 𝔭 𝔓 - 1) +
        factorization (Ideal.span {(Ideal.ramificationIdx' 𝔭 𝔓 : 𝓞 L)}) 𝔓)
        ≤ n * (n + n ^ (2 * n)) := by
    intro 𝔓 h𝔓
    obtain ⟨h𝔓prime, h𝔓0, h𝔓𝔭⟩ := (BSD_T1_mem_primesAbove inferInstance h𝔭0).mp h𝔓
    haveI : 𝔓.IsPrime := h𝔓prime
    have hunder : 𝔓.under (𝓞 BSD_K43) = 𝔭 := h𝔓𝔭
    have hf : Ideal.inertiaDeg' 𝔭 𝔓 ≤ n := BSD_H3A_inertiaDeg_le h𝔭0 hunder
    have he : Ideal.ramificationIdx' 𝔭 𝔓 ≤ n := BSD_H3A_ramificationIdx_le hunder
    have hs : factorization (Ideal.span {(Ideal.ramificationIdx' 𝔭 𝔓 : 𝓞 L)}) 𝔓
        ≤ n ^ (2 * n) := BSD_H3A_s_bound h𝔭0 h𝔓0 h𝔓𝔭
    exact Nat.mul_le_mul hf (Nat.add_le_add (le_trans (Nat.sub_le _ _) he) hs)
  calc ∑ 𝔓 ∈ BSD_T1_primesAbove 𝔭,
        Ideal.inertiaDeg' 𝔭 𝔓 * ((Ideal.ramificationIdx' 𝔭 𝔓 - 1) +
          factorization (Ideal.span {(Ideal.ramificationIdx' 𝔭 𝔓 : 𝓞 L)}) 𝔓)
      ≤ ∑ 𝔓 ∈ BSD_T1_primesAbove 𝔭, n * (n + n ^ (2 * n)) :=
        Finset.sum_le_sum hterm
    _ = (BSD_T1_primesAbove 𝔭).card * (n * (n + n ^ (2 * n))) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    _ ≤ n * (n * (n + n ^ (2 * n))) := by
        refine Nat.mul_le_mul ?_ (le_refl _)
        refine le_trans (Finset.card_le_card ?_)
          (Ideal.card_primesOverFinset_le_finrank (𝓞 L) BSD_K43 L h𝔭0)
        intro 𝔓 h𝔓
        obtain ⟨h𝔓prime, h𝔓0, h𝔓𝔭⟩ :=
          (BSD_T1_mem_primesAbove inferInstance h𝔭0).mp h𝔓
        haveI : 𝔓.IsPrime := h𝔓prime
        have hunder : 𝔓.under (𝓞 BSD_K43) = 𝔭 := h𝔓𝔭
        haveI : 𝔓.LiesOver 𝔭 := ⟨hunder.symm⟩
        exact (IsDedekindDomain.mem_primesOverFinset_iff h𝔭0 (𝓞 L)).mpr
          ⟨h𝔓prime, inferInstance⟩

/-- **Global bound on `absNorm` of the discriminant ideal.**
Given the per-prime bound `B` inside `S` and vanishing outside
`S` (B5 §5b, from the socket's unramifiedness), the absolute
norm of the relative discriminant ideal is at most
`(∏_{𝔭 ∈ S} (absNorm 𝔭 + 1)) ^ B`. -/
theorem BSD_H3A_absNorm_discrIdeal_le [IsGalois BSD_K43 L]
    (c : Module.Basis κ BSD_K43 L) (hc : ∀ i, IsIntegral (𝓞 BSD_K43) (c i))
    (hspan : Submodule.span (𝓞 BSD_K43) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 BSD_K43))
    (S : Finset (Ideal (𝓞 BSD_K43))) (B : ℕ)
    (hB : ∀ 𝔭 ∈ S, 𝔭.IsPrime → 𝔭 ≠ ⊥ →
      factorization (BSD_A1_discrIdeal c hc) 𝔭 ≤ B)
    (hunram : ∀ 𝔭, 𝔭.IsPrime → 𝔭 ≠ ⊥ → 𝔭 ∉ S →
      ∀ 𝔓 ∈ BSD_T1_primesAbove (K := BSD_K43) (L := L) 𝔭,
        Ideal.ramificationIdx' 𝔭 𝔓 = 1) :
    Ideal.absNorm (BSD_A1_discrIdeal c hc) ≤
      (∏ 𝔭 ∈ S, (Ideal.absNorm 𝔭 + 1)) ^ B := by
  classical
  haveI : Module.Free (𝓞 BSD_K43) (𝓞 L) := BSD_D_moduleFree
  haveI : Module.Finite (𝓞 BSD_K43) (𝓞 L) := BSD_D_moduleFinite
  have hzero : ∀ 𝔭, 𝔭.IsPrime → 𝔭 ≠ ⊥ → 𝔭 ∉ S →
      factorization (BSD_A1_discrIdeal c hc) 𝔭 = 0 := by
    intro 𝔭 h𝔭 h𝔭0 h𝔭S
    haveI : 𝔭.IsMaximal := h𝔭.isMaximal h𝔭0
    exact BSD_B5_factorization_discrIdeal_eq_zero c hc hspan 𝔭 h𝔭0
      (hunram 𝔭 h𝔭 h𝔭0 h𝔭S)
  set S' := S.filter (fun 𝔭 => 𝔭.IsPrime ∧ 𝔭 ≠ ⊥) with hS'
  have hne : ∀ 𝔭 ∈ S', 𝔭 ^ B ≠ ⊥ := by
    intro 𝔭 h𝔭
    have h0 := (Finset.mem_filter.mp h𝔭).2.2
    simpa only [Ideal.zero_eq_bot] using
      pow_ne_zero B (show 𝔭 ≠ 0 by simpa only [Ideal.zero_eq_bot] using h0)
  have hprod0 : (∏ 𝔭 ∈ S', 𝔭 ^ B) ≠ ⊥ := by
    have h0 : (∏ 𝔭 ∈ S', 𝔭 ^ B) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun 𝔭 h𝔭 => by
        simpa only [Ideal.zero_eq_bot] using hne 𝔭 h𝔭)
    simpa only [Ideal.zero_eq_bot] using h0
  have hdvd : BSD_A1_discrIdeal c hc ∣ ∏ 𝔭 ∈ S', 𝔭 ^ B := by
    rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        (by simpa only [Ideal.zero_eq_bot] using BSD_B1_discrIdeal_ne_bot c hc)
        (by simpa only [Ideal.zero_eq_bot] using hprod0),
      Multiset.le_iff_count]
    intro 𝔔
    have hprod := BSD_T4_factorization_prod_apply S' (fun 𝔭 => 𝔭 ^ B) 𝔔 hne
    rw [← factorization_eq_count, ← factorization_eq_count, hprod]
    by_cases h𝔔 : 𝔔 ∈ S'
    · obtain ⟨h𝔔S, h𝔔prime, h𝔔0⟩ := Finset.mem_filter.mp h𝔔
      have hsum : ∑ 𝔭 ∈ S', factorization (𝔭 ^ B) 𝔔 = B := by
        refine (Finset.sum_eq_single 𝔔 ?_ ?_).trans ?_
        · intro 𝔭 h𝔭 hne'
          rw [factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            BSD_H3A_factorization_eq_zero_of_ne
              (Finset.mem_filter.mp h𝔭).2.1 (Finset.mem_filter.mp h𝔭).2.2
              (Ne.symm hne'), mul_zero]
        · intro h; exact absurd h𝔔 h
        · rw [factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            BSD_H3A_factorization_self h𝔔prime h𝔔0, mul_one]
      rw [hsum]
      exact hB 𝔔 h𝔔S h𝔔prime h𝔔0
    · have h0 : factorization (BSD_A1_discrIdeal c hc) 𝔔 = 0 := by
        by_cases h𝔔p : 𝔔.IsPrime ∧ 𝔔 ≠ ⊥
        · exact hzero 𝔔 h𝔔p.1 h𝔔p.2
            (fun h => h𝔔 (Finset.mem_filter.mpr ⟨h, h𝔔p⟩))
        · push_neg at h𝔔p
          by_cases h𝔔0 : 𝔔 = ⊥
          · subst h𝔔0
            exact BSD_H3A_factorization_eq_zero_of_not_prime
              (BSD_B1_discrIdeal_ne_bot c hc)
              (fun hp => hp.ne_zero Ideal.zero_eq_bot.symm)
          · exact BSD_H3A_factorization_eq_zero_of_not_prime
              (BSD_B1_discrIdeal_ne_bot c hc)
              (fun hp => h𝔔0 (h𝔔p (Ideal.isPrime_of_prime hp)))
      rw [h0]
      exact Nat.zero_le _
  obtain ⟨C, hC⟩ := hdvd
  have hC0 : C ≠ ⊥ := by
    intro h
    rw [h] at hC
    simp at hC
    exact hprod0 hC
  have hnorm : Ideal.absNorm (∏ 𝔭 ∈ S', 𝔭 ^ B) =
      ∏ 𝔭 ∈ S', (Ideal.absNorm 𝔭) ^ B := by
    rw [map_prod Ideal.absNorm (fun 𝔭 => 𝔭 ^ B) S']
    exact Finset.prod_congr rfl (fun 𝔭 _ => map_pow Ideal.absNorm 𝔭 B)
  have hle1 : Ideal.absNorm (BSD_A1_discrIdeal c hc) ≤
      Ideal.absNorm (∏ 𝔭 ∈ S', 𝔭 ^ B) := by
    rw [hC, map_mul]
    have h1 : 1 ≤ Ideal.absNorm C :=
      Nat.pos_of_ne_zero (by
        rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hC0)
    calc Ideal.absNorm (BSD_A1_discrIdeal c hc)
        = Ideal.absNorm (BSD_A1_discrIdeal c hc) * 1 := (mul_one _).symm
      _ ≤ Ideal.absNorm (BSD_A1_discrIdeal c hc) * Ideal.absNorm C :=
          Nat.mul_le_mul_left _ h1
  refine le_trans hle1 (le_trans (le_of_eq hnorm) ?_)
  calc ∏ 𝔭 ∈ S', (Ideal.absNorm 𝔭) ^ B
      ≤ ∏ 𝔭 ∈ S', (Ideal.absNorm 𝔭 + 1) ^ B :=
        Finset.prod_le_prod' (fun 𝔭 _ => Nat.pow_le_pow_left (Nat.le_succ _) B)
    _ ≤ ∏ 𝔭 ∈ S, (Ideal.absNorm 𝔭 + 1) ^ B :=
        Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
          (fun 𝔭 _ _ => Nat.one_le_pow B _ (Nat.succ_pos _))
    _ = (∏ 𝔭 ∈ S, (Ideal.absNorm 𝔭 + 1)) ^ B :=
        Finset.prod_pow S B (fun 𝔭 => Ideal.absNorm 𝔭 + 1)

/-- **Discriminant tower identity for the package basis.**
`discr_ℚ L = (discr K) ^ [L:K] · N_{K/ℚ}(discr_K c)`, assembled
from H2 and the identification of the product basis with the
localisation of the ℤ-basis `(integralBasis K).smulTower b`. -/
theorem BSD_H3A_discr_eq (b : Module.Basis κ (𝓞 BSD_K43) (𝓞 L))
    (c : Module.Basis κ BSD_K43 L)
    (hb : c = b.localizationLocalization BSD_K43 ((𝓞 BSD_K43)⁰) L) :
    (NumberField.discr L : ℚ) =
      (NumberField.discr BSD_K43 : ℚ) ^ Module.finrank BSD_K43 L *
        Algebra.norm ℚ (Algebra.discr BSD_K43 ⇑c) := by
  classical
  set bZ : Module.Basis (Module.Free.ChooseBasisIndex ℤ (𝓞 BSD_K43) × κ)
      ℤ (𝓞 L) := (NumberField.RingOfIntegers.basis BSD_K43).smulTower b with hbZ
  have hloc : (NumberField.discr L : ℚ) =
      Algebra.discr ℚ ⇑(bZ.localizationLocalization ℚ ℤ⁰ L) := by
    rw [Algebra.discr_localizationLocalization (R := ℤ) (M := ℤ⁰) (Sₘ := L) bZ,
      NumberField.discr_eq_discr L bZ]
    simp
  have hfam : ⇑(bZ.localizationLocalization ℚ ℤ⁰ L) =
      ⇑((NumberField.integralBasis BSD_K43).smulTower c) := by
    funext ij
    obtain ⟨i, j⟩ := ij
    rw [hb, hbZ]
    simp only [Module.Basis.localizationLocalization_apply,
      NumberField.integralBasis_apply, Module.Basis.smulTower_apply,
      Algebra.smul_def, map_mul]
    rw [← IsScalarTower.algebraMap_apply (𝓞 BSD_K43) (𝓞 L) L,
      ← IsScalarTower.algebraMap_apply (𝓞 BSD_K43) BSD_K43 L]
  rw [hloc, hfam]
  exact BSD_H2_discr_tower_numberField c

/-- **Numeric discriminant bound.** From a bound `T` on the
absolute norm of the relative discriminant ideal, via H2 and
A3 §3b: `|discr_ℚ L| ≤ 43 ^ [L:K] · T`. -/
theorem BSD_H3A_discr_abs_le [IsGalois BSD_K43 L]
    (b : Module.Basis κ (𝓞 BSD_K43) (𝓞 L))
    (c : Module.Basis κ BSD_K43 L)
    (hc : ∀ i, IsIntegral (𝓞 BSD_K43) (c i))
    (hb : c = b.localizationLocalization BSD_K43 ((𝓞 BSD_K43)⁰) L)
    (T : ℕ) (habs : Ideal.absNorm (BSD_A1_discrIdeal c hc) ≤ T) :
    |(NumberField.discr L : ℚ)| ≤
      (43 : ℚ) ^ Module.finrank BSD_K43 L * (T : ℚ) := by
  have hdisc : (NumberField.discr L : ℚ) =
      (-43 : ℚ) ^ Module.finrank BSD_K43 L *
        Algebra.norm ℚ (Algebra.discr BSD_K43 ⇑c) := by
    rw [BSD_H3A_discr_eq b c hb, BSD_CN43_discr]
    norm_num
  have hA3 : (Ideal.absNorm (BSD_A1_discrIdeal c hc) : ℚ) =
      |Algebra.norm ℚ (Algebra.discr BSD_K43 ⇑c)| :=
    BSD_A3_absNorm_discrIdeal c hc
  rw [hdisc, abs_mul, abs_pow]
  have h43 : |(-43 : ℚ)| = (43 : ℚ) := by norm_num
  rw [h43, ← hA3]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact_mod_cast habs

/-- The ℚ-view of a `BSD_K43`-intermediate field of
`BSD_Kbar43`, as a ℚ-intermediate field of the same ambient
field (H1's consumption form). -/
noncomputable def BSD_H3A_toQ
    (L : {L : IntermediateField BSD_K43 BSD_Kbar43 //
      FiniteDimensional BSD_K43 L}) :
    {F : IntermediateField ℚ BSD_Kbar43 // FiniteDimensional ℚ F} :=
  letI : FiniteDimensional BSD_K43 L.1 := L.2
  ⟨L.1.restrictScalars ℚ, FiniteDimensional.trans ℚ BSD_K43 L.1⟩

/-- **H3, Galois consumer form — the assembly.** Finiteness of
the Galois intermediate fields of `BSD_Kbar43` over `BSD_K43`
of degree `≤ d` unramified outside `S`: the uniform bound
`|discr L| ≤ 43 ^ d · (∏_{𝔭 ∈ S} (absNorm 𝔭 + 1)) ^ B(d)`,
`B(d) = d · (d · (d + d ^ (2d)))`, fed into H1 at
`BSD_Kbar43`. This inhabits exactly the socket
`BSD_H3_hermite_galois_form`; the frozen HERMITE-K statement
is untouched. -/
theorem BSD_H3_hermite_galois_form_proved :
    BSD_H3_hermite_galois_form := by
  intro d S
  classical
  set M : ℕ := ∏ 𝔭 ∈ S, (Ideal.absNorm 𝔭 + 1) with hMdef
  set B : ℕ := d * (d * (d + d ^ (2 * d))) with hBdef
  set N : ℕ := 43 ^ d * M ^ B with hNdef
  have hfin : {F : {F : IntermediateField ℚ BSD_Kbar43 //
        FiniteDimensional ℚ F} |
      haveI : NumberField F := @NumberField.mk _ _ inferInstance F.prop
      |NumberField.discr F| ≤ N}.Finite :=
    NumberField.finite_of_discr_bdd BSD_Kbar43 N
  refine Set.Finite.of_finite_image (f := BSD_H3A_toQ) (hfin.subset ?_) ?_
  · rintro _ ⟨L, hL, rfl⟩
    obtain ⟨hfin_le, hgal, hunram⟩ := hL
    haveI : FiniteDimensional BSD_K43 L.1 := L.2
    haveI : NumberField L.1 :=
      @NumberField.mk _ _ inferInstance (FiniteDimensional.trans ℚ BSD_K43 L.1)
    haveI : IsGalois BSD_K43 L.1 := hgal
    show |NumberField.discr L.1| ≤ N
    obtain ⟨κ, hκF, hκEq, b, c, hb, hc, hspan⟩ := BSD_H3A_package (L := L.1)
    haveI : Fintype κ := hκF
    haveI : DecidableEq κ := hκEq
    set n := Module.finrank BSD_K43 L.1 with hn
    have hn1 : 1 ≤ n := Module.finrank_pos
    have hnd : n ≤ d := hfin_le
    have hpow : n ^ (2 * n) ≤ d ^ (2 * d) :=
      le_trans (Nat.pow_le_pow_left hnd (2 * n))
        (Nat.pow_le_pow_right (by omega) (by omega))
    have hBn : ∀ 𝔭 ∈ S, 𝔭.IsPrime → 𝔭 ≠ ⊥ →
        factorization (BSD_A1_discrIdeal c hc) 𝔭 ≤ B := by
      intro 𝔭 h𝔭S h𝔭 h𝔭0
      refine le_trans (BSD_H3A_factorization_discrIdeal_le c hc hspan h𝔭 h𝔭0) ?_
      exact Nat.mul_le_mul hnd (Nat.mul_le_mul hnd (Nat.add_le_add hnd hpow))
    have hunram' : ∀ 𝔭, 𝔭.IsPrime → 𝔭 ≠ ⊥ → 𝔭 ∉ S →
        ∀ 𝔓 ∈ BSD_T1_primesAbove (K := BSD_K43) (L := L.1) 𝔭,
          Ideal.ramificationIdx' 𝔭 𝔓 = 1 := by
      intro 𝔭 h𝔭 h𝔭0 h𝔭S 𝔓 h𝔓
      obtain ⟨h𝔓prime, h𝔓0, h𝔓𝔭⟩ :=
        (BSD_T1_mem_primesAbove (h𝔭.isMaximal h𝔭0) h𝔭0).mp h𝔓
      haveI : 𝔓.IsPrime := h𝔓prime
      have hunder : 𝔓.under (𝓞 BSD_K43) = 𝔭 := h𝔓𝔭
      haveI : 𝔓.LiesOver 𝔭 := ⟨hunder.symm⟩
      have h1 : Ideal.ramificationIdx 𝔓 (𝓞 BSD_K43) = 1 :=
        hunram 𝔭 h𝔭 h𝔭0 h𝔭S 𝔓 h𝔓prime h𝔓0 h𝔓𝔭
      rw [Ideal.ramificationIdx'_eq_ramificationIdx 𝔭 𝔓 h𝔭0]
      exact h1
    have habs : Ideal.absNorm (BSD_A1_discrIdeal c hc) ≤ M ^ B :=
      BSD_H3A_absNorm_discrIdeal_le c hc hspan S B hBn hunram'
    have hdisc : |(NumberField.discr L.1 : ℚ)| ≤
        (43 : ℚ) ^ n * ((M ^ B : ℕ) : ℚ) :=
      BSD_H3A_discr_abs_le b c hc hb (M ^ B) habs
    have hQ : ((|NumberField.discr L.1| : ℤ) : ℚ) ≤ (N : ℚ) := by
      rw [show ((|NumberField.discr L.1| : ℤ) : ℚ) =
        |(NumberField.discr L.1 : ℚ)| from Int.cast_abs]
      have h43 : (43 : ℚ) ^ n ≤ (43 : ℚ) ^ d :=
        pow_le_pow_right₀ (by norm_num) hnd
      have hle : (43 : ℚ) ^ n * ((M ^ B : ℕ) : ℚ) ≤
          (43 : ℚ) ^ d * ((M ^ B : ℕ) : ℚ) :=
        mul_le_mul_of_nonneg_right h43 (by positivity)
      refine le_trans hdisc (le_trans hle ?_)
      show (43 : ℚ) ^ d * ((M ^ B : ℕ) : ℚ) ≤ ((43 ^ d * M ^ B : ℕ) : ℚ)
      push_cast
      exact le_refl _
    exact_mod_cast hQ
  · intro L₁ _ L₂ _ h
    have h12 : L₁.1.restrictScalars ℚ = L₂.1.restrictScalars ℚ :=
      congrArg (fun x => x.1) h
    exact Subtype.ext (IntermediateField.restrictScalars_injective ℚ h12)

end Towers.BSD
