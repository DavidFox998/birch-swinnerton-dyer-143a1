import Towers.BSD.BSD_SchaeferBplusG1
import Towers.BSD.BSD_SchaeferNormFormula
import Towers.BSD.BSD_SchaeferE2TransferEval
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.RingTheory.RamificationInertia.Ramification

namespace Towers.BSD

/-! # (B+) G3 brick: the leg-of-norm evaluation

The pinned leg of a norm from a finite intermediate
field `M` of `ℚ̄` over the embedded `L`: for a place
`𝔯` of `L` with pin `π`, the leg of the class of the
norm of `z : Mˣ` is the sum over the primes `𝔓` of
`𝓞_M` above the transported prime `𝔭T` of the
ramification-weighted leg of `z` at `𝔓` plus the
valuation-weighted pinned leg of the norm of an
isolated uniformizer at `𝔓`
(`BSD_legPin_normOf_Q`), with its transfer
instance (`BSD_legPin_transferComp_Q`).

The brick is hypothesis-free arithmetic: no
S-unit generation hypothesis, no (hγ), no
(A10)-at-cut, no (BRIDGE) is consumed.  The leg
term carries the ramification index `e_𝔓`, not the
inertia degree; the `ω`-term (the pinned leg of the
norm of the isolated uniformizer) is load-bearing
at ramified primes.

Model-internal.  No finiteness / Sel² = 0 /
Ш[2] = 0 claim. -/

open scoped Classical

section DedekindHelpers

variable {N : IntermediateField ℚ BSD_KbarQ}
  [FiniteDimensional ℚ ↥N]

/-- A nonzero prime of `𝓞_N`, as a height-one
    spectrum element. -/
noncomputable def BSD_heightOneOfPrimeOf_Q
    {𝔓 : Ideal (BSD_OLOf_Q N)} (h𝔓 : 𝔓.IsPrime)
    (h𝔓0 : 𝔓 ≠ ⊥) :
    IsDedekindDomain.HeightOneSpectrum (BSD_OLOf_Q N) :=
  ⟨𝔓, h𝔓, h𝔓0⟩

/-- Factorization at a nonzero prime of `𝓞_N`, as a
    multiplicity. -/
theorem BSD_factorizationOf_eq_multiplicity_Q
    {𝔓 : Ideal (BSD_OLOf_Q N)} (h𝔓 : 𝔓.IsPrime)
    (h𝔓0 : 𝔓 ≠ ⊥) {I : Ideal (BSD_OLOf_Q N)}
    (hI : I ≠ ⊥) :
    factorization I 𝔓 = multiplicity 𝔓 I :=
  IsDedekindDomain.HeightOneSpectrum.factorization_eq_multiplicity
    hI (BSD_heightOneOfPrimeOf_Q h𝔓 h𝔓0)

/-- `n ≤` the factorization at a nonzero prime of
    `𝓞_N` iff the `n`-th power of the prime divides
    the ideal. -/
theorem BSD_le_factorizationOf_iff_Q
    {𝔓 : Ideal (BSD_OLOf_Q N)} (h𝔓 : 𝔓.IsPrime)
    (h𝔓0 : 𝔓 ≠ ⊥) {I : Ideal (BSD_OLOf_Q N)}
    (hI : I ≠ ⊥) (n : ℕ) :
    n ≤ factorization I 𝔓 ↔ 𝔓 ^ n ∣ I := by
  rw [BSD_factorizationOf_eq_multiplicity_Q h𝔓 h𝔓0 hI]
  exact ((Ideal.finiteMultiplicity h𝔓.ne_top
    hI).pow_dvd_iff_le_multiplicity).symm

/-- An ideal in the support of a factorization in
    `𝓞_N` is prime and nonzero. -/
theorem BSD_prime_of_mem_factorization_supportOf_Q
    {I 𝔓 : Ideal (BSD_OLOf_Q N)}
    (h𝔓 : 𝔓 ∈ (factorization I).support) :
    Prime 𝔓 ∧ 𝔓 ≠ ⊥ := by
  have hmem : 𝔓 ∈ UniqueFactorizationMonoid.normalizedFactors I := by
    rw [support_factorization] at h𝔓
    exact Multiset.mem_toFinset.mp h𝔓
  have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor
    𝔓 hmem
  exact ⟨UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr,
    hirr.ne_zero⟩

/-- Two nonzero ideals of `𝓞_N` with the same
    multiplicity at every height-one prime are
    equal. -/
theorem BSD_ideal_eq_of_multiplicity_eqOf_Q
    {I J : Ideal (BSD_OLOf_Q N)} (hI : I ≠ ⊥)
    (hJ : J ≠ ⊥)
    (h : ∀ q : IsDedekindDomain.HeightOneSpectrum
        (BSD_OLOf_Q N),
      multiplicity q.asIdeal I
        = multiplicity q.asIdeal J) : I = J := by
  have hfun : (fun q : IsDedekindDomain.HeightOneSpectrum
        (BSD_OLOf_Q N) => q.asIdeal ^ multiplicity q.asIdeal I)
      = (fun q : IsDedekindDomain.HeightOneSpectrum
        (BSD_OLOf_Q N) => q.asIdeal ^ multiplicity q.asIdeal J) :=
    funext fun q => by rw [h q]
  rw [← Ideal.finprod_heightOneSpectrum_pow_multiplicity hI,
    ← Ideal.finprod_heightOneSpectrum_pow_multiplicity hJ, hfun]

/-- An ideal `I` of `𝓞_N` is contained in `J` if
    the multiplicity of `J` is at most that of `I`
    at every height-one prime. -/
theorem BSD_ideal_le_of_multiplicity_leOf_Q
    {I J : Ideal (BSD_OLOf_Q N)} (hI : I ≠ ⊥)
    (hJ : J ≠ ⊥)
    (h : ∀ q : IsDedekindDomain.HeightOneSpectrum
        (BSD_OLOf_Q N),
      multiplicity q.asIdeal J
        ≤ multiplicity q.asIdeal I) : I ≤ J := by
  have hsup : I ⊔ J = J := by
    refine BSD_ideal_eq_of_multiplicity_eqOf_Q ?_ hJ ?_
    · intro hbot
      exact hI (le_bot_iff.mp (hbot ▸ le_sup_left))
    · intro q
      rw [IsDedekindDomain.HeightOneSpectrum.multiplicity_sup q hI hJ]
      exact min_eq_right (h q)
  exact hsup ▸ le_sup_left

/-- A product of nonzero ideals of `𝓞_N` is
    nonzero. -/
theorem BSD_finset_prod_ne_botOf_Q
    (s : Finset (Ideal (BSD_OLOf_Q N)))
    (f : Ideal (BSD_OLOf_Q N) → Ideal (BSD_OLOf_Q N))
    (hf : ∀ 𝔓 ∈ s, f 𝔓 ≠ ⊥) :
    ∏ 𝔓 ∈ s, f 𝔓 ≠ ⊥ := by
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty]
    exact ne_of_eq_of_ne Ideal.one_eq_top top_ne_bot
  | insert a s has ih =>
    rw [Finset.prod_insert has]
    obtain ⟨x, hxf, hx0⟩ : ∃ x : BSD_OLOf_Q N, x ∈ f a ∧ x ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hf a (Finset.mem_insert_self a s)
        ((Submodule.eq_bot_iff _).mpr hc)
    obtain ⟨y, hyf, hy0⟩ : ∃ y : BSD_OLOf_Q N,
        y ∈ ∏ 𝔓 ∈ s, f 𝔓 ∧ y ≠ 0 := by
      by_contra hc
      push Not at hc
      exact ih (fun 𝔓 h𝔓 => hf 𝔓 (Finset.mem_insert_of_mem h𝔓))
        ((Submodule.eq_bot_iff _).mpr hc)
    exact fun hbot => mul_ne_zero hx0 hy0
      (Ideal.mem_bot.mp (hbot ▸ Ideal.mul_mem_mul hxf hyf))

end DedekindHelpers

section UnitRepOf

variable {N : IntermediateField ℚ BSD_KbarQ}
  [FiniteDimensional ℚ ↥N]

/-- Denominator-clearing at a finite set of primes
    of `𝓞_N` simultaneously: a unit of `N` of
    valuation `0` at every prime of the finite set
    `T` is a quotient `z / b` with `z, b ∈ 𝓞_N`
    both outside every prime of `T`.  The mirror of
    `BSD_exists_unitRep_Q` with the single
    contracted prime replaced by the finite set
    `T`; the correction ideal `J` is prime to every
    member of `T` because the two presentation
    factorizations agree there. -/
theorem BSD_exists_unitRepOf_Q
    (T : Finset (Ideal (BSD_OLOf_Q N)))
    (hT : ∀ 𝔓 ∈ T, 𝔓.IsPrime ∧ 𝔓 ≠ ⊥)
    (u : (↥N)ˣ)
    (hu : ∀ 𝔓 ∈ T, BSD_valuationFracOf_Q N 𝔓 u = 0) :
    ∃ z b : BSD_OLOf_Q N, z ≠ 0 ∧ b ≠ 0
      ∧ (∀ 𝔓 ∈ T, z ∉ 𝔓 ∧ b ∉ 𝔓)
      ∧ (u : ↥N) = (z : ↥N) / (b : ↥N) := by
  classical
  obtain ⟨hp₂, hp⟩ := BSD_presentationOf_spec_Q N u
  set z₁ := (BSD_presentationOf_Q N u).1 with hz₁def
  set z₂ := (BSD_presentationOf_Q N u).2 with hz₂def
  have hz₁ : z₁ ≠ 0 := BSD_presentationOf_fst_ne_zero_Q N u
  have hz₂ : z₂ ≠ 0 := hp₂
  have hpres : (u : ↥N) = (z₁ : ↥N) / (z₂ : ↥N) := hp
  have hspan₁ : Ideal.span {z₁} ≠ ⊥ :=
    fun h => hz₁ (Ideal.span_singleton_eq_bot.mp h)
  have hspan₂ : Ideal.span {z₂} ≠ ⊥ :=
    fun h => hz₂ (Ideal.span_singleton_eq_bot.mp h)
  -- the two factorizations agree on `T`
  have hval : ∀ 𝔓 ∈ T,
      factorization (Ideal.span {z₁}) 𝔓
        = factorization (Ideal.span {z₂}) 𝔓 := by
    intro 𝔓 h𝔓
    have h := BSD_valuationFracOf_spec_Q N 𝔓 hz₂ hpres
    rw [hu 𝔓 h𝔓] at h
    have h2 : ((factorization (Ideal.span {z₁}) 𝔓 : ℤ))
        = (factorization (Ideal.span {z₂}) 𝔓 : ℤ) :=
      sub_eq_zero.mp h.symm
    exact_mod_cast h2
  -- empty `T` is the presentation itself
  rcases Finset.eq_empty_or_nonempty T with hTe | hTne
  · exact ⟨z₁, z₂, hz₁, hz₂, by simp [hTe], hpres⟩
  obtain ⟨𝔓star, h𝔓star⟩ := hTne
  set S : Finset (Ideal (BSD_OLOf_Q N)) :=
    (factorization (Ideal.span {z₁})).support
      ∪ (factorization (Ideal.span {z₂})).support with hS
  set J : Ideal (BSD_OLOf_Q N) := ∏ 𝔓 ∈ S, 𝔓
    ^ (factorization (Ideal.span {z₂}) 𝔓
      - factorization (Ideal.span {z₁}) 𝔓) with hJ
  have hF1 : ∀ 𝔓 ∈ S, Prime 𝔓 ∧ 𝔓 ≠ ⊥ := by
    intro 𝔓 h𝔓
    rw [hS, Finset.mem_union] at h𝔓
    rcases h𝔓 with h | h
    · exact BSD_prime_of_mem_factorization_supportOf_Q h
    · exact BSD_prime_of_mem_factorization_supportOf_Q h
  have hF2a : ∀ 𝔓 ∈ S, 𝔓 ^ (factorization (Ideal.span {z₂}) 𝔓
      - factorization (Ideal.span {z₁}) 𝔓) ≠ ⊥ := by
    intro 𝔓 h𝔓
    obtain ⟨-, h𝔓ne⟩ := hF1 𝔓 h𝔓
    by_cases he : (factorization (Ideal.span {z₂}) 𝔓
        - factorization (Ideal.span {z₁}) 𝔓) = 0
    · rw [he, pow_zero]
      exact ne_of_eq_of_ne Ideal.one_eq_top top_ne_bot
    · obtain ⟨x, hx𝔓, hx0⟩ : ∃ x : BSD_OLOf_Q N, x ∈ 𝔓 ∧ x ≠ 0 := by
        by_contra hc
        push Not at hc
        exact h𝔓ne ((Submodule.eq_bot_iff _).mpr hc)
      have hxe := Ideal.pow_mem_pow hx𝔓
        (factorization (Ideal.span {z₂}) 𝔓
          - factorization (Ideal.span {z₁}) 𝔓)
      exact fun hbot => pow_ne_zero _ hx0
        (Ideal.mem_bot.mp (hbot ▸ hxe))
  have hJne : J ≠ ⊥ := BSD_finset_prod_ne_botOf_Q S _ hF2a
  -- no prime of `T` divides `J`
  have hnotdvd : ∀ 𝔓₀ ∈ T, ¬ (𝔓₀ ∣ J) := by
    intro 𝔓₀ h𝔓₀T hdvd
    obtain ⟨h𝔓₀prime, h𝔓₀bot⟩ := hT 𝔓₀ h𝔓₀T
    have hle : J ≤ 𝔓₀ := Ideal.dvd_iff_le.mp hdvd
    rw [hJ] at hle
    obtain ⟨𝔓, h𝔓S, h𝔓le⟩ := h𝔓₀prime.prod_le.mp hle
    obtain ⟨h𝔓prime, h𝔓bot⟩ := hF1 𝔓 h𝔓S
    set e := factorization (Ideal.span {z₂}) 𝔓
      - factorization (Ideal.span {z₁}) 𝔓 with hedef
    have hpowne : 𝔓 ^ e ≠ ⊥ := hF2a 𝔓 h𝔓S
    have hdvd2 : 𝔓₀ ∣ 𝔓 ^ e := Ideal.dvd_iff_le.mpr h𝔓le
    rcases Nat.eq_zero_or_pos e with he | he
    · rw [he, pow_zero] at hdvd2
      exact h𝔓₀prime.ne_top (Ideal.isUnit_iff.mp
        (isUnit_of_dvd_one hdvd2))
    · have hge : 1 ≤ factorization (𝔓 ^ e) 𝔓₀ :=
        (BSD_le_factorizationOf_iff_Q h𝔓₀prime h𝔓₀bot
          hpowne 1).mpr (by rwa [pow_one])
      rw [factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hge
      have hf𝔓𝔓₀ : 1 ≤ factorization 𝔓 𝔓₀ := by
        rcases Nat.eq_zero_or_pos (factorization 𝔓 𝔓₀) with h0 | hpos
        · rw [h0, mul_zero] at hge
          exact absurd hge (by norm_num)
        · exact hpos
      have hcount : Multiset.count 𝔓₀
          (UniqueFactorizationMonoid.normalizedFactors 𝔓)
          = factorization 𝔓 𝔓₀ := (factorization_eq_count).symm
      have hmem : 𝔓₀
          ∈ UniqueFactorizationMonoid.normalizedFactors 𝔓 := by
        rw [← Multiset.count_pos, hcount]
        exact hf𝔓𝔓₀
      have hirr𝔓 : Irreducible 𝔓 :=
        UniqueFactorizationMonoid.irreducible_iff_prime.mpr h𝔓prime
      rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hirr𝔓]
        at hmem
      have h𝔓₀eq : 𝔓₀ = 𝔓 := by
        have h := Multiset.mem_singleton.mp hmem
        rwa [show normalize 𝔓 = 𝔓 by simp] at h
      subst h𝔓₀eq
      have hvv := hval 𝔓₀ h𝔓₀T
      omega
  have hfactJ : ∀ 𝔓₀ ∈ T, factorization J 𝔓₀ = 0 := by
    intro 𝔓₀ h𝔓₀T
    obtain ⟨h𝔓₀prime, h𝔓₀bot⟩ := hT 𝔓₀ h𝔓₀T
    by_contra hm
    have hd : 𝔓₀ ^ 1 ∣ J :=
      (BSD_le_factorizationOf_iff_Q h𝔓₀prime h𝔓₀bot
        hJne 1).mp (Nat.one_le_iff_ne_zero.mpr hm)
    rw [pow_one] at hd
    exact hnotdvd 𝔓₀ h𝔓₀T hd
  -- `J` is coprime to the product of the primes of `T`
  set P : Ideal (BSD_OLOf_Q N) := ∏ 𝔓 ∈ T, 𝔓 with hP
  have hcop : IsCoprime J P := by
    rw [Ideal.isCoprime_iff_add]
    by_contra hne
    have hne' : J + P ≠ ⊤ := by
      intro htop
      apply hne
      rw [Ideal.one_eq_top]
      exact htop
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (J + P) hne'
    have hPM : P ≤ M := le_trans le_sup_right hle
    have hJM : J ≤ M := le_trans le_sup_left hle
    rw [hP] at hPM
    obtain ⟨𝔓₀, h𝔓₀T, h𝔓₀M⟩ := hM.isPrime.prod_le.mp hPM
    obtain ⟨h𝔓₀prime, h𝔓₀bot⟩ := hT 𝔓₀ h𝔓₀T
    have hMeq : M = 𝔓₀ :=
      ((IsDedekindDomain.HeightOneSpectrum.isMaximal
        (BSD_heightOneOfPrimeOf_Q h𝔓₀prime h𝔓₀bot)).eq_of_le
        hM.ne_top h𝔓₀M).symm
    rw [hMeq] at hJM
    have hge : 1 ≤ factorization J 𝔓₀ :=
      (BSD_le_factorizationOf_iff_Q h𝔓₀prime h𝔓₀bot
        hJne 1).mpr (by
        rw [pow_one]
        exact Ideal.dvd_iff_le.mpr hJM)
    rw [hfactJ 𝔓₀ h𝔓₀T] at hge
    exact absurd hge (by norm_num)
  obtain ⟨b, hbJ, c, hcP, hbc⟩ := Ideal.isCoprime_iff_exists.mp hcop
  have hb0 : b ≠ 0 := by
    intro hb
    rw [hb, zero_add] at hbc
    have hc1 : c = 1 := hbc
    have hPle : P ≤ 𝔓star := Ideal.dvd_iff_le.mp
      (Finset.dvd_prod_of_mem (fun 𝔓 : Ideal (BSD_OLOf_Q N) => 𝔓)
        h𝔓star)
    have h1mem : (1 : BSD_OLOf_Q N) ∈ 𝔓star := hPle (hc1 ▸ hcP)
    exact (hT 𝔓star h𝔓star).1.ne_top
      ((Ideal.eq_top_iff_one _).mpr h1mem)
  have hbnot : ∀ 𝔓 ∈ T, b ∉ 𝔓 := by
    intro 𝔓 h𝔓T hb𝔓
    have hPle : P ≤ 𝔓 := Ideal.dvd_iff_le.mp
      (Finset.dvd_prod_of_mem (fun 𝔓 : Ideal (BSD_OLOf_Q N) => 𝔓) h𝔓T)
    have h1𝔓 : (1 : BSD_OLOf_Q N) ∈ 𝔓 := by
      rw [← hbc]
      exact Ideal.add_mem _ hb𝔓 (hPle hcP)
    exact (hT 𝔓 h𝔓T).1.ne_top ((Ideal.eq_top_iff_one _).mpr h1𝔓)
  have hspanb : Ideal.span {b} ≠ ⊥ :=
    fun h => hb0 (Ideal.span_singleton_eq_bot.mp h)
  have hJle : ∀ 𝔓 ∈ S, J ≤ 𝔓 ^ (factorization (Ideal.span {z₂}) 𝔓
      - factorization (Ideal.span {z₁}) 𝔓) :=
    fun 𝔓 h𝔓 => Ideal.dvd_iff_le.mp (Finset.dvd_prod_of_mem _ h𝔓)
  have hle : Ideal.span {b} * Ideal.span {z₁} ≤ Ideal.span {z₂} := by
    have hmulne : Ideal.span {b} * Ideal.span {z₁} ≠ ⊥ := by
      rw [Ideal.span_singleton_mul_span_singleton]
      exact fun h => (mul_ne_zero hb0 hz₁)
        (Ideal.span_singleton_eq_bot.mp h)
    apply BSD_ideal_le_of_multiplicity_leOf_Q hmulne hspan₂
    intro q
    have hmul : multiplicity q.asIdeal
          (Ideal.span {b} * Ideal.span {z₁})
        = multiplicity q.asIdeal (Ideal.span {b})
          + multiplicity q.asIdeal (Ideal.span {z₁}) := by
      rw [← IsDedekindDomain.HeightOneSpectrum.factorization_eq_multiplicity
            hmulne q,
        ← IsDedekindDomain.HeightOneSpectrum.factorization_eq_multiplicity
            hspanb q,
        ← IsDedekindDomain.HeightOneSpectrum.factorization_eq_multiplicity
            hspan₁ q,
        factorization_mul hspanb hspan₁, Finsupp.add_apply]
    rw [hmul,
      ← IsDedekindDomain.HeightOneSpectrum.factorization_eq_multiplicity
          hspanb q,
      ← IsDedekindDomain.HeightOneSpectrum.factorization_eq_multiplicity
          hspan₁ q,
      ← IsDedekindDomain.HeightOneSpectrum.factorization_eq_multiplicity
          hspan₂ q]
    by_cases hqS : q.asIdeal ∈ S
    · have heq : (factorization (Ideal.span {z₂}) q.asIdeal
          - factorization (Ideal.span {z₁}) q.asIdeal)
          ≤ factorization (Ideal.span {b}) q.asIdeal := by
        apply (BSD_le_factorizationOf_iff_Q q.isPrime q.ne_bot
          hspanb _).mpr
        apply Ideal.dvd_iff_le.mpr
        exact le_trans
          (Ideal.span_le.mpr
            (Set.singleton_subset_iff.mpr hbJ)) (hJle q.asIdeal hqS)
      omega
    · have hf0 : factorization (Ideal.span {z₂}) q.asIdeal = 0 := by
        by_contra hc
        apply hqS
        rw [hS, Finset.mem_union]
        exact Or.inr (Finsupp.mem_support_iff.mpr hc)
      omega
  obtain ⟨s, hs⟩ : z₂ ∣ b * z₁ := by
    have hmem : b * z₁ ∈ Ideal.span {z₂} :=
      hle (Ideal.mul_mem_mul
        (Ideal.subset_span (Set.mem_singleton b))
        (Ideal.subset_span (Set.mem_singleton z₁)))
    rwa [Ideal.mem_span_singleton] at hmem
  have hs0 : s ≠ 0 := by
    intro h
    apply mul_ne_zero hb0 hz₁
    rw [hs, h, mul_zero]
  have hsnot : ∀ 𝔓 ∈ T, s ∉ 𝔓 := by
    intro 𝔓 h𝔓T hs𝔓
    obtain ⟨h𝔓prime, h𝔓bot⟩ := hT 𝔓 h𝔓T
    have hspans : Ideal.span {s} ≠ ⊥ :=
      fun h => hs0 (Ideal.span_singleton_eq_bot.mp h)
    have hfactb : factorization (Ideal.span {b}) 𝔓 = 0 := by
      have hnd : ¬ (𝔓 ∣ Ideal.span {b}) :=
        fun hd => hbnot 𝔓 h𝔓T ((Ideal.span_singleton_le_iff_mem _).mp
          (Ideal.dvd_iff_le.mp hd))
      by_contra hm
      have hd : 𝔓 ^ 1 ∣ Ideal.span {b} :=
        (BSD_le_factorizationOf_iff_Q h𝔓prime h𝔓bot
          hspanb 1).mp (Nat.one_le_iff_ne_zero.mpr hm)
      rw [pow_one] at hd
      exact hnd hd
    have hfacts : 1 ≤ factorization (Ideal.span {s}) 𝔓 :=
      (BSD_le_factorizationOf_iff_Q h𝔓prime h𝔓bot hspans 1).mpr (by
        rw [pow_one]
        exact Ideal.dvd_iff_le.mpr
          ((Ideal.span_singleton_le_iff_mem _).mpr hs𝔓))
    have hfact : factorization (Ideal.span {z₂}) 𝔓
          + factorization (Ideal.span {s}) 𝔓
        = factorization (Ideal.span {b}) 𝔓
          + factorization (Ideal.span {z₁}) 𝔓 := by
      have hspan : Ideal.span {z₂} * Ideal.span {s}
          = Ideal.span {b} * Ideal.span {z₁} := by
        rw [Ideal.span_singleton_mul_span_singleton,
          Ideal.span_singleton_mul_span_singleton, hs]
      have h := congrArg (fun I : Ideal (BSD_OLOf_Q N) =>
        factorization I 𝔓) hspan
      rwa [factorization_mul hspan₂ hspans, Finsupp.add_apply,
        factorization_mul hspanb hspan₁, Finsupp.add_apply] at h
    have hvv := hval 𝔓 h𝔓T
    omega
  refine ⟨s, b, hs0, hb0,
    fun 𝔓 h𝔓 => ⟨hsnot 𝔓 h𝔓, hbnot 𝔓 h𝔓⟩, ?_⟩
  have hkey : (z₁ : ↥N) * (b : ↥N) = (z₂ : ↥N) * (s : ↥N) := by
    have h := congrArg (fun x : BSD_OLOf_Q N => (x : ↥N)) hs
    push_cast at h
    rw [mul_comm] at h
    exact h
  rw [hpres]
  show (z₁ : ↥N) / (z₂ : ↥N) = (s : ↥N) / (b : ↥N)
  field_simp [BSD_OLOf_coe_ne_zero_Q N hz₂,
    BSD_OLOf_coe_ne_zero_Q N hb0]
  linear_combination hkey

end UnitRepOf

section UnitPartOf

variable {N : IntermediateField ℚ BSD_KbarQ}
  [FiniteDimensional ℚ ↥N]

/-- The `𝔓`-valuation of the inverse unit. -/
theorem BSD_valuationFracOf_inv_Q (𝔓 : Ideal (BSD_OLOf_Q N))
    (u : (↥N)ˣ) :
    BSD_valuationFracOf_Q N 𝔓 u⁻¹
      = - BSD_valuationFracOf_Q N 𝔓 u := by
  have h := BSD_valuationFracOf_mul_Q N 𝔓 u u⁻¹
  rw [mul_inv_cancel, BSD_valuationFracOf_one_Q] at h
  omega

/-- The `𝔓`-valuation of an integral power. -/
theorem BSD_valuationFracOf_zpow_Q (𝔓 : Ideal (BSD_OLOf_Q N))
    (u : (↥N)ˣ) (k : ℤ) :
    BSD_valuationFracOf_Q N 𝔓 (u ^ k)
      = k * BSD_valuationFracOf_Q N 𝔓 u := by
  rcases k with n | n
  · rw [Int.ofNat_eq_coe, zpow_natCast,
      BSD_valuationFracOf_pow_Q]
  · rw [zpow_negSucc, BSD_valuationFracOf_inv_Q,
      BSD_valuationFracOf_pow_Q]
    have hns : (Int.negSucc n : ℤ) = -((n : ℤ) + 1) :=
      Int.negSucc_eq n
    rw [hns]
    simp only [Int.ofNat_eq_coe, Nat.cast_add, Nat.cast_one]
    ring

/-- The unit adjustment at a prime `𝔓` of `𝓞_N`
    against a uniformizer unit `π`: kill the
    `𝔓`-valuation of `z`. -/
noncomputable def BSD_unitAdjustOf_Q
    (𝔓 : Ideal (BSD_OLOf_Q N)) (π z : (↥N)ˣ) : (↥N)ˣ :=
  z * π ^ (-(BSD_valuationFracOf_Q N 𝔓 z))

/-- The adjusted unit has valuation `0` at `𝔓`. -/
theorem BSD_valuationFracOf_unitAdjustOf_Q
    (𝔓 : Ideal (BSD_OLOf_Q N)) (π z : (↥N)ˣ)
    (hπ : BSD_valuationFracOf_Q N 𝔓 π = 1) :
    BSD_valuationFracOf_Q N 𝔓 (BSD_unitAdjustOf_Q 𝔓 π z)
      = 0 := by
  rw [BSD_unitAdjustOf_Q, BSD_valuationFracOf_mul_Q,
    BSD_valuationFracOf_zpow_Q, hπ]
  ring

/-- The adjustment is the identity on valuation-`0`
    units. -/
theorem BSD_unitAdjustOf_eq_of_val_eq_zero_Q
    (𝔓 : Ideal (BSD_OLOf_Q N)) (π z : (↥N)ˣ)
    (hz : BSD_valuationFracOf_Q N 𝔓 z = 0) :
    BSD_unitAdjustOf_Q 𝔓 π z = z := by
  rw [BSD_unitAdjustOf_Q, hz]
  simp

end UnitPartOf

/-- The residue field at a maximal prime of `𝓞_N`
    is a field (the analogue for general primes of
    the contracted-prime instance in
    `BSD_SchaeferSplitCriterion`). -/
noncomputable instance BSD_quotientFieldOf_Q
    (N : IntermediateField ℚ BSD_KbarQ)
    [FiniteDimensional ℚ ↥N]
    (𝔓 : Ideal (BSD_OLOf_Q N)) [𝔓.IsMaximal] :
    Field (BSD_OLOf_Q N ⧸ 𝔓) := Ideal.Quotient.field 𝔓

section UnitPartOfM

variable {M : IntermediateField ↥BSD_Lfield_Q BSD_KbarQ}
  [FiniteDimensional ↥BSD_Lfield_Q ↥M]
  [FiniteDimensional ℚ ↥(M.restrictScalars ℚ)]

/-- A modular inverse exists for an element of
    `𝓞_N` outside a prime: some `c` with
    `b * c ≡ 1` modulo the prime. -/
theorem BSD_exists_modInvOf_Q
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ)))
    (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥)
    {b : BSD_OLOf_Q (M.restrictScalars ℚ)} (hb : b ∉ 𝔓) :
    ∃ c : BSD_OLOf_Q (M.restrictScalars ℚ), b * c - 1 ∈ 𝔓 := by
  classical
  have htop : Ideal.span {b} + 𝔓 = ⊤ := by
    by_contra hne
    obtain ⟨Mx, hMx, hle⟩ := Ideal.exists_le_maximal
      (Ideal.span {b} + 𝔓) hne
    have h𝔓Mx : 𝔓 ≤ Mx := le_trans le_sup_right hle
    have hMeq : Mx = 𝔓 :=
      ((IsDedekindDomain.HeightOneSpectrum.isMaximal
        ⟨𝔓, h𝔓, h𝔓0⟩).eq_of_le hMx.ne_top h𝔓Mx).symm
    have hbMx : b ∈ Mx :=
      hle (Submodule.mem_sup_left
        (Ideal.subset_span (Set.mem_singleton b)))
    rw [hMeq] at hbMx
    exact hb hbMx
  have hcop : IsCoprime (Ideal.span {b}) 𝔓 :=
    Ideal.isCoprime_iff_add.mpr (by
      rw [Ideal.one_eq_top]
      exact htop)
  obtain ⟨x, hx, y, hy, hxy⟩ := Ideal.isCoprime_iff_exists.mp hcop
  rw [Ideal.mem_span_singleton] at hx
  obtain ⟨c, hc⟩ := hx
  refine ⟨c, ?_⟩
  have h3 : b * c - 1 = -y := by
    rw [← hc]
    linear_combination hxy
  rw [h3]
  exact neg_mem hy

/-- The unit-part presentation of the adjusted
    unit at a prime `𝔓` of `𝓞_M`: numerator and
    denominator in `𝓞_M`, both outside `𝔓`. -/
theorem BSD_exists_unitPartRepOf_Q
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ)))
    (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥)
    (π : (↥M)ˣ)
    (hπ : BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓
      (BSD_unitRestrictScalars_Q π) = 1)
    (z : (↥M)ˣ) :
    ∃ z₀ b₀ : BSD_OLOf_Q (M.restrictScalars ℚ),
      z₀ ≠ 0 ∧ b₀ ≠ 0 ∧ z₀ ∉ 𝔓 ∧ b₀ ∉ 𝔓
      ∧ ((BSD_unitAdjustOf_Q 𝔓 (BSD_unitRestrictScalars_Q π)
            (BSD_unitRestrictScalars_Q z)
          : ↥(M.restrictScalars ℚ)))
        = (z₀ : ↥(M.restrictScalars ℚ))
          / (b₀ : ↥(M.restrictScalars ℚ)) := by
  obtain ⟨z₀, b₀, hz₀, hb₀, hmem, hrep⟩ :=
    BSD_exists_unitRepOf_Q {𝔓}
      (fun 𝔓' h𝔓' => by
        rw [Finset.mem_singleton] at h𝔓'
        exact h𝔓' ▸ ⟨h𝔓, h𝔓0⟩)
      (BSD_unitAdjustOf_Q 𝔓 (BSD_unitRestrictScalars_Q π)
        (BSD_unitRestrictScalars_Q z))
      (fun 𝔓' h𝔓' => by
        rw [Finset.mem_singleton] at h𝔓'
        exact h𝔓' ▸ BSD_valuationFracOf_unitAdjustOf_Q 𝔓
          (BSD_unitRestrictScalars_Q π)
          (BSD_unitRestrictScalars_Q z) hπ)
  exact ⟨z₀, b₀, hz₀, hb₀,
    (hmem 𝔓 (Finset.mem_singleton_self 𝔓)).1,
    (hmem 𝔓 (Finset.mem_singleton_self 𝔓)).2, hrep⟩

/-- The numerator of the unit-part presentation at
    `𝔓`. -/
noncomputable def BSD_unitPartOfZ_Q
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ)))
    (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥)
    (π : (↥M)ˣ)
    (hπ : BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓
      (BSD_unitRestrictScalars_Q π) = 1)
    (z : (↥M)ˣ) : BSD_OLOf_Q (M.restrictScalars ℚ) :=
  Classical.choose (BSD_exists_unitPartRepOf_Q 𝔓 h𝔓 h𝔓0 π hπ z)

/-- The denominator of the unit-part presentation
    at `𝔓`. -/
noncomputable def BSD_unitPartOfB_Q
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ)))
    (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥)
    (π : (↥M)ˣ)
    (hπ : BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓
      (BSD_unitRestrictScalars_Q π) = 1)
    (z : (↥M)ˣ) : BSD_OLOf_Q (M.restrictScalars ℚ) :=
  Classical.choose (Classical.choose_spec
    (BSD_exists_unitPartRepOf_Q 𝔓 h𝔓 h𝔓0 π hπ z))

/-- The presentation package of the unit part at
    `𝔓`. -/
theorem BSD_unitPartOf_spec_Q
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ)))
    (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥)
    (π : (↥M)ˣ)
    (hπ : BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓
      (BSD_unitRestrictScalars_Q π) = 1)
    (z : (↥M)ˣ) :
    BSD_unitPartOfZ_Q 𝔓 h𝔓 h𝔓0 π hπ z ≠ 0
      ∧ BSD_unitPartOfB_Q 𝔓 h𝔓 h𝔓0 π hπ z ≠ 0
      ∧ BSD_unitPartOfZ_Q 𝔓 h𝔓 h𝔓0 π hπ z ∉ 𝔓
      ∧ BSD_unitPartOfB_Q 𝔓 h𝔓 h𝔓0 π hπ z ∉ 𝔓
      ∧ ((BSD_unitAdjustOf_Q 𝔓 (BSD_unitRestrictScalars_Q π)
            (BSD_unitRestrictScalars_Q z)
          : ↥(M.restrictScalars ℚ)))
        = (BSD_unitPartOfZ_Q 𝔓 h𝔓 h𝔓0 π hπ z
            : ↥(M.restrictScalars ℚ))
          / (BSD_unitPartOfB_Q 𝔓 h𝔓 h𝔓0 π hπ z
            : ↥(M.restrictScalars ℚ)) :=
  Classical.choose_spec (Classical.choose_spec
    (BSD_exists_unitPartRepOf_Q 𝔓 h𝔓 h𝔓0 π hπ z))

/-- A modular inverse of the unit-part denominator
    at `𝔓`. -/
noncomputable def BSD_unitPartOfBinv_Q
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ)))
    (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥)
    (π : (↥M)ˣ)
    (hπ : BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓
      (BSD_unitRestrictScalars_Q π) = 1)
    (z : (↥M)ˣ) : BSD_OLOf_Q (M.restrictScalars ℚ) :=
  Classical.choose (BSD_exists_modInvOf_Q 𝔓 h𝔓 h𝔓0
    (BSD_unitPartOf_spec_Q 𝔓 h𝔓 h𝔓0 π hπ z).2.2.2.1)

/-- The modular-inverse specification:
    `B * Binv ≡ 1` modulo `𝔓`. -/
theorem BSD_unitPartOfBinv_spec_Q
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ)))
    (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥)
    (π : (↥M)ˣ)
    (hπ : BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓
      (BSD_unitRestrictScalars_Q π) = 1)
    (z : (↥M)ˣ) :
    BSD_unitPartOfB_Q 𝔓 h𝔓 h𝔓0 π hπ z
        * BSD_unitPartOfBinv_Q 𝔓 h𝔓 h𝔓0 π hπ z - 1 ∈ 𝔓 :=
  Classical.choose_spec (BSD_exists_modInvOf_Q 𝔓 h𝔓 h𝔓0
    (BSD_unitPartOf_spec_Q 𝔓 h𝔓 h𝔓0 π hπ z).2.2.2.1)

/-- The unit part of `z` at `𝔓` against the
    uniformizer `π`: the residue of the adjusted
    unit, computed as the residue of the numerator
    times a modular inverse of the denominator.
    Presentation-independent (see
    `BSD_unitPartOf_eq_of_rep_Q`). -/
noncomputable def BSD_unitPartOf_Q
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ)))
    (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥)
    (π : (↥M)ˣ)
    (hπ : BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓
      (BSD_unitRestrictScalars_Q π) = 1)
    (z : (↥M)ˣ) :
    BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 :=
  Ideal.Quotient.mk 𝔓 (BSD_unitPartOfZ_Q 𝔓 h𝔓 h𝔓0 π hπ z)
    * Ideal.Quotient.mk 𝔓
      (BSD_unitPartOfBinv_Q 𝔓 h𝔓 h𝔓0 π hπ z)

/-- The characteristic equation of the unit part:
    times the residue of the denominator it is the
    residue of the numerator. -/
theorem BSD_unitPartOf_mul_mkB_Q
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ)))
    (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥)
    (π : (↥M)ˣ)
    (hπ : BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓
      (BSD_unitRestrictScalars_Q π) = 1)
    (z : (↥M)ˣ) :
    BSD_unitPartOf_Q 𝔓 h𝔓 h𝔓0 π hπ z
        * Ideal.Quotient.mk 𝔓
          (BSD_unitPartOfB_Q 𝔓 h𝔓 h𝔓0 π hπ z)
      = Ideal.Quotient.mk 𝔓
          (BSD_unitPartOfZ_Q 𝔓 h𝔓 h𝔓0 π hπ z) := by
  have h1 : Ideal.Quotient.mk 𝔓
        (BSD_unitPartOfB_Q 𝔓 h𝔓 h𝔓0 π hπ z
          * BSD_unitPartOfBinv_Q 𝔓 h𝔓 h𝔓0 π hπ z) = 1 := by
    have h2 := BSD_unitPartOfBinv_spec_Q 𝔓 h𝔓 h𝔓0 π hπ z
    have h3 : Ideal.Quotient.mk 𝔓
          (BSD_unitPartOfB_Q 𝔓 h𝔓 h𝔓0 π hπ z
            * BSD_unitPartOfBinv_Q 𝔓 h𝔓 h𝔓0 π hπ z - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr h2
    rw [map_sub, map_one] at h3
    exact sub_eq_zero.mp h3
  unfold BSD_unitPartOf_Q
  have h4 : Ideal.Quotient.mk 𝔓
          (BSD_unitPartOfZ_Q 𝔓 h𝔓 h𝔓0 π hπ z)
        * Ideal.Quotient.mk 𝔓
          (BSD_unitPartOfBinv_Q 𝔓 h𝔓 h𝔓0 π hπ z)
        * Ideal.Quotient.mk 𝔓
          (BSD_unitPartOfB_Q 𝔓 h𝔓 h𝔓0 π hπ z)
      = Ideal.Quotient.mk 𝔓
          (BSD_unitPartOfZ_Q 𝔓 h𝔓 h𝔓0 π hπ z)
        * (Ideal.Quotient.mk 𝔓
            (BSD_unitPartOfBinv_Q 𝔓 h𝔓 h𝔓0 π hπ z)
          * Ideal.Quotient.mk 𝔓
            (BSD_unitPartOfB_Q 𝔓 h𝔓 h𝔓0 π hπ z)) := by ring
  rw [h4, ← map_mul, mul_comm
    (BSD_unitPartOfBinv_Q 𝔓 h𝔓 h𝔓0 π hπ z)
    (BSD_unitPartOfB_Q 𝔓 h𝔓 h𝔓0 π hπ z), h1, mul_one]

/-- The unit part computed from any presentation
    of the adjusted unit (multiplicative form):
    times the residue of the presentation's
    denominator it is the residue of its
    numerator. -/
theorem BSD_unitPartOf_eq_of_rep_Q
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ)))
    (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥)
    (π : (↥M)ˣ)
    (hπ : BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓
      (BSD_unitRestrictScalars_Q π) = 1)
    (z : (↥M)ˣ) {z₀ b₀ : BSD_OLOf_Q (M.restrictScalars ℚ)}
    (hz₀ : z₀ ≠ 0) (hb₀ : b₀ ≠ 0)
    (hz₀𝔓 : z₀ ∉ 𝔓) (hb₀𝔓 : b₀ ∉ 𝔓)
    (hrep : ((BSD_unitAdjustOf_Q 𝔓 (BSD_unitRestrictScalars_Q π)
            (BSD_unitRestrictScalars_Q z)
          : ↥(M.restrictScalars ℚ)))
        = (z₀ : ↥(M.restrictScalars ℚ))
          / (b₀ : ↥(M.restrictScalars ℚ))) :
    BSD_unitPartOf_Q 𝔓 h𝔓 h𝔓0 π hπ z
        * Ideal.Quotient.mk 𝔓 b₀
      = Ideal.Quotient.mk 𝔓 z₀ := by
  obtain ⟨hZ, hB, hZ𝔓, hB𝔓, hrep0⟩ :=
    BSD_unitPartOf_spec_Q 𝔓 h𝔓 h𝔓0 π hπ z
  have hzz : (z₀ : ↥(M.restrictScalars ℚ))
        / (b₀ : ↥(M.restrictScalars ℚ))
      = (BSD_unitPartOfZ_Q 𝔓 h𝔓 h𝔓0 π hπ z
          : ↥(M.restrictScalars ℚ))
        / (BSD_unitPartOfB_Q 𝔓 h𝔓 h𝔓0 π hπ z
          : ↥(M.restrictScalars ℚ)) := hrep.symm.trans hrep0
  have hcross : (z₀ : ↥(M.restrictScalars ℚ))
        * (BSD_unitPartOfB_Q 𝔓 h𝔓 h𝔓0 π hπ z
          : ↥(M.restrictScalars ℚ))
      = (BSD_unitPartOfZ_Q 𝔓 h𝔓 h𝔓0 π hπ z
          : ↥(M.restrictScalars ℚ))
        * (b₀ : ↥(M.restrictScalars ℚ)) := by
    field_simp [BSD_OLOf_coe_ne_zero_Q _ hb₀,
      BSD_OLOf_coe_ne_zero_Q _ hB] at hzz
    linear_combination hzz
  have hOL : z₀ * BSD_unitPartOfB_Q 𝔓 h𝔓 h𝔓0 π hπ z
      = BSD_unitPartOfZ_Q 𝔓 h𝔓 h𝔓0 π hπ z * b₀ := by
    apply NumberField.RingOfIntegers.coe_injective
    push_cast
    exact hcross
  have hmk : Ideal.Quotient.mk 𝔓 z₀
        * Ideal.Quotient.mk 𝔓
          (BSD_unitPartOfB_Q 𝔓 h𝔓 h𝔓0 π hπ z)
      = Ideal.Quotient.mk 𝔓
          (BSD_unitPartOfZ_Q 𝔓 h𝔓 h𝔓0 π hπ z)
        * Ideal.Quotient.mk 𝔓 b₀ := by
    have h := congrArg (Ideal.Quotient.mk 𝔓) hOL
    rwa [map_mul, map_mul] at h
  haveI : 𝔓.IsMaximal :=
    IsDedekindDomain.HeightOneSpectrum.isMaximal ⟨𝔓, h𝔓, h𝔓0⟩
  have hmkB : Ideal.Quotient.mk 𝔓
      (BSD_unitPartOfB_Q 𝔓 h𝔓 h𝔓0 π hπ z) ≠ 0 := by
    rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact hB𝔓
  have hchar := BSD_unitPartOf_mul_mkB_Q 𝔓 h𝔓 h𝔓0 π hπ z
  apply mul_right_cancel₀ hmkB
  calc BSD_unitPartOf_Q 𝔓 h𝔓 h𝔓0 π hπ z
          * Ideal.Quotient.mk 𝔓 b₀
          * Ideal.Quotient.mk 𝔓
            (BSD_unitPartOfB_Q 𝔓 h𝔓 h𝔓0 π hπ z)
      = (BSD_unitPartOf_Q 𝔓 h𝔓 h𝔓0 π hπ z
          * Ideal.Quotient.mk 𝔓
            (BSD_unitPartOfB_Q 𝔓 h𝔓 h𝔓0 π hπ z))
          * Ideal.Quotient.mk 𝔓 b₀ := by ring
    _ = Ideal.Quotient.mk 𝔓
            (BSD_unitPartOfZ_Q 𝔓 h𝔓 h𝔓0 π hπ z)
          * Ideal.Quotient.mk 𝔓 b₀ := by rw [hchar]
    _ = Ideal.Quotient.mk 𝔓 z₀
          * Ideal.Quotient.mk 𝔓
            (BSD_unitPartOfB_Q 𝔓 h𝔓 h𝔓0 π hπ z) := hmk.symm

/-- The unit part is nonzero. -/
theorem BSD_unitPartOf_ne_zero_Q
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ)))
    (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥)
    (π : (↥M)ˣ)
    (hπ : BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓
      (BSD_unitRestrictScalars_Q π) = 1)
    (z : (↥M)ˣ) :
    BSD_unitPartOf_Q 𝔓 h𝔓 h𝔓0 π hπ z ≠ 0 := by
  intro h0
  have hchar := BSD_unitPartOf_mul_mkB_Q 𝔓 h𝔓 h𝔓0 π hπ z
  rw [h0, zero_mul] at hchar
  obtain ⟨-, -, hZ𝔓, -, -⟩ :=
    BSD_unitPartOf_spec_Q 𝔓 h𝔓 h𝔓0 π hπ z
  exact hZ𝔓 (Ideal.Quotient.eq_zero_iff_mem.mp hchar.symm)

/-- The unit part is exactly multiplicative. -/
theorem BSD_unitPartOf_mul_Q
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ)))
    (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥)
    (π : (↥M)ˣ)
    (hπ : BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓
      (BSD_unitRestrictScalars_Q π) = 1)
    (z w : (↥M)ˣ) :
    BSD_unitPartOf_Q 𝔓 h𝔓 h𝔓0 π hπ (z * w)
      = BSD_unitPartOf_Q 𝔓 h𝔓 h𝔓0 π hπ z
        * BSD_unitPartOf_Q 𝔓 h𝔓 h𝔓0 π hπ w := by
  obtain ⟨hZz, hBz, hZz𝔓, hBz𝔓, hrepz⟩ :=
    BSD_unitPartOf_spec_Q 𝔓 h𝔓 h𝔓0 π hπ z
  obtain ⟨hZw, hBw, hZw𝔓, hBw𝔓, hrepw⟩ :=
    BSD_unitPartOf_spec_Q 𝔓 h𝔓 h𝔓0 π hπ w
  have hnotmem : ∀ {x y : BSD_OLOf_Q (M.restrictScalars ℚ)},
      x ∉ 𝔓 → y ∉ 𝔓 → x * y ∉ 𝔓 :=
    fun hx hy hxy => (h𝔓.mem_or_mem hxy).elim hx hy
  have hunits : BSD_unitAdjustOf_Q 𝔓 (BSD_unitRestrictScalars_Q π)
        (BSD_unitRestrictScalars_Q (z * w))
      = BSD_unitAdjustOf_Q 𝔓 (BSD_unitRestrictScalars_Q π)
          (BSD_unitRestrictScalars_Q z)
        * BSD_unitAdjustOf_Q 𝔓 (BSD_unitRestrictScalars_Q π)
          (BSD_unitRestrictScalars_Q w) := by
    have hmul : BSD_unitRestrictScalars_Q (z * w)
        = BSD_unitRestrictScalars_Q z
          * BSD_unitRestrictScalars_Q w := rfl
    rw [BSD_unitAdjustOf_Q, BSD_unitAdjustOf_Q, BSD_unitAdjustOf_Q,
      hmul, BSD_valuationFracOf_mul_Q, neg_add,
      zpow_add, mul_mul_mul_comm]
  have hrep : ((BSD_unitAdjustOf_Q 𝔓 (BSD_unitRestrictScalars_Q π)
            (BSD_unitRestrictScalars_Q (z * w))
          : ↥(M.restrictScalars ℚ)))
      = ((BSD_unitPartOfZ_Q 𝔓 h𝔓 h𝔓0 π hπ z
            * BSD_unitPartOfZ_Q 𝔓 h𝔓 h𝔓0 π hπ w
          : BSD_OLOf_Q (M.restrictScalars ℚ))
          : ↥(M.restrictScalars ℚ))
        / ((BSD_unitPartOfB_Q 𝔓 h𝔓 h𝔓0 π hπ z
            * BSD_unitPartOfB_Q 𝔓 h𝔓 h𝔓0 π hπ w
          : BSD_OLOf_Q (M.restrictScalars ℚ))
          : ↥(M.restrictScalars ℚ)) := by
    rw [hunits]
    push_cast only [Units.val_mul]
    rw [hrepz, hrepw, div_mul_div_comm]
    push_cast
    ring_nf
  have h1 := BSD_unitPartOf_eq_of_rep_Q 𝔓 h𝔓 h𝔓0 π hπ (z * w)
    (mul_ne_zero hZz hZw) (mul_ne_zero hBz hBw)
    (hnotmem hZz𝔓 hZw𝔓) (hnotmem hBz𝔓 hBw𝔓) hrep
  have h2 := BSD_unitPartOf_mul_mkB_Q 𝔓 h𝔓 h𝔓0 π hπ z
  have h3 := BSD_unitPartOf_mul_mkB_Q 𝔓 h𝔓 h𝔓0 π hπ w
  haveI : 𝔓.IsMaximal :=
    IsDedekindDomain.HeightOneSpectrum.isMaximal ⟨𝔓, h𝔓, h𝔓0⟩
  have hmkB : Ideal.Quotient.mk 𝔓
        (BSD_unitPartOfB_Q 𝔓 h𝔓 h𝔓0 π hπ z
          * BSD_unitPartOfB_Q 𝔓 h𝔓 h𝔓0 π hπ w) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero
      (by rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]; exact hBz𝔓)
      (by rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]; exact hBw𝔓)
  apply mul_right_cancel₀ hmkB
  calc BSD_unitPartOf_Q 𝔓 h𝔓 h𝔓0 π hπ (z * w)
          * Ideal.Quotient.mk 𝔓
            (BSD_unitPartOfB_Q 𝔓 h𝔓 h𝔓0 π hπ z
              * BSD_unitPartOfB_Q 𝔓 h𝔓 h𝔓0 π hπ w)
      = Ideal.Quotient.mk 𝔓
          (BSD_unitPartOfZ_Q 𝔓 h𝔓 h𝔓0 π hπ z
            * BSD_unitPartOfZ_Q 𝔓 h𝔓 h𝔓0 π hπ w) := h1
    _ = Ideal.Quotient.mk 𝔓
            (BSD_unitPartOfZ_Q 𝔓 h𝔓 h𝔓0 π hπ z)
          * Ideal.Quotient.mk 𝔓
            (BSD_unitPartOfZ_Q 𝔓 h𝔓 h𝔓0 π hπ w) := map_mul _ _ _
    _ = (BSD_unitPartOf_Q 𝔓 h𝔓 h𝔓0 π hπ z
            * Ideal.Quotient.mk 𝔓
              (BSD_unitPartOfB_Q 𝔓 h𝔓 h𝔓0 π hπ z))
          * (BSD_unitPartOf_Q 𝔓 h𝔓 h𝔓0 π hπ w
            * Ideal.Quotient.mk 𝔓
              (BSD_unitPartOfB_Q 𝔓 h𝔓 h𝔓0 π hπ w)) := by
        rw [h2, h3]
    _ = (BSD_unitPartOf_Q 𝔓 h𝔓 h𝔓0 π hπ z
            * BSD_unitPartOf_Q 𝔓 h𝔓 h𝔓0 π hπ w)
          * Ideal.Quotient.mk 𝔓
            (BSD_unitPartOfB_Q 𝔓 h𝔓 h𝔓0 π hπ z
              * BSD_unitPartOfB_Q 𝔓 h𝔓 h𝔓0 π hπ w) := by
        rw [map_mul]; ring

/-- The leg of `z` at `𝔓` against the uniformizer
    `π`: `0` if the unit part is a square in the
    residue field `𝓞_M ⧸ 𝔓`, `1` otherwise. -/
noncomputable def BSD_legOf_Q
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ)))
    (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥)
    (π : (↥M)ˣ)
    (hπ : BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓
      (BSD_unitRestrictScalars_Q π) = 1)
    (z : (↥M)ˣ) : ZMod 2 :=
  if IsSquare (BSD_unitPartOf_Q 𝔓 h𝔓 h𝔓0 π hπ z) then 0 else 1

/-- The leg is additive. -/
theorem BSD_legOf_mul_Q
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ)))
    (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥)
    (π : (↥M)ˣ)
    (hπ : BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓
      (BSD_unitRestrictScalars_Q π) = 1)
    (z w : (↥M)ˣ) :
    BSD_legOf_Q 𝔓 h𝔓 h𝔓0 π hπ (z * w)
      = BSD_legOf_Q 𝔓 h𝔓 h𝔓0 π hπ z
        + BSD_legOf_Q 𝔓 h𝔓 h𝔓0 π hπ w := by
  haveI : 𝔓.IsMaximal :=
    IsDedekindDomain.HeightOneSpectrum.isMaximal ⟨𝔓, h𝔓, h𝔓0⟩
  haveI : Finite (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓) :=
    Ring.HasFiniteQuotients.finiteQuotient h𝔓0
  haveI := Fintype.ofFinite (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓)
  have hne1 := BSD_unitPartOf_ne_zero_Q 𝔓 h𝔓 h𝔓0 π hπ z
  have hne2 := BSD_unitPartOf_ne_zero_Q 𝔓 h𝔓 h𝔓0 π hπ w
  unfold BSD_legOf_Q
  rw [BSD_unitPartOf_mul_Q]
  have hiff : IsSquare (BSD_unitPartOf_Q 𝔓 h𝔓 h𝔓0 π hπ z
        * BSD_unitPartOf_Q 𝔓 h𝔓 h𝔓0 π hπ w)
      = (IsSquare (BSD_unitPartOf_Q 𝔓 h𝔓 h𝔓0 π hπ z)
        ↔ IsSquare (BSD_unitPartOf_Q 𝔓 h𝔓 h𝔓0 π hπ w)) :=
    propext (BSD_isSquare_mul_iff_of_finiteField hne1 hne2)
  rw [hiff]
  by_cases hz : IsSquare (BSD_unitPartOf_Q 𝔓 h𝔓 h𝔓0 π hπ z) <;>
    by_cases hw : IsSquare (BSD_unitPartOf_Q 𝔓 h𝔓 h𝔓0 π hπ w) <;>
    simp only [hz, hw, iff_true, iff_false, if_true, if_false,
      not_false_eq_true, not_true_eq_false] <;> decide

/-- The unit part of the uniformizer itself is
    `1`. -/
theorem BSD_unitPartOf_pi_Q
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ)))
    (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥)
    (π : (↥M)ˣ)
    (hπ : BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓
      (BSD_unitRestrictScalars_Q π) = 1) :
    BSD_unitPartOf_Q 𝔓 h𝔓 h𝔓0 π hπ π = 1 := by
  have hadj : BSD_unitAdjustOf_Q 𝔓 (BSD_unitRestrictScalars_Q π)
        (BSD_unitRestrictScalars_Q π) = 1 := by
    rw [BSD_unitAdjustOf_Q, hπ, zpow_neg, zpow_one]
    exact mul_inv_cancel _
  have h1not : (1 : BSD_OLOf_Q (M.restrictScalars ℚ)) ∉ 𝔓 :=
    fun h => h𝔓.ne_top (Ideal.eq_top_iff_one 𝔓 |>.mpr h)
  have hrep : ((BSD_unitAdjustOf_Q 𝔓 (BSD_unitRestrictScalars_Q π)
            (BSD_unitRestrictScalars_Q π)
          : ↥(M.restrictScalars ℚ)))
      = ((1 : BSD_OLOf_Q (M.restrictScalars ℚ))
          : ↥(M.restrictScalars ℚ))
        / ((1 : BSD_OLOf_Q (M.restrictScalars ℚ))
          : ↥(M.restrictScalars ℚ)) := by
    rw [hadj]
    simp
  have h := BSD_unitPartOf_eq_of_rep_Q 𝔓 h𝔓 h𝔓0 π hπ π
    one_ne_zero one_ne_zero h1not h1not hrep
  rwa [map_one, mul_one] at h

/-- The unit part of a valuation-`0` unit
    represented by a ring element is the residue of
    that element. -/
theorem BSD_unitPartOf_eq_mk_of_val_zero_Q
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ)))
    (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥)
    (π : (↥M)ˣ)
    (hπ : BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓
      (BSD_unitRestrictScalars_Q π) = 1)
    (u : (↥M)ˣ) {x : BSD_OLOf_Q (M.restrictScalars ℚ)}
    (hx : x ≠ 0)
    (hu : (BSD_unitRestrictScalars_Q u
        : ↥(M.restrictScalars ℚ))
      = (x : ↥(M.restrictScalars ℚ)))
    (hv : BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓
      (BSD_unitRestrictScalars_Q u) = 0) :
    BSD_unitPartOf_Q 𝔓 h𝔓 h𝔓0 π hπ u
      = Ideal.Quotient.mk 𝔓 x := by
  have hx𝔓 : x ∉ 𝔓 := by
    intro hxm
    have hspec := BSD_valuationFracOf_spec_Q
      (M.restrictScalars ℚ) 𝔓 (z₂ := (1 : BSD_OLOf_Q
        (M.restrictScalars ℚ))) one_ne_zero
      (u := BSD_unitRestrictScalars_Q u) (z₁ := x)
      (by rw [hu]; simp)
    rw [hv] at hspec
    have hspanx : Ideal.span {x} ≠ ⊥ :=
      fun h => hx (Ideal.span_singleton_eq_bot.mp h)
    have hge : (1 : ℤ) ≤ (factorization (Ideal.span {x}) 𝔓 : ℤ) := by
      have h1 : (1 : ℕ) ≤ factorization (Ideal.span {x}) 𝔓 :=
        (BSD_le_factorizationOf_iff_Q h𝔓 h𝔓0 hspanx 1).mpr (by
          rw [pow_one]
          exact Ideal.dvd_iff_le.mpr
            ((Ideal.span_singleton_le_iff_mem _).mpr hxm))
      exact_mod_cast h1
    have htop0 : factorization
        (Ideal.span {(1 : BSD_OLOf_Q (M.restrictScalars ℚ))}) = 0 := by
      rw [Ideal.span_singleton_one, ← Ideal.one_eq_top]
      exact factorization_one
    rw [htop0] at hspec
    simp at hspec
    omega
  have h1not : (1 : BSD_OLOf_Q (M.restrictScalars ℚ)) ∉ 𝔓 :=
    fun h => h𝔓.ne_top (Ideal.eq_top_iff_one 𝔓 |>.mpr h)
  have hrep : ((BSD_unitAdjustOf_Q 𝔓 (BSD_unitRestrictScalars_Q π)
            (BSD_unitRestrictScalars_Q u)
          : ↥(M.restrictScalars ℚ)))
      = (x : ↥(M.restrictScalars ℚ))
        / ((1 : BSD_OLOf_Q (M.restrictScalars ℚ))
          : ↥(M.restrictScalars ℚ)) := by
    rw [BSD_unitAdjustOf_eq_of_val_eq_zero_Q 𝔓 _ _ hv, hu]
    simp
  have h := BSD_unitPartOf_eq_of_rep_Q 𝔓 h𝔓 h𝔓0 π hπ u
    hx one_ne_zero hx𝔓 h1not hrep
  rwa [map_one, mul_one] at h

end UnitPartOfM

section IsolatedUniformizer

variable {M : IntermediateField ↥BSD_Lfield_Q BSD_KbarQ}
  [FiniteDimensional ↥BSD_Lfield_Q ↥M]
  [FiniteDimensional ℚ ↥(M.restrictScalars ℚ)]

/-- An element of a nonzero prime of `𝓞_N` outside
    its square: a prime ideal is not its own
    square, by the factorization count at the
    prime itself. -/
theorem BSD_exists_mem_prime_not_mem_pow_two_Q
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ)))
    (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥) :
    ∃ ϖ : BSD_OLOf_Q (M.restrictScalars ℚ), ϖ ∈ 𝔓 ∧ ϖ ∉ 𝔓 ^ 2 := by
  classical
  have hirr : Irreducible 𝔓 :=
    (BSD_heightOneOfPrimeOf_Q h𝔓 h𝔓0).irreducible
  have hfact : factorization 𝔓 𝔓 = 1 := by
    rw [factorization_eq_count,
      UniqueFactorizationMonoid.normalizedFactors_irreducible hirr,
      show normalize 𝔓 = 𝔓 by simp, Multiset.count_singleton_self]
  have hnotle : ¬ (𝔓 ≤ 𝔓 ^ 2) := by
    intro hle
    have hdvd : 𝔓 ^ 2 ∣ 𝔓 := Ideal.dvd_iff_le.mpr hle
    obtain ⟨C, hC⟩ := hdvd
    have h𝔓2 : 𝔓 ^ 2 ≠ ⊥ := by
      by_cases he : (2 : ℕ) = 0
      · rw [he, pow_zero]
        exact ne_of_eq_of_ne Ideal.one_eq_top top_ne_bot
      · obtain ⟨x, hx𝔓, hx0⟩ :
            ∃ x : BSD_OLOf_Q (M.restrictScalars ℚ),
              x ∈ 𝔓 ∧ x ≠ 0 := by
          by_contra hc
          push Not at hc
          exact h𝔓0 ((Submodule.eq_bot_iff _).mpr hc)
        have hxe := Ideal.pow_mem_pow hx𝔓 2
        exact fun hbot => pow_ne_zero 2 hx0
          (Ideal.mem_bot.mp (hbot ▸ hxe))
    have hC0 : C ≠ ⊥ := by
      intro h
      rw [h, Ideal.mul_bot] at hC
      exact h𝔓0 hC
    have h := congrArg (fun I : Ideal
        (BSD_OLOf_Q (M.restrictScalars ℚ)) => factorization I 𝔓) hC
    rw [factorization_mul h𝔓2 hC0, Finsupp.add_apply,
      factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      hfact] at h
    omega
  obtain ⟨ϖ, hϖ, hϖ2⟩ :
      ∃ ϖ : BSD_OLOf_Q (M.restrictScalars ℚ),
        ϖ ∈ 𝔓 ∧ ϖ ∉ 𝔓 ^ 2 := by
    by_contra hc
    push Not at hc
    exact hnotle (fun y hy => hc y hy)
  exact ⟨ϖ, hϖ, hϖ2⟩

/-- CRT isolation: at every prime `𝔓₀` of the
    fibre over `𝔭T` there is a unit of `M` of
    valuation `1` at `𝔓₀`, valuation `0` at every
    sibling prime of the fibre, and unit part `1`
    at every sibling (against any uniformizer
    there).  Built from an element `≡ ϖ₀` modulo
    `𝔓₀²` and `≡ 1` modulo the product of the
    siblings, the two moduli being coprime. -/
theorem BSD_exists_isolatedUniformizer_Q
    (𝔭T : Ideal (BSD_OLOf_Q BSD_Lfield_Q)) (h𝔭T : 𝔭T ≠ ⊥)
    (h𝔭Tprime : 𝔭T.IsPrime)
    (𝔓₀ : 𝔭T.primesOver (BSD_OLOf_Q (M.restrictScalars ℚ))) :
    ∃ π₀ : (↥M)ˣ,
      BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓₀.1
          (BSD_unitRestrictScalars_Q π₀) = 1
      ∧ ∀ 𝔓' : 𝔭T.primesOver
            (BSD_OLOf_Q (M.restrictScalars ℚ)),
          𝔓'.1 ≠ 𝔓₀.1 →
          BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓'.1
              (BSD_unitRestrictScalars_Q π₀) = 0
          ∧ ∀ π' : (↥M)ˣ,
            ∀ hπ' : BSD_valuationFracOf_Q (M.restrictScalars ℚ)
                𝔓'.1 (BSD_unitRestrictScalars_Q π') = 1,
            BSD_unitPartOf_Q 𝔓'.1 (𝔓'.2.1)
              (Ideal.ne_bot_of_mem_primesOver h𝔭T 𝔓'.2)
              π' hπ' π₀ = 1 := by
  classical
  haveI : FiniteDimensional ℚ ↥BSD_Lfield_Q :=
    BSD_LfieldEquiv_Q.toLinearEquiv.finiteDimensional
  haveI : 𝔭T.IsMaximal :=
    IsDedekindDomain.HeightOneSpectrum.isMaximal
      ⟨𝔭T, h𝔭Tprime, h𝔭T⟩
  haveI : Finite (𝔭T.primesOver
      (BSD_OLOf_Q (M.restrictScalars ℚ))) :=
    IsDedekindDomain.primesOver_finite _ _
  haveI := Fintype.ofFinite (𝔭T.primesOver
    (BSD_OLOf_Q (M.restrictScalars ℚ)))
  have h𝔓₀ : 𝔓₀.1.IsPrime := 𝔓₀.2.1
  have h𝔓₀0 : 𝔓₀.1 ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver h𝔭T 𝔓₀.2
  obtain ⟨ϖ₀, hϖ₀, hϖ₀2⟩ :=
    BSD_exists_mem_prime_not_mem_pow_two_Q 𝔓₀.1 h𝔓₀ h𝔓₀0
  set S' : Finset (𝔭T.primesOver
      (BSD_OLOf_Q (M.restrictScalars ℚ))) :=
    Finset.univ.filter (fun 𝔓' => 𝔓'.1 ≠ 𝔓₀.1) with hS'
  set B : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ)) :=
    ∏ 𝔓' ∈ S', 𝔓'.1 with hB
  have hBle : ∀ 𝔓' ∈ S', B ≤ 𝔓'.1 :=
    fun 𝔓' h𝔓' => Ideal.dvd_iff_le.mp (Finset.dvd_prod_of_mem _ h𝔓')
  have htop : 𝔓₀.1 ^ 2 + B = ⊤ := by
    by_contra hne
    obtain ⟨Mx, hMx, hle⟩ := Ideal.exists_le_maximal
      (𝔓₀.1 ^ 2 + B) hne
    have hBMx : B ≤ Mx := le_trans le_sup_right hle
    have hAMx : 𝔓₀.1 ^ 2 ≤ Mx := le_trans le_sup_left hle
    rw [hB] at hBMx
    obtain ⟨𝔓', h𝔓'S', h𝔓'Mx⟩ := hMx.isPrime.prod_le.mp hBMx
    have h𝔓' : 𝔓'.1.IsPrime := 𝔓'.2.1
    have h𝔓'0 : 𝔓'.1 ≠ ⊥ :=
      Ideal.ne_bot_of_mem_primesOver h𝔭T 𝔓'.2
    have hMxeq : Mx = 𝔓'.1 :=
      ((IsDedekindDomain.HeightOneSpectrum.isMaximal
        ⟨𝔓'.1, h𝔓', h𝔓'0⟩).eq_of_le hMx.ne_top h𝔓'Mx).symm
    rw [hMxeq] at hAMx
    have hle2 : 𝔓₀.1 ≤ 𝔓'.1 := by
      intro y hy
      have hyy : y * y ∈ 𝔓'.1 := hAMx (by
        rw [pow_two]
        exact Ideal.mul_mem_mul hy hy)
      exact (h𝔓'.mem_or_mem hyy).elim id id
    have heq : 𝔓₀.1 = 𝔓'.1 :=
      (IsDedekindDomain.HeightOneSpectrum.isMaximal
        ⟨𝔓₀.1, h𝔓₀, h𝔓₀0⟩).eq_of_le h𝔓'.ne_top hle2
    rw [hS', Finset.mem_filter] at h𝔓'S'
    exact h𝔓'S'.2 heq.symm
  have hcop : IsCoprime (𝔓₀.1 ^ 2) B :=
    Ideal.isCoprime_iff_add.mpr (by
      rw [Ideal.one_eq_top]
      exact htop)
  obtain ⟨a, ha, b, hb, hab⟩ := Ideal.isCoprime_iff_exists.mp hcop
  set x : BSD_OLOf_Q (M.restrictScalars ℚ) := ϖ₀ * b + a with hxdef
  have hxsub : x - ϖ₀ ∈ 𝔓₀.1 ^ 2 := by
    have hid : x - ϖ₀ = a * (1 - ϖ₀) := by
      rw [hxdef]
      linear_combination ϖ₀ * hab
    rw [hid]
    exact Ideal.IsTwoSided.mul_mem_of_left _ ha
  have hx𝔓₀ : x ∈ 𝔓₀.1 := by
    have hle : 𝔓₀.1 ^ 2 ≤ 𝔓₀.1 :=
      Ideal.dvd_iff_le.mp ⟨𝔓₀.1, pow_two _⟩
    have hxx : x = ϖ₀ + (x - ϖ₀) := by abel
    rw [hxx]
    exact Ideal.add_mem _ hϖ₀ (hle hxsub)
  have hx𝔓₀2 : x ∉ 𝔓₀.1 ^ 2 := by
    intro hx2
    have : ϖ₀ = x - (x - ϖ₀) := (sub_sub_self x ϖ₀).symm
    rw [this] at hϖ₀2
    exact hϖ₀2 (Ideal.sub_mem _ hx2 hxsub)
  have hxB : x - 1 ∈ B := by
    have hid : x - 1 = b * (ϖ₀ - 1) := by
      rw [hxdef]
      linear_combination hab
    rw [hid]
    exact Ideal.IsTwoSided.mul_mem_of_left _ hb
  have hx0 : x ≠ 0 := fun h => hx𝔓₀2 (h ▸ Ideal.zero_mem _)
  have hxcoe : (x : ↥(M.restrictScalars ℚ)) ≠ 0 :=
    BSD_OLOf_coe_ne_zero_Q _ hx0
  set π₀N : (↥(M.restrictScalars ℚ))ˣ :=
    Units.mk0 (x : ↥(M.restrictScalars ℚ)) hxcoe with hπ₀N
  have hvalπ₀ : ∀ 𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ)),
      BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓 π₀N
        = (factorization (Ideal.span {x}) 𝔓 : ℤ) := by
    intro 𝔓
    have hspec := BSD_valuationFracOf_spec_Q
      (M.restrictScalars ℚ) 𝔓
      (z₁ := x) (z₂ := (1 : BSD_OLOf_Q (M.restrictScalars ℚ)))
      (u := π₀N) one_ne_zero (by
        show (π₀N : ↥(M.restrictScalars ℚ))
          = (x : ↥(M.restrictScalars ℚ))
            / ((1 : BSD_OLOf_Q (M.restrictScalars ℚ))
              : ↥(M.restrictScalars ℚ))
        rw [hπ₀N]
        simp)
    have htop0 : factorization
        (Ideal.span {(1 : BSD_OLOf_Q (M.restrictScalars ℚ))}) = 0 := by
      rw [Ideal.span_singleton_one, ← Ideal.one_eq_top]
      exact factorization_one
    rw [htop0] at hspec
    simp only [Finsupp.zero_apply, Nat.cast_zero, sub_zero] at hspec
    exact hspec
  have hspanx : Ideal.span {x} ≠ ⊥ :=
    fun h => hx0 (Ideal.span_singleton_eq_bot.mp h)
  have hfx0 : factorization (Ideal.span {x}) 𝔓₀.1 = 1 := by
    have hge : 1 ≤ factorization (Ideal.span {x}) 𝔓₀.1 :=
      (BSD_le_factorizationOf_iff_Q h𝔓₀ h𝔓₀0 hspanx 1).mpr (by
        rw [pow_one]
        exact Ideal.dvd_iff_le.mpr
          ((Ideal.span_singleton_le_iff_mem _).mpr hx𝔓₀))
    have hle : factorization (Ideal.span {x}) 𝔓₀.1 ≤ 1 := by
      by_contra hc
      push Not at hc
      have h2 : (2 : ℕ) ≤ factorization (Ideal.span {x}) 𝔓₀.1 := hc
      have hdvd : 𝔓₀.1 ^ 2 ∣ Ideal.span {x} :=
        (BSD_le_factorizationOf_iff_Q h𝔓₀ h𝔓₀0 hspanx 2).mp h2
      exact hx𝔓₀2 ((Ideal.span_singleton_le_iff_mem _).mp
        (Ideal.dvd_iff_le.mp hdvd))
    omega
  refine ⟨π₀N, ?_, ?_⟩
  · show BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓₀.1 π₀N = 1
    rw [hvalπ₀, hfx0]
    norm_num
  · intro 𝔓' hne
    have h𝔓' : 𝔓'.1.IsPrime := 𝔓'.2.1
    have h𝔓'0 : 𝔓'.1 ≠ ⊥ :=
      Ideal.ne_bot_of_mem_primesOver h𝔭T 𝔓'.2
    have h𝔓'S' : 𝔓' ∈ S' := by
      rw [hS', Finset.mem_filter]
      exact ⟨Finset.mem_univ 𝔓', hne⟩
    have hx𝔓' : x - 1 ∈ 𝔓'.1 := hBle 𝔓' h𝔓'S' hxB
    have hfx' : factorization (Ideal.span {x}) 𝔓'.1 = 0 := by
      by_contra hc
      have h1 : (1 : ℕ) ≤ factorization (Ideal.span {x}) 𝔓'.1 :=
        Nat.one_le_iff_ne_zero.mpr hc
      have hdvd : 𝔓'.1 ^ 1 ∣ Ideal.span {x} :=
        (BSD_le_factorizationOf_iff_Q h𝔓' h𝔓'0 hspanx 1).mp h1
      rw [pow_one] at hdvd
      have hxm : x ∈ 𝔓'.1 :=
        (Ideal.span_singleton_le_iff_mem _).mp
          (Ideal.dvd_iff_le.mp hdvd)
      have h1mem : (1 : BSD_OLOf_Q (M.restrictScalars ℚ))
          ∈ 𝔓'.1 := by
        have : (1 : BSD_OLOf_Q (M.restrictScalars ℚ))
            = x - (x - 1) := (sub_sub_self x 1).symm
        rw [this]
        exact Ideal.sub_mem _ hxm hx𝔓'
      exact h𝔓'.ne_top ((Ideal.eq_top_iff_one _).mpr h1mem)
    have hv0 : BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓'.1
        (BSD_unitRestrictScalars_Q π₀N) = 0 := by
      show BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓'.1 π₀N = 0
      rw [hvalπ₀, hfx']
      norm_num
    refine ⟨hv0, ?_⟩
    intro π' hπ'
    have hmk : BSD_unitPartOf_Q 𝔓'.1 h𝔓' h𝔓'0 π' hπ' π₀N
        = Ideal.Quotient.mk 𝔓'.1 x :=
      BSD_unitPartOf_eq_mk_of_val_zero_Q 𝔓'.1 h𝔓' h𝔓'0 π' hπ'
        π₀N hx0 rfl hv0
    rw [hmk]
    have h1 : Ideal.Quotient.mk 𝔓'.1 x
        = Ideal.Quotient.mk 𝔓'.1
          (1 : BSD_OLOf_Q (M.restrictScalars ℚ)) := by
      rw [Ideal.Quotient.eq]
      exact hx𝔓'
    rw [h1, map_one]

end IsolatedUniformizer

section LegPinAdditivity

/-- The class projection is multiplicative. -/
theorem BSD_SchaeferClassOf_mul_Q (u v : BSD_SchaeferL_Qˣ) :
    BSD_SchaeferClassOf_Q (u * v)
      = BSD_SchaeferClassOf_Q u * BSD_SchaeferClassOf_Q v :=
  map_mul (QuotientGroup.mk' BSD_SchaeferSqSub_Q) u v

/-- The class of a unit is `1` iff the unit lies
    in the square subgroup. -/
theorem BSD_SchaeferClassOf_eq_one_iff_Q
    (u : BSD_SchaeferL_Qˣ) :
    BSD_SchaeferClassOf_Q u = 1
      ↔ u ∈ BSD_SchaeferSqSub_Q :=
  QuotientGroup.eq_one_iff u

/-- The chosen representative of the class of a
    unit differs from the unit by a square. -/
theorem BSD_classRep_classOf_Q (u : BSD_SchaeferL_Qˣ) :
    ∃ s : BSD_SchaeferL_Qˣ,
      BSD_classRep_Q (BSD_SchaeferClassOf_Q u) = u * (s * s) := by
  have h1 : BSD_SchaeferClassOf_Q
        (BSD_classRep_Q (BSD_SchaeferClassOf_Q u) * u⁻¹) = 1 := by
    rw [BSD_SchaeferClassOf_mul_Q, BSD_classOf_classRep_Q,
      BSD_SchaeferClassOf_inv_Q, ← BSD_SchaeferClassOf_mul_Q,
      BSD_SchaeferClassOf_eq_one_iff_Q]
    exact (BSD_SchaeferSqSub_mem_Q _).mpr ⟨u, rfl⟩
  have hmem : BSD_classRep_Q (BSD_SchaeferClassOf_Q u) * u⁻¹
      ∈ BSD_SchaeferSqSub_Q :=
    (BSD_SchaeferClassOf_eq_one_iff_Q _).mp h1
  obtain ⟨s, hs⟩ := (BSD_SchaeferSqSub_mem_Q _).mp hmem
  refine ⟨s, ?_⟩
  rw [hs]
  apply Units.ext
  push_cast only [Units.val_mul, Units.val_inv_eq_inv_val]
  rw [mul_comm (u : BSD_SchaeferL_Q) _, mul_assoc,
    inv_mul_cancel₀ (Units.ne_zero u), mul_one]

/-- The pinned unit part is nonzero. -/
theorem BSD_unitPartPin_ne_zero_Q (𝔮 : BSD_PlaceQ)
    (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮) π = 1)
    (a : BSD_SchaeferSqClasses_Q) :
    BSD_unitPartPin_Q 𝔮 π hπ a ≠ 0 := by
  obtain ⟨hZ, hB, hZ𝔭, hB𝔭, -⟩ := BSD_unitPartPin_spec_Q 𝔮 π hπ a
  rw [BSD_unitPartPin_eq_Q]
  exact div_ne_zero
    (by rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]; exact hZ𝔭)
    (by rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]; exact hB𝔭)

/-- The pinned leg is additive on square classes:
    the representative of a product differs from
    the product of representatives by a square,
    whose adjusted residue is a square in the
    residue field. -/
theorem BSD_legPin_mul_Q (𝔮 : BSD_PlaceQ)
    (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮) π = 1)
    (a b : BSD_SchaeferSqClasses_Q) :
    BSD_legPin_Q 𝔮 π hπ (a * b)
      = BSD_legPin_Q 𝔮 π hπ a + BSD_legPin_Q 𝔮 π hπ b := by
  classical
  haveI : Finite (BSD_SchaeferOL_Q ⧸ BSD_contractToL_Q 𝔮) :=
    Ring.HasFiniteQuotients.finiteQuotient
      (BSD_contractToL_ne_bot_Q 𝔮)
  haveI := Fintype.ofFinite
    (BSD_SchaeferOL_Q ⧸ BSD_contractToL_Q 𝔮)
  obtain ⟨s, hs⟩ := BSD_classRep_classOf_Q
    (BSD_classRep_Q a * BSD_classRep_Q b)
  have hclass : BSD_SchaeferClassOf_Q
        (BSD_classRep_Q a * BSD_classRep_Q b) = a * b := by
    rw [BSD_SchaeferClassOf_mul_Q, BSD_classOf_classRep_Q,
      BSD_classOf_classRep_Q]
  have hrep : BSD_classRep_Q (a * b)
      = (BSD_classRep_Q a * BSD_classRep_Q b) * (s * s) := by
    have h2 : BSD_classRep_Q (BSD_SchaeferClassOf_Q
          (BSD_classRep_Q a * BSD_classRep_Q b))
        = BSD_classRep_Q (a * b) := by rw [hclass]
    rw [h2] at hs
    exact hs
  set pa : ℤ := BSD_valuationParity_Q (BSD_contractToL_Q 𝔮) a
    with hpa
  set pb : ℤ := BSD_valuationParity_Q (BSD_contractToL_Q 𝔮) b
    with hpb
  set vs : ℤ := BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮) s
    with hvs
  have hpar : BSD_valuationParity_Q (BSD_contractToL_Q 𝔮) (a * b)
      = pa + pb + 2 * vs := by
    have e1 : BSD_valuationParity_Q (BSD_contractToL_Q 𝔮) (a * b)
        = BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮)
          (BSD_classRep_Q (a * b)) := rfl
    have e2 : pa = BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮)
        (BSD_classRep_Q a) := rfl
    have e3 : pb = BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮)
        (BSD_classRep_Q b) := rfl
    rw [e1, hrep, BSD_valuationFrac_mul_Q,
      BSD_valuationFrac_mul_Q, BSD_valuationFrac_mul_Q,
      ← e2, ← e3, ← hvs]
    ring
  set t : BSD_SchaeferL_Qˣ := s * π ^ (-vs) with htdef
  have ht0 : BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮) t = 0 := by
    rw [htdef, BSD_valuationFrac_mul_Q,
      BSD_valuationFrac_zpow_Q, hπ, ← hvs]
    ring
  have hadj : BSD_unitAdjustPin_Q 𝔮 π (a * b)
      = BSD_unitAdjustPin_Q 𝔮 π a
        * BSD_unitAdjustPin_Q 𝔮 π b * (t * t) := by
    have hpow : π ^ (-(pa + pb + 2 * vs))
        = π ^ (-pa) * π ^ (-pb) * (π ^ (-vs) * π ^ (-vs)) := by
      rw [show -(pa + pb + 2 * vs)
          = -pa + -pb + (-vs + -vs) by ring, zpow_add, zpow_add,
        zpow_add]
    rw [BSD_unitAdjustPin_Q, BSD_unitAdjustPin_Q,
      BSD_unitAdjustPin_Q, hrep, ← hpa, ← hpb, hpar, hpow,
      htdef]
    ac_rfl
  obtain ⟨hZa, hBa, hZa𝔭, hBa𝔭, hrepa⟩ :=
    BSD_unitPartPin_spec_Q 𝔮 π hπ a
  obtain ⟨hZb, hBb, hZb𝔭, hBb𝔭, hrepb⟩ :=
    BSD_unitPartPin_spec_Q 𝔮 π hπ b
  obtain ⟨Zt, Bt, hZt, hBt, hZt𝔭, hBt𝔭, hrept⟩ :=
    BSD_exists_unitRep_Q 𝔮 t ht0
  have hrepab : (BSD_unitAdjustPin_Q 𝔮 π (a * b)
        : BSD_SchaeferL_Q)
      = ((BSD_unitPartPinZ_Q 𝔮 π hπ a
            * BSD_unitPartPinZ_Q 𝔮 π hπ b * (Zt * Zt)
          : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q)
        / ((BSD_unitPartPinB_Q 𝔮 π hπ a
            * BSD_unitPartPinB_Q 𝔮 π hπ b * (Bt * Bt)
          : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q) := by
    rw [hadj]
    push_cast only [Units.val_mul]
    rw [hrepa, hrepb, hrept, div_mul_div_comm,
      div_mul_div_comm]
    push_cast
    ring_nf
  have hmulnot : ∀ {x y : BSD_SchaeferOL_Q},
      x ∉ BSD_contractToL_Q 𝔮 → y ∉ BSD_contractToL_Q 𝔮 →
      x * y ∉ BSD_contractToL_Q 𝔮 :=
    fun hx hy h =>
      ((BSD_contractToL_isPrime_Q 𝔮).mem_or_mem h).elim hx hy
  have hupab := BSD_unitPartPin_eq_of_rep_Q 𝔮 π hπ (a * b)
    (mul_ne_zero (mul_ne_zero hZa hZb) (mul_ne_zero hZt hZt))
    (mul_ne_zero (mul_ne_zero hBa hBb) (mul_ne_zero hBt hBt))
    (hmulnot (hmulnot hZa𝔭 hZb𝔭) (hmulnot hZt𝔭 hZt𝔭))
    (hmulnot (hmulnot hBa𝔭 hBb𝔭) (hmulnot hBt𝔭 hBt𝔭))
    hrepab
  have hneZ : ∀ {x : BSD_SchaeferOL_Q},
      x ∉ BSD_contractToL_Q 𝔮 →
      Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) x ≠ 0 :=
    fun hx => by
      rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
      exact hx
  have hfield : Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
        (BSD_unitPartPinZ_Q 𝔮 π hπ a
          * BSD_unitPartPinZ_Q 𝔮 π hπ b * (Zt * Zt))
        / Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
          (BSD_unitPartPinB_Q 𝔮 π hπ a
            * BSD_unitPartPinB_Q 𝔮 π hπ b * (Bt * Bt))
      = (BSD_unitPartPin_Q 𝔮 π hπ a
          * BSD_unitPartPin_Q 𝔮 π hπ b)
        * ((Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) Zt
            / Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) Bt)
          * (Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) Zt
            / Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) Bt)) := by
    simp only [map_mul]
    rw [BSD_unitPartPin_eq_Q, BSD_unitPartPin_eq_Q,
      div_mul_div_comm, div_mul_div_comm, div_mul_div_comm]
  have hsq : IsSquare (BSD_unitPartPin_Q 𝔮 π hπ (a * b))
      ↔ IsSquare (BSD_unitPartPin_Q 𝔮 π hπ a
          * BSD_unitPartPin_Q 𝔮 π hπ b) := by
    rw [hupab, hfield]
    exact BSD_isSquare_mul_sq_iff_Q
      (div_ne_zero (hneZ hZt𝔭) (hneZ hBt𝔭))
  unfold BSD_legPin_Q
  rw [hsq, BSD_isSquare_mul_iff_of_finiteField
    (BSD_unitPartPin_ne_zero_Q 𝔮 π hπ a)
    (BSD_unitPartPin_ne_zero_Q 𝔮 π hπ b)]
  by_cases ha2 : IsSquare (BSD_unitPartPin_Q 𝔮 π hπ a) <;>
    by_cases hb2 : IsSquare (BSD_unitPartPin_Q 𝔮 π hπ b) <;>
    simp only [ha2, hb2, iff_true, iff_false, if_true,
      if_false, not_false_eq_true, not_true_eq_false] <;>
    decide

end LegPinAdditivity

section TransferNormOf

/-- The readback of the fixed-extension norm as a
    unit of the Schaefer field: the norm in `M`
    read back through the embedding equivalence. -/
noncomputable def BSD_transferNormOf_Q
    (M : IntermediateField ↥BSD_Lfield_Q BSD_KbarQ)
    [FiniteDimensional ↥BSD_Lfield_Q ↥M] (z : (↥M)ˣ) :
    BSD_SchaeferL_Qˣ :=
  Units.map BSD_LfieldEquiv_Q.symm.toRingEquiv.toMonoidHom
    (Units.mk0 (BSD_normOf_Q M (z : ↥M))
      (BSD_normOf_ne_zero_Q M _ (Units.ne_zero z)))

/-- The underlying element of the readback. -/
theorem BSD_transferNormOf_val_Q
    (M : IntermediateField ↥BSD_Lfield_Q BSD_KbarQ)
    [FiniteDimensional ↥BSD_Lfield_Q ↥M] (z : (↥M)ˣ) :
    (BSD_transferNormOf_Q M z : BSD_SchaeferL_Q)
      = BSD_LfieldEquiv_Q.symm (BSD_normOf_Q M (z : ↥M)) :=
  rfl

/-- The readback is multiplicative. -/
theorem BSD_transferNormOf_mul_Q
    (M : IntermediateField ↥BSD_Lfield_Q BSD_KbarQ)
    [FiniteDimensional ↥BSD_Lfield_Q ↥M] (z w : (↥M)ˣ) :
    BSD_transferNormOf_Q M (z * w)
      = BSD_transferNormOf_Q M z * BSD_transferNormOf_Q M w := by
  apply Units.ext
  rw [Units.val_mul, BSD_transferNormOf_val_Q,
    BSD_transferNormOf_val_Q, BSD_transferNormOf_val_Q,
    Units.val_mul, BSD_normOf_mul_Q, map_mul]

/-- The fixed-extension norm of an inverse. -/
theorem BSD_normOf_inv_Q
    (M : IntermediateField ↥BSD_Lfield_Q BSD_KbarQ)
    [FiniteDimensional ↥BSD_Lfield_Q ↥M] (z : (↥M)ˣ) :
    BSD_normOf_Q M ((z : ↥M)⁻¹)
      = (BSD_normOf_Q M (z : ↥M))⁻¹ := by
  have h1 : BSD_normOf_Q M ((z : ↥M)⁻¹)
        * BSD_normOf_Q M (z : ↥M) = 1 := by
    rw [← BSD_normOf_mul_Q, inv_mul_cancel₀ (Units.ne_zero z),
      BSD_normOf_one_Q]
  exact eq_inv_of_mul_eq_one_left h1

/-- The readback of an inverse. -/
theorem BSD_transferNormOf_inv_Q
    (M : IntermediateField ↥BSD_Lfield_Q BSD_KbarQ)
    [FiniteDimensional ↥BSD_Lfield_Q ↥M] (z : (↥M)ˣ) :
    BSD_transferNormOf_Q M z⁻¹
      = (BSD_transferNormOf_Q M z)⁻¹ := by
  apply Units.ext
  rw [Units.val_inv_eq_inv_val, BSD_transferNormOf_val_Q,
    BSD_transferNormOf_val_Q, Units.val_inv_eq_inv_val,
    BSD_normOf_inv_Q, map_inv₀]

/-- The readback of a natural power. -/
theorem BSD_transferNormOf_pow_Q
    (M : IntermediateField ↥BSD_Lfield_Q BSD_KbarQ)
    [FiniteDimensional ↥BSD_Lfield_Q ↥M] (z : (↥M)ˣ) :
    ∀ n : ℕ, BSD_transferNormOf_Q M (z ^ n)
      = (BSD_transferNormOf_Q M z) ^ n := by
  intro n
  induction n with
  | zero =>
      apply Units.ext
      simp only [pow_zero, Units.val_one,
        BSD_transferNormOf_val_Q, BSD_normOf_one_Q, map_one]
  | succ n ih =>
      rw [pow_succ, BSD_transferNormOf_mul_Q, ih, pow_succ]

/-- The readback of an integer power. -/
theorem BSD_transferNormOf_zpow_Q
    (M : IntermediateField ↥BSD_Lfield_Q BSD_KbarQ)
    [FiniteDimensional ↥BSD_Lfield_Q ↥M] (z : (↥M)ˣ)
    (n : ℤ) :
    BSD_transferNormOf_Q M (z ^ n)
      = (BSD_transferNormOf_Q M z) ^ n := by
  cases n with
  | ofNat n => exact BSD_transferNormOf_pow_Q M z n
  | negSucc n =>
      rw [zpow_negSucc, zpow_negSucc,
        BSD_transferNormOf_inv_Q, BSD_transferNormOf_pow_Q]

end TransferNormOf

section UnitPartBase

variable [FiniteDimensional ℚ ↥BSD_Lfield_Q]

/-- The base adjustment at a prime of the embedded
    `L`: multiply by the pinned uniformizer power
    killing the valuation. -/
noncomputable def BSD_unitAdjustBase_Q
    (𝔭₀ : Ideal (BSD_OLOf_Q BSD_Lfield_Q))
    (πF : (↥BSD_Lfield_Q)ˣ) (u : (↥BSD_Lfield_Q)ˣ) :
    (↥BSD_Lfield_Q)ˣ :=
  u * πF ^ (-(BSD_valuationFracOf_Q BSD_Lfield_Q 𝔭₀ u))

/-- The base adjustment has valuation zero. -/
theorem BSD_valuationFracOf_unitAdjustBase_Q
    (𝔭₀ : Ideal (BSD_OLOf_Q BSD_Lfield_Q))
    (πF : (↥BSD_Lfield_Q)ˣ)
    (hπF : BSD_valuationFracOf_Q BSD_Lfield_Q 𝔭₀ πF = 1)
    (u : (↥BSD_Lfield_Q)ˣ) :
    BSD_valuationFracOf_Q BSD_Lfield_Q 𝔭₀
        (BSD_unitAdjustBase_Q 𝔭₀ πF u) = 0 := by
  have hinv : ∀ v : (↥BSD_Lfield_Q)ˣ,
      BSD_valuationFracOf_Q BSD_Lfield_Q 𝔭₀ v⁻¹
        = -(BSD_valuationFracOf_Q BSD_Lfield_Q 𝔭₀ v) := by
    intro v
    have h := BSD_valuationFracOf_mul_Q BSD_Lfield_Q 𝔭₀ v v⁻¹
    rw [mul_inv_cancel, BSD_valuationFracOf_one_Q] at h
    linarith
  have hpow : ∀ (v : (↥BSD_Lfield_Q)ˣ) (n : ℕ),
      BSD_valuationFracOf_Q BSD_Lfield_Q 𝔭₀ (v ^ n)
        = (n : ℤ) * BSD_valuationFracOf_Q BSD_Lfield_Q 𝔭₀ v := by
    intro v n
    induction n with
    | zero => simp [BSD_valuationFracOf_one_Q]
    | succ n ih =>
        rw [pow_succ, BSD_valuationFracOf_mul_Q, ih]
        push_cast
        ring
  have hzpow : ∀ (v : (↥BSD_Lfield_Q)ˣ) (n : ℤ),
      BSD_valuationFracOf_Q BSD_Lfield_Q 𝔭₀ (v ^ n)
        = n * BSD_valuationFracOf_Q BSD_Lfield_Q 𝔭₀ v := by
    intro v n
    cases n with
    | ofNat n => exact hpow v n
    | negSucc n =>
        rw [zpow_negSucc, hinv, hpow]
        push_cast [Int.negSucc_eq]
        ring
  rw [BSD_unitAdjustBase_Q, BSD_valuationFracOf_mul_Q,
    hzpow, hπF]
  ring

/-- The chosen numerator of the base unit part. -/
noncomputable def BSD_unitPartBaseZ_Q
    (𝔭₀ : Ideal (BSD_OLOf_Q BSD_Lfield_Q))
    (h𝔭₀ : 𝔭₀.IsPrime) (h𝔭₀0 : 𝔭₀ ≠ ⊥)
    (πF : (↥BSD_Lfield_Q)ˣ)
    (hπF : BSD_valuationFracOf_Q BSD_Lfield_Q 𝔭₀ πF = 1)
    (u : (↥BSD_Lfield_Q)ˣ) : BSD_OLOf_Q BSD_Lfield_Q :=
  Classical.choose (BSD_exists_unitRepOf_Q (N := BSD_Lfield_Q) {𝔭₀}
    (fun 𝔓 h𝔓 => by
      rw [Finset.mem_singleton] at h𝔓
      subst h𝔓
      exact ⟨h𝔭₀, h𝔭₀0⟩)
    (BSD_unitAdjustBase_Q 𝔭₀ πF u)
    (fun 𝔓 h𝔓 => by
      rw [Finset.mem_singleton] at h𝔓
      subst h𝔓
      exact BSD_valuationFracOf_unitAdjustBase_Q 𝔓 πF hπF u))

/-- The chosen denominator of the base unit part. -/
noncomputable def BSD_unitPartBaseB_Q
    (𝔭₀ : Ideal (BSD_OLOf_Q BSD_Lfield_Q))
    (h𝔭₀ : 𝔭₀.IsPrime) (h𝔭₀0 : 𝔭₀ ≠ ⊥)
    (πF : (↥BSD_Lfield_Q)ˣ)
    (hπF : BSD_valuationFracOf_Q BSD_Lfield_Q 𝔭₀ πF = 1)
    (u : (↥BSD_Lfield_Q)ˣ) : BSD_OLOf_Q BSD_Lfield_Q :=
  Classical.choose (Classical.choose_spec
    (BSD_exists_unitRepOf_Q (N := BSD_Lfield_Q) {𝔭₀}
      (fun 𝔓 h𝔓 => by
        rw [Finset.mem_singleton] at h𝔓
        subst h𝔓
        exact ⟨h𝔭₀, h𝔭₀0⟩)
      (BSD_unitAdjustBase_Q 𝔭₀ πF u)
      (fun 𝔓 h𝔓 => by
        rw [Finset.mem_singleton] at h𝔓
        subst h𝔓
        exact BSD_valuationFracOf_unitAdjustBase_Q 𝔓 πF
          hπF u)))

/-- The presentation specification of the base
    unit part choices. -/
theorem BSD_unitPartBase_spec_Q
    (𝔭₀ : Ideal (BSD_OLOf_Q BSD_Lfield_Q))
    (h𝔭₀ : 𝔭₀.IsPrime) (h𝔭₀0 : 𝔭₀ ≠ ⊥)
    (πF : (↥BSD_Lfield_Q)ˣ)
    (hπF : BSD_valuationFracOf_Q BSD_Lfield_Q 𝔭₀ πF = 1)
    (u : (↥BSD_Lfield_Q)ˣ) :
    BSD_unitPartBaseZ_Q 𝔭₀ h𝔭₀ h𝔭₀0 πF hπF u ≠ 0
      ∧ BSD_unitPartBaseB_Q 𝔭₀ h𝔭₀ h𝔭₀0 πF hπF u ≠ 0
      ∧ (∀ 𝔓 ∈ ({𝔭₀} : Finset (Ideal (BSD_OLOf_Q BSD_Lfield_Q))),
          BSD_unitPartBaseZ_Q 𝔭₀ h𝔭₀ h𝔭₀0 πF hπF u ∉ 𝔓
            ∧ BSD_unitPartBaseB_Q 𝔭₀ h𝔭₀ h𝔭₀0 πF hπF u ∉ 𝔓)
      ∧ (BSD_unitAdjustBase_Q 𝔭₀ πF u : ↥BSD_Lfield_Q)
        = (BSD_unitPartBaseZ_Q 𝔭₀ h𝔭₀ h𝔭₀0 πF hπF u
            : ↥BSD_Lfield_Q)
          / (BSD_unitPartBaseB_Q 𝔭₀ h𝔭₀ h𝔭₀0 πF hπF u
            : ↥BSD_Lfield_Q) :=
  Classical.choose_spec (Classical.choose_spec
    (BSD_exists_unitRepOf_Q (N := BSD_Lfield_Q) {𝔭₀}
      (fun 𝔓 h𝔓 => by
        rw [Finset.mem_singleton] at h𝔓
        subst h𝔓
        exact ⟨h𝔭₀, h𝔭₀0⟩)
      (BSD_unitAdjustBase_Q 𝔭₀ πF u)
      (fun 𝔓 h𝔓 => by
        rw [Finset.mem_singleton] at h𝔓
        subst h𝔓
        exact BSD_valuationFracOf_unitAdjustBase_Q 𝔓 πF
          hπF u)))

/-- The base unit part: the residue of the adjusted
    unit at `𝔭₀`, computed from the chosen
    presentation. -/
noncomputable def BSD_unitPartBase_Q
    (𝔭₀ : Ideal (BSD_OLOf_Q BSD_Lfield_Q)) [𝔭₀.IsMaximal]
    (h𝔭₀ : 𝔭₀.IsPrime) (h𝔭₀0 : 𝔭₀ ≠ ⊥)
    (πF : (↥BSD_Lfield_Q)ˣ)
    (hπF : BSD_valuationFracOf_Q BSD_Lfield_Q 𝔭₀ πF = 1)
    (u : (↥BSD_Lfield_Q)ˣ) :
    BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀ :=
  Ideal.Quotient.mk 𝔭₀
      (BSD_unitPartBaseZ_Q 𝔭₀ h𝔭₀ h𝔭₀0 πF hπF u)
    / Ideal.Quotient.mk 𝔭₀
      (BSD_unitPartBaseB_Q 𝔭₀ h𝔭₀ h𝔭₀0 πF hπF u)

/-- The base unit part computed from any
    presentation of the base adjustment. -/
theorem BSD_unitPartBase_eq_of_rep_Q
    (𝔭₀ : Ideal (BSD_OLOf_Q BSD_Lfield_Q)) [𝔭₀.IsMaximal]
    (h𝔭₀ : 𝔭₀.IsPrime) (h𝔭₀0 : 𝔭₀ ≠ ⊥)
    (πF : (↥BSD_Lfield_Q)ˣ)
    (hπF : BSD_valuationFracOf_Q BSD_Lfield_Q 𝔭₀ πF = 1)
    (u : (↥BSD_Lfield_Q)ˣ) {z₀ b₀ : BSD_OLOf_Q BSD_Lfield_Q}
    (hz₀ : z₀ ≠ 0) (hb₀ : b₀ ≠ 0)
    (hz₀𝔭 : z₀ ∉ 𝔭₀) (hb₀𝔭 : b₀ ∉ 𝔭₀)
    (hrep : (BSD_unitAdjustBase_Q 𝔭₀ πF u : ↥BSD_Lfield_Q)
      = (z₀ : ↥BSD_Lfield_Q) / (b₀ : ↥BSD_Lfield_Q)) :
    BSD_unitPartBase_Q 𝔭₀ h𝔭₀ h𝔭₀0 πF hπF u
      = Ideal.Quotient.mk 𝔭₀ z₀ / Ideal.Quotient.mk 𝔭₀ b₀ := by
  obtain ⟨hZ, hB, hTB, hrep0⟩ :=
    BSD_unitPartBase_spec_Q 𝔭₀ h𝔭₀ h𝔭₀0 πF hπF u
  have hZ𝔭 : BSD_unitPartBaseZ_Q 𝔭₀ h𝔭₀ h𝔭₀0 πF hπF u
      ∉ 𝔭₀ :=
    (hTB 𝔭₀ (Finset.mem_singleton_self 𝔭₀)).1
  have hB𝔭 : BSD_unitPartBaseB_Q 𝔭₀ h𝔭₀ h𝔭₀0 πF hπF u
      ∉ 𝔭₀ :=
    (hTB 𝔭₀ (Finset.mem_singleton_self 𝔭₀)).2
  have hzz : (z₀ : ↥BSD_Lfield_Q) / (b₀ : ↥BSD_Lfield_Q)
      = (BSD_unitPartBaseZ_Q 𝔭₀ h𝔭₀ h𝔭₀0 πF hπF u
          : ↥BSD_Lfield_Q)
        / (BSD_unitPartBaseB_Q 𝔭₀ h𝔭₀ h𝔭₀0 πF hπF u
          : ↥BSD_Lfield_Q) := hrep.symm.trans hrep0
  have hcross : (z₀ : ↥BSD_Lfield_Q)
        * (BSD_unitPartBaseB_Q 𝔭₀ h𝔭₀ h𝔭₀0 πF hπF u
          : ↥BSD_Lfield_Q)
      = (BSD_unitPartBaseZ_Q 𝔭₀ h𝔭₀ h𝔭₀0 πF hπF u
          : ↥BSD_Lfield_Q) * (b₀ : ↥BSD_Lfield_Q) := by
    have hb0' : (b₀ : ↥BSD_Lfield_Q) ≠ 0 :=
      BSD_OLOf_coe_ne_zero_Q BSD_Lfield_Q hb₀
    have hB' : (BSD_unitPartBaseB_Q 𝔭₀ h𝔭₀ h𝔭₀0 πF hπF u
        : ↥BSD_Lfield_Q) ≠ 0 := BSD_OLOf_coe_ne_zero_Q BSD_Lfield_Q hB
    field_simp [hb0', hB'] at hzz
    linear_combination hzz
  have key : Ideal.Quotient.mk 𝔭₀ z₀
        * Ideal.Quotient.mk 𝔭₀
          (BSD_unitPartBaseB_Q 𝔭₀ h𝔭₀ h𝔭₀0 πF hπF u)
      = Ideal.Quotient.mk 𝔭₀
          (BSD_unitPartBaseZ_Q 𝔭₀ h𝔭₀ h𝔭₀0 πF hπF u)
        * Ideal.Quotient.mk 𝔭₀ b₀ := by
    rw [← map_mul, ← map_mul]
    exact congrArg (Ideal.Quotient.mk 𝔭₀) (by
      exact_mod_cast hcross)
  have hBq : Ideal.Quotient.mk 𝔭₀
        (BSD_unitPartBaseB_Q 𝔭₀ h𝔭₀ h𝔭₀0 πF hπF u) ≠ 0 := by
    rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact hB𝔭
  have hb0q : Ideal.Quotient.mk 𝔭₀ b₀ ≠ 0 := by
    rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact hb₀𝔭
  rw [BSD_unitPartBase_Q, div_eq_iff hBq, div_mul_eq_mul_div,
    eq_div_iff hb0q]
  linear_combination -key

/-- The base unit part is nonzero. -/
theorem BSD_unitPartBase_ne_zero_Q
    (𝔭₀ : Ideal (BSD_OLOf_Q BSD_Lfield_Q)) [𝔭₀.IsMaximal]
    (h𝔭₀ : 𝔭₀.IsPrime) (h𝔭₀0 : 𝔭₀ ≠ ⊥)
    (πF : (↥BSD_Lfield_Q)ˣ)
    (hπF : BSD_valuationFracOf_Q BSD_Lfield_Q 𝔭₀ πF = 1)
    (u : (↥BSD_Lfield_Q)ˣ) :
    BSD_unitPartBase_Q 𝔭₀ h𝔭₀ h𝔭₀0 πF hπF u ≠ 0 := by
  obtain ⟨hZ, hB, hTB, -⟩ :=
    BSD_unitPartBase_spec_Q 𝔭₀ h𝔭₀ h𝔭₀0 πF hπF u
  have hZ𝔭 : BSD_unitPartBaseZ_Q 𝔭₀ h𝔭₀ h𝔭₀0 πF hπF u
      ∉ 𝔭₀ :=
    (hTB 𝔭₀ (Finset.mem_singleton_self 𝔭₀)).1
  have hB𝔭 : BSD_unitPartBaseB_Q 𝔭₀ h𝔭₀ h𝔭₀0 πF hπF u
      ∉ 𝔭₀ :=
    (hTB 𝔭₀ (Finset.mem_singleton_self 𝔭₀)).2
  rw [BSD_unitPartBase_Q]
  exact div_ne_zero
    (by rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]; exact hZ𝔭)
    (by rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]; exact hB𝔭)

end UnitPartBase

section TransportD4

variable [FiniteDimensional ℚ ↥BSD_Lfield_Q]

/-- The factorization of a principal ideal at a
    prime is positive iff the generator lies in
    the prime. -/
theorem BSD_factorization_span_singleton_pos_iff_Q
    {N : IntermediateField ℚ BSD_KbarQ}
    [FiniteDimensional ℚ ↥N]
    {𝔓 : Ideal (BSD_OLOf_Q N)} (h𝔓 : 𝔓.IsPrime)
    (h𝔓0 : 𝔓 ≠ ⊥) {x : BSD_OLOf_Q N} (hx : x ≠ 0) :
    0 < factorization (Ideal.span {x}) 𝔓 ↔ x ∈ 𝔓 := by
  have hspan : Ideal.span {x} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact hx
  constructor
  · intro h
    have hdvd : 𝔓 ^ 1 ∣ Ideal.span {x} :=
      (BSD_le_factorizationOf_iff_Q h𝔓 h𝔓0 hspan 1).mp h
    rw [pow_one, Ideal.dvd_iff_le] at hdvd
    exact hdvd (Ideal.mem_span_singleton_self x)
  · intro hxP
    have hdvd : 𝔓 ^ 1 ∣ Ideal.span {x} := by
      rw [pow_one, Ideal.dvd_iff_le, Ideal.span_le]
      exact Set.singleton_subset_iff.mpr hxP
    exact (BSD_le_factorizationOf_iff_Q h𝔓 h𝔓0 hspan 1).mpr
      hdvd

/-- The prime of `𝓞_{Lfield}` above the contracted
    prime, transported along the embedding
    equivalence. -/
noncomputable def BSD_primeOver_Q (𝔯 : BSD_PlaceQ) :
    Ideal (BSD_OLOf_Q BSD_Lfield_Q) :=
  Ideal.map
    (NumberField.RingOfIntegers.mapRingEquiv
      BSD_LfieldEquiv_Q.toRingEquiv).toRingHom
    (BSD_contractToL_Q 𝔯)

/-- Mapping the transported prime back along the
    equivalence recovers the contracted prime. -/
theorem BSD_map_symm_primeOver_Q (𝔯 : BSD_PlaceQ) :
    Ideal.map
        (NumberField.RingOfIntegers.mapRingEquiv
          BSD_LfieldEquiv_Q.toRingEquiv).symm.toRingHom
        (BSD_primeOver_Q 𝔯)
      = BSD_contractToL_Q 𝔯 := by
  have hcomp :
      (NumberField.RingOfIntegers.mapRingEquiv
          BSD_LfieldEquiv_Q.toRingEquiv).symm.toRingHom.comp
        (NumberField.RingOfIntegers.mapRingEquiv
          BSD_LfieldEquiv_Q.toRingEquiv).toRingHom
        = RingHom.id _ := by
    apply RingHom.ext
    intro x
    show (NumberField.RingOfIntegers.mapRingEquiv
          BSD_LfieldEquiv_Q.toRingEquiv).symm
        ((NumberField.RingOfIntegers.mapRingEquiv
          BSD_LfieldEquiv_Q.toRingEquiv) x) = x
    exact RingEquiv.symm_apply_apply _ x
  rw [BSD_primeOver_Q, Ideal.map_map, hcomp, Ideal.map_id]

/-- The transported prime is prime. -/
theorem BSD_primeOver_isPrime_Q (𝔯 : BSD_PlaceQ) :
    (BSD_primeOver_Q 𝔯).IsPrime := by
  have h : BSD_primeOver_Q 𝔯
      = Ideal.comap
          (NumberField.RingOfIntegers.mapRingEquiv
            BSD_LfieldEquiv_Q.toRingEquiv).symm.toRingHom
          (BSD_contractToL_Q 𝔯) := by
    rw [BSD_primeOver_Q]
    exact Ideal.map_comap_of_equiv
      (NumberField.RingOfIntegers.mapRingEquiv
        BSD_LfieldEquiv_Q.toRingEquiv)
  rw [h]
  exact (BSD_contractToL_isPrime_Q 𝔯).comap _

/-- The transported prime is nonzero. -/
theorem BSD_primeOver_ne_bot_Q (𝔯 : BSD_PlaceQ) :
    BSD_primeOver_Q 𝔯 ≠ ⊥ := by
  intro hbot
  have hP := BSD_map_symm_primeOver_Q 𝔯
  rw [hbot, Ideal.map_bot] at hP
  exact BSD_contractToL_ne_bot_Q 𝔯 hP.symm

/-- The transported prime as a comap. -/
theorem BSD_contractToL_eq_comap_primeOver_Q
    (𝔯 : BSD_PlaceQ) :
    BSD_contractToL_Q 𝔯
      = Ideal.comap
          (NumberField.RingOfIntegers.mapRingEquiv
            BSD_LfieldEquiv_Q.toRingEquiv).toRingHom
          (BSD_primeOver_Q 𝔯) := by
  rw [← BSD_map_symm_primeOver_Q 𝔯]
  exact Ideal.map_comap_of_equiv
    (NumberField.RingOfIntegers.mapRingEquiv
      BSD_LfieldEquiv_Q.toRingEquiv).symm

/-- Valuation transport at the transported prime:
    the `Lfield`-side valuation of the transported
    pin is the Schaefer-side valuation of the pin. -/
theorem BSD_valuationFracOf_primeOver_map_Q
    (𝔯 : BSD_PlaceQ) (π : BSD_SchaeferL_Qˣ) :
    BSD_valuationFracOf_Q BSD_Lfield_Q (BSD_primeOver_Q 𝔯)
        (Units.map BSD_LfieldEquiv_Q.toRingEquiv.toMonoidHom
          π)
      = BSD_valuationFrac_Q (BSD_contractToL_Q 𝔯) π := by
  have hT1 := BSD_valuationFrac_transport_Q
    (BSD_primeOver_Q 𝔯) π
  rw [BSD_map_symm_primeOver_Q] at hT1
  exact hT1.symm

/-- The fixed-extension norm of an inverse
    element. -/
theorem BSD_normOf_inv_elem_Q
    (M : IntermediateField ↥BSD_Lfield_Q BSD_KbarQ)
    [FiniteDimensional ↥BSD_Lfield_Q ↥M] (x : ↥M)
    (hx : x ≠ 0) :
    BSD_normOf_Q M x⁻¹ = (BSD_normOf_Q M x)⁻¹ := by
  have h1 : BSD_normOf_Q M x⁻¹ * BSD_normOf_Q M x = 1 := by
    rw [← BSD_normOf_mul_Q, inv_mul_cancel₀ hx,
      BSD_normOf_one_Q]
  exact eq_inv_of_mul_eq_one_left h1

/-- The base leg at a prime of the embedded `L`:
    the quadratic character of the base unit part. -/
noncomputable def BSD_legBase_Q
    (𝔭₀ : Ideal (BSD_OLOf_Q BSD_Lfield_Q)) [𝔭₀.IsMaximal]
    (h𝔭₀ : 𝔭₀.IsPrime) (h𝔭₀0 : 𝔭₀ ≠ ⊥)
    (πF : (↥BSD_Lfield_Q)ˣ)
    (hπF : BSD_valuationFracOf_Q BSD_Lfield_Q 𝔭₀ πF = 1)
    (u : (↥BSD_Lfield_Q)ˣ) : ZMod 2 :=
  if IsSquare (BSD_unitPartBase_Q 𝔭₀ h𝔭₀ h𝔭₀0 πF hπF u)
    then 0 else 1

end TransportD4

section LegPinTransport

variable [FiniteDimensional ℚ ↥BSD_Lfield_Q]

/-- **Transport of the pinned leg along the
    fixed-extension norm**: at a fibre-unit `w`
    (given by a presentation whose numerator and
    denominator avoid every prime above the
    transported prime), the pinned leg of the
    class of the transfer equals the base leg of
    the norm unit at the transported prime. -/
theorem BSD_legPin_transferNormOf_Q
    (𝔯 : BSD_PlaceQ) (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q (BSD_contractToL_Q 𝔯) π = 1)
    (M : IntermediateField ↥BSD_Lfield_Q BSD_KbarQ)
    [FiniteDimensional ↥BSD_Lfield_Q ↥M]
    [FiniteDimensional ℚ ↥(M.restrictScalars ℚ)]
    [(BSD_primeOver_Q 𝔯).IsMaximal]
    (w : (↥M)ˣ)
    {z₀ b₀ : BSD_OLOf_Q (M.restrictScalars ℚ)}
    (hz₀ : z₀ ≠ 0) (hb₀ : b₀ ≠ 0)
    (hz₀T : ∀ 𝔓 : (BSD_primeOver_Q 𝔯).primesOver
        (BSD_OLOf_Q (M.restrictScalars ℚ)), z₀ ∉ 𝔓.1)
    (hb₀T : ∀ 𝔓 : (BSD_primeOver_Q 𝔯).primesOver
        (BSD_OLOf_Q (M.restrictScalars ℚ)), b₀ ∉ 𝔓.1)
    (hrep : (BSD_unitRestrictScalars_Q w
        : ↥(M.restrictScalars ℚ))
      = (z₀ : ↥(M.restrictScalars ℚ))
        / (b₀ : ↥(M.restrictScalars ℚ))) :
    BSD_legPin_Q 𝔯 π hπ
        (BSD_SchaeferClassOf_Q (BSD_transferNormOf_Q M w))
      = BSD_legBase_Q (BSD_primeOver_Q 𝔯)
          (BSD_primeOver_isPrime_Q 𝔯)
          (BSD_primeOver_ne_bot_Q 𝔯)
          (Units.map BSD_LfieldEquiv_Q.toRingEquiv.toMonoidHom
            π)
          ((BSD_valuationFracOf_primeOver_map_Q 𝔯 π).trans
            hπ)
          (Units.mk0 (BSD_normOf_Q M (w : ↥M))
            (BSD_normOf_ne_zero_Q M (w : ↥M)
              (Units.ne_zero w))) := by
  classical
  set E := NumberField.RingOfIntegers.mapRingEquiv
    BSD_LfieldEquiv_Q.toRingEquiv with hEdef
  have hIJ : BSD_primeOver_Q 𝔯
      = Ideal.map
          (E : BSD_SchaeferOL_Q →+* BSD_OLOf_Q BSD_Lfield_Q)
          (BSD_contractToL_Q 𝔯) := rfl
  set 𝔭T := BSD_primeOver_Q 𝔯 with h𝔭Tdef
  set πF := Units.map BSD_LfieldEquiv_Q.toRingEquiv.toMonoidHom
    π with hπFdef
  have hπF : BSD_valuationFracOf_Q BSD_Lfield_Q 𝔭T πF = 1 :=
    (BSD_valuationFracOf_primeOver_map_Q 𝔯 π).trans hπ
  have h𝔭Tprime : 𝔭T.IsPrime := BSD_primeOver_isPrime_Q 𝔯
  have h𝔭T0 : 𝔭T ≠ ⊥ := BSD_primeOver_ne_bot_Q 𝔯
  haveI : 𝔭T.IsMaximal :=
    IsDedekindDomain.HeightOneSpectrum.isMaximal
      ⟨𝔭T, h𝔭Tprime, h𝔭T0⟩
  -- S1: the fibre valuations of `w` vanish.
  have hS1 : ∀ 𝔓 : 𝔭T.primesOver
        (BSD_OLOf_Q (M.restrictScalars ℚ)),
      BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓.1
          (BSD_unitRestrictScalars_Q w) = 0 := by
    intro 𝔓
    have h𝔓prime : 𝔓.1.IsPrime := 𝔓.2.1
    have h𝔓0 : 𝔓.1 ≠ ⊥ :=
      Ideal.ne_bot_of_mem_primesOver h𝔭T0 𝔓.2
    have hfz : factorization (Ideal.span {z₀}) 𝔓.1 = 0 := by
      by_contra hne
      exact hz₀T 𝔓
        ((BSD_factorization_span_singleton_pos_iff_Q
          h𝔓prime h𝔓0 hz₀).mp (Nat.pos_of_ne_zero hne))
    have hfb : factorization (Ideal.span {b₀}) 𝔓.1 = 0 := by
      by_contra hne
      exact hb₀T 𝔓
        ((BSD_factorization_span_singleton_pos_iff_Q
          h𝔓prime h𝔓0 hb₀).mp (Nat.pos_of_ne_zero hne))
    rw [BSD_valuationFracOf_spec_Q (M.restrictScalars ℚ) 𝔓.1
      hb₀ hrep, hfz, hfb]
    simp
  -- S2: the norm unit has valuation zero at `𝔭T`.
  have hS2 : BSD_valuationFracOf_Q BSD_Lfield_Q 𝔭T
      (Units.mk0 (BSD_normOf_Q M (w : ↥M))
        (BSD_normOf_ne_zero_Q M (w : ↥M) (Units.ne_zero w)))
      = 0 := by
    rw [BSD_valuationFracOf_normOf_Q 𝔭T h𝔭Tprime h𝔭T0 w]
    apply Finset.sum_eq_zero
    intro 𝔓 h𝔓
    rw [IsDedekindDomain.mem_primesOverFinset_iff h𝔭T0] at h𝔓
    rw [show BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓
        (BSD_unitRestrictScalars_Q w) = 0 from hS1 ⟨𝔓, h𝔓⟩,
      mul_zero]
  -- The presentation elements viewed in `M`.
  set z₀M : ↥M := ((z₀ : ↥(M.restrictScalars ℚ)) : ↥M)
    with hz₀Mdef
  set b₀M : ↥M := ((b₀ : ↥(M.restrictScalars ℚ)) : ↥M)
    with hb₀Mdef
  have hz₀M0 : z₀M ≠ 0 := BSD_OLOf_coe_ne_zero_Q _ hz₀
  have hb₀M0 : b₀M ≠ 0 := BSD_OLOf_coe_ne_zero_Q _ hb₀
  -- S3: the norm of `w` is the quotient of the
  -- integer norms of the presentation.
  have hnormz : ((Algebra.intNorm
        (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ)) z₀
      : BSD_OLOf_Q BSD_Lfield_Q) : ↥BSD_Lfield_Q)
      = BSD_normOf_Q M z₀M := by
    have h := Algebra.algebraMap_intNorm
      (A := BSD_OLOf_Q BSD_Lfield_Q)
      (B := BSD_OLOf_Q (M.restrictScalars ℚ))
      (K := ↥BSD_Lfield_Q) (L := ↥(M.restrictScalars ℚ)) z₀
    exact h
  have hnormb : ((Algebra.intNorm
        (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ)) b₀
      : BSD_OLOf_Q BSD_Lfield_Q) : ↥BSD_Lfield_Q)
      = BSD_normOf_Q M b₀M := by
    have h := Algebra.algebraMap_intNorm
      (A := BSD_OLOf_Q BSD_Lfield_Q)
      (B := BSD_OLOf_Q (M.restrictScalars ℚ))
      (K := ↥BSD_Lfield_Q) (L := ↥(M.restrictScalars ℚ)) b₀
    exact h
  have hnormrep : BSD_normOf_Q M (w : ↥M)
      = ((Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
            (BSD_OLOf_Q (M.restrictScalars ℚ)) z₀
          : BSD_OLOf_Q BSD_Lfield_Q) : ↥BSD_Lfield_Q)
        / ((Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
            (BSD_OLOf_Q (M.restrictScalars ℚ)) b₀
          : BSD_OLOf_Q BSD_Lfield_Q) : ↥BSD_Lfield_Q) := by
    have hnormw : BSD_normOf_Q M (w : ↥M)
        = BSD_normOf_Q M (z₀M / b₀M) := by
      have hdiv : ((z₀ : ↥(M.restrictScalars ℚ))
          / (b₀ : ↥(M.restrictScalars ℚ))) = z₀M / b₀M :=
        rfl
      show BSD_normOf_Q M
          ((BSD_unitRestrictScalars_Q w
            : ↥(M.restrictScalars ℚ)))
        = BSD_normOf_Q M (z₀M / b₀M)
      rw [hrep, hdiv]
    rw [hnormw, div_eq_mul_inv, BSD_normOf_mul_Q,
      BSD_normOf_inv_elem_Q _ b₀M hb₀M0,
      ← hnormz, ← hnormb, div_eq_mul_inv]
  -- S4: the base unit part of the norm unit is
  -- computed by the integer-norm presentation.
  have hnz₀ : Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
      (BSD_OLOf_Q (M.restrictScalars ℚ)) z₀ ≠ 0 := by
    intro h
    have h2 : ((Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ)) z₀
        : BSD_OLOf_Q BSD_Lfield_Q) : ↥BSD_Lfield_Q) ≠ 0 :=
      hnormz ▸ BSD_normOf_ne_zero_Q M _
        (BSD_OLOf_coe_ne_zero_Q _ hz₀)
    exact h2 (by rw [h]; rfl)
  have hnzb : Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
      (BSD_OLOf_Q (M.restrictScalars ℚ)) b₀ ≠ 0 := by
    intro h
    have h2 : ((Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ)) b₀
        : BSD_OLOf_Q BSD_Lfield_Q) : ↥BSD_Lfield_Q) ≠ 0 :=
      hnormb ▸ BSD_normOf_ne_zero_Q M _
        (BSD_OLOf_coe_ne_zero_Q _ hb₀)
    exact h2 (by rw [h]; rfl)
  have hone : ∀ 𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ)),
      factorization (Ideal.span {(1 : BSD_OLOf_Q
        (M.restrictScalars ℚ))}) 𝔓 = 0 := by
    intro 𝔓
    rw [Ideal.span_singleton_one, ← Ideal.one_eq_top,
      factorization_eq_count,
      UniqueFactorizationMonoid.normalizedFactors_one]
    simp
  have hvalz₀ : BSD_valuationFracOf_Q BSD_Lfield_Q 𝔭T
      (Units.mk0 (BSD_normOf_Q M z₀M)
        (BSD_normOf_ne_zero_Q M z₀M hz₀M0)) = 0 := by
    have hsum : (∑ 𝔓 ∈ IsDedekindDomain.primesOverFinset 𝔭T
          (BSD_OLOf_Q (M.restrictScalars ℚ)),
        (𝔓.inertiaDeg (BSD_OLOf_Q BSD_Lfield_Q) : ℤ)
          * BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓
              (BSD_unitRestrictScalars_Q
                (Units.mk0 z₀M hz₀M0))) = 0 := by
      apply Finset.sum_eq_zero
      intro 𝔓 h𝔓
      rw [IsDedekindDomain.mem_primesOverFinset_iff h𝔭T0]
        at h𝔓
      have h𝔓prime : 𝔓.IsPrime :=
        (⟨𝔓, h𝔓⟩ : 𝔭T.primesOver
          (BSD_OLOf_Q (M.restrictScalars ℚ))).2.1
      have h𝔓0 : 𝔓 ≠ ⊥ :=
        Ideal.ne_bot_of_mem_primesOver h𝔭T0 h𝔓
      have hfz : factorization (Ideal.span {z₀}) 𝔓 = 0 := by
        by_contra hne
        exact hz₀T ⟨𝔓, h𝔓⟩
          ((BSD_factorization_span_singleton_pos_iff_Q
            h𝔓prime h𝔓0 hz₀).mp (Nat.pos_of_ne_zero hne))
      have hval : BSD_valuationFracOf_Q (M.restrictScalars ℚ)
          𝔓 (BSD_unitRestrictScalars_Q
            (Units.mk0 z₀M hz₀M0)) = 0 := by
        rw [BSD_valuationFracOf_spec_Q (M.restrictScalars ℚ) 𝔓
          (z₁ := z₀)
          (z₂ := (1 : BSD_OLOf_Q (M.restrictScalars ℚ)))
          (one_ne_zero)
          (by rw [show ((BSD_unitRestrictScalars_Q
                (Units.mk0 z₀M hz₀M0)
              : (↥(M.restrictScalars ℚ))ˣ)
              : ↥(M.restrictScalars ℚ))
              = ((z₀ : BSD_OLOf_Q (M.restrictScalars ℚ))
                : ↥(M.restrictScalars ℚ)) from rfl]; simp),
          hfz, hone 𝔓]
        simp
      rw [hval, mul_zero]
    have hb2 := BSD_valuationFracOf_normOf_Q 𝔭T h𝔭Tprime
      h𝔭T0 (Units.mk0 z₀M hz₀M0)
    rw [hsum] at hb2
    exact hb2
  have hnm₀ : Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
      (BSD_OLOf_Q (M.restrictScalars ℚ)) z₀ ∉ 𝔭T := by
    intro hmem
    have hspec := BSD_valuationFracOf_spec_Q BSD_Lfield_Q 𝔭T
      (z₁ := Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ)) z₀)
      (z₂ := (1 : BSD_OLOf_Q BSD_Lfield_Q))
      (u := Units.mk0 (BSD_normOf_Q M z₀M)
        (BSD_normOf_ne_zero_Q M z₀M hz₀M0))
      (one_ne_zero)
      (by
        have h1 : ((Units.mk0 (BSD_normOf_Q M z₀M)
              (BSD_normOf_ne_zero_Q M z₀M hz₀M0)
            : (↥BSD_Lfield_Q)ˣ) : ↥BSD_Lfield_Q)
            = BSD_normOf_Q M z₀M := rfl
        rw [h1, ← hnormz]
        simp)
    rw [hvalz₀] at hspec
    have honeT : factorization (Ideal.span
        {(1 : BSD_OLOf_Q BSD_Lfield_Q)}) 𝔭T = 0 := by
      rw [Ideal.span_singleton_one, ← Ideal.one_eq_top,
        factorization_eq_count,
        UniqueFactorizationMonoid.normalizedFactors_one]
      simp
    rw [honeT] at hspec
    have hpos : 0 < factorization (Ideal.span
        {Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
          (BSD_OLOf_Q (M.restrictScalars ℚ)) z₀}) 𝔭T :=
      (BSD_factorization_span_singleton_pos_iff_Q
        h𝔭Tprime h𝔭T0 hnz₀).mpr hmem
    have hcast : (factorization (Ideal.span
        {Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
          (BSD_OLOf_Q (M.restrictScalars ℚ)) z₀}) 𝔭T : ℤ)
        = 0 := by omega
    have hfac : factorization (Ideal.span
        {Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
          (BSD_OLOf_Q (M.restrictScalars ℚ)) z₀}) 𝔭T
        = 0 := by exact_mod_cast hcast
    exact hpos.ne' hfac
  have hnmb : Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
      (BSD_OLOf_Q (M.restrictScalars ℚ)) b₀ ∉ 𝔭T := by
    intro hmem
    have hvalb : BSD_valuationFracOf_Q BSD_Lfield_Q 𝔭T
        (Units.mk0 (BSD_normOf_Q M b₀M)
          (BSD_normOf_ne_zero_Q M b₀M hb₀M0)) = 0 := by
      have hsum : (∑ 𝔓 ∈ IsDedekindDomain.primesOverFinset
            𝔭T (BSD_OLOf_Q (M.restrictScalars ℚ)),
          (𝔓.inertiaDeg (BSD_OLOf_Q BSD_Lfield_Q) : ℤ)
            * BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓
                (BSD_unitRestrictScalars_Q
                  (Units.mk0 b₀M hb₀M0))) = 0 := by
        apply Finset.sum_eq_zero
        intro 𝔓 h𝔓
        rw [IsDedekindDomain.mem_primesOverFinset_iff h𝔭T0]
          at h𝔓
        have h𝔓prime : 𝔓.IsPrime :=
          (⟨𝔓, h𝔓⟩ : 𝔭T.primesOver
            (BSD_OLOf_Q (M.restrictScalars ℚ))).2.1
        have h𝔓0 : 𝔓 ≠ ⊥ :=
          Ideal.ne_bot_of_mem_primesOver h𝔭T0 h𝔓
        have hfb : factorization (Ideal.span {b₀}) 𝔓 = 0 := by
          by_contra hne
          exact hb₀T ⟨𝔓, h𝔓⟩
            ((BSD_factorization_span_singleton_pos_iff_Q
              h𝔓prime h𝔓0 hb₀).mp (Nat.pos_of_ne_zero hne))
        have hval : BSD_valuationFracOf_Q
            (M.restrictScalars ℚ) 𝔓
            (BSD_unitRestrictScalars_Q
              (Units.mk0 b₀M hb₀M0)) = 0 := by
          rw [BSD_valuationFracOf_spec_Q
            (M.restrictScalars ℚ) 𝔓
            (z₁ := b₀)
            (z₂ := (1 : BSD_OLOf_Q (M.restrictScalars ℚ)))
            (one_ne_zero)
            (by rw [show ((BSD_unitRestrictScalars_Q
                  (Units.mk0 b₀M hb₀M0)
                : (↥(M.restrictScalars ℚ))ˣ)
                : ↥(M.restrictScalars ℚ))
                = ((b₀ : BSD_OLOf_Q (M.restrictScalars ℚ))
                  : ↥(M.restrictScalars ℚ)) from rfl]; simp),
            hfb, hone 𝔓]
          simp
        rw [hval, mul_zero]
      have hb2 := BSD_valuationFracOf_normOf_Q 𝔭T h𝔭Tprime
        h𝔭T0 (Units.mk0 b₀M hb₀M0)
      rw [hsum] at hb2
      exact hb2
    have hspec := BSD_valuationFracOf_spec_Q BSD_Lfield_Q 𝔭T
      (z₁ := Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ)) b₀)
      (z₂ := (1 : BSD_OLOf_Q BSD_Lfield_Q))
      (u := Units.mk0 (BSD_normOf_Q M b₀M)
        (BSD_normOf_ne_zero_Q M b₀M hb₀M0))
      (one_ne_zero)
      (by
        have h1 : ((Units.mk0 (BSD_normOf_Q M b₀M)
              (BSD_normOf_ne_zero_Q M b₀M hb₀M0)
            : (↥BSD_Lfield_Q)ˣ) : ↥BSD_Lfield_Q)
            = BSD_normOf_Q M b₀M := rfl
        rw [h1, ← hnormb]
        simp)
    rw [hvalb] at hspec
    have honeT : factorization (Ideal.span
        {(1 : BSD_OLOf_Q BSD_Lfield_Q)}) 𝔭T = 0 := by
      rw [Ideal.span_singleton_one, ← Ideal.one_eq_top,
        factorization_eq_count,
        UniqueFactorizationMonoid.normalizedFactors_one]
      simp
    rw [honeT] at hspec
    have hpos : 0 < factorization (Ideal.span
        {Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
          (BSD_OLOf_Q (M.restrictScalars ℚ)) b₀}) 𝔭T :=
      (BSD_factorization_span_singleton_pos_iff_Q
        h𝔭Tprime h𝔭T0 hnzb).mpr hmem
    have hcast : (factorization (Ideal.span
        {Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
          (BSD_OLOf_Q (M.restrictScalars ℚ)) b₀}) 𝔭T : ℤ)
        = 0 := by omega
    have hfac : factorization (Ideal.span
        {Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
          (BSD_OLOf_Q (M.restrictScalars ℚ)) b₀}) 𝔭T
        = 0 := by exact_mod_cast hcast
    exact hpos.ne' hfac
  have hS4 : BSD_unitPartBase_Q 𝔭T
        (BSD_primeOver_isPrime_Q 𝔯) (BSD_primeOver_ne_bot_Q 𝔯)
        πF ((BSD_valuationFracOf_primeOver_map_Q 𝔯 π).trans
          hπ)
        (Units.mk0 (BSD_normOf_Q M (w : ↥M))
          (BSD_normOf_ne_zero_Q M (w : ↥M) (Units.ne_zero w)))
      = Ideal.Quotient.mk 𝔭T
          (Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
            (BSD_OLOf_Q (M.restrictScalars ℚ)) z₀)
        / Ideal.Quotient.mk 𝔭T
          (Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
            (BSD_OLOf_Q (M.restrictScalars ℚ)) b₀) := by
    apply BSD_unitPartBase_eq_of_rep_Q 𝔭T
      (BSD_primeOver_isPrime_Q 𝔯) (BSD_primeOver_ne_bot_Q 𝔯)
      πF ((BSD_valuationFracOf_primeOver_map_Q 𝔯 π).trans
        hπ) _ hnz₀ hnzb hnm₀ hnmb
    have hadj : BSD_unitAdjustBase_Q 𝔭T πF
        (Units.mk0 (BSD_normOf_Q M (w : ↥M))
          (BSD_normOf_ne_zero_Q M (w : ↥M) (Units.ne_zero w)))
        = Units.mk0 (BSD_normOf_Q M (w : ↥M))
          (BSD_normOf_ne_zero_Q M (w : ↥M)
            (Units.ne_zero w)) := by
      rw [BSD_unitAdjustBase_Q, hS2]
      simp
    rw [hadj]
    exact hnormrep
  -- S5: the Schaefer-side computation.
  obtain ⟨s, hs⟩ := BSD_classRep_classOf_Q
    (BSD_transferNormOf_Q M w)
  have hvU : BSD_valuationFrac_Q (BSD_contractToL_Q 𝔯)
      (BSD_transferNormOf_Q M w) = 0 := by
    have hT := BSD_valuationFracOf_primeOver_map_Q 𝔯
      (BSD_transferNormOf_Q M w)
    have hmap : Units.map
          BSD_LfieldEquiv_Q.toRingEquiv.toMonoidHom
          (BSD_transferNormOf_Q M w)
        = Units.mk0 (BSD_normOf_Q M (w : ↥M))
          (BSD_normOf_ne_zero_Q M (w : ↥M)
            (Units.ne_zero w)) := by
      apply Units.ext
      show BSD_LfieldEquiv_Q
          (BSD_transferNormOf_Q M w : BSD_SchaeferL_Q)
        = BSD_normOf_Q M (w : ↥M)
      rw [BSD_transferNormOf_val_Q, AlgEquiv.apply_symm_apply]
    rw [hmap, hS2] at hT
    exact hT.symm
  set t : BSD_SchaeferL_Qˣ :=
    s * π ^ (-(BSD_valuationFrac_Q (BSD_contractToL_Q 𝔯) s))
    with htdef
  have ht0 : BSD_valuationFrac_Q (BSD_contractToL_Q 𝔯) t
      = 0 := by
    rw [htdef, BSD_valuationFrac_mul_Q,
      BSD_valuationFrac_zpow_Q, hπ]
    ring
  have hpar : BSD_valuationParity_Q (BSD_contractToL_Q 𝔯)
        (BSD_SchaeferClassOf_Q (BSD_transferNormOf_Q M w))
      = 2 * BSD_valuationFrac_Q (BSD_contractToL_Q 𝔯) s := by
    have e1 : BSD_valuationParity_Q (BSD_contractToL_Q 𝔯)
          (BSD_SchaeferClassOf_Q (BSD_transferNormOf_Q M w))
        = BSD_valuationFrac_Q (BSD_contractToL_Q 𝔯)
          (BSD_classRep_Q (BSD_SchaeferClassOf_Q
            (BSD_transferNormOf_Q M w))) := rfl
    rw [e1, hs, BSD_valuationFrac_mul_Q,
      BSD_valuationFrac_mul_Q, hvU]
    ring
  have hadj : BSD_unitAdjustPin_Q 𝔯 π
        (BSD_SchaeferClassOf_Q (BSD_transferNormOf_Q M w))
      = BSD_transferNormOf_Q M w * (t * t) := by
    have hpow : π ^ (-(2 * BSD_valuationFrac_Q
          (BSD_contractToL_Q 𝔯) s))
        = π ^ (-(BSD_valuationFrac_Q (BSD_contractToL_Q 𝔯) s))
          * π ^ (-(BSD_valuationFrac_Q
              (BSD_contractToL_Q 𝔯) s)) := by
      rw [show -(2 * BSD_valuationFrac_Q
            (BSD_contractToL_Q 𝔯) s)
          = -(BSD_valuationFrac_Q (BSD_contractToL_Q 𝔯) s)
            + -(BSD_valuationFrac_Q (BSD_contractToL_Q 𝔯) s)
          by ring, zpow_add]
    rw [BSD_unitAdjustPin_Q, hpar, hs, hpow, htdef]
    ac_rfl
  obtain ⟨Zt, Bt, hZt, hBt, hZt𝔭, hBt𝔭, hrept⟩ :=
    BSD_exists_unitRep_Q 𝔯 t ht0
  set Zu : BSD_SchaeferOL_Q := E.symm
    (Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
      (BSD_OLOf_Q (M.restrictScalars ℚ)) z₀) with hZudef
  set Bu : BSD_SchaeferOL_Q := E.symm
    (Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
      (BSD_OLOf_Q (M.restrictScalars ℚ)) b₀) with hBudef
  have hEZu : E Zu
      = Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ)) z₀ := by
    rw [hZudef]
    exact RingEquiv.apply_symm_apply _ _
  have hEBu : E Bu
      = Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ)) b₀ := by
    rw [hBudef]
    exact RingEquiv.apply_symm_apply _ _
  have hZu0 : Zu ≠ 0 := by
    intro h
    apply hnz₀
    have h2 := congrArg E h
    rw [hZudef, RingEquiv.apply_symm_apply, map_zero] at h2
    exact h2
  have hBu0 : Bu ≠ 0 := by
    intro h
    apply hnzb
    have h2 := congrArg E h
    rw [hBudef, RingEquiv.apply_symm_apply, map_zero] at h2
    exact h2
  have hZu𝔭 : Zu ∉ BSD_contractToL_Q 𝔯 := by
    intro h
    rw [BSD_contractToL_eq_comap_primeOver_Q,
      Ideal.mem_comap] at h
    have h2 : E Zu ∈ 𝔭T := h
    rw [hEZu] at h2
    exact hnm₀ h2
  have hBu𝔭 : Bu ∉ BSD_contractToL_Q 𝔯 := by
    intro h
    rw [BSD_contractToL_eq_comap_primeOver_Q,
      Ideal.mem_comap] at h
    have h2 : E Bu ∈ 𝔭T := h
    rw [hEBu] at h2
    exact hnmb h2
  have hcoe : ∀ z : BSD_SchaeferOL_Q,
      ((E z : BSD_OLOf_Q BSD_Lfield_Q) : ↥BSD_Lfield_Q)
        = BSD_LfieldEquiv_Q (z : BSD_SchaeferL_Q) :=
    fun z => rfl
  have hurep : (BSD_transferNormOf_Q M w : BSD_SchaeferL_Q)
      = (Zu : BSD_SchaeferL_Q) / (Bu : BSD_SchaeferL_Q) := by
    apply BSD_LfieldEquiv_Q.injective
    rw [BSD_transferNormOf_val_Q,
      BSD_LfieldEquiv_Q.apply_symm_apply, map_div₀,
      ← hcoe Zu, ← hcoe Bu, hEZu, hEBu, hnormrep]
  have hrepab : (BSD_unitAdjustPin_Q 𝔯 π
        (BSD_SchaeferClassOf_Q (BSD_transferNormOf_Q M w))
        : BSD_SchaeferL_Q)
      = ((Zu * (Zt * Zt) : BSD_SchaeferOL_Q)
          : BSD_SchaeferL_Q)
        / ((Bu * (Bt * Bt) : BSD_SchaeferOL_Q)
          : BSD_SchaeferL_Q) := by
    rw [hadj]
    push_cast only [Units.val_mul]
    rw [hurep, hrept, div_mul_div_comm, div_mul_div_comm]
    push_cast
    ring_nf
  have hmulnot : ∀ {x y : BSD_SchaeferOL_Q},
      x ∉ BSD_contractToL_Q 𝔯 → y ∉ BSD_contractToL_Q 𝔯 →
      x * y ∉ BSD_contractToL_Q 𝔯 :=
    fun hx hy h =>
      ((BSD_contractToL_isPrime_Q 𝔯).mem_or_mem h).elim hx hy
  have hup := BSD_unitPartPin_eq_of_rep_Q 𝔯 π hπ
    (BSD_SchaeferClassOf_Q (BSD_transferNormOf_Q M w))
    (mul_ne_zero hZu0 (mul_ne_zero hZt hZt))
    (mul_ne_zero hBu0 (mul_ne_zero hBt hBt))
    (hmulnot hZu𝔭 (hmulnot hZt𝔭 hZt𝔭))
    (hmulnot hBu𝔭 (hmulnot hBt𝔭 hBt𝔭)) hrepab
  -- Transport of squareness along the quotient
  -- equivalence.
  set Φ : (BSD_SchaeferOL_Q ⧸ BSD_contractToL_Q 𝔯)
      ≃+* (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭T) :=
    Ideal.quotientEquiv (BSD_contractToL_Q 𝔯) 𝔭T E hIJ
    with hΦdef
  have hEZt : E Zt ∉ 𝔭T := by
    intro h
    have h2 : Zt ∈ BSD_contractToL_Q 𝔯 := by
      rw [BSD_contractToL_eq_comap_primeOver_Q,
        Ideal.mem_comap]
      exact h
    exact hZt𝔭 h2
  have hEBt : E Bt ∉ 𝔭T := by
    intro h
    have h2 : Bt ∈ BSD_contractToL_Q 𝔯 := by
      rw [BSD_contractToL_eq_comap_primeOver_Q,
        Ideal.mem_comap]
      exact h
    exact hBt𝔭 h2
  have hneZ : ∀ {x : BSD_OLOf_Q BSD_Lfield_Q}, x ∉ 𝔭T →
      Ideal.Quotient.mk 𝔭T x ≠ 0 :=
    fun hx => by
      rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
      exact hx
  have hΦapp1 : Φ (BSD_unitPartPin_Q 𝔯 π hπ
        (BSD_SchaeferClassOf_Q (BSD_transferNormOf_Q M w)))
      = Ideal.Quotient.mk 𝔭T
          (Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
              (BSD_OLOf_Q (M.restrictScalars ℚ)) z₀
            * (E Zt * E Zt))
        / Ideal.Quotient.mk 𝔭T
          (Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
              (BSD_OLOf_Q (M.restrictScalars ℚ)) b₀
            * (E Bt * E Bt)) := by
    rw [hup]
    show Φ (Ideal.Quotient.mk (BSD_contractToL_Q 𝔯)
          (Zu * (Zt * Zt))
        / Ideal.Quotient.mk (BSD_contractToL_Q 𝔯)
          (Bu * (Bt * Bt))) = _
    rw [hΦdef, map_div₀, Ideal.quotientEquiv_mk,
      Ideal.quotientEquiv_mk]
    simp only [map_mul, hEZu, hEBu]
  have hΦapp : Φ (BSD_unitPartPin_Q 𝔯 π hπ
        (BSD_SchaeferClassOf_Q (BSD_transferNormOf_Q M w)))
      = (Ideal.Quotient.mk 𝔭T
            (Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
              (BSD_OLOf_Q (M.restrictScalars ℚ)) z₀)
          / Ideal.Quotient.mk 𝔭T
            (Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
              (BSD_OLOf_Q (M.restrictScalars ℚ)) b₀))
        * ((Ideal.Quotient.mk 𝔭T (E Zt)
            / Ideal.Quotient.mk 𝔭T (E Bt))
          * (Ideal.Quotient.mk 𝔭T (E Zt)
            / Ideal.Quotient.mk 𝔭T (E Bt))) := by
    rw [hΦapp1]
    simp only [map_mul]
    rw [div_mul_div_comm, div_mul_div_comm]
  have hΦsq : IsSquare (BSD_unitPartPin_Q 𝔯 π hπ
        (BSD_SchaeferClassOf_Q (BSD_transferNormOf_Q M w)))
      ↔ IsSquare (Ideal.Quotient.mk 𝔭T
          (Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
            (BSD_OLOf_Q (M.restrictScalars ℚ)) z₀)
        / Ideal.Quotient.mk 𝔭T
          (Algebra.intNorm (BSD_OLOf_Q BSD_Lfield_Q)
            (BSD_OLOf_Q (M.restrictScalars ℚ)) b₀)) := by
    constructor
    · intro h
      have h2 : IsSquare (Φ (BSD_unitPartPin_Q 𝔯 π hπ
          (BSD_SchaeferClassOf_Q
            (BSD_transferNormOf_Q M w)))) :=
        h.map Φ.toRingHom
      rw [hΦapp] at h2
      exact (BSD_isSquare_mul_sq_iff_Q
        (div_ne_zero (hneZ hEZt) (hneZ hEBt))).mp h2
    · intro h
      have h2 : IsSquare (Φ (BSD_unitPartPin_Q 𝔯 π hπ
          (BSD_SchaeferClassOf_Q
            (BSD_transferNormOf_Q M w)))) := by
        rw [hΦapp]
        exact (BSD_isSquare_mul_sq_iff_Q
          (div_ne_zero (hneZ hEZt) (hneZ hEBt))).mpr h
      obtain ⟨y, hy⟩ := h2
      obtain ⟨x, hx⟩ := Φ.surjective y
      exact ⟨x, Φ.injective (by rw [map_mul, hx]; exact hy)⟩
  unfold BSD_legPin_Q BSD_legBase_Q
  rw [hS4, hΦsq]

end LegPinTransport
