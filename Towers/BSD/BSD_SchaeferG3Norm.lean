import Towers.BSD.BSD_SchaeferBplusG1
import Towers.BSD.BSD_SchaeferNormFormula
import Towers.BSD.BSD_SchaeferE2TransferEval
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.RingTheory.RamificationInertia.Ramification
import Towers.BSD.BSD_SchaeferG3Core

namespace Towers.BSD


/-! ## §E — the finite-field norm character -/

section FiniteFieldNormChar

/-- In characteristic two every element of a finite
    field is a square (Frobenius is injective, hence
    surjective). -/
theorem BSD_isSquare_of_charTwo_Q {E : Type} [Field E]
    [Fintype E] (h20 : (2 : E) = 0) (z : E) :
    IsSquare z := by
  classical
  have hinj : Function.Injective (fun w : E => w * w) := by
    intro u v huv
    have huv' : u * u = v * v := huv
    have hsq : (u - v) * (u - v) = 0 := by
      have e : (u - v) * (u - v) = u * u + v * v := by
        have hrw : (u - v) * (u - v)
            = u * u - (2 : E) * (u * v) + v * v := by ring
        rw [h20] at hrw
        simpa using hrw
      rw [e, huv', ← two_mul (v * v), h20, zero_mul]
    have h0 : u - v = 0 := mul_self_eq_zero.mp hsq
    exact sub_eq_zero.mp h0
  obtain ⟨r, hr⟩ :=
    (Finite.injective_iff_surjective.mp hinj) z
  exact ⟨r, by simpa using hr.symm⟩

/-- The norm on a finite field extension preserves
    squareness: `χ_{𝔭₀}(N y) = χ_𝔓(y)`.  Via
    `FiniteField.algebraMap_norm_eq_pow_sum` the norm is
    `y ^ s` with `s = ∑ i < f, q ^ i`, and
    `s * (q / 2) = (q ^ f - 1) / 2` at odd `q`. -/
theorem BSD_isSquare_norm_of_finiteField_Q
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F]
    [Algebra K F] (y : F) :
    IsSquare (Algebra.norm K y) ↔ IsSquare y := by
  classical
  by_cases h2 : ringChar K = 2
  · have h20K : (2 : K) = 0 := by
      have hP : CharP K 2 := h2 ▸ ringChar.charP K
      exact CharP.cast_eq_zero K 2
    have h20F : (2 : F) = 0 := by
      have h : algebraMap K F (2 : K) = (2 : F) :=
        map_ofNat _ _
      rw [h20K, map_zero] at h
      exact h.symm
    exact ⟨fun _ => BSD_isSquare_of_charTwo_Q h20F y,
      fun _ => BSD_isSquare_of_charTwo_Q h20K _⟩
  · -- `ringChar F ≠ 2`, by divisibility of characteristics.
    have hF2 : ringChar F ≠ 2 := by
      have hcast0 : ((ringChar K : ℕ) : F) = 0 := by
        rw [← map_natCast (algebraMap K F) (ringChar K),
          CharP.cast_eq_zero K (ringChar K), map_zero]
      have hdvd : ringChar F ∣ ringChar K :=
        (CharP.cast_eq_zero_iff F (ringChar F)
          (ringChar K)).mp hcast0
      have hpK : (ringChar K).Prime := by
        obtain ⟨p, hpchar, n, hpprime, -⟩ :=
          FiniteField.card' (K := K)
        haveI := hpchar
        have hrc : ringChar K = p :=
          CharP.ringChar_of_prime_eq_zero hpprime
            (CharP.cast_eq_zero K p)
        rwa [hrc]
      rcases (Nat.dvd_prime hpK).mp hdvd with h1 | h1
      · exfalso
        have hP : CharP F 1 := h1 ▸ ringChar.charP F
        haveI := hP
        have hcast : ((1 : ℕ) : F) = 0 :=
          CharP.cast_eq_zero F 1
        rw [Nat.cast_one] at hcast
        exact one_ne_zero hcast
      · rw [h1]; exact h2
    -- The geometric-sum identity and parity bookkeeping.
    have hqpos : 0 < Nat.card K := Nat.card_pos
    have hqodd : Odd (Nat.card K) := by
      obtain ⟨p, hpchar, n, hpprime, hcard⟩ :=
        FiniteField.card' (K := K)
      have hp2 : p ≠ 2 := by
        intro hp
        apply h2
        haveI := hpchar
        have hrc : ringChar K = p :=
          CharP.ringChar_of_prime_eq_zero hpprime
            (CharP.cast_eq_zero K p)
        rw [hrc, hp]
      rw [Nat.card_eq_fintype_card, hcard]
      exact (hpprime.odd_of_ne_two hp2).pow
    have hgeo : ∀ n : ℕ,
        (∑ i ∈ Finset.range n, Nat.card K ^ i)
          * (Nat.card K - 1) = Nat.card K ^ n - 1 := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, add_mul, ih]
        have hmul : Nat.card K ^ m * (Nat.card K - 1)
            = Nat.card K ^ m * Nat.card K - Nat.card K ^ m := by
          rw [Nat.mul_sub, mul_one]
        rw [hmul, pow_succ]
        have h1 : 1 ≤ Nat.card K ^ m :=
          Nat.one_le_pow m _ hqpos
        have hrq : Nat.card K ^ m
            ≤ Nat.card K ^ m * Nat.card K :=
          Nat.le_mul_of_pos_right _ hqpos
        omega
    have hs0 : (∑ i ∈ Finset.range (Module.finrank K F),
        Nat.card K ^ i) ≠ 0 := by
      have hpos : 0 < Module.finrank K F := Module.finrank_pos
      have hle : Nat.card K ^ 0
          ≤ ∑ i ∈ Finset.range (Module.finrank K F),
            Nat.card K ^ i :=
        Finset.single_le_sum (fun i _ => Nat.zero_le _)
          (Finset.mem_range.mpr hpos)
      simp only [pow_zero] at hle
      omega
    have hsq2 : (∑ i ∈ Finset.range (Module.finrank K F),
          Nat.card K ^ i) * (Nat.card K / 2)
        = (Nat.card K ^ Module.finrank K F - 1) / 2 := by
      have h1 : Nat.card K - 1 = 2 * (Nat.card K / 2) := by
        obtain ⟨k, hk⟩ := hqodd; omega
      have h2' : Nat.card K ^ Module.finrank K F - 1
          = 2 * ((Nat.card K ^ Module.finrank K F - 1) / 2) := by
        have hodd : Odd (Nat.card K ^ Module.finrank K F) :=
          hqodd.pow
        obtain ⟨k, hk⟩ := hodd; omega
      have h3 : (∑ i ∈ Finset.range (Module.finrank K F),
            Nat.card K ^ i) * (Nat.card K / 2) * 2
          = (Nat.card K ^ Module.finrank K F - 1) / 2 * 2 := by
        have e1 : Nat.card K / 2 * 2 = Nat.card K - 1 := by
          rw [mul_comm]; exact h1.symm
        calc (∑ i ∈ Finset.range (Module.finrank K F),
              Nat.card K ^ i) * (Nat.card K / 2) * 2
            = (∑ i ∈ Finset.range (Module.finrank K F),
                Nat.card K ^ i) * (Nat.card K / 2 * 2) := by
                ring
          _ = (∑ i ∈ Finset.range (Module.finrank K F),
                Nat.card K ^ i) * (Nat.card K - 1) := by
                rw [e1]
          _ = Nat.card K ^ Module.finrank K F - 1 := hgeo _
          _ = (Nat.card K ^ Module.finrank K F - 1) / 2
                * 2 := by
                rw [mul_comm]; exact h2'
      omega
    have hodd2 : Nat.card K ^ Module.finrank K F / 2
        = (Nat.card K ^ Module.finrank K F - 1) / 2 := by
      have hodd : Odd (Nat.card K ^ Module.finrank K F) :=
        hqodd.pow
      obtain ⟨k, hk⟩ := hodd; omega
    have hnorm : algebraMap K F (Algebra.norm K y)
        = y ^ (∑ i ∈ Finset.range (Module.finrank K F),
            Nat.card K ^ i) :=
      FiniteField.algebraMap_norm_eq_pow_sum K F y
    by_cases hy : y = 0
    · subst hy
      have hnorm0 : Algebra.norm K (0 : F) = 0 := by
        have h := hnorm
        rw [zero_pow hs0] at h
        exact FaithfulSMul.algebraMap_injective K F
          (by rw [h, map_zero])
      exact ⟨fun _ => ⟨0, by simp⟩, fun _ => ⟨0, by simp⟩⟩
    · have hnorm_ne : Algebra.norm K y ≠ 0 := by
        intro hcon
        rw [hcon, map_zero] at hnorm
        exact hy ((pow_eq_zero_iff hs0).mp hnorm.symm)
      have hK : IsSquare (Algebra.norm K y)
          ↔ (Algebra.norm K y) ^ (Fintype.card K / 2) = 1 :=
        FiniteField.isSquare_iff h2 hnorm_ne
      have hF : IsSquare y
          ↔ y ^ (Fintype.card F / 2) = 1 :=
        FiniteField.isSquare_iff hF2 hy
      rw [hK, hF]
      have hcardK : Fintype.card K = Nat.card K :=
        Nat.card_eq_fintype_card.symm
      have hcardF : Fintype.card F
          = Nat.card K ^ Module.finrank K F := by
        rw [Nat.card_eq_fintype_card]
        exact Module.card_eq_pow_finrank
      rw [hcardK, hcardF]
      constructor
      · intro h
        have h' := congrArg (algebraMap K F) h
        rw [map_pow, hnorm, map_one, ← pow_mul, hsq2] at h'
        rwa [hodd2]
      · intro h
        have key : algebraMap K F
            ((Algebra.norm K y) ^ (Nat.card K / 2))
            = algebraMap K F (1 : K) := by
          rw [map_pow, hnorm, map_one, ← pow_mul, hsq2]
          rwa [hodd2] at h
        exact FaithfulSMul.algebraMap_injective K F key

end FiniteFieldNormChar

/-! ## §F — the core unit-part-of-norm factorization -/

section QuotientNormHelpers

variable {M : IntermediateField ↥BSD_Lfield_Q BSD_KbarQ}
  [FiniteDimensional ↥BSD_Lfield_Q ↥M]
  [FiniteDimensional ℚ ↥(M.restrictScalars ℚ)]

/-- A nonzero ideal in a domain has nonzero powers. -/
theorem BSD_ideal_pow_ne_bot_Q
    {N : IntermediateField ℚ BSD_KbarQ}
    [FiniteDimensional ℚ ↥N]
    {I : Ideal (BSD_OLOf_Q N)} (hI : I ≠ ⊥) (n : ℕ) :
    I ^ n ≠ ⊥ := by
  obtain ⟨x, hxI, hx0⟩ :
      ∃ x : BSD_OLOf_Q N, x ∈ I ∧ x ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hI ((Submodule.eq_bot_iff I).mpr hc)
  intro hbot
  have hx : x ^ n ∈ I ^ n := Ideal.pow_mem_pow hxI n
  rw [hbot] at hx
  exact pow_ne_zero n hx0 (Ideal.mem_bot.mp hx)

/-- Membership in a prime power is a factorization
    inequality. -/
theorem BSD_mem_prime_pow_iff_Q
    {𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ))}
    (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥)
    {x : BSD_OLOf_Q (M.restrictScalars ℚ)} (hx : x ≠ 0)
    (n : ℕ) :
    x ∈ 𝔓 ^ n ↔
      n ≤ factorization (Ideal.span {x}) 𝔓 := by
  have hspan : Ideal.span {x} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact hx
  rw [← Ideal.span_singleton_le_iff_mem,
    ← Ideal.dvd_iff_le]
  exact (BSD_le_factorizationOf_iff_Q h𝔓 h𝔓0 hspan n).symm

/-- Factorization of a prime ideal at itself is `1`. -/
theorem BSD_factorization_self_Q
    {𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ))}
    (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥) :
    factorization 𝔓 𝔓 = 1 := by
  have hirr : Irreducible 𝔓 :=
    (BSD_heightOneOfPrimeOf_Q h𝔓 h𝔓0).irreducible
  rw [factorization_eq_count,
    UniqueFactorizationMonoid.normalizedFactors_irreducible
      hirr, show normalize 𝔓 = 𝔓 by simp,
    Multiset.count_singleton_self]

/-- Factorization of a prime ideal at a different
    prime is `0`. -/
theorem BSD_factorization_prime_of_ne_Q
    {𝔓 𝔔 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ))}
    (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥) (h𝔔 : 𝔔.IsPrime)
    (h𝔔0 : 𝔔 ≠ ⊥) (hne : 𝔔 ≠ 𝔓) :
    factorization 𝔓 𝔔 = 0 := by
  have hirr : Irreducible 𝔓 :=
    (BSD_heightOneOfPrimeOf_Q h𝔓 h𝔓0).irreducible
  rw [factorization_eq_count,
    UniqueFactorizationMonoid.normalizedFactors_irreducible
      hirr, show normalize 𝔓 = 𝔓 by simp,
    Multiset.count_singleton]
  exact if_neg hne

/-- An element of `𝔓 ∖ 𝔓²` has factorization `1`
    at `𝔓`. -/
theorem BSD_factorization_span_singleton_eq_one_Q
    {𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ))}
    (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥)
    {ϖ : BSD_OLOf_Q (M.restrictScalars ℚ)}
    (hϖ : ϖ ∈ 𝔓) (hϖ2 : ϖ ∉ 𝔓 ^ 2) :
    factorization (Ideal.span {ϖ}) 𝔓 = 1 := by
  haveI : FiniteDimensional ℚ ↥BSD_Lfield_Q :=
    BSD_LfieldEquiv_Q.toLinearEquiv.finiteDimensional
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl
    exact hϖ2 (Ideal.zero_mem _)
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    have h2 : 2 ≤ factorization (Ideal.span {ϖ}) 𝔓 := hlt
    exact hϖ2 ((BSD_mem_prime_pow_iff_Q h𝔓 h𝔓0 hϖ0 2).mpr h2)
  · have hpos : 0 < factorization (Ideal.span {ϖ}) 𝔓 :=
      (BSD_factorization_span_singleton_pos_iff_Q
        h𝔓 h𝔓0 hϖ0).mpr hϖ
    omega

/-- Factorization of a prime power at a prime. -/
theorem BSD_factorization_prime_pow_Q
    {𝔓 𝔔 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ))}
    (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥) (h𝔔 : 𝔔.IsPrime)
    (h𝔔0 : 𝔔 ≠ ⊥) (n : ℕ) :
    factorization (𝔓 ^ n) 𝔔
      = if 𝔔 = 𝔓 then n else 0 := by
  have hirr : Irreducible 𝔓 :=
    (BSD_heightOneOfPrimeOf_Q h𝔓 h𝔓0).irreducible
  rw [factorization_eq_count,
    UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_irreducible
      hirr, show normalize 𝔓 = 𝔓 by simp,
    Multiset.count_nsmul, Multiset.count_singleton]
  by_cases h : 𝔔 = 𝔓
  · subst h; simp
  · simp [h, fun hh : 𝔓 = 𝔔 => h hh.symm]

/-- Factorization of `span {ϖ ^ k}` at `𝔓`. -/
theorem BSD_factorization_span_pow_Q
    {𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ))}
    (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥)
    (ϖ : BSD_OLOf_Q (M.restrictScalars ℚ)) (hϖ0 : ϖ ≠ 0)
    (k : ℕ) :
    factorization (Ideal.span {ϖ ^ k}) 𝔓
      = k * factorization (Ideal.span {ϖ}) 𝔓 := by
  have hspan : Ideal.span {ϖ} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact hϖ0
  have hspank : Ideal.span {ϖ ^ k} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact pow_ne_zero k hϖ0
  rw [factorization_eq_count, factorization_eq_count,
    ← Ideal.span_singleton_pow,
    UniqueFactorizationMonoid.normalizedFactors_pow,
    Multiset.count_nsmul]

/-- The generation identity: at a prime `𝔓`, the
    powers are generated by a single element of
    `𝔓 ∖ 𝔓²` modulo the next power. -/
theorem BSD_generation_Q
    {𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ))}
    (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥)
    {ϖ : BSD_OLOf_Q (M.restrictScalars ℚ)}
    (hϖ : ϖ ∈ 𝔓) (hϖ2 : ϖ ∉ 𝔓 ^ 2) (k : ℕ) :
    Ideal.span {ϖ ^ k} ⊔ 𝔓 ^ (k + 1) = 𝔓 ^ k := by
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl
    exact hϖ2 (Ideal.zero_mem _)
  have hspan : Ideal.span {ϖ ^ k} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact pow_ne_zero k hϖ0
  have hpow1 : 𝔓 ^ (k + 1) ≠ ⊥ :=
    BSD_ideal_pow_ne_bot_Q h𝔓0 _
  have hpow : 𝔓 ^ k ≠ ⊥ := BSD_ideal_pow_ne_bot_Q h𝔓0 _
  have hsup0 : Ideal.span {ϖ ^ k} ⊔ 𝔓 ^ (k + 1) ≠ ⊥ := by
    intro hbot
    exact hpow1 (le_antisymm (hbot ▸ le_sup_right) bot_le)
  apply BSD_ideal_eq_of_multiplicity_eqOf_Q hsup0 hpow
  intro q
  rw [IsDedekindDomain.HeightOneSpectrum.multiplicity_sup
      q hspan hpow1,
    ← BSD_factorizationOf_eq_multiplicity_Q q.isPrime
      q.ne_bot hspan,
    ← BSD_factorizationOf_eq_multiplicity_Q q.isPrime
      q.ne_bot hpow1,
    ← BSD_factorizationOf_eq_multiplicity_Q q.isPrime
      q.ne_bot hpow,
    BSD_factorization_prime_pow_Q h𝔓 h𝔓0 q.isPrime q.ne_bot
      (k + 1),
    BSD_factorization_prime_pow_Q h𝔓 h𝔓0 q.isPrime q.ne_bot
      k]
  by_cases hq : q.asIdeal = 𝔓
  · rw [if_pos hq, if_pos hq,
      BSD_factorization_span_pow_Q q.isPrime q.ne_bot ϖ
        hϖ0 k,
      BSD_factorization_span_singleton_eq_one_Q q.isPrime
        q.ne_bot (hq ▸ hϖ) (hq ▸ hϖ2)]
    simp
  · rw [if_neg hq, if_neg hq]
    simp

end QuotientNormHelpers

/-! ## §F.1 — quotient algebras and norm calculus -/

section QuotientAlgebra

variable {M : IntermediateField ↥BSD_Lfield_Q BSD_KbarQ}
  [FiniteDimensional ↥BSD_Lfield_Q ↥M]
  [FiniteDimensional ℚ ↥(M.restrictScalars ℚ)]

/-- The residue field structure on `𝓞_L ⧸ 𝔭₀`. -/
noncomputable instance BSD_residueFieldOf_Q
    (𝔭₀ : Ideal (BSD_OLOf_Q BSD_Lfield_Q)) [𝔭₀.IsMaximal] :
    Field (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀) :=
  Ideal.Quotient.field 𝔭₀

/-- The `κ(𝔭₀)`-algebra structure on `𝓞_N ⧸ J`
    induced by `𝓞_L → 𝓞_N`, for `𝔭₀A₀ ≤ J`. -/
noncomputable def BSD_quotientAlgebra_Q
    (𝔭₀ : Ideal (BSD_OLOf_Q BSD_Lfield_Q))
    {J : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ))}
    (hJ : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ J) :
    Algebra (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ J) :=
  (Ideal.Quotient.lift 𝔭₀
    ((Ideal.Quotient.mk J).comp
      (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))))
    (fun x hx => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact hJ (Ideal.mem_map_of_mem _ hx))).toAlgebra

/-- The norm is the determinant of left
    multiplication. -/
theorem BSD_norm_eq_det_lmul_Q {κ A : Type} [Field κ]
    [CommRing A] [Algebra κ A] [Module.Finite κ A]
    [Module.Free κ A] (x : A) :
    Algebra.norm κ x
      = LinearMap.det (Algebra.lmul κ A x) := by
  classical
  rw [Algebra.norm_eq_matrix_det
      (Module.Free.chooseBasis κ A) x,
    Algebra.leftMulMatrix_apply, LinearMap.det_toMatrix]

/-- The application of `Algebra.lmul` is the product,
    definitionally. Stated as a lemma so that later
    rewrites can use it in term mode (rewriting with
    `Algebra.coe_lmul_eq_mul` on quotient rings is
    prohibitively slow). -/
theorem BSD_lmul_apply_Q {R A : Type} [CommSemiring R]
    [Semiring A] [Algebra R A] (x y : A) :
    (Algebra.lmul R A x) y = x * y := rfl

/-- The norm over a product of algebras. -/
theorem BSD_norm_prod_Q {κ A B : Type} [Field κ]
    [CommRing A] [CommRing B] [Algebra κ A] [Algebra κ B]
    [Module.Finite κ A] [Module.Finite κ B]
    [Module.Free κ A] [Module.Free κ B] (x : A × B) :
    Algebra.norm κ x
      = Algebra.norm κ x.1 * Algebra.norm κ x.2 := by
  classical
  obtain ⟨x₁, x₂⟩ := x
  rw [BSD_norm_eq_det_lmul_Q, BSD_norm_eq_det_lmul_Q,
    BSD_norm_eq_det_lmul_Q]
  have h : Algebra.lmul κ (A × B) (x₁, x₂)
      = LinearMap.prodMap (Algebra.lmul κ A x₁)
          (Algebra.lmul κ B x₂) := by
    apply LinearMap.ext
    rintro ⟨a, b⟩
    simp only [Algebra.coe_lmul_eq_mul, LinearMap.mul_apply',
      LinearMap.prodMap_apply, Prod.mk_mul_mk]
  rw [h, LinearMap.det_prodMap]

/-- The norm is invariant under algebra
    isomorphisms. -/
theorem BSD_norm_algEquiv_Q {κ A B : Type} [Field κ]
    [CommRing A] [CommRing B] [Algebra κ A] [Algebra κ B]
    [Module.Finite κ A] [Module.Finite κ B]
    [Module.Free κ A] [Module.Free κ B]
    (e : A ≃ₐ[κ] B) (x : A) :
    Algebra.norm κ (e x) = Algebra.norm κ x := by
  classical
  rw [BSD_norm_eq_det_lmul_Q, BSD_norm_eq_det_lmul_Q]
  have h : Algebra.lmul κ B (e x)
      = (e.toLinearEquiv : A →ₗ[κ] B)
        ∘ₗ Algebra.lmul κ A x
        ∘ₗ (e.toLinearEquiv.symm : B →ₗ[κ] A) := by
    apply LinearMap.ext
    intro y
    simp only [LinearMap.comp_apply,
      Algebra.coe_lmul_eq_mul, LinearMap.mul_apply',
      ← AlgEquiv.toLinearEquiv_symm,
      AlgEquiv.coe_toLinearEquiv]
    show e x * y = e (x * e.symm y)
    rw [map_mul, AlgEquiv.apply_symm_apply]
  rw [h]
  exact LinearMap.det_conj _ _

end QuotientAlgebra




/-! ## §F.2 — the per-factor filtration step, in parts -/

section PerFactor

variable {M : IntermediateField ↥BSD_Lfield_Q BSD_KbarQ}
  [FiniteDimensional ↥BSD_Lfield_Q ↥M]
  [FiniteDimensional ℚ ↥(M.restrictScalars ℚ)]

/-- The kernel fact behind multiplication by `ϖ^k`:
    it kills `𝔓` into `𝔓 ^ (k + 1)`. -/
theorem BSD_quotientMulMapB_ker_Q
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ))) (k : ℕ)
    (ϖ : BSD_OLOf_Q (M.restrictScalars ℚ)) (hϖ : ϖ ∈ 𝔓) :
    (𝔓.restrictScalars (BSD_OLOf_Q BSD_Lfield_Q)) ≤
      LinearMap.ker
        ((Submodule.mkQ ((𝔓 ^ (k + 1)).restrictScalars
            (BSD_OLOf_Q BSD_Lfield_Q)))
          ∘ₗ (Algebra.lmul (BSD_OLOf_Q BSD_Lfield_Q)
            (BSD_OLOf_Q (M.restrictScalars ℚ)) (ϖ ^ k))) := by
  intro a ha
  simp only [LinearMap.mem_ker, LinearMap.comp_apply,
    Submodule.mkQ_apply, Algebra.coe_lmul_eq_mul,
    LinearMap.mul_apply']
  show Ideal.Quotient.mk (𝔓 ^ (k + 1)) (ϖ ^ k * a) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, pow_succ]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hϖ k) ha

/-- Multiplication by `ϖ^k`, as an `𝓞_L`-linear map
    `𝓞 ⧸ 𝔓 → 𝓞 ⧸ 𝔓 ^ (k + 1)`. -/
noncomputable def BSD_quotientMulMapB_Q
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ))) (k : ℕ)
    (ϖ : BSD_OLOf_Q (M.restrictScalars ℚ)) (hϖ : ϖ ∈ 𝔓) :
    (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓)
      →ₗ[BSD_OLOf_Q BSD_Lfield_Q]
        (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1)) :=
  Submodule.liftQ _ _ (BSD_quotientMulMapB_ker_Q 𝔓 k ϖ hϖ)

theorem BSD_quotientMulMapB_apply_Q
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ))) (k : ℕ)
    (ϖ : BSD_OLOf_Q (M.restrictScalars ℚ)) (hϖ : ϖ ∈ 𝔓)
    (a : BSD_OLOf_Q (M.restrictScalars ℚ)) :
    BSD_quotientMulMapB_Q 𝔓 k ϖ hϖ (Ideal.Quotient.mk 𝔓 a)
      = Ideal.Quotient.mk (𝔓 ^ (k + 1)) (ϖ ^ k * a) :=
  Submodule.liftQ_apply (𝔓.restrictScalars
      (BSD_OLOf_Q BSD_Lfield_Q))
    ((Submodule.mkQ ((𝔓 ^ (k + 1)).restrictScalars
        (BSD_OLOf_Q BSD_Lfield_Q)))
      ∘ₗ (Algebra.lmul (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ)) (ϖ ^ k))) a

/-- Multiplication by `ϖ^k`, promoted to a
    `κ(𝔭₀)`-linear map for the canonical quotient
    algebra structures. -/
noncomputable def BSD_quotientMulMap_Q
    (𝔭₀ : Ideal (BSD_OLOf_Q BSD_Lfield_Q))
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ))) (k : ℕ)
    (ϖ : BSD_OLOf_Q (M.restrictScalars ℚ)) (hϖ : ϖ ∈ 𝔓)
    (hJ1 : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓 ^ (k + 1))
    (hJ3 : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓)
    [a1 : Algebra (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))]
    [a3 : Algebra (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓)]
    (ha1 : a1 = BSD_quotientAlgebra_Q 𝔭₀ hJ1)
    (ha3 : a3 = BSD_quotientAlgebra_Q 𝔭₀ hJ3) :
    (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓)
      →ₗ[BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀]
        (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1)) :=
  { toFun := BSD_quotientMulMapB_Q 𝔓 k ϖ hϖ,
    map_add' := (BSD_quotientMulMapB_Q 𝔓 k ϖ hϖ).map_add',
    map_smul' := by
      subst ha1
      subst ha3
      intro c x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
      show (BSD_quotientMulMapB_Q 𝔓 k ϖ hϖ) (b • x)
          = b • (BSD_quotientMulMapB_Q 𝔓 k ϖ hϖ) x
      exact (BSD_quotientMulMapB_Q 𝔓 k ϖ hϖ).map_smul b x }

theorem BSD_quotientMulMap_apply_Q
    (𝔭₀ : Ideal (BSD_OLOf_Q BSD_Lfield_Q))
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ))) (k : ℕ)
    (ϖ : BSD_OLOf_Q (M.restrictScalars ℚ)) (hϖ : ϖ ∈ 𝔓)
    (hJ1 : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓 ^ (k + 1))
    (hJ3 : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓)
    [a1 : Algebra (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))]
    [a3 : Algebra (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓)]
    (ha1 : a1 = BSD_quotientAlgebra_Q 𝔭₀ hJ1)
    (ha3 : a3 = BSD_quotientAlgebra_Q 𝔭₀ hJ3)
    (a : BSD_OLOf_Q (M.restrictScalars ℚ)) :
    BSD_quotientMulMap_Q 𝔭₀ 𝔓 k ϖ hϖ hJ1 hJ3 ha1 ha3
        (Ideal.Quotient.mk 𝔓 a)
      = Ideal.Quotient.mk (𝔓 ^ (k + 1)) (ϖ ^ k * a) :=
  BSD_quotientMulMapB_apply_Q 𝔓 k ϖ hϖ a

/-- The range of multiplication by `ϖ^k` is the graded
    piece `W`. -/
theorem BSD_quotientMulMap_mem_Q
    (𝔭₀ : Ideal (BSD_OLOf_Q BSD_Lfield_Q))
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ))) (k : ℕ)
    (ϖ : BSD_OLOf_Q (M.restrictScalars ℚ)) (hϖ : ϖ ∈ 𝔓)
    (hJ1 : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓 ^ (k + 1))
    (hJ3 : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓)
    [a1 : Algebra (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))]
    [a3 : Algebra (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓)]
    (ha1 : a1 = BSD_quotientAlgebra_Q 𝔭₀ hJ1)
    (ha3 : a3 = BSD_quotientAlgebra_Q 𝔭₀ hJ3)
    (W : Submodule (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1)))
    (hW : ∀ x, x ∈ W ↔ x ∈ (Ideal.span {ϖ ^ k}).map
        (Ideal.Quotient.mk (𝔓 ^ (k + 1)))) :
    ∀ x, BSD_quotientMulMap_Q 𝔭₀ 𝔓 k ϖ hϖ hJ1 hJ3 ha1 ha3 x
        ∈ W := by
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [BSD_quotientMulMap_apply_Q 𝔭₀ 𝔓 k ϖ hϖ hJ1 hJ3 ha1 ha3]
  have hmem : ϖ ^ k ∈ Ideal.span {ϖ ^ k} :=
    Ideal.subset_span rfl
  exact (hW _).mpr (Ideal.mem_map_of_mem _
    (Ideal.IsTwoSided.mul_mem_of_left _ hmem))

/-- Multiplication by `ϖ^k` is injective onto `W`:
    `ϖ^k * a ∈ 𝔓 ^ (k + 1)` forces `a ∈ 𝔓`, by the
    factorization count at `𝔓`. -/
theorem BSD_quotientMulMap_injective_Q
    (𝔭₀ : Ideal (BSD_OLOf_Q BSD_Lfield_Q))
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ)))
    (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥) (k : ℕ)
    (ϖ : BSD_OLOf_Q (M.restrictScalars ℚ)) (hϖ : ϖ ∈ 𝔓)
    (hϖ2 : ϖ ∉ 𝔓 ^ 2)
    (hJ1 : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓 ^ (k + 1))
    (hJ3 : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓)
    [a1 : Algebra (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))]
    [a3 : Algebra (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓)]
    (ha1 : a1 = BSD_quotientAlgebra_Q 𝔭₀ hJ1)
    (ha3 : a3 = BSD_quotientAlgebra_Q 𝔭₀ hJ3)
    (W : Submodule (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1)))
    (hW : ∀ x, x ∈ W ↔ x ∈ (Ideal.span {ϖ ^ k}).map
        (Ideal.Quotient.mk (𝔓 ^ (k + 1))))
    (hΦW : ∀ x, BSD_quotientMulMap_Q 𝔭₀ 𝔓 k ϖ hϖ hJ1 hJ3
        ha1 ha3 x ∈ W) :
    Function.Injective
      ((BSD_quotientMulMap_Q 𝔭₀ 𝔓 k ϖ hϖ hJ1 hJ3 ha1 ha3
        ).codRestrict W hΦW) := by
  classical
  have hϖ0 : ϖ ≠ 0 := by
    intro h
    rw [h] at hϖ2
    exact hϖ2 (Submodule.zero_mem _)
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h0 : BSD_quotientMulMap_Q 𝔭₀ 𝔓 k ϖ hϖ hJ1 hJ3 ha1 ha3
        (Ideal.Quotient.mk 𝔓 a) = 0 := by
    have h := congrArg Subtype.val hx
    exact h
  rw [BSD_quotientMulMap_apply_Q 𝔭₀ 𝔓 k ϖ hϖ hJ1 hJ3 ha1 ha3,
    Ideal.Quotient.eq_zero_iff_mem] at h0
  by_cases ha0 : a = 0
  · rw [ha0]; exact (Ideal.Quotient.eq_zero_iff_mem).mpr
      (Submodule.zero_mem _)
  by_cases hpa : ϖ ^ k * a = 0
  · exfalso
    exact ha0 ((mul_eq_zero.mp hpa).resolve_left
      (pow_ne_zero k hϖ0))
  have hle := (BSD_mem_prime_pow_iff_Q h𝔓 h𝔓0 hpa (k + 1)).mp h0
  have hsp1 : Ideal.span {ϖ ^ k} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact pow_ne_zero k hϖ0
  have hsp2 : Ideal.span {a} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]; exact ha0
  have hfact : factorization (Ideal.span {ϖ ^ k * a}) 𝔓
      = factorization (Ideal.span {a}) 𝔓 + k := by
    have h1 : factorization (Ideal.span {ϖ ^ k * a}) 𝔓
        = factorization (Ideal.span {ϖ ^ k}) 𝔓
          + factorization (Ideal.span {a}) 𝔓 := by
      rw [← Ideal.span_singleton_mul_span_singleton,
        factorization_mul hsp1 hsp2, Finsupp.add_apply]
    rw [h1, BSD_factorization_span_pow_Q h𝔓 h𝔓0 ϖ hϖ0 k,
      BSD_factorization_span_singleton_eq_one_Q h𝔓 h𝔓0 hϖ hϖ2]
    ring
  rw [hfact] at hle
  have hge : 1 ≤ factorization (Ideal.span {a}) 𝔓 := by omega
  have ha𝔓 : a ∈ 𝔓 := by
    have h := (BSD_mem_prime_pow_iff_Q h𝔓 h𝔓0 ha0 1).mpr hge
    rwa [pow_one] at h
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr ha𝔓

/-- Multiplication by `ϖ^k` surjects onto `W`, since
    `W`'s elements are `ϖ^k` times a residue class. -/
theorem BSD_quotientMulMap_surjective_Q
    (𝔭₀ : Ideal (BSD_OLOf_Q BSD_Lfield_Q))
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ))) (k : ℕ)
    (ϖ : BSD_OLOf_Q (M.restrictScalars ℚ)) (hϖ : ϖ ∈ 𝔓)
    (hJ1 : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓 ^ (k + 1))
    (hJ3 : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓)
    [a1 : Algebra (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))]
    [a3 : Algebra (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓)]
    (ha1 : a1 = BSD_quotientAlgebra_Q 𝔭₀ hJ1)
    (ha3 : a3 = BSD_quotientAlgebra_Q 𝔭₀ hJ3)
    (W : Submodule (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1)))
    (hW : ∀ x, x ∈ W ↔ x ∈ (Ideal.span {ϖ ^ k}).map
        (Ideal.Quotient.mk (𝔓 ^ (k + 1))))
    (hΦW : ∀ x, BSD_quotientMulMap_Q 𝔭₀ 𝔓 k ϖ hϖ hJ1 hJ3
        ha1 ha3 x ∈ W) :
    Function.Surjective
      ((BSD_quotientMulMap_Q 𝔭₀ 𝔓 k ϖ hϖ hJ1 hJ3 ha1 ha3
        ).codRestrict W hΦW) := by
  intro y
  have hy : (y : BSD_OLOf_Q (M.restrictScalars ℚ)
      ⧸ 𝔓 ^ (k + 1)) ∈ (Ideal.span {ϖ ^ k}).map
        (Ideal.Quotient.mk (𝔓 ^ (k + 1))) := (hW _).mp y.2
  obtain ⟨b, hb, hb2⟩ :=
    (Ideal.mem_map_iff_of_surjective
      (Ideal.Quotient.mk (𝔓 ^ (k + 1)))
      Ideal.Quotient.mk_surjective).mp hy
  rw [Ideal.mem_span_singleton] at hb
  obtain ⟨c, rfl⟩ := hb
  refine ⟨Ideal.Quotient.mk 𝔓 c, ?_⟩
  apply Subtype.ext
  show BSD_quotientMulMap_Q 𝔭₀ 𝔓 k ϖ hϖ hJ1 hJ3 ha1 ha3
        (Ideal.Quotient.mk 𝔓 c)
      = (y : BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))
  rw [BSD_quotientMulMap_apply_Q 𝔭₀ 𝔓 k ϖ hϖ hJ1 hJ3 ha1 ha3]
  exact hb2

/-- The intertwining: multiplication by `ϖ^k`
    commutes with multiplication by `z`. -/
theorem BSD_quotientMulMap_intertwine_Q
    (𝔭₀ : Ideal (BSD_OLOf_Q BSD_Lfield_Q))
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ))) (k : ℕ)
    (ϖ : BSD_OLOf_Q (M.restrictScalars ℚ)) (hϖ : ϖ ∈ 𝔓)
    (z : BSD_OLOf_Q (M.restrictScalars ℚ))
    (hJ1 : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓 ^ (k + 1))
    (hJ3 : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓)
    [a1 : Algebra (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))]
    [a3 : Algebra (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓)]
    (ha1 : a1 = BSD_quotientAlgebra_Q 𝔭₀ hJ1)
    (ha3 : a3 = BSD_quotientAlgebra_Q 𝔭₀ hJ3)
    (W : Submodule (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1)))
    (hΦW : ∀ x, BSD_quotientMulMap_Q 𝔭₀ 𝔓 k ϖ hϖ hJ1 hJ3
        ha1 ha3 x ∈ W)
    (hWμ' : W ≤ W.comap (Algebra.lmul
        (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
        (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))
        (Ideal.Quotient.mk (𝔓 ^ (k + 1)) z))) :
    ∀ x, (Algebra.lmul (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))
          (Ideal.Quotient.mk (𝔓 ^ (k + 1)) z)).restrict hWμ'
        (((BSD_quotientMulMap_Q 𝔭₀ 𝔓 k ϖ hϖ hJ1 hJ3 ha1 ha3
          ).codRestrict W hΦW) x)
      = ((BSD_quotientMulMap_Q 𝔭₀ 𝔓 k ϖ hϖ hJ1 hJ3 ha1 ha3
          ).codRestrict W hΦW)
          ((Algebra.lmul (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
            (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓)
            (Ideal.Quotient.mk 𝔓 z)) x) := by
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  apply Subtype.ext
  show (Algebra.lmul (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
        (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))
        (Ideal.Quotient.mk (𝔓 ^ (k + 1)) z))
      (BSD_quotientMulMap_Q 𝔭₀ 𝔓 k ϖ hϖ hJ1 hJ3 ha1 ha3
        (Ideal.Quotient.mk 𝔓 a))
    = BSD_quotientMulMap_Q 𝔭₀ 𝔓 k ϖ hϖ hJ1 hJ3 ha1 ha3
        ((Algebra.lmul (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓)
          (Ideal.Quotient.mk 𝔓 z)) (Ideal.Quotient.mk 𝔓 a))
  have e1 : BSD_quotientMulMap_Q 𝔭₀ 𝔓 k ϖ hϖ hJ1 hJ3 ha1 ha3
        (Ideal.Quotient.mk 𝔓 a)
      = Ideal.Quotient.mk (𝔓 ^ (k + 1)) (ϖ ^ k * a) :=
    BSD_quotientMulMap_apply_Q 𝔭₀ 𝔓 k ϖ hϖ hJ1 hJ3 ha1 ha3 a
  have e2 : (Algebra.lmul (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
        (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓)
        (Ideal.Quotient.mk 𝔓 z)) (Ideal.Quotient.mk 𝔓 a)
      = Ideal.Quotient.mk 𝔓 (z * a) := by
    show Ideal.Quotient.mk 𝔓 z * Ideal.Quotient.mk 𝔓 a
        = Ideal.Quotient.mk 𝔓 (z * a)
    rw [← map_mul]
  have e3 : BSD_quotientMulMap_Q 𝔭₀ 𝔓 k ϖ hϖ hJ1 hJ3 ha1 ha3
        (Ideal.Quotient.mk 𝔓 (z * a))
      = Ideal.Quotient.mk (𝔓 ^ (k + 1)) (ϖ ^ k * (z * a)) :=
    BSD_quotientMulMap_apply_Q 𝔭₀ 𝔓 k ϖ hϖ hJ1 hJ3 ha1 ha3
      (z * a)
  calc (Algebra.lmul (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))
          (Ideal.Quotient.mk (𝔓 ^ (k + 1)) z))
        (BSD_quotientMulMap_Q 𝔭₀ 𝔓 k ϖ hϖ hJ1 hJ3 ha1 ha3
          (Ideal.Quotient.mk 𝔓 a))
      = (Algebra.lmul (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))
          (Ideal.Quotient.mk (𝔓 ^ (k + 1)) z))
          (Ideal.Quotient.mk (𝔓 ^ (k + 1)) (ϖ ^ k * a)) :=
        congrArg _ e1
    _ = Ideal.Quotient.mk (𝔓 ^ (k + 1)) z
          * Ideal.Quotient.mk (𝔓 ^ (k + 1)) (ϖ ^ k * a) :=
        BSD_lmul_apply_Q _ _
    _ = Ideal.Quotient.mk (𝔓 ^ (k + 1)) (ϖ ^ k * (z * a)) := by
        rw [← map_mul]
        congr 1
        ring
    _ = BSD_quotientMulMap_Q 𝔭₀ 𝔓 k ϖ hϖ hJ1 hJ3 ha1 ha3
          (Ideal.Quotient.mk 𝔓 (z * a)) := e3.symm
    _ = BSD_quotientMulMap_Q 𝔭₀ 𝔓 k ϖ hϖ hJ1 hJ3 ha1 ha3
          ((Algebra.lmul (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
            (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓)
            (Ideal.Quotient.mk 𝔓 z)) (Ideal.Quotient.mk 𝔓 a)) :=
        congrArg _ e2.symm

/-- The `Ψ` side of the filtration step: the determinant
    of multiplication by `z` restricted to the graded
    piece `W = ϖ^k · (𝓞 ⧸ 𝔓^{k+1})` is the residue-field
    norm of `z` at `𝔓`. -/
theorem BSD_det_restrict_quotient_prime_pow_Q
    (𝔭₀ : Ideal (BSD_OLOf_Q BSD_Lfield_Q)) (h𝔭₀ : 𝔭₀.IsPrime)
    (h𝔭₀0 : 𝔭₀ ≠ ⊥)
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ)))
    (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥)
    (z : BSD_OLOf_Q (M.restrictScalars ℚ)) (k : ℕ)
    (ϖ : BSD_OLOf_Q (M.restrictScalars ℚ)) (hϖ : ϖ ∈ 𝔓)
    (hϖ2 : ϖ ∉ 𝔓 ^ 2)
    (hJ1 : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓 ^ (k + 1))
    (hJ3 : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓)
    [a1 : Algebra (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))]
    [a3 : Algebra (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓)]
    (ha1 : a1 = BSD_quotientAlgebra_Q 𝔭₀ hJ1)
    (ha3 : a3 = BSD_quotientAlgebra_Q 𝔭₀ hJ3)
    (W : Submodule (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1)))
    (hW : ∀ x, x ∈ W ↔ x ∈ (Ideal.span {ϖ ^ k}).map
        (Ideal.Quotient.mk (𝔓 ^ (k + 1))))
    (hWμ' : W ≤ W.comap (Algebra.lmul
        (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
        (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))
        (Ideal.Quotient.mk (𝔓 ^ (k + 1)) z)))
    [Module.Finite (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀) ↥W]
    [Module.Finite (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓)] :
    LinearMap.det ((Algebra.lmul
        (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
        (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))
        (Ideal.Quotient.mk (𝔓 ^ (k + 1)) z)).restrict hWμ')
      = Algebra.norm (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          (Ideal.Quotient.mk 𝔓 z) := by
  classical
  haveI : FiniteDimensional ℚ ↥BSD_Lfield_Q :=
    BSD_LfieldEquiv_Q.toLinearEquiv.finiteDimensional
  haveI : 𝔭₀.IsMaximal :=
    IsDedekindDomain.HeightOneSpectrum.isMaximal ⟨𝔭₀, h𝔭₀, h𝔭₀0⟩
  have hΦW := BSD_quotientMulMap_mem_Q 𝔭₀ 𝔓 k ϖ hϖ hJ1 hJ3
    ha1 ha3 W hW
  let Ψ : (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓)
      ≃ₗ[BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀] ↥W :=
    LinearEquiv.ofBijective
      ((BSD_quotientMulMap_Q 𝔭₀ 𝔓 k ϖ hϖ hJ1 hJ3 ha1 ha3
        ).codRestrict W hΦW)
      ⟨BSD_quotientMulMap_injective_Q 𝔭₀ 𝔓 h𝔓 h𝔓0 k ϖ hϖ hϖ2
          hJ1 hJ3 ha1 ha3 W hW hΦW,
       BSD_quotientMulMap_surjective_Q 𝔭₀ 𝔓 k ϖ hϖ
          hJ1 hJ3 ha1 ha3 W hW hΦW⟩
  have hinter' := BSD_quotientMulMap_intertwine_Q 𝔭₀ 𝔓 k ϖ
    hϖ z hJ1 hJ3 ha1 ha3 W hΦW hWμ'
  have hinterΨ : ∀ x, (Algebra.lmul
          (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))
          (Ideal.Quotient.mk (𝔓 ^ (k + 1)) z)).restrict hWμ'
        (Ψ x)
      = Ψ ((Algebra.lmul (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓)
          (Ideal.Quotient.mk 𝔓 z)) x) := hinter'
  have h3 : (Algebra.lmul (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
        (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))
        (Ideal.Quotient.mk (𝔓 ^ (k + 1)) z)).restrict hWμ'
      = (Ψ : (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓)
          →ₗ[BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀] ↥W)
        ∘ₗ (Algebra.lmul (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
            (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓)
            (Ideal.Quotient.mk 𝔓 z))
        ∘ₗ ((Ψ.symm : ↥W
          →ₗ[BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀]
            (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓))) := by
    apply LinearMap.ext
    intro x
    show (Algebra.lmul (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))
          (Ideal.Quotient.mk (𝔓 ^ (k + 1)) z)).restrict hWμ' x
        = Ψ ((Algebra.lmul (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
            (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓)
            (Ideal.Quotient.mk 𝔓 z)) (Ψ.symm x))
    conv_lhs => rw [← LinearEquiv.apply_symm_apply Ψ x]
    exact hinterΨ (Ψ.symm x)
  calc LinearMap.det ((Algebra.lmul
          (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))
          (Ideal.Quotient.mk (𝔓 ^ (k + 1)) z)).restrict hWμ')
      = LinearMap.det ((Ψ : (BSD_OLOf_Q (M.restrictScalars ℚ)
            ⧸ 𝔓) →ₗ[BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀] ↥W)
          ∘ₗ (Algebra.lmul (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
              (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓)
              (Ideal.Quotient.mk 𝔓 z))
          ∘ₗ (Ψ.symm : ↥W
            →ₗ[BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀]
              (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓))) :=
        congrArg LinearMap.det h3
    _ = LinearMap.det (Algebra.lmul
          (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓)
          (Ideal.Quotient.mk 𝔓 z)) :=
        LinearMap.det_conj _ Ψ
    _ = Algebra.norm (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          (Ideal.Quotient.mk 𝔓 z) :=
        (BSD_norm_eq_det_lmul_Q _).symm

/-- Powers of an ideal decrease: `𝔓 ^ (k + 1) ≤ 𝔓 ^ k`. -/
theorem BSD_pow_succ_le_Q
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ))) (k : ℕ) :
    𝔓 ^ (k + 1) ≤ 𝔓 ^ k := by
  rw [pow_succ, Ideal.mul_le]
  intro x hx y hy
  exact Ideal.IsTwoSided.mul_mem_of_left y hx

/-- The quotient factor ring homomorphism
    `𝓞 ⧸ 𝔓 ^ (k + 1) →+* 𝓞 ⧸ 𝔓 ^ k`. -/
noncomputable def BSD_quotientFactorRingHom_Q
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ))) (k : ℕ) :
    (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))
      →+* (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ k) :=
  Ideal.Quotient.factor (BSD_pow_succ_le_Q 𝔓 k)

theorem BSD_quotientFactorRingHom_apply_Q
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ))) (k : ℕ)
    (a : BSD_OLOf_Q (M.restrictScalars ℚ)) :
    BSD_quotientFactorRingHom_Q 𝔓 k
        (Ideal.Quotient.mk (𝔓 ^ (k + 1)) a)
      = Ideal.Quotient.mk (𝔓 ^ k) a :=
  Ideal.Quotient.factor_mk _ a

/-- The quotient factor map, as a `κ(𝔭₀)`-linear map
    for the canonical quotient algebra structures. -/
noncomputable def BSD_quotientFactorMap_Q
    (𝔭₀ : Ideal (BSD_OLOf_Q BSD_Lfield_Q))
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ))) (k : ℕ)
    (hJ1 : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓 ^ (k + 1))
    (hJ2 : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓 ^ k)
    [a1 : Algebra (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))]
    [a2 : Algebra (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ k)]
    (ha1 : a1 = BSD_quotientAlgebra_Q 𝔭₀ hJ1)
    (ha2 : a2 = BSD_quotientAlgebra_Q 𝔭₀ hJ2) :
    (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))
      →ₗ[BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀]
        (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ k) :=
  { toFun := BSD_quotientFactorRingHom_Q 𝔓 k,
    map_add' := (BSD_quotientFactorRingHom_Q 𝔓 k).map_add,
    map_smul' := by
      subst ha1
      subst ha2
      intro c x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
      show BSD_quotientFactorRingHom_Q 𝔓 k
          (Ideal.Quotient.mk (𝔓 ^ (k + 1))
            (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
              (BSD_OLOf_Q (M.restrictScalars ℚ)) b) * x)
        = Ideal.Quotient.mk (𝔓 ^ k)
            (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
              (BSD_OLOf_Q (M.restrictScalars ℚ)) b)
          * BSD_quotientFactorRingHom_Q 𝔓 k x
      rw [map_mul, BSD_quotientFactorRingHom_apply_Q] }

theorem BSD_quotientFactorMap_apply_Q
    (𝔭₀ : Ideal (BSD_OLOf_Q BSD_Lfield_Q))
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ))) (k : ℕ)
    (hJ1 : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓 ^ (k + 1))
    (hJ2 : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓 ^ k)
    [a1 : Algebra (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))]
    [a2 : Algebra (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ k)]
    (ha1 : a1 = BSD_quotientAlgebra_Q 𝔭₀ hJ1)
    (ha2 : a2 = BSD_quotientAlgebra_Q 𝔭₀ hJ2)
    (a : BSD_OLOf_Q (M.restrictScalars ℚ)) :
    BSD_quotientFactorMap_Q 𝔭₀ 𝔓 k hJ1 hJ2 ha1 ha2
        (Ideal.Quotient.mk (𝔓 ^ (k + 1)) a)
      = Ideal.Quotient.mk (𝔓 ^ k) a :=
  BSD_quotientFactorRingHom_apply_Q 𝔓 k a

/-- The graded piece `W` lies in the kernel of the
    factor map. -/
theorem BSD_quotientFactorMap_ker_Q
    (𝔭₀ : Ideal (BSD_OLOf_Q BSD_Lfield_Q))
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ))) (k : ℕ)
    (ϖ : BSD_OLOf_Q (M.restrictScalars ℚ)) (hϖ : ϖ ∈ 𝔓)
    (hJ1 : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓 ^ (k + 1))
    (hJ2 : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓 ^ k)
    [a1 : Algebra (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))]
    [a2 : Algebra (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ k)]
    (ha1 : a1 = BSD_quotientAlgebra_Q 𝔭₀ hJ1)
    (ha2 : a2 = BSD_quotientAlgebra_Q 𝔭₀ hJ2)
    (W : Submodule (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1)))
    (hW : ∀ x, x ∈ W ↔ x ∈ (Ideal.span {ϖ ^ k}).map
        (Ideal.Quotient.mk (𝔓 ^ (k + 1)))) :
    W ≤ LinearMap.ker (BSD_quotientFactorMap_Q 𝔭₀ 𝔓 k
        hJ1 hJ2 ha1 ha2) := by
  intro x hx
  have hx' : x ∈ (Ideal.span {ϖ ^ k}).map
      (Ideal.Quotient.mk (𝔓 ^ (k + 1))) := (hW x).mp hx
  obtain ⟨b, hb, rfl⟩ :=
    (Ideal.mem_map_iff_of_surjective
      (Ideal.Quotient.mk (𝔓 ^ (k + 1)))
      Ideal.Quotient.mk_surjective).mp hx'
  show BSD_quotientFactorMap_Q 𝔭₀ 𝔓 k hJ1 hJ2 ha1 ha2
      (Ideal.Quotient.mk (𝔓 ^ (k + 1)) b) = 0
  rw [BSD_quotientFactorMap_apply_Q 𝔭₀ 𝔓 k hJ1 hJ2 ha1 ha2,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.span_le.mpr
    (Set.singleton_subset_iff.mpr (Ideal.pow_mem_pow hϖ k)) hb

/-- The preimage of `0` under the factor map is
    exactly `W`: this is the generation identity
    `span {ϖ^k} ⊔ 𝔓 ^ (k + 1) = 𝔓 ^ k`. -/
theorem BSD_quotientFactorMap_preimage_Q
    (𝔭₀ : Ideal (BSD_OLOf_Q BSD_Lfield_Q))
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ)))
    (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥) (k : ℕ)
    (ϖ : BSD_OLOf_Q (M.restrictScalars ℚ)) (hϖ : ϖ ∈ 𝔓)
    (hϖ2 : ϖ ∉ 𝔓 ^ 2)
    (hJ1 : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓 ^ (k + 1))
    (hJ2 : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓 ^ k)
    [a1 : Algebra (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))]
    [a2 : Algebra (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ k)]
    (ha1 : a1 = BSD_quotientAlgebra_Q 𝔭₀ hJ1)
    (ha2 : a2 = BSD_quotientAlgebra_Q 𝔭₀ hJ2)
    (W : Submodule (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1)))
    (hW : ∀ x, x ∈ W ↔ x ∈ (Ideal.span {ϖ ^ k}).map
        (Ideal.Quotient.mk (𝔓 ^ (k + 1)))) :
    ∀ a, Ideal.Quotient.mk (𝔓 ^ (k + 1)) a ∈ W
      ↔ a ∈ 𝔓 ^ k := by
  have hle : 𝔓 ^ (k + 1) ≤ 𝔓 ^ k := BSD_pow_succ_le_Q 𝔓 k
  intro a
  constructor
  · intro ha
    have ha' : Ideal.Quotient.mk (𝔓 ^ (k + 1)) a
        ∈ (Ideal.span {ϖ ^ k}).map
          (Ideal.Quotient.mk (𝔓 ^ (k + 1))) := (hW _).mp ha
    obtain ⟨b, hb, hb2⟩ :=
      (Ideal.mem_map_iff_of_surjective
        (Ideal.Quotient.mk (𝔓 ^ (k + 1)))
        Ideal.Quotient.mk_surjective).mp ha'
    have hsub : a - b ∈ 𝔓 ^ (k + 1) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hb2,
        sub_self]
    have hb3 : b ∈ 𝔓 ^ k := Ideal.span_le.mpr
      (Set.singleton_subset_iff.mpr (Ideal.pow_mem_pow hϖ k)) hb
    have haeq : a = b + (a - b) := by rw [add_sub_cancel]
    rw [haeq]
    exact Submodule.add_mem _ hb3 (hle hsub)
  · intro ha
    have hgen := BSD_generation_Q h𝔓 h𝔓0 hϖ hϖ2 k
    rw [← hgen] at ha
    obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.mp ha
    have hmk : Ideal.Quotient.mk (𝔓 ^ (k + 1)) a
        = Ideal.Quotient.mk (𝔓 ^ (k + 1)) b := by
      conv_lhs => rw [← hbc]
      rw [map_add, (Ideal.Quotient.eq_zero_iff_mem).mpr hc,
        add_zero]
    exact (hW _).mpr (by
      rw [hmk]
      exact Ideal.mem_map_of_mem _ hb)

/-- The factor map descends injectively to the
    quotient by `W`. -/
theorem BSD_quotientFactorMap_liftQ_injective_Q
    (𝔭₀ : Ideal (BSD_OLOf_Q BSD_Lfield_Q))
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ)))
    (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥) (k : ℕ)
    (ϖ : BSD_OLOf_Q (M.restrictScalars ℚ)) (hϖ : ϖ ∈ 𝔓)
    (hϖ2 : ϖ ∉ 𝔓 ^ 2)
    (hJ1 : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓 ^ (k + 1))
    (hJ2 : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓 ^ k)
    [a1 : Algebra (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))]
    [a2 : Algebra (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ k)]
    (ha1 : a1 = BSD_quotientAlgebra_Q 𝔭₀ hJ1)
    (ha2 : a2 = BSD_quotientAlgebra_Q 𝔭₀ hJ2)
    (W : Submodule (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1)))
    (hW : ∀ x, x ∈ W ↔ x ∈ (Ideal.span {ϖ ^ k}).map
        (Ideal.Quotient.mk (𝔓 ^ (k + 1))))
    (hkerW : W ≤ LinearMap.ker (BSD_quotientFactorMap_Q
        𝔭₀ 𝔓 k hJ1 hJ2 ha1 ha2))
    (hpre : ∀ a, Ideal.Quotient.mk (𝔓 ^ (k + 1)) a ∈ W
      ↔ a ∈ 𝔓 ^ k) :
    Function.Injective (Submodule.liftQ W
      (BSD_quotientFactorMap_Q 𝔭₀ 𝔓 k hJ1 hJ2 ha1 ha2)
      hkerW) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective W y
  have e : (Submodule.liftQ W (BSD_quotientFactorMap_Q 𝔭₀ 𝔓
        k hJ1 hJ2 ha1 ha2) hkerW) (Submodule.mkQ W x)
      = BSD_quotientFactorMap_Q 𝔭₀ 𝔓 k hJ1 hJ2 ha1 ha2 x :=
    Submodule.liftQ_apply _ _ x
  rw [e] at hy
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [BSD_quotientFactorMap_apply_Q 𝔭₀ 𝔓 k hJ1 hJ2 ha1 ha2,
    Ideal.Quotient.eq_zero_iff_mem] at hy
  have hxW : Ideal.Quotient.mk (𝔓 ^ (k + 1)) a ∈ W :=
    (hpre a).mpr hy
  exact (Submodule.Quotient.mk_eq_zero (p := W)).mpr hxW

/-- The descended factor map is surjective. -/
theorem BSD_quotientFactorMap_liftQ_surjective_Q
    (𝔭₀ : Ideal (BSD_OLOf_Q BSD_Lfield_Q))
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ))) (k : ℕ)
    (hJ1 : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓 ^ (k + 1))
    (hJ2 : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓 ^ k)
    [a1 : Algebra (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))]
    [a2 : Algebra (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ k)]
    (ha1 : a1 = BSD_quotientAlgebra_Q 𝔭₀ hJ1)
    (ha2 : a2 = BSD_quotientAlgebra_Q 𝔭₀ hJ2)
    (W : Submodule (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1)))
    (hkerW : W ≤ LinearMap.ker (BSD_quotientFactorMap_Q
        𝔭₀ 𝔓 k hJ1 hJ2 ha1 ha2)) :
    Function.Surjective (Submodule.liftQ W
      (BSD_quotientFactorMap_Q 𝔭₀ 𝔓 k hJ1 hJ2 ha1 ha2)
      hkerW) := by
  intro y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨Submodule.mkQ W (Ideal.Quotient.mk (𝔓 ^ (k + 1)) a),
    ?_⟩
  have e : (Submodule.liftQ W (BSD_quotientFactorMap_Q 𝔭₀ 𝔓
        k hJ1 hJ2 ha1 ha2) hkerW)
      (Submodule.mkQ W (Ideal.Quotient.mk (𝔓 ^ (k + 1)) a))
      = BSD_quotientFactorMap_Q 𝔭₀ 𝔓 k hJ1 hJ2 ha1 ha2
          (Ideal.Quotient.mk (𝔓 ^ (k + 1)) a) :=
    Submodule.liftQ_apply _ _ _
  rw [e]
  exact BSD_quotientFactorMap_apply_Q 𝔭₀ 𝔓 k hJ1 hJ2 ha1 ha2 a

/-- The left half of the intertwining for the
    descended factor map: it sends the `mapQ` of a
    representative to the class of `z * a`. -/
theorem BSD_quotientFactorMap_intertwine_left_Q
    (𝔭₀ : Ideal (BSD_OLOf_Q BSD_Lfield_Q))
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ))) (k : ℕ)
    (z : BSD_OLOf_Q (M.restrictScalars ℚ))
    (hJ1 : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓 ^ (k + 1))
    (hJ2 : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓 ^ k)
    [a1 : Algebra (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))]
    [a2 : Algebra (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ k)]
    (ha1 : a1 = BSD_quotientAlgebra_Q 𝔭₀ hJ1)
    (ha2 : a2 = BSD_quotientAlgebra_Q 𝔭₀ hJ2)
    (W : Submodule (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1)))
    (hWμ' : W ≤ W.comap (Algebra.lmul
        (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
        (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))
        (Ideal.Quotient.mk (𝔓 ^ (k + 1)) z)))
    (E : ((BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))
        ⧸ W) ≃ₗ[BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀]
        (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ k))
    (hE : ∀ x, E (Submodule.mkQ W x)
      = BSD_quotientFactorMap_Q 𝔭₀ 𝔓 k hJ1 hJ2 ha1 ha2 x) :
    ∀ a, E (W.mapQ W (Algebra.lmul
          (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))
          (Ideal.Quotient.mk (𝔓 ^ (k + 1)) z)) hWμ'
        (Submodule.mkQ W (Ideal.Quotient.mk (𝔓 ^ (k + 1)) a)))
      = Ideal.Quotient.mk (𝔓 ^ k) (z * a) := by
  intro a
  calc E (W.mapQ W (Algebra.lmul
          (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))
          (Ideal.Quotient.mk (𝔓 ^ (k + 1)) z)) hWμ'
        (Submodule.mkQ W (Ideal.Quotient.mk (𝔓 ^ (k + 1)) a)))
      = E (Submodule.mkQ W ((Algebra.lmul
          (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))
          (Ideal.Quotient.mk (𝔓 ^ (k + 1)) z))
          (Ideal.Quotient.mk (𝔓 ^ (k + 1)) a))) :=
        congrArg E (Submodule.mapQ_apply _ _ _
          (Ideal.Quotient.mk (𝔓 ^ (k + 1)) a))
    _ = E (Submodule.mkQ W (Ideal.Quotient.mk (𝔓 ^ (k + 1)) z
          * Ideal.Quotient.mk (𝔓 ^ (k + 1)) a)) :=
        congrArg E (congrArg (Submodule.mkQ W)
          (BSD_lmul_apply_Q _ _))
    _ = E (Submodule.mkQ W (Ideal.Quotient.mk (𝔓 ^ (k + 1))
          (z * a))) :=
        congrArg E (congrArg (Submodule.mkQ W) (by
          rw [← map_mul]))
    _ = BSD_quotientFactorMap_Q 𝔭₀ 𝔓 k hJ1 hJ2 ha1 ha2
          (Ideal.Quotient.mk (𝔓 ^ (k + 1)) (z * a)) := hE _
    _ = Ideal.Quotient.mk (𝔓 ^ k) (z * a) :=
        BSD_quotientFactorMap_apply_Q 𝔭₀ 𝔓 k hJ1 hJ2 ha1 ha2
          (z * a)

/-- The right half of the intertwining for the
    descended factor map: the class of `z * a` is
    multiplication by `z` applied to the descended
    class of `a`. -/
theorem BSD_quotientFactorMap_intertwine_right_Q
    (𝔭₀ : Ideal (BSD_OLOf_Q BSD_Lfield_Q))
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ))) (k : ℕ)
    (z : BSD_OLOf_Q (M.restrictScalars ℚ))
    (hJ1 : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓 ^ (k + 1))
    (hJ2 : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓 ^ k)
    [a1 : Algebra (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))]
    [a2 : Algebra (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ k)]
    (ha1 : a1 = BSD_quotientAlgebra_Q 𝔭₀ hJ1)
    (ha2 : a2 = BSD_quotientAlgebra_Q 𝔭₀ hJ2)
    (W : Submodule (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1)))
    (hWμ' : W ≤ W.comap (Algebra.lmul
        (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
        (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))
        (Ideal.Quotient.mk (𝔓 ^ (k + 1)) z)))
    (E : ((BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))
        ⧸ W) ≃ₗ[BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀]
        (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ k))
    (hE : ∀ x, E (Submodule.mkQ W x)
      = BSD_quotientFactorMap_Q 𝔭₀ 𝔓 k hJ1 hJ2 ha1 ha2 x) :
    ∀ a, Ideal.Quotient.mk (𝔓 ^ k) (z * a)
      = (Algebra.lmul (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ k)
          (Ideal.Quotient.mk (𝔓 ^ k) z))
          (E (Submodule.mkQ W
            (Ideal.Quotient.mk (𝔓 ^ (k + 1)) a))) := by
  intro a
  calc Ideal.Quotient.mk (𝔓 ^ k) (z * a)
      = Ideal.Quotient.mk (𝔓 ^ k) z
          * Ideal.Quotient.mk (𝔓 ^ k) a := by
        rw [← map_mul]
    _ = (Algebra.lmul (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ k)
          (Ideal.Quotient.mk (𝔓 ^ k) z))
          (Ideal.Quotient.mk (𝔓 ^ k) a) :=
        (BSD_lmul_apply_Q _ _).symm
    _ = (Algebra.lmul (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ k)
          (Ideal.Quotient.mk (𝔓 ^ k) z))
          (BSD_quotientFactorMap_Q 𝔭₀ 𝔓 k hJ1 hJ2 ha1 ha2
            (Ideal.Quotient.mk (𝔓 ^ (k + 1)) a)) :=
        congrArg _ (BSD_quotientFactorMap_apply_Q 𝔭₀ 𝔓 k
          hJ1 hJ2 ha1 ha2 a).symm
    _ = (Algebra.lmul (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ k)
          (Ideal.Quotient.mk (𝔓 ^ k) z))
          (E (Submodule.mkQ W
            (Ideal.Quotient.mk (𝔓 ^ (k + 1)) a))) :=
        congrArg _ (hE _).symm

/-- The intertwining for the descended factor map:
    it commutes with multiplication by `z`. -/
theorem BSD_quotientFactorMap_intertwine_Q
    (𝔭₀ : Ideal (BSD_OLOf_Q BSD_Lfield_Q))
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ))) (k : ℕ)
    (z : BSD_OLOf_Q (M.restrictScalars ℚ))
    (hJ1 : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓 ^ (k + 1))
    (hJ2 : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓 ^ k)
    [a1 : Algebra (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))]
    [a2 : Algebra (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ k)]
    (ha1 : a1 = BSD_quotientAlgebra_Q 𝔭₀ hJ1)
    (ha2 : a2 = BSD_quotientAlgebra_Q 𝔭₀ hJ2)
    (W : Submodule (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1)))
    (hWμ' : W ≤ W.comap (Algebra.lmul
        (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
        (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))
        (Ideal.Quotient.mk (𝔓 ^ (k + 1)) z)))
    (E : ((BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))
        ⧸ W) ≃ₗ[BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀]
        (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ k))
    (hE : ∀ x, E (Submodule.mkQ W x)
      = BSD_quotientFactorMap_Q 𝔭₀ 𝔓 k hJ1 hJ2 ha1 ha2 x) :
    ∀ y, E (W.mapQ W (Algebra.lmul
          (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))
          (Ideal.Quotient.mk (𝔓 ^ (k + 1)) z)) hWμ' y)
      = (Algebra.lmul (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ k)
          (Ideal.Quotient.mk (𝔓 ^ k) z)) (E y) := by
  intro y
  induction y using Submodule.Quotient.induction_on with
  | _ x =>
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (BSD_quotientFactorMap_intertwine_left_Q 𝔭₀ 𝔓 k z
      hJ1 hJ2 ha1 ha2 W hWμ' E hE a).trans
      (BSD_quotientFactorMap_intertwine_right_Q 𝔭₀ 𝔓 k z
        hJ1 hJ2 ha1 ha2 W hWμ' E hE a)

/-- The `E` side of the filtration step: the determinant
    of multiplication by `z` on the quotient
    `(𝓞 ⧸ 𝔓^{k+1}) ⧸ W` is the residue-field norm of `z`
    at `𝔓^k`. -/
theorem BSD_det_mapQ_quotient_prime_pow_Q
    (𝔭₀ : Ideal (BSD_OLOf_Q BSD_Lfield_Q)) (h𝔭₀ : 𝔭₀.IsPrime)
    (h𝔭₀0 : 𝔭₀ ≠ ⊥)
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ)))
    (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥)
    (z : BSD_OLOf_Q (M.restrictScalars ℚ)) (k : ℕ)
    (ϖ : BSD_OLOf_Q (M.restrictScalars ℚ)) (hϖ : ϖ ∈ 𝔓)
    (hϖ2 : ϖ ∉ 𝔓 ^ 2)
    (hJ1 : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓 ^ (k + 1))
    (hJ2 : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓 ^ k)
    [a1 : Algebra (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))]
    [a2 : Algebra (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ k)]
    (ha1 : a1 = BSD_quotientAlgebra_Q 𝔭₀ hJ1)
    (ha2 : a2 = BSD_quotientAlgebra_Q 𝔭₀ hJ2)
    (W : Submodule (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1)))
    (hW : ∀ x, x ∈ W ↔ x ∈ (Ideal.span {ϖ ^ k}).map
        (Ideal.Quotient.mk (𝔓 ^ (k + 1))))
    (hWμ' : W ≤ W.comap (Algebra.lmul
        (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
        (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))
        (Ideal.Quotient.mk (𝔓 ^ (k + 1)) z)))
    [Module.Finite (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      ((BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1)) ⧸ W)]
    [Module.Finite (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ k)] :
    LinearMap.det (W.mapQ W (Algebra.lmul
        (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
        (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))
        (Ideal.Quotient.mk (𝔓 ^ (k + 1)) z)) hWμ')
      = Algebra.norm (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          (Ideal.Quotient.mk (𝔓 ^ k) z) := by
  classical
  haveI : FiniteDimensional ℚ ↥BSD_Lfield_Q :=
    BSD_LfieldEquiv_Q.toLinearEquiv.finiteDimensional
  haveI : 𝔭₀.IsMaximal :=
    IsDedekindDomain.HeightOneSpectrum.isMaximal ⟨𝔭₀, h𝔭₀, h𝔭₀0⟩
  have hkerW := BSD_quotientFactorMap_ker_Q 𝔭₀ 𝔓 k ϖ hϖ
    hJ1 hJ2 ha1 ha2 W hW
  have hpre := BSD_quotientFactorMap_preimage_Q 𝔭₀ 𝔓 h𝔓
    h𝔓0 k ϖ hϖ hϖ2 hJ1 hJ2 ha1 ha2 W hW
  let E : ((BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))
        ⧸ W) ≃ₗ[BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀]
        (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ k) :=
    LinearEquiv.ofBijective (Submodule.liftQ W
      (BSD_quotientFactorMap_Q 𝔭₀ 𝔓 k hJ1 hJ2 ha1 ha2) hkerW)
      ⟨BSD_quotientFactorMap_liftQ_injective_Q 𝔭₀ 𝔓 h𝔓 h𝔓0
          k ϖ hϖ hϖ2 hJ1 hJ2 ha1 ha2 W hW hkerW hpre,
       BSD_quotientFactorMap_liftQ_surjective_Q 𝔭₀ 𝔓 k
          hJ1 hJ2 ha1 ha2 W hkerW⟩
  have hE : ∀ x, E (Submodule.mkQ W x)
      = BSD_quotientFactorMap_Q 𝔭₀ 𝔓 k hJ1 hJ2 ha1 ha2 x := by
    intro x
    show (Submodule.liftQ W (BSD_quotientFactorMap_Q 𝔭₀ 𝔓
        k hJ1 hJ2 ha1 ha2) hkerW) (Submodule.mkQ W x)
      = BSD_quotientFactorMap_Q 𝔭₀ 𝔓 k hJ1 hJ2 ha1 ha2 x
    exact Submodule.liftQ_apply _ _ _
  have hinterE := BSD_quotientFactorMap_intertwine_Q 𝔭₀ 𝔓
    k z hJ1 hJ2 ha1 ha2 W hWμ' E hE
  have h3E : W.mapQ W (Algebra.lmul
        (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
        (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))
        (Ideal.Quotient.mk (𝔓 ^ (k + 1)) z)) hWμ'
      = (E.symm : (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ k)
          →ₗ[BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀]
            ((BSD_OLOf_Q (M.restrictScalars ℚ)
              ⧸ 𝔓 ^ (k + 1)) ⧸ W))
        ∘ₗ (Algebra.lmul (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
            (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ k)
            (Ideal.Quotient.mk (𝔓 ^ k) z))
        ∘ₗ (E : ((BSD_OLOf_Q (M.restrictScalars ℚ)
              ⧸ 𝔓 ^ (k + 1)) ⧸ W)
          →ₗ[BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀]
            (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ k)) := by
    apply LinearMap.ext
    intro y
    exact (LinearEquiv.symm_apply_apply E _).symm.trans
      (congrArg _ (hinterE y))
  calc LinearMap.det (W.mapQ W (Algebra.lmul
          (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))
          (Ideal.Quotient.mk (𝔓 ^ (k + 1)) z)) hWμ')
      = LinearMap.det ((E.symm :
            (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ k)
            →ₗ[BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀]
              ((BSD_OLOf_Q (M.restrictScalars ℚ)
                ⧸ 𝔓 ^ (k + 1)) ⧸ W))
          ∘ₗ (Algebra.lmul (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
              (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ k)
              (Ideal.Quotient.mk (𝔓 ^ k) z))
          ∘ₗ (E : ((BSD_OLOf_Q (M.restrictScalars ℚ)
                ⧸ 𝔓 ^ (k + 1)) ⧸ W)
            →ₗ[BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀]
              (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ k))) :=
        congrArg LinearMap.det h3E
    _ = LinearMap.det (Algebra.lmul
          (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ k)
          (Ideal.Quotient.mk (𝔓 ^ k) z)) :=
        LinearMap.det_conj _ _
    _ = Algebra.norm (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          (Ideal.Quotient.mk (𝔓 ^ k) z) :=
        (BSD_norm_eq_det_lmul_Q _).symm

/-- The filtration step assembled: for a prime `𝔓` of
    `𝓞_{Mˢ}` over `𝔭₀`, the residue-field norm of `z` at
    the `(k+1)`-st quotient is the norm at the `k`-th
    quotient times the norm at `𝔓` itself. The algebra
    structures on the quotients are the canonical ones
    induced by `𝔭₀` (pinned explicitly in the
    statement). -/
theorem BSD_norm_quotient_prime_pow_succ_Q
    (𝔭₀ : Ideal (BSD_OLOf_Q BSD_Lfield_Q)) (h𝔭₀ : 𝔭₀.IsPrime)
    (h𝔭₀0 : 𝔭₀ ≠ ⊥)
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ)))
    (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥)
    (z : BSD_OLOf_Q (M.restrictScalars ℚ)) (k : ℕ)
    (hJ1 : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓 ^ (k + 1))
    (hJ2 : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓 ^ k)
    (hJ3 : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓) :
    @Algebra.norm (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
        (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1)) _ _
        (BSD_quotientAlgebra_Q 𝔭₀ hJ1)
        (Ideal.Quotient.mk (𝔓 ^ (k + 1)) z)
      = @Algebra.norm (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ k) _ _
          (BSD_quotientAlgebra_Q 𝔭₀ hJ2)
          (Ideal.Quotient.mk (𝔓 ^ k) z)
        * @Algebra.norm (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
            (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓) _ _
            (BSD_quotientAlgebra_Q 𝔭₀ hJ3)
            (Ideal.Quotient.mk 𝔓 z) := by
  classical
  haveI : FiniteDimensional ℚ ↥BSD_Lfield_Q :=
    BSD_LfieldEquiv_Q.toLinearEquiv.finiteDimensional
  haveI : 𝔭₀.IsMaximal :=
    IsDedekindDomain.HeightOneSpectrum.isMaximal ⟨𝔭₀, h𝔭₀, h𝔭₀0⟩
  haveI : Finite (BSD_OLOf_Q (M.restrictScalars ℚ)
      ⧸ 𝔓 ^ (k + 1)) :=
    Ring.HasFiniteQuotients.finiteQuotient
      (BSD_ideal_pow_ne_bot_Q h𝔓0 _)
  haveI : Finite (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ k) :=
    Ring.HasFiniteQuotients.finiteQuotient
      (BSD_ideal_pow_ne_bot_Q h𝔓0 _)
  haveI : Finite (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓) :=
    Ring.HasFiniteQuotients.finiteQuotient h𝔓0
  letI a1 := BSD_quotientAlgebra_Q 𝔭₀ hJ1
  letI a2 := BSD_quotientAlgebra_Q 𝔭₀ hJ2
  letI a3 := BSD_quotientAlgebra_Q 𝔭₀ hJ3
  obtain ⟨ϖ, hϖ, hϖ2⟩ :=
    BSD_exists_mem_prime_not_mem_pow_two_Q 𝔓 h𝔓 h𝔓0
  set W : Submodule (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1)) :=
    ((Ideal.span {ϖ ^ k}).map
      (Ideal.Quotient.mk (𝔓 ^ (k + 1)))).restrictScalars
        (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀) with hWdef
  have hWμ : ∀ x ∈ W, (Algebra.lmul
        (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
        (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))
        (Ideal.Quotient.mk (𝔓 ^ (k + 1)) z)) x ∈ W := by
    intro x hx
    have hx' : x ∈ (Ideal.span {ϖ ^ k}).map
        (Ideal.Quotient.mk (𝔓 ^ (k + 1))) := hx
    show Ideal.Quotient.mk (𝔓 ^ (k + 1)) z * x ∈ W
    rw [mul_comm]
    exact Ideal.IsTwoSided.mul_mem_of_left _ hx'
  have hWμ' : W ≤ W.comap (Algebra.lmul
      (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))
      (Ideal.Quotient.mk (𝔓 ^ (k + 1)) z)) :=
    fun x hx => hWμ x hx
  have hdet := LinearMap.det_eq_det_mul_det W
    (Algebra.lmul (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))
      (Ideal.Quotient.mk (𝔓 ^ (k + 1)) z)) hWμ'
  have hR := BSD_det_restrict_quotient_prime_pow_Q 𝔭₀ h𝔭₀
    h𝔭₀0 𝔓 h𝔓 h𝔓0 z k ϖ hϖ hϖ2 hJ1 hJ3 rfl rfl W
    (fun x => Iff.rfl) hWμ'
  have hQ := BSD_det_mapQ_quotient_prime_pow_Q 𝔭₀ h𝔭₀
    h𝔭₀0 𝔓 h𝔓 h𝔓0 z k ϖ hϖ hϖ2 hJ1 hJ2 rfl rfl W
    (fun x => Iff.rfl) hWμ'
  calc @Algebra.norm (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
        (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1)) _ _
        (BSD_quotientAlgebra_Q 𝔭₀ hJ1)
        (Ideal.Quotient.mk (𝔓 ^ (k + 1)) z)
      = LinearMap.det (Algebra.lmul
          (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))
          (Ideal.Quotient.mk (𝔓 ^ (k + 1)) z)) :=
        BSD_norm_eq_det_lmul_Q _
    _ = LinearMap.det ((Algebra.lmul
          (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))
          (Ideal.Quotient.mk (𝔓 ^ (k + 1)) z)).restrict hWμ')
        * LinearMap.det (W.mapQ W (Algebra.lmul
          (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (k + 1))
          (Ideal.Quotient.mk (𝔓 ^ (k + 1)) z)) hWμ') := hdet
    _ = Algebra.norm (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          (Ideal.Quotient.mk 𝔓 z)
        * Algebra.norm (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
            (Ideal.Quotient.mk (𝔓 ^ k) z) :=
        congrArg₂ (· * ·) hR hQ
    _ = Algebra.norm (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          (Ideal.Quotient.mk (𝔓 ^ k) z)
        * Algebra.norm (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
            (Ideal.Quotient.mk 𝔓 z) := mul_comm _ _

end PerFactor
