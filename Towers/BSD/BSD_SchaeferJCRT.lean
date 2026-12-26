import Towers.BSD.BSD_SchaeferJFiltration

namespace Towers.BSD

/-! # J component (c): CRT product split

The extended ideal `𝔭₀.map` factors as the product
of the prime powers `𝔓 ^ e_𝔓` over the primes above
`𝔭₀` (`Ideal.map_algebraMap_eq_finsetProd_pow`), the
factors are pairwise coprime, and the residue-field
norm over the quotient by the product splits as the
product of the norms at the factors, via the binary
Chinese remainder algebra equivalence and induction
on the factor set.

Model-internal.  No finiteness / Sel² = 0 /
Ш[2] = 0 claim. -/

open scoped Classical

section JCRT

variable {M : IntermediateField ↥BSD_Lfield_Q BSD_KbarQ}
  [FiniteDimensional ↥BSD_Lfield_Q ↥M]
  [FiniteDimensional ℚ ↥BSD_Lfield_Q]
  [FiniteDimensional ℚ ↥(M.restrictScalars ℚ)]

/-- The algebra map into a quotient by `J`, at a
    residue class of the base ring, is the residue
    class of the algebra map. -/
theorem BSD_algebraMap_quotientAlgebra_mk_Q
    (𝔭₀ : Ideal (BSD_OLOf_Q BSD_Lfield_Q))
    {J : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ))}
    (hJ : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ J)
    (a : BSD_OLOf_Q BSD_Lfield_Q) :
    @algebraMap (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
        (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ J) _ _
        (BSD_quotientAlgebra_Q 𝔭₀ hJ)
        (Ideal.Quotient.mk 𝔭₀ a)
      = Ideal.Quotient.mk J
          (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
            (BSD_OLOf_Q (M.restrictScalars ℚ)) a) := by
  show (Ideal.Quotient.lift 𝔭₀
      ((Ideal.Quotient.mk J).comp
        (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
          (BSD_OLOf_Q (M.restrictScalars ℚ)))) _)
      (Ideal.Quotient.mk 𝔭₀ a) = _
  rw [Ideal.Quotient.lift_mk]
  rfl

/-- The identity algebra equivalence between
    quotients by equal ideals, for the induced
    quotient algebra structures. -/
noncomputable def BSD_quotientEquivOfEqAlgEquiv_Q
    (𝔭₀ : Ideal (BSD_OLOf_Q BSD_Lfield_Q))
    {I J : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ))}
    (h : I = J)
    (hI : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ I)
    (hJ : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ J) :
    @AlgEquiv (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ I)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ J) _ _ _
      (BSD_quotientAlgebra_Q 𝔭₀ hI)
      (BSD_quotientAlgebra_Q 𝔭₀ hJ) :=
  @AlgEquiv.ofRingEquiv _ _ _ _ _ _
    (BSD_quotientAlgebra_Q 𝔭₀ hI)
    (BSD_quotientAlgebra_Q 𝔭₀ hJ)
    (Ideal.quotEquivOfEq h) (by
      intro y
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [BSD_algebraMap_quotientAlgebra_mk_Q 𝔭₀ hI a,
        Ideal.quotEquivOfEq_mk,
        BSD_algebraMap_quotientAlgebra_mk_Q 𝔭₀ hJ a])

/-- The binary Chinese remainder algebra
    equivalence: the quotient by a product of two
    coprime ideals is the product of the
    quotients, as an algebra over the residue
    field. -/
noncomputable def BSD_quotientMulCRTAlgEquiv_Q
    (𝔭₀ : Ideal (BSD_OLOf_Q BSD_Lfield_Q))
    (I J : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ)))
    (hcop : IsCoprime I J)
    (hI : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ I)
    (hJ : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ J)
    (hIJ : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ I * J) :
    @AlgEquiv (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ I * J)
      ((BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ I)
        × (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ J)) _ _ _
      (BSD_quotientAlgebra_Q 𝔭₀ hIJ)
      (@Prod.algebra (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
        (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ I)
        (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ J) _ _
        (BSD_quotientAlgebra_Q 𝔭₀ hI) _
        (BSD_quotientAlgebra_Q 𝔭₀ hJ)) :=
  @AlgEquiv.ofRingEquiv _ _ _ _ _ _
    (BSD_quotientAlgebra_Q 𝔭₀ hIJ)
    (@Prod.algebra (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ I)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ J) _ _
      (BSD_quotientAlgebra_Q 𝔭₀ hI) _
      (BSD_quotientAlgebra_Q 𝔭₀ hJ))
    (Ideal.quotientMulEquivQuotientProd I J hcop) (by
      intro y
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [BSD_algebraMap_quotientAlgebra_mk_Q 𝔭₀ hIJ a]
      apply Prod.ext
      · rw [Ideal.quotientMulEquivQuotientProd_fst,
          Ideal.Quotient.factor_mk]
        exact (BSD_algebraMap_quotientAlgebra_mk_Q 𝔭₀ hI a).symm
      · rw [Ideal.quotientMulEquivQuotientProd_snd,
          Ideal.Quotient.factor_mk]
        exact (BSD_algebraMap_quotientAlgebra_mk_Q 𝔭₀ hJ a).symm)

/-- The extended ideal is the product of the prime
    powers over the base prime (finset form). -/
theorem BSD_map_eq_prod_pow_primesOverFinset_Q
    (𝔭T : Ideal (BSD_OLOf_Q BSD_Lfield_Q)) [𝔭T.IsMaximal]
    (h𝔭T0 : 𝔭T ≠ ⊥) :
    𝔭T.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ)))
      = ∏ P ∈ IsDedekindDomain.primesOverFinset 𝔭T
          (BSD_OLOf_Q (M.restrictScalars ℚ)),
        P ^ P.ramificationIdx (BSD_OLOf_Q BSD_Lfield_Q) := by
  have h1 := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := BSD_OLOf_Q (M.restrictScalars ℚ)) h𝔭T0
  have h2 : (𝔭T.primesOver
        (BSD_OLOf_Q (M.restrictScalars ℚ))).toFinset
      = IsDedekindDomain.primesOverFinset 𝔭T
          (BSD_OLOf_Q (M.restrictScalars ℚ)) := by
    apply Finset.coe_injective
    rw [Set.coe_toFinset,
      IsDedekindDomain.coe_primesOverFinset h𝔭T0]
  rw [h2] at h1
  exact h1

/-- The extended ideal is the product of the prime
    powers over the base prime (subtype form). -/
theorem BSD_map_eq_prod_pow_primesOver_Q
    (𝔭T : Ideal (BSD_OLOf_Q BSD_Lfield_Q)) [𝔭T.IsMaximal]
    (h𝔭T0 : 𝔭T ≠ ⊥)
    [Fintype (𝔭T.primesOver
      (BSD_OLOf_Q (M.restrictScalars ℚ)))] :
    𝔭T.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ)))
      = ∏ 𝔓 : 𝔭T.primesOver
          (BSD_OLOf_Q (M.restrictScalars ℚ)),
        𝔓.1 ^ 𝔓.1.ramificationIdx
          (BSD_OLOf_Q BSD_Lfield_Q) := by
  rw [BSD_map_eq_prod_pow_primesOverFinset_Q 𝔭T h𝔭T0,
    Finset.prod_subtype _
      (fun P => IsDedekindDomain.mem_primesOverFinset_iff
        h𝔭T0 (BSD_OLOf_Q (M.restrictScalars ℚ)))]

/-- Distinct prime powers over the base prime are
    coprime. -/
theorem BSD_isCoprime_prime_pow_of_ne_Q
    {P Q : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ))}
    (hP : P.IsPrime) (hP0 : P ≠ ⊥)
    (hQ : Q.IsPrime) (hQ0 : Q ≠ ⊥) (hPQ : P ≠ Q) :
    IsCoprime (P ^ P.ramificationIdx
        (BSD_OLOf_Q BSD_Lfield_Q))
      (Q ^ Q.ramificationIdx
        (BSD_OLOf_Q BSD_Lfield_Q)) := by
  have hPmax : P.IsMaximal :=
    IsDedekindDomain.HeightOneSpectrum.isMaximal
      ⟨P, hP, hP0⟩
  have hQmax : Q.IsMaximal :=
    IsDedekindDomain.HeightOneSpectrum.isMaximal
      ⟨Q, hQ, hQ0⟩
  have hsup : P ⊔ Q = ⊤ := by
    by_contra hne
    obtain ⟨𝔪, h𝔪max, h𝔪⟩ := Ideal.exists_le_maximal _ hne
    have h𝔪0 : 𝔪 ≠ ⊤ := h𝔪max.isPrime.ne_top
    have hP𝔪 : P = 𝔪 :=
      hPmax.eq_of_le h𝔪0 (le_trans le_sup_left h𝔪)
    have hQ𝔪 : Q = 𝔪 :=
      hQmax.eq_of_le h𝔪0 (le_trans le_sup_right h𝔪)
    exact hPQ (hP𝔪.trans hQ𝔪.symm)
  exact IsCoprime.pow
    (Ideal.isCoprime_iff_sup_eq.mpr hsup)

/-- The extended ideal is contained in each prime
    power over the base prime. -/
theorem BSD_map_le_prime_pow_of_mem_Q
    (𝔭₀ : Ideal (BSD_OLOf_Q BSD_Lfield_Q)) [𝔭₀.IsMaximal]
    (h𝔭₀0 : 𝔭₀ ≠ ⊥)
    {P : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ))}
    (hP : P ∈ IsDedekindDomain.primesOverFinset 𝔭₀
      (BSD_OLOf_Q (M.restrictScalars ℚ))) :
    𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ)))
      ≤ P ^ (P.ramificationIdx
          (BSD_OLOf_Q BSD_Lfield_Q)) := by
  rw [BSD_map_eq_prod_pow_primesOverFinset_Q 𝔭₀ h𝔭₀0,
    ← Finset.mul_prod_erase _ _ hP]
  exact Ideal.mul_le.mpr
    (fun r hr s _ => Ideal.mul_mem_right _ _ hr)

/-- The extended ideal is contained in each prime
    power over the base prime (subtype form). -/
theorem BSD_map_le_prime_pow_Q
    (𝔭₀ : Ideal (BSD_OLOf_Q BSD_Lfield_Q)) [𝔭₀.IsMaximal]
    (h𝔭₀0 : 𝔭₀ ≠ ⊥)
    (𝔓 : 𝔭₀.primesOver
      (BSD_OLOf_Q (M.restrictScalars ℚ))) :
    𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ)))
      ≤ 𝔓.1 ^ (𝔓.1.ramificationIdx
          (BSD_OLOf_Q BSD_Lfield_Q)) :=
  BSD_map_le_prime_pow_of_mem_Q 𝔭₀ h𝔭₀0
    ((IsDedekindDomain.mem_primesOverFinset_iff h𝔭₀0
      (BSD_OLOf_Q (M.restrictScalars ℚ))).mpr 𝔓.2)

set_option maxHeartbeats 800000 in
/-- **Norm over a product of prime powers**: the
    residue-field norm over the quotient by a
    product of pairwise coprime prime powers is
    the product of the norms at the factors.
    Stated for an arbitrary ideal `J` equal to the
    product, so the induction never rewrites a
    quotient by a dependent ideal expression. -/
theorem BSD_norm_quotient_prod_pow_eq_prod_Q
    (𝔭₀ : Ideal (BSD_OLOf_Q BSD_Lfield_Q)) (h𝔭₀ : 𝔭₀.IsPrime)
    (h𝔭₀0 : 𝔭₀ ≠ ⊥)
    (x : BSD_OLOf_Q (M.restrictScalars ℚ)) :
    ∀ s : Finset (Ideal (BSD_OLOf_Q (M.restrictScalars ℚ))),
      ∀ (hs : ∀ P ∈ s, P.IsPrime ∧ P ≠ ⊥ ∧
        𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
            (BSD_OLOf_Q (M.restrictScalars ℚ)))
          ≤ P ^ (P.ramificationIdx
              (BSD_OLOf_Q BSD_Lfield_Q))),
      ∀ (hcop : ∀ P ∈ s, ∀ Q ∈ s, P ≠ Q →
        IsCoprime (P ^ (P.ramificationIdx
            (BSD_OLOf_Q BSD_Lfield_Q)))
          (Q ^ (Q.ramificationIdx
            (BSD_OLOf_Q BSD_Lfield_Q)))),
      ∀ (J : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ))),
        J = ∏ P ∈ s, P ^ (P.ramificationIdx
            (BSD_OLOf_Q BSD_Lfield_Q)) →
        ∀ (hJ : 𝔭₀.map (algebraMap
              (BSD_OLOf_Q BSD_Lfield_Q)
              (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ J),
        @Algebra.norm (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
            (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ J) _ _
            (BSD_quotientAlgebra_Q 𝔭₀ hJ)
            (Ideal.Quotient.mk J x)
          = ∏ P : ↥s, @Algebra.norm
              (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
              (BSD_OLOf_Q (M.restrictScalars ℚ)
                ⧸ P.1 ^ (P.1.ramificationIdx
                  (BSD_OLOf_Q BSD_Lfield_Q))) _ _
              (BSD_quotientAlgebra_Q 𝔭₀
                ((hs P.1 P.2).2.2)) (Ideal.Quotient.mk _ x) := by
  classical
  haveI : 𝔭₀.IsMaximal :=
    IsDedekindDomain.HeightOneSpectrum.isMaximal
      ⟨𝔭₀, h𝔭₀, h𝔭₀0⟩
  intro s
  induction s using Finset.induction with
  | empty =>
    intro hs hcop J hJeq hJ
    rw [Finset.prod_empty] at hJeq
    subst hJeq
    haveI : IsEmpty ↥(∅ : Finset
        (Ideal (BSD_OLOf_Q (M.restrictScalars ℚ)))) :=
      ⟨fun P => (Finset.notMem_empty P.1 P.2).elim⟩
    rw [Fintype.prod_empty]
    haveI : Subsingleton
        (BSD_OLOf_Q (M.restrictScalars ℚ)
          ⧸ (1 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ)))) :=
      ⟨fun a b => by
        obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective b
        exact Ideal.Quotient.eq.mpr (by simp)⟩
    haveI : Finite
        (BSD_OLOf_Q (M.restrictScalars ℚ)
          ⧸ (1 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ)))) :=
      Ring.HasFiniteQuotients.finiteQuotient (by simp)
    letI a1 := BSD_quotientAlgebra_Q 𝔭₀ hJ
    show Algebra.norm (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
        (Ideal.Quotient.mk
          (1 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ))) x)
      = 1
    rw [BSD_norm_eq_det_lmul_Q,
      LinearMap.det_eq_one_of_subsingleton]
  | @insert a s ha ih =>
    intro hs hcop J hJeq hJ
    have hs' : ∀ P ∈ s, P.IsPrime ∧ P ≠ ⊥ ∧
        𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
            (BSD_OLOf_Q (M.restrictScalars ℚ)))
          ≤ P ^ (P.ramificationIdx
              (BSD_OLOf_Q BSD_Lfield_Q)) :=
      fun P hP => hs P (Finset.mem_insert_of_mem hP)
    have hcop' : ∀ P ∈ s, ∀ Q ∈ s, P ≠ Q →
        IsCoprime (P ^ (P.ramificationIdx
            (BSD_OLOf_Q BSD_Lfield_Q)))
          (Q ^ (Q.ramificationIdx
            (BSD_OLOf_Q BSD_Lfield_Q))) :=
      fun P hP Q hQ hPQ => hcop P
        (Finset.mem_insert_of_mem hP) Q
        (Finset.mem_insert_of_mem hQ) hPQ
    have hJeq' : J = a ^ (a.ramificationIdx
          (BSD_OLOf_Q BSD_Lfield_Q))
        * ∏ P ∈ s, P ^ (P.ramificationIdx
            (BSD_OLOf_Q BSD_Lfield_Q)) := by
      rw [Finset.prod_insert ha] at hJeq
      exact hJeq
    have hprodJ : 𝔭₀.map (algebraMap
          (BSD_OLOf_Q BSD_Lfield_Q)
          (BSD_OLOf_Q (M.restrictScalars ℚ)))
        ≤ a ^ (a.ramificationIdx
            (BSD_OLOf_Q BSD_Lfield_Q))
          * ∏ P ∈ s, P ^ (P.ramificationIdx
              (BSD_OLOf_Q BSD_Lfield_Q)) :=
      hJeq' ▸ hJ
    have hIa : 𝔭₀.map (algebraMap
          (BSD_OLOf_Q BSD_Lfield_Q)
          (BSD_OLOf_Q (M.restrictScalars ℚ)))
        ≤ a ^ (a.ramificationIdx
            (BSD_OLOf_Q BSD_Lfield_Q)) :=
      (hs a (Finset.mem_insert_self a s)).2.2
    have hJs : 𝔭₀.map (algebraMap
          (BSD_OLOf_Q BSD_Lfield_Q)
          (BSD_OLOf_Q (M.restrictScalars ℚ)))
        ≤ ∏ P ∈ s, P ^ (P.ramificationIdx
            (BSD_OLOf_Q BSD_Lfield_Q)) :=
      le_trans hprodJ Ideal.mul_le_right
    have hcop_prod : ∀ (t : Finset
          (Ideal (BSD_OLOf_Q (M.restrictScalars ℚ))))
        (g : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ)) →
          Ideal (BSD_OLOf_Q (M.restrictScalars ℚ))),
        (∀ P ∈ t, IsCoprime
          (a ^ (a.ramificationIdx
            (BSD_OLOf_Q BSD_Lfield_Q))) (g P)) →
        IsCoprime (a ^ (a.ramificationIdx
            (BSD_OLOf_Q BSD_Lfield_Q)))
          (∏ P ∈ t, g P) := by
      intro t g ht
      induction t using Finset.induction with
      | empty =>
        rw [Finset.prod_empty]
        exact isCoprime_one_right
      | @insert b t hb ih2 =>
        rw [Finset.prod_insert hb]
        exact IsCoprime.mul_right
          (ht _ (Finset.mem_insert_self _ _))
          (ih2 (fun P hP => ht P
            (Finset.mem_insert_of_mem hP)))
    have hcop_a : IsCoprime
        (a ^ (a.ramificationIdx
          (BSD_OLOf_Q BSD_Lfield_Q)))
        (∏ P ∈ s, P ^ (P.ramificationIdx
          (BSD_OLOf_Q BSD_Lfield_Q))) :=
      hcop_prod s _ (fun P hP => hcop a
        (Finset.mem_insert_self a s) P
        (Finset.mem_insert_of_mem hP)
        (fun h => ha (h ▸ hP)))
    have hJne : J ≠ ⊥ := fun h =>
      Ideal.map_ne_bot_of_ne_bot h𝔭₀0
        (eq_bot_iff.mpr (h ▸ hJ))
    have hprodne : (∏ P ∈ s, P ^ (P.ramificationIdx
        (BSD_OLOf_Q BSD_Lfield_Q))) ≠ ⊥ := fun h =>
      Ideal.map_ne_bot_of_ne_bot h𝔭₀0
        (eq_bot_iff.mpr (h ▸ hJs))
    have hane : (a ^ (a.ramificationIdx
        (BSD_OLOf_Q BSD_Lfield_Q))) ≠ ⊥ :=
      BSD_ideal_pow_ne_bot_Q
        (hs a (Finset.mem_insert_self a s)).2.1 _
    haveI : Finite (BSD_OLOf_Q (M.restrictScalars ℚ)
        ⧸ J) :=
      Ring.HasFiniteQuotients.finiteQuotient hJne
    haveI : Finite (BSD_OLOf_Q (M.restrictScalars ℚ)
        ⧸ (a ^ (a.ramificationIdx
            (BSD_OLOf_Q BSD_Lfield_Q))
          * ∏ P ∈ s, P ^ (P.ramificationIdx
              (BSD_OLOf_Q BSD_Lfield_Q)))) :=
      hJeq' ▸ Ring.HasFiniteQuotients.finiteQuotient hJne
    haveI : Finite (BSD_OLOf_Q (M.restrictScalars ℚ)
        ⧸ a ^ (a.ramificationIdx
            (BSD_OLOf_Q BSD_Lfield_Q))) :=
      Ring.HasFiniteQuotients.finiteQuotient hane
    haveI : Finite (BSD_OLOf_Q (M.restrictScalars ℚ)
        ⧸ ∏ P ∈ s, P ^ (P.ramificationIdx
            (BSD_OLOf_Q BSD_Lfield_Q))) :=
      Ring.HasFiniteQuotients.finiteQuotient hprodne
    letI := BSD_quotientAlgebra_Q 𝔭₀ hJ
    letI := BSD_quotientAlgebra_Q 𝔭₀ hprodJ
    letI := BSD_quotientAlgebra_Q 𝔭₀ hIa
    letI := BSD_quotientAlgebra_Q 𝔭₀ hJs
    have hT : (BSD_quotientEquivOfEqAlgEquiv_Q 𝔭₀ hJeq'
          hJ hprodJ) (Ideal.Quotient.mk J x)
        = Ideal.Quotient.mk _ x :=
      Ideal.quotEquivOfEq_mk hJeq' x
    have hE : (BSD_quotientMulCRTAlgEquiv_Q 𝔭₀
          (a ^ (a.ramificationIdx
            (BSD_OLOf_Q BSD_Lfield_Q)))
          (∏ P ∈ s, P ^ (P.ramificationIdx
            (BSD_OLOf_Q BSD_Lfield_Q)))
          hcop_a hIa hJs hprodJ) (Ideal.Quotient.mk
          (a ^ (a.ramificationIdx
              (BSD_OLOf_Q BSD_Lfield_Q))
            * ∏ P ∈ s, P ^ (P.ramificationIdx
                (BSD_OLOf_Q BSD_Lfield_Q))) x)
        = (Ideal.Quotient.mk _ x,
            Ideal.Quotient.mk _ x) := by
      apply Prod.ext
      · show ((Ideal.quotientMulEquivQuotientProd _ _
            hcop_a) (Ideal.Quotient.mk _ x)).1
          = (Ideal.Quotient.mk _ x,
              Ideal.Quotient.mk _ x).1
        rw [Ideal.quotientMulEquivQuotientProd_fst,
          Ideal.Quotient.factor_mk]
      · show ((Ideal.quotientMulEquivQuotientProd _ _
            hcop_a) (Ideal.Quotient.mk _ x)).2
          = (Ideal.Quotient.mk _ x,
              Ideal.Quotient.mk _ x).2
        rw [Ideal.quotientMulEquivQuotientProd_snd,
          Ideal.Quotient.factor_mk]
    have step1 : @Algebra.norm
        (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
        (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ J) _ _
        (BSD_quotientAlgebra_Q 𝔭₀ hJ)
        (Ideal.Quotient.mk J x)
      = @Algebra.norm (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          (BSD_OLOf_Q (M.restrictScalars ℚ)
            ⧸ (a ^ (a.ramificationIdx
                (BSD_OLOf_Q BSD_Lfield_Q))
              * ∏ P ∈ s, P ^ (P.ramificationIdx
                  (BSD_OLOf_Q BSD_Lfield_Q)))) _ _
          (BSD_quotientAlgebra_Q 𝔭₀ hprodJ)
          (Ideal.Quotient.mk _ x) := by
      rw [← BSD_norm_algEquiv_Q
        (BSD_quotientEquivOfEqAlgEquiv_Q 𝔭₀ hJeq' hJ hprodJ)
        (Ideal.Quotient.mk J x), hT]
    have step2 : @Algebra.norm
        (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
        (BSD_OLOf_Q (M.restrictScalars ℚ)
          ⧸ (a ^ (a.ramificationIdx
              (BSD_OLOf_Q BSD_Lfield_Q))
            * ∏ P ∈ s, P ^ (P.ramificationIdx
                (BSD_OLOf_Q BSD_Lfield_Q)))) _ _
        (BSD_quotientAlgebra_Q 𝔭₀ hprodJ)
        (Ideal.Quotient.mk _ x)
      = @Algebra.norm (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          (BSD_OLOf_Q (M.restrictScalars ℚ)
            ⧸ a ^ (a.ramificationIdx
                (BSD_OLOf_Q BSD_Lfield_Q))) _ _
          (BSD_quotientAlgebra_Q 𝔭₀ hIa)
          (Ideal.Quotient.mk _ x)
        * @Algebra.norm (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          (BSD_OLOf_Q (M.restrictScalars ℚ)
            ⧸ ∏ P ∈ s, P ^ (P.ramificationIdx
                (BSD_OLOf_Q BSD_Lfield_Q))) _ _
          (BSD_quotientAlgebra_Q 𝔭₀ hJs)
          (Ideal.Quotient.mk _ x) := by
      have h2a : Algebra.norm (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          ((BSD_quotientMulCRTAlgEquiv_Q 𝔭₀
            (a ^ (a.ramificationIdx
              (BSD_OLOf_Q BSD_Lfield_Q)))
            (∏ P ∈ s, P ^ (P.ramificationIdx
              (BSD_OLOf_Q BSD_Lfield_Q)))
            hcop_a hIa hJs hprodJ) (Ideal.Quotient.mk _ x))
        = Algebra.norm (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          (Ideal.Quotient.mk
            (a ^ (a.ramificationIdx
                (BSD_OLOf_Q BSD_Lfield_Q))
              * ∏ P ∈ s, P ^ (P.ramificationIdx
                  (BSD_OLOf_Q BSD_Lfield_Q))) x) :=
        BSD_norm_algEquiv_Q _ _
      rw [hE] at h2a
      simp only [BSD_norm_prod_Q] at h2a
      exact h2a.symm
    have step3 := ih
      (fun P hP => hs P (Finset.mem_insert_of_mem hP))
      hcop' _ rfl hJs
    let emb : ↥s ↪ ↥(insert a s) :=
      ⟨fun P : ↥s => (⟨P.1,
            Finset.mem_insert_of_mem P.2⟩ :
          ↥(insert a s)),
        by
          intro P Q h
          have hval : (⟨P.1,
                Finset.mem_insert_of_mem P.2⟩ :
              ↥(insert a s)).1
              = (⟨Q.1,
                Finset.mem_insert_of_mem Q.2⟩ :
              ↥(insert a s)).1 :=
            congrArg Subtype.val h
          exact Subtype.ext hval⟩
    have hattach : (insert a s).attach
        = insert ⟨a, Finset.mem_insert_self a s⟩
            (s.attach.map emb) := by
      ext ⟨P, hP⟩
      simp only [Finset.mem_attach, Finset.mem_insert,
        Finset.mem_map, true_and, true_iff]
      rcases Finset.mem_insert.mp hP with rfl | h
      · exact Or.inl (Subtype.ext rfl)
      · exact Or.inr ⟨⟨P, h⟩, Subtype.ext rfl⟩
    have hnotmem : (⟨a, Finset.mem_insert_self a s⟩ :
        ↥(insert a s)) ∉ s.attach.map emb := by
      rw [Finset.mem_map]
      rintro ⟨Q, -, hQa⟩
      have hval : (⟨Q.1, Finset.mem_insert_of_mem Q.2⟩ :
          ↥(insert a s)).1 = a :=
        congrArg Subtype.val hQa
      have hval2 : Q.1 = a := hval
      exact ha (hval2 ▸ Q.2)
    have hsplit : ∏ P : ↥(insert a s), @Algebra.norm
          (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          (BSD_OLOf_Q (M.restrictScalars ℚ)
            ⧸ P.1 ^ (P.1.ramificationIdx
              (BSD_OLOf_Q BSD_Lfield_Q))) _ _
          (BSD_quotientAlgebra_Q 𝔭₀ (hs P.1 P.2).2.2)
          (Ideal.Quotient.mk _ x)
        = @Algebra.norm (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
            (BSD_OLOf_Q (M.restrictScalars ℚ)
              ⧸ a ^ (a.ramificationIdx
                (BSD_OLOf_Q BSD_Lfield_Q))) _ _
            (BSD_quotientAlgebra_Q 𝔭₀ hIa)
            (Ideal.Quotient.mk _ x)
          * ∏ P : ↥s, @Algebra.norm
            (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
            (BSD_OLOf_Q (M.restrictScalars ℚ)
              ⧸ P.1 ^ (P.1.ramificationIdx
                (BSD_OLOf_Q BSD_Lfield_Q))) _ _
            (BSD_quotientAlgebra_Q 𝔭₀
              ((fun Q hQ => hs Q
                (Finset.mem_insert_of_mem hQ)) P.1 P.2).2.2)
            (Ideal.Quotient.mk _ x) := by
      conv_lhs => rw [Finset.univ_eq_attach, hattach,
        Finset.prod_insert hnotmem, Finset.prod_map,
        ← Finset.univ_eq_attach]
      rfl
    rw [step1, step2, step3, hsplit]

/-- **Component (c) assembled**: the residue-field
    norm over the quotient by the extended ideal is
    the product, over the primes above `𝔭₀`, of the
    residue-field norms at the prime powers. -/
theorem BSD_norm_quotient_map_eq_prod_pow_Q
    (𝔭₀ : Ideal (BSD_OLOf_Q BSD_Lfield_Q)) [𝔭₀.IsMaximal]
    (h𝔭₀ : 𝔭₀.IsPrime) (h𝔭₀0 : 𝔭₀ ≠ ⊥)
    [Fintype (𝔭₀.primesOver
      (BSD_OLOf_Q (M.restrictScalars ℚ)))]
    (x : BSD_OLOf_Q (M.restrictScalars ℚ)) :
    @Algebra.norm (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
        (BSD_OLOf_Q (M.restrictScalars ℚ)
          ⧸ 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
            (BSD_OLOf_Q (M.restrictScalars ℚ)))) _ _
        (BSD_quotientAlgebra_Q 𝔭₀ (le_refl _))
        (Ideal.Quotient.mk _ x)
      = ∏ 𝔓 : 𝔭₀.primesOver
          (BSD_OLOf_Q (M.restrictScalars ℚ)),
        @Algebra.norm (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          (BSD_OLOf_Q (M.restrictScalars ℚ)
            ⧸ 𝔓.1 ^ (𝔓.1.ramificationIdx
              (BSD_OLOf_Q BSD_Lfield_Q))) _ _
          (BSD_quotientAlgebra_Q 𝔭₀
            (BSD_map_le_prime_pow_Q 𝔭₀ h𝔭₀0 𝔓))
          (Ideal.Quotient.mk _ x) := by
  classical
  have hmain := BSD_norm_quotient_prod_pow_eq_prod_Q 𝔭₀
    h𝔭₀ h𝔭₀0 x
    (IsDedekindDomain.primesOverFinset 𝔭₀
      (BSD_OLOf_Q (M.restrictScalars ℚ)))
    (fun P hP => ⟨((IsDedekindDomain.mem_primesOverFinset_iff
        h𝔭₀0 (BSD_OLOf_Q (M.restrictScalars ℚ))).mp hP).1,
      Ideal.ne_bot_of_mem_primesOver h𝔭₀0
        ((IsDedekindDomain.mem_primesOverFinset_iff h𝔭₀0
          (BSD_OLOf_Q (M.restrictScalars ℚ))).mp hP),
      BSD_map_le_prime_pow_of_mem_Q 𝔭₀ h𝔭₀0 hP⟩)
    (fun P hP Q hQ hPQ => by
      rw [IsDedekindDomain.mem_primesOverFinset_iff h𝔭₀0
        (BSD_OLOf_Q (M.restrictScalars ℚ))] at hP hQ
      exact BSD_isCoprime_prime_pow_of_ne_Q hP.1
        (Ideal.ne_bot_of_mem_primesOver h𝔭₀0 hP) hQ.1
        (Ideal.ne_bot_of_mem_primesOver h𝔭₀0 hQ) hPQ)
    (𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
      (BSD_OLOf_Q (M.restrictScalars ℚ))))
    (BSD_map_eq_prod_pow_primesOverFinset_Q 𝔭₀ h𝔭₀0)
    (le_refl _)
  rw [hmain]
  let e : ↥(IsDedekindDomain.primesOverFinset 𝔭₀
        (BSD_OLOf_Q (M.restrictScalars ℚ)))
      ≃ ↥(𝔭₀.primesOver
        (BSD_OLOf_Q (M.restrictScalars ℚ))) :=
    { toFun := fun P => ⟨P.1,
        (IsDedekindDomain.mem_primesOverFinset_iff h𝔭₀0
          (BSD_OLOf_Q (M.restrictScalars ℚ))).mp P.2⟩,
      invFun := fun P => ⟨P.1,
        (IsDedekindDomain.mem_primesOverFinset_iff h𝔭₀0
          (BSD_OLOf_Q (M.restrictScalars ℚ))).mpr P.2⟩,
      left_inv := fun P => Subtype.ext rfl,
      right_inv := fun P => Subtype.ext rfl }
  exact Fintype.prod_equiv e _ _ (fun P => rfl)

end JCRT

end Towers.BSD
