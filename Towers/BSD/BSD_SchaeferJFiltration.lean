import Towers.BSD.BSD_SchaeferG3Norm

namespace Towers.BSD

/-! # J component (d): filtration iteration

The landed filtration step
(`BSD_norm_quotient_prime_pow_succ_Q`) iterated: the
residue-field norm at the `e`-th quotient
`𝓞_{Mˢ} ⧸ 𝔓^e` is the `e`-th power of the norm at
`𝔓` itself, and its quadratic character is
`e · χ_𝔓(z)`, closing at
`BSD_isSquare_norm_of_finiteField_Q`.

Model-internal.  No finiteness / Sel² = 0 /
Ш[2] = 0 claim. -/

open scoped Classical

section JFiltration

variable {M : IntermediateField ↥BSD_Lfield_Q BSD_KbarQ}
  [FiniteDimensional ↥BSD_Lfield_Q ↥M]
  [FiniteDimensional ℚ ↥BSD_Lfield_Q]
  [FiniteDimensional ℚ ↥(M.restrictScalars ℚ)]

/-- The quadratic character of a field element, as
    an element of `ZMod 2` (`0` iff square). -/
noncomputable def BSD_chi_Q {F : Type} [Field F] (u : F) :
    ZMod 2 :=
  if IsSquare u then 0 else 1

/-- The character is additive on nonzero elements
    of a finite field. -/
theorem BSD_chi_mul_Q {F : Type} [Field F] [Fintype F]
    {u v : F} (hu : u ≠ 0) (hv : v ≠ 0) :
    BSD_chi_Q (u * v) = BSD_chi_Q u + BSD_chi_Q v := by
  classical
  unfold BSD_chi_Q
  simp only [BSD_isSquare_mul_iff_of_finiteField hu hv]
  by_cases hu2 : IsSquare u <;> by_cases hv2 : IsSquare v <;>
    simp [hu2, hv2] <;> decide

/-- The character of a power is the exponent times
    the character. -/
theorem BSD_chi_pow_Q {F : Type} [Field F] [Fintype F]
    {a : F} (ha : a ≠ 0) (e : ℕ) :
    BSD_chi_Q (a ^ e) = (e : ZMod 2) * BSD_chi_Q a := by
  classical
  induction e with
  | zero => simp [BSD_chi_Q]
  | succ n ih =>
    rw [pow_succ, BSD_chi_mul_Q (pow_ne_zero n ha) ha, ih]
    push_cast
    ring

/-- **Filtration iteration**: the residue-field
    norm at `𝔓^e` is the `e`-th power of the norm
    at `𝔓`. -/
theorem BSD_norm_quotient_prime_pow_Q
    (𝔭₀ : Ideal (BSD_OLOf_Q BSD_Lfield_Q)) (h𝔭₀ : 𝔭₀.IsPrime)
    (h𝔭₀0 : 𝔭₀ ≠ ⊥)
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ)))
    (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥)
    (z : BSD_OLOf_Q (M.restrictScalars ℚ))
    {e : ℕ} (he : 1 ≤ e)
    (hJe : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓 ^ e)
    (hJ1 : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓) :
    @Algebra.norm (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
        (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ e) _ _
        (BSD_quotientAlgebra_Q 𝔭₀ hJe)
        (Ideal.Quotient.mk (𝔓 ^ e) z)
      = (@Algebra.norm (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓) _ _
          (BSD_quotientAlgebra_Q 𝔭₀ hJ1)
          (Ideal.Quotient.mk 𝔓 z)) ^ e := by
  classical
  haveI : 𝔭₀.IsMaximal :=
    IsDedekindDomain.HeightOneSpectrum.isMaximal
      ⟨𝔭₀, h𝔭₀, h𝔭₀0⟩
  have key : ∀ n : ℕ, ∀ hJ : 𝔭₀.map
        (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
          (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓 ^ (n + 1),
      @Algebra.norm (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ (n + 1)) _ _
          (BSD_quotientAlgebra_Q 𝔭₀ hJ)
          (Ideal.Quotient.mk (𝔓 ^ (n + 1)) z)
        = (@Algebra.norm (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
            (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓) _ _
            (BSD_quotientAlgebra_Q 𝔭₀ hJ1)
            (Ideal.Quotient.mk 𝔓 z)) ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro hJ
      have hJ0 : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
          (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓 ^ 0 := by
        simp
      have hnorm0 : @Algebra.norm
          (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ 0) _ _
          (BSD_quotientAlgebra_Q 𝔭₀ hJ0)
          (Ideal.Quotient.mk (𝔓 ^ 0) z) = 1 := by
        haveI : Subsingleton
            (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ 0) := by
          rw [pow_zero]
          refine ⟨fun a b => ?_⟩
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
          obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
          exact Ideal.Quotient.eq.mpr (by simp)
        haveI : Finite
            (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ 0) :=
          Ring.HasFiniteQuotients.finiteQuotient
            (BSD_ideal_pow_ne_bot_Q h𝔓0 0)
        letI a0 := BSD_quotientAlgebra_Q 𝔭₀ hJ0
        show Algebra.norm (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
            (Ideal.Quotient.mk (𝔓 ^ 0) z) = 1
        rw [BSD_norm_eq_det_lmul_Q,
          LinearMap.det_eq_one_of_subsingleton]
      rw [BSD_norm_quotient_prime_pow_succ_Q 𝔭₀ h𝔭₀ h𝔭₀0 𝔓
        h𝔓 h𝔓0 z 0 hJ hJ0 hJ1, hnorm0, one_mul]
      show @Algebra.norm (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
          (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓) _ _
          (BSD_quotientAlgebra_Q 𝔭₀ hJ1)
          (Ideal.Quotient.mk 𝔓 z)
        = (@Algebra.norm (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
            (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓) _ _
            (BSD_quotientAlgebra_Q 𝔭₀ hJ1)
            (Ideal.Quotient.mk 𝔓 z)) ^ 1
      rw [pow_one]
    | succ k ih =>
      intro hJ
      have hJk : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
          (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓 ^ (k + 1) :=
        le_trans hJ (Ideal.pow_le_pow_right (Nat.le_succ _))
      rw [BSD_norm_quotient_prime_pow_succ_Q 𝔭₀ h𝔭₀ h𝔭₀0 𝔓
        h𝔓 h𝔓0 z (k + 1) hJ hJk hJ1, ih hJk]
      exact (pow_succ _ _).symm
  obtain ⟨n, rfl⟩ : ∃ n, e = n + 1 := ⟨e - 1, by omega⟩
  exact key n hJe

/-- **Component (d) assembled**: the character of
    the residue-field norm at `𝔓^e` of an element
    outside `𝔓` is `e` times the character at
    `𝔓`. -/
theorem BSD_chi_norm_quotient_prime_pow_Q
    (𝔭₀ : Ideal (BSD_OLOf_Q BSD_Lfield_Q)) [𝔭₀.IsMaximal]
    (h𝔭₀ : 𝔭₀.IsPrime)
    (h𝔭₀0 : 𝔭₀ ≠ ⊥)
    (𝔓 : Ideal (BSD_OLOf_Q (M.restrictScalars ℚ)))
    [𝔓.IsMaximal]
    (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥)
    {z : BSD_OLOf_Q (M.restrictScalars ℚ)} (hz : z ∉ 𝔓)
    {e : ℕ} (he : 1 ≤ e)
    (hJe : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓 ^ e)
    (hJ1 : 𝔭₀.map (algebraMap (BSD_OLOf_Q BSD_Lfield_Q)
        (BSD_OLOf_Q (M.restrictScalars ℚ))) ≤ 𝔓) :
    BSD_chi_Q (@Algebra.norm
        (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
        (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓 ^ e) _ _
        (BSD_quotientAlgebra_Q 𝔭₀ hJe)
        (Ideal.Quotient.mk (𝔓 ^ e) z))
      = (e : ZMod 2) * BSD_chi_Q (Ideal.Quotient.mk 𝔓 z) := by
  classical
  haveI : Finite (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀) :=
    Ring.HasFiniteQuotients.finiteQuotient h𝔭₀0
  haveI : Finite (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓) :=
    Ring.HasFiniteQuotients.finiteQuotient h𝔓0
  haveI : Fintype (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀) :=
    Fintype.ofFinite _
  haveI : Fintype
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓) :=
    Fintype.ofFinite _
  letI a1 := BSD_quotientAlgebra_Q 𝔭₀ hJ1
  have hmk : Ideal.Quotient.mk 𝔓 z ≠ 0 := by
    rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
  have hnorm0 : @Algebra.norm
      (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
      (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓) _ _ a1
      (Ideal.Quotient.mk 𝔓 z) ≠ 0 := by
    intro h
    have h1 : @Algebra.norm
        (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
        (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓) _ _ a1
        (Ideal.Quotient.mk 𝔓 z)
      * @Algebra.norm
        (BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
        (BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓) _ _ a1
        (Ideal.Quotient.mk 𝔓 z)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hmk, map_one]
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  rw [BSD_norm_quotient_prime_pow_Q 𝔭₀ h𝔭₀ h𝔭₀0 𝔓 h𝔓
    h𝔓0 z he hJe hJ1,
    BSD_chi_pow_Q hnorm0 e]
  congr 1
  unfold BSD_chi_Q
  rw [BSD_isSquare_norm_of_finiteField_Q
    (K := BSD_OLOf_Q BSD_Lfield_Q ⧸ 𝔭₀)
    (F := BSD_OLOf_Q (M.restrictScalars ℚ) ⧸ 𝔓)
    (Ideal.Quotient.mk 𝔓 z)]

end JFiltration

end Towers.BSD
