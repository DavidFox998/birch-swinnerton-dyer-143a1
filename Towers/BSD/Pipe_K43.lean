import Towers.BSD.BSD_Stage0_Grounded
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.Squarefree.Basic

/-!
# Pipe K43 — the Heegner datum for K = ℚ(√−43), discharged

Pipe part K43 (David's pipe order, 2026-12-05): prove, in the tree's own
vocabulary, the exact statement Track A registered as blocked item B1:

    `HeegnerDatum_143a1 : NumberField.discr K43 = -43 ∧ NumberField.classNumber K43 = 1`

(`Towers.BSD.BSD_Stage0_Grounded`, the named hypothesis the K9 socket
consumes via `trackA_K9_discharge`). Scratch module: NOT imported by
Towers.lean, NOT pushed. Parts exit the pipe prefit; landings are fired
separately.

Method (fastest gated route found by racing, see the part report):
* discr: transport of the tree's ℚ(√−143) integral-basis skeleton
  (`BSD_IntBasis` / `BSD_Discriminant`) to K43 — trace matrix of {1, ω43}
  is !![2, 1; 1, -21], determinant −43, squarefree change of basis.
* classNumber: the pin's packaged Minkowski PID criterion
  (`NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_pow_le_of_mem_primesOver_of_mem_Icc`)
  with ⌊M K43⌋₊ = 4; the primes 2 and 3 are both inert, the prime above
  each is the principal ideal (p) itself, of inertia degree 2.
-/

namespace Towers.BSD

open Polynomial NumberField FiniteDimensional Matrix Algebra

/-! ### Power basis for K43 over ℚ -/

noncomputable def pb43 : PowerBasis ℚ K43 :=
  AdjoinRoot.powerBasis (show (X ^ 2 + C (43 : ℚ)) ≠ 0 from by
    intro h
    have := congr_arg (AddMonoidAlgebra.coeff · 2) h
    simp [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C] at this)

lemma pb43_gen : pb43.gen = α43 := by
  simp [pb43, α43, AdjoinRoot.powerBasis]

lemma pb43_monic : (X ^ 2 + C (43 : ℚ)).Monic :=
  monic_X_pow_add (degree_C_le.trans_lt (by decide))

lemma pb43_minpoly : minpoly ℚ pb43.gen = X ^ 2 + C 43 :=
  AdjoinRoot.minpoly_powerBasis_gen_of_monic pb43_monic

/-! ### ℚ-trace computations -/

theorem trace_one_K43 : Algebra.trace ℚ K43 1 = 2 := by
  rw [show (1 : K43) = algebraMap ℚ K43 1 from (map_one _).symm,
      Algebra.trace_algebraMap, finrank_K43]
  norm_num

theorem trace_α43 : Algebra.trace ℚ K43 α43 = 0 := by
  rw [← pb43_gen, pb43.trace_gen_eq_nextCoeff_minpoly, pb43_minpoly]
  simp [Polynomial.nextCoeff, Polynomial.natDegree_X_pow_add_C,
        Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]

/-! ### ω43 = (1 + √−43) / 2 -/

/-- ω43 = (1 + α43) / 2: the integral generator of 𝓞 K43.
    Satisfies ω43² − ω43 + 11 = 0; {1, ω43} spans 𝓞 K43 over ℤ. -/
noncomputable def ω43 : K43 := (1 + α43) / 2

/-- ω43² − ω43 + 11 = 0.
    Proof: 4(ω43² − ω43 + 11) = α43² + 43 = 0. -/
theorem ω43_sq_eq : ω43 ^ 2 - ω43 + 11 = 0 := by
  have hα : α43 ^ 2 + (43 : K43) = 0 := by
    rw [α43_sq]; simp
  have key : ω43 ^ 2 - ω43 + 11 = (α43 ^ 2 + 43) / 4 := by
    unfold ω43; field_simp; ring
  rw [key, hα, zero_div]

/-- ω43 is integral over ℤ. Witness: monic X² − X + 11. -/
theorem ω43_integral : IsIntegral ℤ ω43 := by
  refine ⟨X ^ 2 - X + C (11 : ℤ), ?_, ?_⟩
  · have hrw : X ^ 2 - X + C (11 : ℤ) = X ^ 2 + (-X + C 11) := by ring
    rw [hrw]
    exact monic_X_pow_add (lt_of_le_of_lt (by compute_degree!) (by norm_num))
  · show aeval ω43 (X ^ 2 - X + C (11 : ℤ)) = 0
    simp only [aeval_add, map_sub, aeval_X_pow, aeval_X, aeval_C]
    have hcast : algebraMap ℤ K43 (11 : ℤ) = (11 : K43) := by norm_cast
    rw [hcast]
    exact ω43_sq_eq

/-- Algebra.trace ℚ K43 ω43 = 1. -/
theorem trace_ω43 : Algebra.trace ℚ K43 ω43 = 1 := by
  have hdecomp : ω43 = (2 : ℚ)⁻¹ • (1 : K43) + (2 : ℚ)⁻¹ • α43 := by
    unfold ω43
    simp only [Algebra.smul_def, map_inv₀, map_ofNat]
    field_simp
  rw [hdecomp,
      (Algebra.trace ℚ K43).map_add,
      (Algebra.trace ℚ K43).map_smul,
      (Algebra.trace ℚ K43).map_smul,
      trace_one_K43, trace_α43]
  norm_num

/-- Algebra.trace ℚ K43 (ω43 ^ 2) = −21.
    Proof: ω43² = ω43 − 11; Tr(ω43²) = Tr(ω43) − 11·Tr(1) = 1 − 22 = −21. -/
theorem trace_ω43_sq : Algebra.trace ℚ K43 (ω43 ^ 2) = -21 := by
  have h : ω43 ^ 2 = ω43 - (11 : K43) := by linear_combination ω43_sq_eq
  have h11 : (11 : K43) = algebraMap ℚ K43 11 := by norm_cast
  rw [h, h11, map_sub, Algebra.trace_algebraMap, finrank_K43, trace_ω43]
  norm_num


/-! ### Candidate spanning vectors 1 and ω43 as elements of 𝓞 K43 -/

noncomputable def one_OK43 : 𝓞 K43 := ⟨1, isIntegral_one⟩
noncomputable def ω_OK43 : 𝓞 K43 := ⟨ω43, ω43_integral⟩

lemma one_OK43_coe : (one_OK43 : K43) = 1 := rfl
lemma ω_OK43_coe : (ω_OK43 : K43) = ω43 := rfl

/-! ### ℤ-trace computations via Algebra.coe_trace_int -/

lemma trace_11_int43 : Algebra.trace ℤ (𝓞 K43) (one_OK43 * one_OK43) = 2 := by
  have h : (Algebra.trace ℤ (𝓞 K43) (one_OK43 * one_OK43) : ℚ) = 2 := by
    rw [Algebra.coe_trace_int]
    have heq : ((one_OK43 * one_OK43 : 𝓞 K43) : K43) = 1 := by
      show (one_OK43 : K43) * (one_OK43 : K43) = 1; rw [one_OK43_coe, mul_one]
    rw [heq]; exact_mod_cast trace_one_K43
  exact_mod_cast h

lemma trace_1ω_int43 : Algebra.trace ℤ (𝓞 K43) (one_OK43 * ω_OK43) = 1 := by
  have h : (Algebra.trace ℤ (𝓞 K43) (one_OK43 * ω_OK43) : ℚ) = 1 := by
    rw [Algebra.coe_trace_int]
    have heq : ((one_OK43 * ω_OK43 : 𝓞 K43) : K43) = ω43 := by
      show (one_OK43 : K43) * (ω_OK43 : K43) = ω43; rw [one_OK43_coe, ω_OK43_coe, one_mul]
    rw [heq]; exact_mod_cast trace_ω43
  exact_mod_cast h

lemma trace_ω1_int43 : Algebra.trace ℤ (𝓞 K43) (ω_OK43 * one_OK43) = 1 := by
  have h : (Algebra.trace ℤ (𝓞 K43) (ω_OK43 * one_OK43) : ℚ) = 1 := by
    rw [Algebra.coe_trace_int]
    have heq : ((ω_OK43 * one_OK43 : 𝓞 K43) : K43) = ω43 := by
      show (ω_OK43 : K43) * (one_OK43 : K43) = ω43; rw [one_OK43_coe, ω_OK43_coe, mul_one]
    rw [heq]; exact_mod_cast trace_ω43
  exact_mod_cast h

lemma trace_ωω_int43 : Algebra.trace ℤ (𝓞 K43) (ω_OK43 * ω_OK43) = -21 := by
  have h : (Algebra.trace ℤ (𝓞 K43) (ω_OK43 * ω_OK43) : ℚ) = -21 := by
    rw [Algebra.coe_trace_int]
    have heq : ((ω_OK43 * ω_OK43 : 𝓞 K43) : K43) = ω43 ^ 2 := by
      show (ω_OK43 : K43) * (ω_OK43 : K43) = ω43 ^ 2; conv_lhs => rw [ω_OK43_coe]; exact (pow_two ω43).symm
    rw [heq]; exact_mod_cast trace_ω43_sq
  exact_mod_cast h

/-! ### Candidate pair as a function Fin 2 → 𝓞 K43 -/

noncomputable def v43 : Fin 2 → 𝓞 K43 := ![one_OK43, ω_OK43]

lemma v43_zero : v43 0 = one_OK43 := rfl
lemma v43_one : v43 1 = ω_OK43 := rfl

/-! ### Trace matrix = !![2, 1; 1, −21] -/

lemma traceMatrix_v43 :
    Algebra.traceMatrix ℤ v43 = !![2, 1; 1, -21] := by
  have h00 : Algebra.traceMatrix ℤ v43 0 0 = 2 := by
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply,
          v43_zero, trace_11_int43]
  have h01 : Algebra.traceMatrix ℤ v43 0 1 = 1 := by
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply,
          v43_zero, v43_one, trace_1ω_int43]
  have h10 : Algebra.traceMatrix ℤ v43 1 0 = 1 := by
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply,
          v43_zero, v43_one, trace_ω1_int43]
  have h11 : Algebra.traceMatrix ℤ v43 1 1 = -21 := by
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply,
          v43_one, trace_ωω_int43]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp_all [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
              Matrix.head_fin_const]

/-! ### Discriminant of v43 = −43 -/

lemma discr_v43 : Algebra.discr ℤ v43 = -43 := by
  rw [Algebra.discr_def, traceMatrix_v43]
  norm_num [Matrix.det_fin_two]

private lemma neg43_squarefree : Squarefree (-43 : ℤ) := by
  rw [← Int.squarefree_natAbs, show (-43 : ℤ).natAbs = 43 from rfl,
      Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd
  have hbnd : p * p ≤ 43 := Nat.le_of_dvd (by norm_num) hdvd
  have hle : p ≤ 6 := by nlinarith [hp.two_le]
  interval_cases p <;>
    first | exact absurd hp (by decide) | norm_num at hdvd

/-- **discr K43 = −43** (transport of `BSD_K_disc_neg143`):
    `v43 = {1, ω43}` has `Algebra.discr ℤ v43 = -43`; the change-of-basis
    matrix from any ℤ-basis of 𝓞 K43 has determinant squared dividing −43;
    Squarefree(−43) forces determinant ±1. -/
theorem K43_disc_neg43 : NumberField.discr K43 = -43 := by
  have hrank : Module.finrank ℤ (𝓞 K43) = 2 := by
    rw [RingOfIntegers.rank]; exact finrank_K43
  let b₁ : Module.Basis (Fin 2) ℤ (𝓞 K43) := Module.finBasisOfFinrankEq ℤ (𝓞 K43) hrank
  let P : Matrix (Fin 2) (Fin 2) ℤ := b₁.toMatrix v43
  have hdisc_formula : Algebra.discr ℤ v43 = P.det ^ 2 * Algebra.discr ℤ (↑b₁) := by
    conv_lhs => rw [← Module.Basis.toMatrix_map_vecMul b₁ v43]
    exact Algebra.discr_of_matrix_vecMul (↑b₁) P
  have hdisc_b1 : Algebra.discr ℤ (↑b₁) = NumberField.discr K43 :=
    NumberField.discr_eq_discr K43 b₁
  have hprod : P.det ^ 2 * NumberField.discr K43 = -43 := by
    rw [← hdisc_b1, ← hdisc_formula]; exact discr_v43
  have hdvd : P.det ^ 2 ∣ (-43 : ℤ) := ⟨NumberField.discr K43, hprod.symm⟩
  have hunit_det : IsUnit P.det := neg43_squarefree P.det (by rwa [sq] at hdvd)
  have hdet_sq : P.det ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp hunit_det with h | h <;> rw [h] <;> norm_num
  linarith [hdet_sq ▸ hprod]

/-! ### The integral basis of 𝓞 K43 -/

lemma v43_li : LinearIndependent ℤ v43 := by
  by_contra hNLI
  have h0 := Algebra.discr_zero_of_not_linearIndependent (A := ℤ) (B := 𝓞 K43) hNLI
  rw [discr_v43] at h0; norm_num at h0

lemma v43_span : ⊤ ≤ Submodule.span ℤ (Set.range v43) := by
  have hrank : Module.finrank ℤ (𝓞 K43) = 2 := by
    rw [RingOfIntegers.rank]; exact finrank_K43
  let b₁ : Module.Basis (Fin 2) ℤ (𝓞 K43) := Module.finBasisOfFinrankEq ℤ (𝓞 K43) hrank
  let P : Matrix (Fin 2) (Fin 2) ℤ := b₁.toMatrix v43
  have hv : b₁ ᵥ* (P.map (algebraMap ℤ (𝓞 K43))) = v43 :=
    Module.Basis.toMatrix_map_vecMul b₁ v43
  have hdisc_formula : Algebra.discr ℤ v43 = P.det ^ 2 * Algebra.discr ℤ (↑b₁) := by
    conv_lhs => rw [← hv]
    exact Algebra.discr_of_matrix_vecMul (↑b₁) P
  have hdisc_b1 : Algebra.discr ℤ (↑b₁) = NumberField.discr K43 :=
    NumberField.discr_eq_discr K43 b₁
  have hdvd : P.det ^ 2 ∣ (-43 : ℤ) :=
    ⟨NumberField.discr K43, by
      have h1 := discr_v43
      rw [hdisc_formula, hdisc_b1] at h1
      linarith⟩
  have hunit_det : IsUnit P.det := neg43_squarefree P.det (by rwa [sq] at hdvd)
  have hPunit : IsUnit P := P.isUnit_iff_isUnit_det.mpr hunit_det
  rw [← b₁.span_eq, Submodule.span_le]
  rintro x ⟨j, rfl⟩
  let Pu : (Matrix (Fin 2) (Fin 2) ℤ)ˣ := hPunit.unit
  have hPu_val : (Pu : Matrix (Fin 2) (Fin 2) ℤ) = P := hPunit.unit_spec
  have hm1 : (1 : Matrix (Fin 2) (Fin 2) ℤ).map (algebraMap ℤ (𝓞 K43)) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  have hrow : v43 ᵥ* (Pu⁻¹.val.map (algebraMap ℤ (𝓞 K43))) = (↑b₁ : Fin 2 → 𝓞 K43) := by
    have step : ((↑b₁ : Fin 2 → 𝓞 K43) ᵥ* (Pu.val.map (algebraMap ℤ (𝓞 K43)))) ᵥ*
                (Pu⁻¹.val.map (algebraMap ℤ (𝓞 K43))) = (↑b₁ : Fin 2 → 𝓞 K43) := by
      rw [Matrix.vecMul_vecMul, ← Matrix.map_mul, Units.mul_inv, hm1, Matrix.vecMul_one]
    rw [show Pu.val = P from hPu_val, hv] at step
    exact step
  rw [show (↑b₁ : Fin 2 → 𝓞 K43) j =
        (v43 ᵥ* (Pu⁻¹.val.map (algebraMap ℤ (𝓞 K43)))) j from (congr_fun hrow j).symm]
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply]
  apply Submodule.sum_mem
  intro i _
  rw [mul_comm, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

/-- The ℤ-basis {1, ω43} of 𝓞 K43. -/
noncomputable def intBasis43 : Module.Basis (Fin 2) ℤ (𝓞 K43) :=
  Module.Basis.mk v43_li v43_span

lemma intBasis43_apply (i : Fin 2) : intBasis43 i = v43 i :=
  Module.Basis.mk_apply v43_li v43_span i

lemma intBasis43_zero : intBasis43 0 = one_OK43 := by
  rw [intBasis43_apply, v43_zero]

lemma intBasis43_one : intBasis43 1 = ω_OK43 := by
  rw [intBasis43_apply, v43_one]

lemma intBasis43_zero_coe : (intBasis43 0 : K43) = 1 := by
  rw [intBasis43_zero, one_OK43_coe]

lemma intBasis43_one_coe : (intBasis43 1 : K43) = ω43 := by
  rw [intBasis43_one, ω_OK43_coe]


/-! ### Infinite places: nrRealPlaces K43 = 0, nrComplexPlaces K43 = 1 -/

lemma no_real_embedding_K43 (φ : K43 →+* ℂ) :
    ¬ NumberField.ComplexEmbedding.IsReal φ := by
  intro hreal
  have hα : hreal.embedding α43 ^ 2 = -(43 : ℝ) := by
    have h := congr_arg hreal.embedding α43_sq
    simp only [map_pow, map_neg] at h
    have h43 : hreal.embedding (43 : K43) = (43 : ℝ) := by
      have := map_natCast hreal.embedding (43 : ℕ)
      simp only [Nat.cast_ofNat] at this
      exact this
    linarith [h, h43]
  linarith [sq_nonneg (hreal.embedding α43), hα]

/-- PROVED: nrRealPlaces K43 = 0 (transport of `nrRealPlaces_zero_BSD`). -/
theorem nrRealPlaces_K43 : NumberField.InfinitePlace.nrRealPlaces K43 = 0 := by
  simp only [Fintype.card_eq_zero_iff, isEmpty_subtype]
  intro w hw
  exact no_real_embedding_K43 w.embedding (NumberField.InfinitePlace.isReal_iff.mp hw)

/-- PROVED: nrComplexPlaces K43 = 1, from finrank ℚ K43 = 2. -/
theorem nrComplexPlaces_K43 : NumberField.InfinitePlace.nrComplexPlaces K43 = 1 := by
  have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K43
  rw [nrRealPlaces_K43, finrank_K43] at h
  omega


/-! ### The Minkowski bound for K43: ⌊M K43⌋₊ = 4 -/

/-- ⌊M K43⌋₊ = 4, where M K43 = (4/π)¹ · (2!/2² · √|discr K43|) = 2√43/π ≈ 4.17.
    The expression is written exactly as the packaged criterion states it. -/
theorem floorM_K43 :
    ⌊(4 / Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K43 *
      (Nat.factorial (Module.finrank ℚ K43) / (Module.finrank ℚ K43) ^ Module.finrank ℚ K43 *
        Real.sqrt |(NumberField.discr K43 : ℝ)|)⌋₊ = 4 := by
  have hexpr : (4 / Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K43 *
      (Nat.factorial (Module.finrank ℚ K43) / (Module.finrank ℚ K43) ^ Module.finrank ℚ K43 *
        Real.sqrt |(NumberField.discr K43 : ℝ)|) = 2 * Real.sqrt 43 / Real.pi := by
    rw [nrComplexPlaces_K43, finrank_K43, K43_disc_neg43]
    norm_num
    field_simp
    ring
  rw [hexpr, Nat.floor_eq_iff (by positivity)]
  constructor
  · rw [le_div_iff₀ Real.pi_pos]
    norm_num only [Nat.cast_ofNat]
    have h63 : (6.3:ℝ) ≤ Real.sqrt 43 := Real.le_sqrt_of_sq_le (by norm_num)
    have hpi := Real.pi_lt_d2
    linarith
  · rw [div_lt_iff₀ Real.pi_pos]
    norm_num only [Nat.cast_ofNat]
    have h66 : Real.sqrt 43 < (6.6:ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hpi := Real.pi_gt_d2
    linarith


/-! ### Coordinates in the basis {1, ω43} -/

lemma one_OK43_eq_one : one_OK43 = (1 : 𝓞 K43) := rfl

/-- ω_OK43² = ω_OK43 − 11 in 𝓞 K43. -/
lemma ω_OK43_sq : ω_OK43 * ω_OK43 = ω_OK43 - 11 := by
  apply Subtype.ext
  show ω43 * ω43 = ω43 - 11
  linear_combination ω43_sq_eq

lemma sum_repr43 (x : 𝓞 K43) :
    x = intBasis43.repr x 0 • intBasis43 0 + intBasis43.repr x 1 • intBasis43 1 := by
  have h := intBasis43.sum_repr x
  rw [Fin.sum_univ_two] at h
  exact h.symm

lemma repr_comb_zero (u v : ℤ) :
    intBasis43.repr (u • intBasis43 0 + v • intBasis43 1) 0 = u := by
  rw [map_add, map_smul, map_smul, Module.Basis.repr_self, Module.Basis.repr_self]
  simp [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply]

lemma repr_comb_one (u v : ℤ) :
    intBasis43.repr (u • intBasis43 0 + v • intBasis43 1) 1 = v := by
  rw [map_add, map_smul, map_smul, Module.Basis.repr_self, Module.Basis.repr_self]
  simp [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply]

/-- The product formula in coordinates: if x = a + bω43 and y = c + dω43 then
    x·y = (ac − 11bd) + (ad + bc + bd)ω43, since ω43² = ω43 − 11. -/
lemma mul_eq_comb (x y : 𝓞 K43) :
    x * y = (intBasis43.repr x 0 * intBasis43.repr y 0
        - 11 * (intBasis43.repr x 1 * intBasis43.repr y 1)) • intBasis43 0
      + (intBasis43.repr x 0 * intBasis43.repr y 1
        + intBasis43.repr x 1 * intBasis43.repr y 0
        + intBasis43.repr x 1 * intBasis43.repr y 1) • intBasis43 1 := by
  have hx : x = intBasis43.repr x 0 • intBasis43 0
      + intBasis43.repr x 1 • intBasis43 1 := sum_repr43 x
  have hy : y = intBasis43.repr y 0 • intBasis43 0
      + intBasis43.repr y 1 • intBasis43 1 := sum_repr43 y
  have hB0 : intBasis43 0 = (1 : 𝓞 K43) := by
    rw [intBasis43_zero]; exact one_OK43_eq_one
  have hB1 : intBasis43 1 = ω_OK43 := intBasis43_one
  conv_lhs => rw [hx, hy]
  simp only [zsmul_eq_mul]
  rw [hB0, hB1]
  push_cast
  linear_combination
    ((intBasis43.repr x 1 : 𝓞 K43) * (intBasis43.repr y 1 : 𝓞 K43)) * ω_OK43_sq

lemma repr_mul_zero (x y : 𝓞 K43) :
    intBasis43.repr (x * y) 0 = intBasis43.repr x 0 * intBasis43.repr y 0
      - 11 * (intBasis43.repr x 1 * intBasis43.repr y 1) := by
  rw [mul_eq_comb]; exact repr_comb_zero _ _

lemma repr_mul_one (x y : 𝓞 K43) :
    intBasis43.repr (x * y) 1 = intBasis43.repr x 0 * intBasis43.repr y 1
      + intBasis43.repr x 1 * intBasis43.repr y 0
      + intBasis43.repr x 1 * intBasis43.repr y 1 := by
  rw [mul_eq_comb]; exact repr_comb_one _ _


/-! ### Membership in the ideal (p) via coordinates -/

lemma natCast_mul_eq_zsmul (p : ℕ) (w : 𝓞 K43) :
    ((p : 𝓞 K43)) * w = (p : ℤ) • w := by
  have h1 : ((p : 𝓞 K43)) = ((p : ℤ) : 𝓞 K43) := (Int.cast_natCast p).symm
  rw [h1, zsmul_eq_mul]

/-- x ∈ (p) iff both coordinates of x in {1, ω43} are divisible by p. -/
lemma mem_span_prime_iff (p : ℕ) (x : 𝓞 K43) :
    x ∈ Ideal.span {((p : 𝓞 K43))} ↔
      (p : ℤ) ∣ intBasis43.repr x 0 ∧ (p : ℤ) ∣ intBasis43.repr x 1 := by
  constructor
  · intro hx
    rw [Ideal.mem_span_singleton] at hx
    obtain ⟨w, rfl⟩ := hx
    rw [natCast_mul_eq_zsmul]
    refine ⟨⟨intBasis43.repr w 0, ?_⟩, ⟨intBasis43.repr w 1, ?_⟩⟩
    · rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    · rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  · rintro ⟨⟨m₀, hm₀⟩, ⟨m₁, hm₁⟩⟩
    rw [Ideal.mem_span_singleton]
    refine ⟨m₀ • intBasis43 0 + m₁ • intBasis43 1, ?_⟩
    rw [natCast_mul_eq_zsmul, smul_add, smul_smul, smul_smul, ← hm₀, ← hm₁]
    exact sum_repr43 x

/-! ### The finite check over ZMod p: 𝔽_p[X]/(X² − X + 11) is a domain -/

/-- For p ∈ {2, 3} the coordinate ring mod p has no zero divisors:
    a·c − 11bd ≡ 0 and ad + bc + bd ≡ 0 force (a, b) ≡ 0 or (c, d) ≡ 0.
    This is the irreducibility of X² − X + 11 over 𝔽₂ and 𝔽₃, checked by
    the kernel over all residue tuples. -/
lemma zmod_aux (p : ℕ) (hp : p = 2 ∨ p = 3) :
    ∀ a b c d : ZMod p,
      a * c - 11 * (b * d) = 0 → a * d + b * c + b * d = 0 →
      (a = 0 ∧ b = 0) ∨ (c = 0 ∧ d = 0) := by
  rcases hp with rfl | rfl <;> decide

/-! ### The ideals (2) and (3) are prime in 𝓞 K43 -/

/-- For p ∈ {2, 3}, the principal ideal (p) is prime in 𝓞 K43:
    both primes are inert in ℚ(√−43). -/
lemma span_natCast_isPrime (p : ℕ) (hp : p = 2 ∨ p = 3) :
    (Ideal.span {((p : 𝓞 K43))}).IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : 𝓞 K43) ∈ Ideal.span {((p : 𝓞 K43))} := by
      rw [htop]; exact Submodule.mem_top
    rw [mem_span_prime_iff] at h1
    have hr1 : intBasis43.repr (1 : 𝓞 K43) 0 = 1 := by
      have h1eq : (1 : 𝓞 K43) = intBasis43 0 := by
        rw [intBasis43_zero]; exact one_OK43_eq_one.symm
      rw [h1eq, Module.Basis.repr_self]
      simp
    rw [hr1] at h1
    have hunit : IsUnit (p : ℤ) := isUnit_of_dvd_one h1.1
    rw [Int.isUnit_iff] at hunit
    rcases hp with rfl | rfl <;> norm_num at hunit
  · intro x y hxy
    rw [mem_span_prime_iff] at hxy
    rw [mem_span_prime_iff p x, mem_span_prime_iff p y] at ⊢
    have e0 : ((intBasis43.repr x 0 : ℤ) : ZMod p) * ((intBasis43.repr y 0 : ℤ) : ZMod p)
        - 11 * (((intBasis43.repr x 1 : ℤ) : ZMod p)
          * ((intBasis43.repr y 1 : ℤ) : ZMod p)) = 0 := by
      have h := hxy.1
      rw [repr_mul_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at h
      push_cast at h
      exact h
    have e1 : ((intBasis43.repr x 0 : ℤ) : ZMod p) * ((intBasis43.repr y 1 : ℤ) : ZMod p)
        + ((intBasis43.repr x 1 : ℤ) : ZMod p) * ((intBasis43.repr y 0 : ℤ) : ZMod p)
        + ((intBasis43.repr x 1 : ℤ) : ZMod p) * ((intBasis43.repr y 1 : ℤ) : ZMod p) = 0 := by
      have h := hxy.2
      rw [repr_mul_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at h
      push_cast at h
      exact h
    rcases zmod_aux p hp _ _ _ _ e0 e1 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · left
      exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0,
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1⟩
    · right
      exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0,
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1⟩


/-! ### (p) lies over (p); inertia degree of (p) is 2; (p) is maximal -/

/-- The ideal (p) in 𝓞 K43 lies over the ideal (p) in ℤ. -/
lemma liesOver_span_natCast (p : ℕ) :
    (Ideal.span {((p : 𝓞 K43))}).LiesOver (Ideal.span {((p : ℤ))}) := by
  refine ⟨?_⟩
  apply le_antisymm
  · rw [Ideal.span_le]
    intro z hz
    simp only [Set.mem_singleton_iff] at hz
    rw [hz]
    have hmem : algebraMap ℤ (𝓞 K43) (p : ℤ) ∈ Ideal.span {((p : 𝓞 K43))} := by
      rw [map_natCast]
      exact Ideal.mem_span_singleton_self _
    exact hmem
  · intro z hz
    rw [Ideal.mem_span_singleton]
    have hz2 : algebraMap ℤ (𝓞 K43) z ∈ Ideal.span {((p : 𝓞 K43))} := hz
    rw [mem_span_prime_iff] at hz2
    have hrepr : intBasis43.repr (algebraMap ℤ (𝓞 K43) z) 0 = z := by
      have h1 : algebraMap ℤ (𝓞 K43) z = z • intBasis43 0 := by
        rw [Algebra.algebraMap_eq_smul_one]
        congr 1
        rw [intBasis43_zero]
        exact one_OK43_eq_one.symm
      rw [h1, map_smul, Module.Basis.repr_self]
      simp
    rw [hrepr] at hz2
    exact hz2.1

/-- For p ∈ {2, 3} the inertia degree of (p) over ℤ is 2:
    p ^ inertiaDeg = absNorm (p) = p ^ finrank ℤ (𝓞 K43) = p². -/
lemma inertiaDeg_span_natCast (p : ℕ) (hp : p = 2 ∨ p = 3) :
    (Ideal.span {((p : 𝓞 K43))}).inertiaDeg ℤ = 2 := by
  haveI : (Ideal.span {((p : 𝓞 K43))}).IsPrime := span_natCast_isPrime p hp
  haveI : (Ideal.span {((p : 𝓞 K43))}).LiesOver (Ideal.span {((p : ℤ))}) :=
    liesOver_span_natCast p
  have h := Ideal.pow_inertiaDeg p (Ideal.span {((p : 𝓞 K43))})
  rw [Ideal.absNorm_span_natCast] at h
  have hfin : Module.finrank ℤ (𝓞 K43) = 2 := by
    rw [RingOfIntegers.rank]
    exact finrank_K43
  rw [hfin] at h
  have hp2 : 2 ≤ p := by rcases hp with rfl | rfl <;> norm_num
  exact Nat.pow_right_injective hp2 h

/-- For p ∈ {2, 3}, the prime ideal (p) is maximal (Dedekind domain). -/
lemma span_natCast_isMaximal (p : ℕ) (hp : p = 2 ∨ p = 3) :
    (Ideal.span {((p : 𝓞 K43))}).IsMaximal := by
  haveI : (Ideal.span {((p : 𝓞 K43))}).IsPrime := span_natCast_isPrime p hp
  apply Ideal.isMaximal_of_isPrime_of_ne_bot
  intro hbot
  have hmem : ((p : 𝓞 K43)) ∈ Ideal.span {((p : 𝓞 K43))} :=
    Ideal.mem_span_singleton_self _
  rw [hbot] at hmem
  simp only [Ideal.mem_bot] at hmem
  have hp0 : p ≠ 0 := by rcases hp with rfl | rfl <;> norm_num
  exact Nat.cast_ne_zero.mpr hp0 hmem

/-! ### Assembly: class number of K43 is 1 -/

/-- PROVED: classNumber K43 = 1, via the packaged Minkowski criterion at the
    bound ⌊M K43⌋₊ = 4. The primes in [1, 4] are 2 and 3; both are inert, so
    any prime P above p equals (p) itself; the case p = 3 is vacuous
    (3 ^ inertiaDeg = 9 > 4), and (2) is principal. -/
theorem K43_classNumber_one : NumberField.classNumber K43 = 1 := by
  rw [NumberField.classNumber_eq_one_iff]
  refine NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_pow_le_of_mem_primesOver_of_mem_Icc (K := K43) ?_
  intro p hp_mem hp_prime P hP hple
  rw [floorM_K43] at hp_mem hple
  obtain ⟨hp1, hp4⟩ := Finset.mem_Icc.mp hp_mem
  have hp23 : p = 2 ∨ p = 3 := by
    interval_cases p
    · exact absurd hp_prime (by decide)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hp_prime (by decide)
  obtain ⟨hPprime, hPlies⟩ := hP
  haveI := hPprime
  haveI := hPlies
  have hq_prime : (Ideal.span {((p : 𝓞 K43))}).IsPrime := span_natCast_isPrime p hp23
  have hq_max : (Ideal.span {((p : 𝓞 K43))}).IsMaximal := span_natCast_isMaximal p hp23
  have hle : Ideal.span {((p : 𝓞 K43))} ≤ P := by
    rw [Ideal.span_le]
    intro z hz
    simp only [Set.mem_singleton_iff] at hz
    rw [hz]
    have hmem : ((p : ℤ)) ∈ P.under ℤ := by
      rw [← hPlies.over]
      exact Ideal.mem_span_singleton_self _
    have hmem2 : algebraMap ℤ (𝓞 K43) (p : ℤ) ∈ P := hmem
    rwa [map_natCast] at hmem2
  have hPeq : Ideal.span {((p : 𝓞 K43))} = P := hq_max.eq_of_le hPprime.ne_top hle
  have hIn : P.inertiaDeg ℤ = 2 := by
    rw [← hPeq]
    exact inertiaDeg_span_natCast p hp23
  rcases hp23 with rfl | rfl
  · rw [← hPeq]
    exact ⟨(2 : 𝓞 K43), rfl⟩
  · rw [hIn] at hple
    norm_num at hple

/-- **The K43 Heegner datum** (Track A blocker B1), in the exact form the
    tree states it: discr K43 = -43 and classNumber K43 = 1. -/
theorem K43_heegnerDatum : HeegnerDatum_143a1 :=
  ⟨K43_disc_neg43, K43_classNumber_one⟩

end Towers.BSD
