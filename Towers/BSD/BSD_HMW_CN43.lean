import Towers.BSD.BSD_KolyvaginGrounding
import Mathlib

/-
  BSD_HMW_CN43 — Stage A (steps 1-2): field numerics and integral basis
  for K43 = Q(sqrt(-43)). Port of the -143 templates BSD_Discriminant /
  BSD_IntBasis by substitution 143 -> 43, 36 -> 11, -71 -> -21.
  No results about Q(sqrt(-143)) are cited as facts for Q(sqrt(-43)).
-/

/-
PORT NOTE (Route 1 S1, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim.
Repairs: (1) the selective import block is replaced by
`import Mathlib` — at this pin the imported modules have split
(`NumberTheory.NumberField.Discriminant` ->
`.Discriminant.Defs`, `RingTheory.Ideal.Norm` -> `.Norm.AbsNorm`,
`RingTheory.DedekindDomain.Ideal` -> `.Ideal.Basic`) and several
constants are no longer transitively imported by the selective
list; the sibling ports of this shard all import `Mathlib`;
(2) `Basis` -> `Module.Basis` (types, `Basis.mk`, `Basis.mk_apply`,
`Basis.toMatrix_map_vecMul`), `finBasisOfFinrankEq` ->
`Module.finBasisOfFinrankEq`, `finrank` -> `Module.finrank`;
(3) `NumberField.InfinitePlace.NrRealPlaces` -> `.nrRealPlaces`,
`.NrComplexPlaces` -> `.nrComplexPlaces`; (4) `Polynomial.coeff`
is no longer a constant at this pin (coeff is the polynomial
projection) — the one use site takes `(fun p => p.coeff 2)`;
(5) `Matrix.dotProduct` -> the root `dotProduct` in one simp set;
(6) `div_lt_iff` -> `div_lt_iff₀`; (7)
`prod_normalizedFactors_eq_self` ->
`Ideal.prod_normalizedFactors_eq_self`, `Irreducible.not_unit` ->
`Irreducible.not_isUnit`; (8) the four integral trace coe-mul
identities (`BSD_CN43_trace_11_int` and siblings): the pin's simp
form no longer closes them — each is proved by the definitional
`show` form with `mul_one` / `one_mul` / `pow_two` (proof repairs,
statements unchanged). Original header above carried verbatim.
-/

namespace Towers.BSD

open Polynomial NumberField FiniteDimensional Matrix Algebra

/-! Step 1: field numerics -/

noncomputable def BSD_CN43_root : BSD_K43 := AdjoinRoot.root _

lemma BSD_CN43_root_sq : BSD_CN43_root ^ 2 = -(43 : BSD_K43) := by
  have h := BSD_root_sq
  have h43 : algebraMap ℚ BSD_K43 (-43 : ℚ) = -(43 : BSD_K43) := by norm_cast
  rw [h43] at h
  exact h

lemma BSD_CN43_root_eval_zero : BSD_CN43_root ^ 2 + (43 : BSD_K43) = 0 := by
  rw [BSD_CN43_root_sq]; simp

noncomputable def BSD_CN43_pb : PowerBasis ℚ BSD_K43 :=
  AdjoinRoot.powerBasis (show (X ^ 2 + C (43 : ℚ)) ≠ 0 from by
    intro h
    have := congr_arg (fun p => p.coeff 2) h
    simp [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C] at this)

lemma BSD_CN43_pb_gen_eq : BSD_CN43_pb.gen = BSD_CN43_root := by
  simp [BSD_CN43_pb, BSD_CN43_root, AdjoinRoot.powerBasis]

lemma BSD_CN43_pb_monic : (X ^ 2 + C (43 : ℚ)).Monic :=
  monic_X_pow_add (degree_C_le.trans_lt (by decide))

lemma BSD_CN43_pb_minpoly : minpoly ℚ BSD_CN43_pb.gen = X ^ 2 + C 43 :=
  AdjoinRoot.minpoly_powerBasis_gen_of_monic BSD_CN43_pb_monic

theorem BSD_CN43_finrank : Module.finrank ℚ BSD_K43 = 2 := by
  rw [BSD_CN43_pb.finrank]
  simp [BSD_CN43_pb, Polynomial.natDegree_X_pow_add_C]

theorem BSD_CN43_trace_one : Algebra.trace ℚ BSD_K43 1 = 2 := by
  rw [show (1 : BSD_K43) = algebraMap ℚ BSD_K43 1 from by simp,
      Algebra.trace_algebraMap, BSD_CN43_finrank]
  norm_num

theorem BSD_CN43_trace_root : Algebra.trace ℚ BSD_K43 BSD_CN43_root = 0 := by
  rw [← BSD_CN43_pb_gen_eq,
      BSD_CN43_pb.trace_gen_eq_nextCoeff_minpoly,
      BSD_CN43_pb_minpoly]
  simp [Polynomial.nextCoeff, Polynomial.natDegree_X_pow_add_C,
        Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]

theorem BSD_CN43_trace_root_sq : Algebra.trace ℚ BSD_K43 (BSD_CN43_root ^ 2) = -86 := by
  rw [BSD_CN43_root_sq,
      show -(43 : BSD_K43) = algebraMap ℚ BSD_K43 (-43) from by norm_cast,
      Algebra.trace_algebraMap, BSD_CN43_finrank]
  norm_num

theorem BSD_CN43_norm_root : Algebra.norm ℚ BSD_CN43_root = 43 := by
  rw [← BSD_CN43_pb_gen_eq,
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly BSD_CN43_pb,
      BSD_CN43_pb_minpoly]
  simp [BSD_CN43_pb, AdjoinRoot.powerBasis, Polynomial.natDegree_X_pow_add_C,
        Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]

lemma BSD_CN43_no_real_embedding (φ : BSD_K43 →+* ℂ) :
    ¬ NumberField.ComplexEmbedding.IsReal φ := by
  intro hreal
  have hα : hreal.embedding BSD_CN43_root ^ 2 = -(43 : ℝ) := by
    have h := congr_arg hreal.embedding BSD_CN43_root_sq
    simp only [map_pow, map_neg] at h
    have h43 : hreal.embedding (43 : BSD_K43) = (43 : ℝ) := by
      have := map_natCast hreal.embedding (43 : ℕ)
      simp only [Nat.cast_ofNat] at this
      exact this
    linarith [h, h43]
  linarith [sq_nonneg (hreal.embedding BSD_CN43_root), hα]

theorem BSD_CN43_nrRealPlaces_zero : NumberField.InfinitePlace.nrRealPlaces BSD_K43 = 0 := by
  simp only [Fintype.card_eq_zero_iff, isEmpty_subtype]
  intro w hw
  exact BSD_CN43_no_real_embedding w.embedding (NumberField.InfinitePlace.isReal_iff.mp hw)

theorem BSD_CN43_nrComplexPlaces_one : NumberField.InfinitePlace.nrComplexPlaces BSD_K43 = 1 := by
  have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank BSD_K43
  rw [BSD_CN43_nrRealPlaces_zero, BSD_CN43_finrank] at h
  omega

/-! Step 2: omega, traces, discriminant, integral spanning -/

noncomputable def BSD_CN43_omega : BSD_K43 := (1 + BSD_CN43_root) / 2

theorem BSD_CN43_omega_sq_eq : BSD_CN43_omega ^ 2 - BSD_CN43_omega + 11 = 0 := by
  have hα : BSD_CN43_root ^ 2 + (43 : BSD_K43) = 0 := BSD_CN43_root_eval_zero
  have key : BSD_CN43_omega ^ 2 - BSD_CN43_omega + 11 = (BSD_CN43_root ^ 2 + 43) / 4 := by
    unfold BSD_CN43_omega; field_simp; ring
  rw [key, hα, zero_div]

theorem BSD_CN43_omega_integral : IsIntegral ℤ BSD_CN43_omega := by
  refine ⟨X ^ 2 - X + C (11 : ℤ), ?_, ?_⟩
  · have hrw : X ^ 2 - X + C (11 : ℤ) = X ^ 2 + (-X + C 11) := by ring
    rw [hrw]
    exact monic_X_pow_add (lt_of_le_of_lt (by compute_degree!) (by norm_num))
  · show aeval BSD_CN43_omega (X ^ 2 - X + C (11 : ℤ)) = 0
    simp only [aeval_add, map_sub, aeval_X_pow, aeval_X, aeval_C]
    have hcast : algebraMap ℤ BSD_K43 (11 : ℤ) = (11 : BSD_K43) := by norm_cast
    rw [hcast]
    exact BSD_CN43_omega_sq_eq

theorem BSD_CN43_trace_omega : Algebra.trace ℚ BSD_K43 BSD_CN43_omega = 1 := by
  have hdecomp : BSD_CN43_omega = (2 : ℚ)⁻¹ • (1 : BSD_K43) + (2 : ℚ)⁻¹ • BSD_CN43_root := by
    unfold BSD_CN43_omega
    simp only [Algebra.smul_def, map_inv₀, map_ofNat]
    field_simp
  rw [hdecomp,
      (Algebra.trace ℚ BSD_K43).map_add,
      (Algebra.trace ℚ BSD_K43).map_smul,
      (Algebra.trace ℚ BSD_K43).map_smul,
      BSD_CN43_trace_one, BSD_CN43_trace_root]
  norm_num

theorem BSD_CN43_trace_omega_sq : Algebra.trace ℚ BSD_K43 (BSD_CN43_omega ^ 2) = -21 := by
  have h : BSD_CN43_omega ^ 2 = BSD_CN43_omega - (11 : BSD_K43) := by
    linear_combination BSD_CN43_omega_sq_eq
  have h11 : (11 : BSD_K43) = algebraMap ℚ BSD_K43 11 := by norm_cast
  rw [h, h11, map_sub, Algebra.trace_algebraMap, BSD_CN43_finrank, BSD_CN43_trace_omega]
  norm_num

/-! Discriminant over Q of the basis ![1, omega] -/

theorem BSD_CN43_discr_basis_rat :
    Algebra.discr ℚ ![1, BSD_CN43_omega] = -43 := by
  rw [Algebra.discr_def]
  have h00 : Algebra.traceMatrix ℚ ![1, BSD_CN43_omega] 0 0 = 2 := by
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, BSD_CN43_trace_one]
  have h01 : Algebra.traceMatrix ℚ ![1, BSD_CN43_omega] 0 1 = 1 := by
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, BSD_CN43_trace_omega]
  have h10 : Algebra.traceMatrix ℚ ![1, BSD_CN43_omega] 1 0 = 1 := by
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, mul_comm, BSD_CN43_trace_omega]
  have h11 : Algebra.traceMatrix ℚ ![1, BSD_CN43_omega] 1 1 = -21 := by
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    simp only [Matrix.cons_val_one, Matrix.head_cons]
    rw [← pow_two]
    exact BSD_CN43_trace_omega_sq
  have hmat : Algebra.traceMatrix ℚ ![1, BSD_CN43_omega] = !![2, 1; 1, -21] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp_all [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
                Matrix.head_fin_const]
  rw [hmat]
  norm_num [Matrix.det_fin_two]

/-! Integral spanning via the squarefree-discriminant criterion (template: BSD_IntBasis) -/

noncomputable def BSD_CN43_one_OK : 𝓞 BSD_K43 := ⟨1, isIntegral_one⟩
noncomputable def BSD_CN43_omega_OK : 𝓞 BSD_K43 := ⟨BSD_CN43_omega, BSD_CN43_omega_integral⟩

lemma BSD_CN43_one_OK_coe : (BSD_CN43_one_OK : BSD_K43) = 1 := rfl
lemma BSD_CN43_omega_OK_coe : (BSD_CN43_omega_OK : BSD_K43) = BSD_CN43_omega := rfl

lemma BSD_CN43_trace_11_int :
    Algebra.trace ℤ (𝓞 BSD_K43) (BSD_CN43_one_OK * BSD_CN43_one_OK) = 2 := by
  have h : (Algebra.trace ℤ (𝓞 BSD_K43) (BSD_CN43_one_OK * BSD_CN43_one_OK) : ℚ) = 2 := by
    rw [Algebra.coe_trace_int]
    have heq : ((BSD_CN43_one_OK * BSD_CN43_one_OK : 𝓞 BSD_K43) : BSD_K43) = 1 := by
      show (1 : BSD_K43) * 1 = 1; exact mul_one 1
    rw [heq]; exact_mod_cast BSD_CN43_trace_one
  exact_mod_cast h

lemma BSD_CN43_trace_1omega_int :
    Algebra.trace ℤ (𝓞 BSD_K43) (BSD_CN43_one_OK * BSD_CN43_omega_OK) = 1 := by
  have h : (Algebra.trace ℤ (𝓞 BSD_K43) (BSD_CN43_one_OK * BSD_CN43_omega_OK) : ℚ) = 1 := by
    rw [Algebra.coe_trace_int]
    have heq : ((BSD_CN43_one_OK * BSD_CN43_omega_OK : 𝓞 BSD_K43) : BSD_K43) = BSD_CN43_omega := by
      show (1 : BSD_K43) * BSD_CN43_omega = BSD_CN43_omega; exact one_mul _
    rw [heq]; exact_mod_cast BSD_CN43_trace_omega
  exact_mod_cast h

lemma BSD_CN43_trace_omega1_int :
    Algebra.trace ℤ (𝓞 BSD_K43) (BSD_CN43_omega_OK * BSD_CN43_one_OK) = 1 := by
  have h : (Algebra.trace ℤ (𝓞 BSD_K43) (BSD_CN43_omega_OK * BSD_CN43_one_OK) : ℚ) = 1 := by
    rw [Algebra.coe_trace_int]
    have heq : ((BSD_CN43_omega_OK * BSD_CN43_one_OK : 𝓞 BSD_K43) : BSD_K43) = BSD_CN43_omega := by
      show BSD_CN43_omega * (1 : BSD_K43) = BSD_CN43_omega; exact mul_one _
    rw [heq]; exact_mod_cast BSD_CN43_trace_omega
  exact_mod_cast h

lemma BSD_CN43_trace_omegaomega_int :
    Algebra.trace ℤ (𝓞 BSD_K43) (BSD_CN43_omega_OK * BSD_CN43_omega_OK) = -21 := by
  have h : (Algebra.trace ℤ (𝓞 BSD_K43) (BSD_CN43_omega_OK * BSD_CN43_omega_OK) : ℚ) = -21 := by
    rw [Algebra.coe_trace_int]
    have heq : ((BSD_CN43_omega_OK * BSD_CN43_omega_OK : 𝓞 BSD_K43) : BSD_K43) =
        BSD_CN43_omega ^ 2 := by
      show BSD_CN43_omega * BSD_CN43_omega = BSD_CN43_omega ^ 2; exact (pow_two BSD_CN43_omega).symm
    rw [heq]; exact_mod_cast BSD_CN43_trace_omega_sq
  exact_mod_cast h

noncomputable def BSD_CN43_v : Fin 2 → 𝓞 BSD_K43 := ![BSD_CN43_one_OK, BSD_CN43_omega_OK]

lemma BSD_CN43_v_zero : BSD_CN43_v 0 = BSD_CN43_one_OK := rfl
lemma BSD_CN43_v_one : BSD_CN43_v 1 = BSD_CN43_omega_OK := rfl

lemma BSD_CN43_traceMatrix_v :
    Algebra.traceMatrix ℤ BSD_CN43_v = !![2, 1; 1, -21] := by
  have h00 : Algebra.traceMatrix ℤ BSD_CN43_v 0 0 = 2 := by
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply,
          BSD_CN43_v_zero, BSD_CN43_trace_11_int]
  have h01 : Algebra.traceMatrix ℤ BSD_CN43_v 0 1 = 1 := by
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply,
          BSD_CN43_v_zero, BSD_CN43_v_one, BSD_CN43_trace_1omega_int]
  have h10 : Algebra.traceMatrix ℤ BSD_CN43_v 1 0 = 1 := by
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply,
          BSD_CN43_v_zero, BSD_CN43_v_one, BSD_CN43_trace_omega1_int]
  have h11 : Algebra.traceMatrix ℤ BSD_CN43_v 1 1 = -21 := by
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply,
          BSD_CN43_v_one, BSD_CN43_trace_omegaomega_int]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp_all [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
              Matrix.head_fin_const]

lemma BSD_CN43_discr_v : Algebra.discr ℤ BSD_CN43_v = -43 := by
  rw [Algebra.discr_def, BSD_CN43_traceMatrix_v]
  norm_num [Matrix.det_fin_two]

private lemma BSD_CN43_neg43_squarefree : Squarefree (-43 : ℤ) := by
  rw [← Int.squarefree_natAbs, show (-43 : ℤ).natAbs = 43 from rfl,
      Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd
  have hbnd : p * p ≤ 43 := Nat.le_of_dvd (by norm_num) hdvd
  have hle : p ≤ 6 := by nlinarith [hp.two_le]
  interval_cases p <;>
    first | exact absurd hp (by decide) | norm_num at hdvd

theorem BSD_CN43_discr : NumberField.discr BSD_K43 = -43 := by
  have hrank : Module.finrank ℤ (𝓞 BSD_K43) = 2 := by
    rw [RingOfIntegers.rank]; exact BSD_CN43_finrank
  let b₁ : Module.Basis (Fin 2) ℤ (𝓞 BSD_K43) := Module.finBasisOfFinrankEq ℤ (𝓞 BSD_K43) hrank
  let P : Matrix (Fin 2) (Fin 2) ℤ := b₁.toMatrix BSD_CN43_v
  have hdisc_formula : Algebra.discr ℤ BSD_CN43_v = P.det ^ 2 * Algebra.discr ℤ (↑b₁) := by
    conv_lhs => rw [← Module.Basis.toMatrix_map_vecMul b₁ BSD_CN43_v]
    exact Algebra.discr_of_matrix_vecMul (↑b₁) P
  have hdisc_b1 : Algebra.discr ℤ (↑b₁) = NumberField.discr BSD_K43 :=
    NumberField.discr_eq_discr BSD_K43 b₁
  have hprod : P.det ^ 2 * NumberField.discr BSD_K43 = -43 := by
    rw [← hdisc_b1, ← hdisc_formula]; exact BSD_CN43_discr_v
  have hdvd : P.det ^ 2 ∣ (-43 : ℤ) := ⟨NumberField.discr BSD_K43, hprod.symm⟩
  have hunit_det : IsUnit P.det := BSD_CN43_neg43_squarefree P.det (by rwa [sq] at hdvd)
  have hdet_sq : P.det ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp hunit_det with h | h <;> rw [h] <;> norm_num
  linarith [hdet_sq ▸ hprod]

theorem BSD_CN43_integralSpanning :
    ∀ x : 𝓞 BSD_K43, ∃ a b : ℤ, (x : BSD_K43) = a • (1 : BSD_K43) + b • BSD_CN43_omega := by
  have hrank : Module.finrank ℤ (𝓞 BSD_K43) = 2 := by
    rw [RingOfIntegers.rank]
    exact BSD_CN43_finrank
  let b₁ : Module.Basis (Fin 2) ℤ (𝓞 BSD_K43) := Module.finBasisOfFinrankEq ℤ (𝓞 BSD_K43) hrank
  let P : Matrix (Fin 2) (Fin 2) ℤ := b₁.toMatrix BSD_CN43_v
  have hv : b₁ ᵥ* (P.map (algebraMap ℤ (𝓞 BSD_K43))) = BSD_CN43_v :=
    Module.Basis.toMatrix_map_vecMul b₁ BSD_CN43_v
  have hdisc_formula : Algebra.discr ℤ BSD_CN43_v = P.det ^ 2 * Algebra.discr ℤ (↑b₁) := by
    conv_lhs => rw [← hv]
    exact Algebra.discr_of_matrix_vecMul (↑b₁) P
  have hdisc_b1 : Algebra.discr ℤ (↑b₁) = NumberField.discr BSD_K43 :=
    NumberField.discr_eq_discr BSD_K43 b₁
  have hdvd : P.det ^ 2 ∣ (-43 : ℤ) := by
    exact ⟨NumberField.discr BSD_K43, by
      have h1 := BSD_CN43_discr_v
      rw [hdisc_formula, hdisc_b1] at h1
      linarith⟩
  have hunit_det : IsUnit P.det := BSD_CN43_neg43_squarefree P.det (by rwa [sq] at hdvd)
  have hPunit : IsUnit P := P.isUnit_iff_isUnit_det.mpr hunit_det
  have hLI : LinearIndependent ℤ BSD_CN43_v := by
    by_contra hNLI
    have h0 := Algebra.discr_zero_of_not_linearIndependent (A := ℤ) (B := 𝓞 BSD_K43) hNLI
    rw [BSD_CN43_discr_v] at h0; norm_num at h0
  have hspan : ⊤ ≤ Submodule.span ℤ (Set.range BSD_CN43_v) := by
    rw [← b₁.span_eq, Submodule.span_le]
    rintro x ⟨j, rfl⟩
    let Pu : (Matrix (Fin 2) (Fin 2) ℤ)ˣ := hPunit.unit
    have hPu_val : (Pu : Matrix (Fin 2) (Fin 2) ℤ) = P := hPunit.unit_spec
    have hm1 : (1 : Matrix (Fin 2) (Fin 2) ℤ).map (algebraMap ℤ (𝓞 BSD_K43)) = 1 :=
      Matrix.map_one _ (map_zero _) (map_one _)
    have hrow : BSD_CN43_v ᵥ* (Pu⁻¹.val.map (algebraMap ℤ (𝓞 BSD_K43))) = (↑b₁ : Fin 2 → 𝓞 BSD_K43) := by
      have step : ((↑b₁ : Fin 2 → 𝓞 BSD_K43) ᵥ* (Pu.val.map (algebraMap ℤ (𝓞 BSD_K43)))) ᵥ*
                  (Pu⁻¹.val.map (algebraMap ℤ (𝓞 BSD_K43))) = (↑b₁ : Fin 2 → 𝓞 BSD_K43) := by
        rw [Matrix.vecMul_vecMul, ← Matrix.map_mul, Units.mul_inv, hm1, Matrix.vecMul_one]
      rw [show Pu.val = P from hPu_val, hv] at step
      exact step
    rw [show (↑b₁ : Fin 2 → 𝓞 BSD_K43) j =
          (BSD_CN43_v ᵥ* (Pu⁻¹.val.map (algebraMap ℤ (𝓞 BSD_K43)))) j from
          (congr_fun hrow j).symm]
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply]
    apply Submodule.sum_mem
    intro i _
    rw [mul_comm, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  let v_basis : Module.Basis (Fin 2) ℤ (𝓞 BSD_K43) := Module.Basis.mk hLI hspan
  intro x
  refine ⟨v_basis.repr x 0, v_basis.repr x 1, ?_⟩
  have h0 : (v_basis 0 : BSD_K43) = 1 := by
    rw [show v_basis 0 = BSD_CN43_v 0 from Module.Basis.mk_apply hLI hspan 0,
        BSD_CN43_v_zero, BSD_CN43_one_OK_coe]
  have h1 : (v_basis 1 : BSD_K43) = BSD_CN43_omega := by
    rw [show v_basis 1 = BSD_CN43_v 1 from Module.Basis.mk_apply hLI hspan 1,
        BSD_CN43_v_one, BSD_CN43_omega_OK_coe]
  have hrep_K : (x : BSD_K43) =
      v_basis.repr x 0 • (v_basis 0 : BSD_K43) + v_basis.repr x 1 • (v_basis 1 : BSD_K43) := by
    have h := v_basis.sum_repr x
    simp only [Fin.sum_univ_two] at h
    have h2 := congr_arg ((↑) : 𝓞 BSD_K43 → BSD_K43) h.symm
    simp only [_root_.map_add, _root_.map_smul] at h2
    exact h2
  rw [hrep_K, h0, h1]

/-! Step 3: Minkowski bound — every class has a representative of absNorm ≤ 4 -/

open scoped nonZeroDivisors

theorem BSD_CN43_minkowski_lt_five :
    (4 / Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces BSD_K43 *
      ((Module.finrank ℚ BSD_K43).factorial / (Module.finrank ℚ BSD_K43) ^ (Module.finrank ℚ BSD_K43) *
        Real.sqrt |NumberField.discr BSD_K43|) < 5 := by
  rw [BSD_CN43_nrComplexPlaces_one, BSD_CN43_finrank, BSD_CN43_discr]
  have hsqrt : Real.sqrt (43 : ℝ) < 7 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 7)]
    norm_num
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have habs : |((-43 : ℤ) : ℝ)| = (43 : ℝ) := by norm_num
  rw [habs]
  simp only [Nat.factorial_two, Nat.cast_ofNat]
  have heq : (4 / Real.pi) ^ 1 * ((2 : ℝ) / 2 ^ 2 * Real.sqrt (43 : ℝ)) =
      2 * Real.sqrt 43 / Real.pi := by
    field_simp
    ring
  rw [heq, div_lt_iff₀ Real.pi_pos]
  linarith [hsqrt, hpi, Real.sqrt_nonneg (43 : ℝ)]

theorem BSD_CN43_bound (C : ClassGroup (𝓞 BSD_K43)) :
    ∃ I : (Ideal (𝓞 BSD_K43))⁰, ClassGroup.mk0 I = C ∧
      Ideal.absNorm (I : Ideal (𝓞 BSD_K43)) ≤ 4 := by
  obtain ⟨I, hmk, hle⟩ := NumberField.exists_ideal_in_class_of_norm_le (K := BSD_K43) C
  refine ⟨I, hmk, ?_⟩
  have h5 : (Ideal.absNorm (I : Ideal (𝓞 BSD_K43)) : ℝ) < 5 :=
    lt_of_le_of_lt hle BSD_CN43_minkowski_lt_five
  have hlt : Ideal.absNorm (I : Ideal (𝓞 BSD_K43)) < 5 := by exact_mod_cast h5
  omega

/-! Step 4: small ideals are principal -/

theorem BSD_CN43_omega_OK_sq_eq :
    BSD_CN43_omega_OK ^ 2 - BSD_CN43_omega_OK + 11 = 0 := by
  apply Subtype.ext
  show BSD_CN43_omega ^ 2 - BSD_CN43_omega + 11 = 0
  exact BSD_CN43_omega_sq_eq

/-- Every element of a quotient of `𝓞 BSD_K43` of cardinality `p ∈ {2, 3}` is a
natural cast of some `r < p`. -/
theorem BSD_CN43_quotient_eq_cast (I : Ideal (𝓞 BSD_K43)) {p : ℕ} (hp : p = 2 ∨ p = 3)
    (hcard : Nat.card (𝓞 BSD_K43 ⧸ I) = p) (hp0 : ((p : ℕ) : 𝓞 BSD_K43 ⧸ I) = 0)
    (z : 𝓞 BSD_K43 ⧸ I) :
    ∃ r : ℕ, r < p ∧ ((r : ℕ) : 𝓞 BSD_K43 ⧸ I) = z := by
  haveI : Finite (𝓞 BSD_K43 ⧸ I) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; rcases hp with rfl | rfl <;> norm_num)
  letI : Fintype (𝓞 BSD_K43 ⧸ I) := Fintype.ofFinite _
  have hcardF : Fintype.card (𝓞 BSD_K43 ⧸ I) = p := by
    rw [← Nat.card_eq_fintype_card]; exact hcard
  have h10 : (1 : 𝓞 BSD_K43 ⧸ I) ≠ 0 := by
    intro h10
    have hle1 : Fintype.card (𝓞 BSD_K43 ⧸ I) ≤ 1 := by
      rw [Fintype.card_le_one_iff]
      intro a b
      have ha : a = 0 := by rw [← mul_one a, h10, mul_zero]
      have hb : b = 0 := by rw [← mul_one b, h10, mul_zero]
      rw [ha, hb]
    have hpge : 2 ≤ p := by rcases hp with rfl | rfl <;> norm_num
    omega
  haveI : Nontrivial (𝓞 BSD_K43 ⧸ I) := ⟨1, 0, h10⟩
  have hinj : Function.Injective (fun i : Fin p => ((i.val : ℕ) : 𝓞 BSD_K43 ⧸ I)) := by
    intro i j hij
    obtain ⟨a, ha⟩ := i
    obtain ⟨b, hb⟩ := j
    dsimp only at hij
    have h01 : ((0 : ℕ) : 𝓞 BSD_K43 ⧸ I) ≠ ((1 : ℕ) : 𝓞 BSD_K43 ⧸ I) := by
      simp only [Nat.cast_zero, Nat.cast_one]; exact zero_ne_one
    rcases hp with rfl | rfl
    · interval_cases a <;> interval_cases b <;>
        first
          | exact Fin.ext rfl
          | exact absurd hij h01
          | exact absurd hij.symm h01
    · have hp0' : (3 : 𝓞 BSD_K43 ⧸ I) = 0 := by simpa using hp0
      have h20' : (2 : 𝓞 BSD_K43 ⧸ I) ≠ 0 := by
        intro h20'
        have h1 : (1 : 𝓞 BSD_K43 ⧸ I) = 0 := by linear_combination hp0' - h20'
        exact h10 h1
      have h20 : ((2 : ℕ) : 𝓞 BSD_K43 ⧸ I) ≠ 0 := by simpa using h20'
      have h21' : (2 : 𝓞 BSD_K43 ⧸ I) ≠ 1 := by
        intro h21'
        have h1 : (1 : 𝓞 BSD_K43 ⧸ I) = 0 := by linear_combination h21'
        exact h10 h1
      have h21 : ((2 : ℕ) : 𝓞 BSD_K43 ⧸ I) ≠ ((1 : ℕ) : 𝓞 BSD_K43 ⧸ I) := by
        simpa using h21'
      have h02 : ((0 : ℕ) : 𝓞 BSD_K43 ⧸ I) ≠ ((2 : ℕ) : 𝓞 BSD_K43 ⧸ I) := by
        simpa using (fun hh : (0 : 𝓞 BSD_K43 ⧸ I) = 2 => h20' hh.symm)
      have h12 : ((1 : ℕ) : 𝓞 BSD_K43 ⧸ I) ≠ ((2 : ℕ) : 𝓞 BSD_K43 ⧸ I) := by
        simpa using (fun hh : (1 : 𝓞 BSD_K43 ⧸ I) = 2 => h21' hh.symm)
      interval_cases a <;> interval_cases b <;>
        first
          | exact Fin.ext rfl
          | exact absurd hij h01
          | exact absurd hij.symm h01
          | exact absurd hij h02
          | exact absurd hij.symm h02
          | exact absurd hij h12
          | exact absurd hij.symm h12
  have hbij : Function.Bijective (fun i : Fin p => ((i.val : ℕ) : 𝓞 BSD_K43 ⧸ I)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [Fintype.card_fin, hcardF]⟩
  obtain ⟨i, hi⟩ := hbij.2 z
  exact ⟨i.val, i.is_lt, hi⟩

set_option maxHeartbeats 800000 in
theorem BSD_CN43_absNorm_ne_two_or_three (I : Ideal (𝓞 BSD_K43))
    (hI : Ideal.absNorm I = 2 ∨ Ideal.absNorm I = 3) : False := by
  obtain ⟨p, hp, hI⟩ : ∃ p : ℕ, (p = 2 ∨ p = 3) ∧ Ideal.absNorm I = p := by
    rcases hI with h | h
    · exact ⟨2, Or.inl rfl, h⟩
    · exact ⟨3, Or.inr rfl, h⟩
  have hcard : Nat.card (𝓞 BSD_K43 ⧸ I) = p := by
    have e : Nat.card (𝓞 BSD_K43 ⧸ I) = Ideal.absNorm I := by
      rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    rw [e, hI]
  have hp0 : ((p : ℕ) : 𝓞 BSD_K43 ⧸ I) = 0 := by
    have hmem : ((Ideal.absNorm I : ℕ) : 𝓞 BSD_K43) ∈ I := Ideal.absNorm_mem I
    rw [hI] at hmem
    have h0 : Ideal.Quotient.mk I ((p : 𝓞 BSD_K43)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rwa [map_natCast] at h0
  haveI : Finite (𝓞 BSD_K43 ⧸ I) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; rcases hp with rfl | rfl <;> norm_num)
  letI : Fintype (𝓞 BSD_K43 ⧸ I) := Fintype.ofFinite _
  have hcardF : Fintype.card (𝓞 BSD_K43 ⧸ I) = p := by
    rw [← Nat.card_eq_fintype_card]; exact hcard
  have h10 : (1 : 𝓞 BSD_K43 ⧸ I) ≠ 0 := by
    intro h10
    have hle1 : Fintype.card (𝓞 BSD_K43 ⧸ I) ≤ 1 := by
      rw [Fintype.card_le_one_iff]
      intro a b
      have ha : a = 0 := by rw [← mul_one a, h10, mul_zero]
      have hb : b = 0 := by rw [← mul_one b, h10, mul_zero]
      rw [ha, hb]
    have hpge : 2 ≤ p := by rcases hp with rfl | rfl <;> norm_num
    omega
  have hmod : ∀ k : ℕ, ((k : ℕ) : 𝓞 BSD_K43 ⧸ I) = ((k % p : ℕ) : 𝓞 BSD_K43 ⧸ I) := by
    intro k
    conv_lhs => rw [← Nat.div_add_mod k p]
    rw [Nat.cast_add, Nat.cast_mul, hp0, zero_mul, zero_add]
  obtain ⟨r, hrp, hr⟩ := BSD_CN43_quotient_eq_cast I hp hcard hp0
    (Ideal.Quotient.mk I BSD_CN43_omega_OK)
  have hω : (Ideal.Quotient.mk I BSD_CN43_omega_OK) ^ 2
      - Ideal.Quotient.mk I BSD_CN43_omega_OK + 11 = 0 := by
    show (Ideal.Quotient.mk I) (BSD_CN43_omega_OK ^ 2 - BSD_CN43_omega_OK + 11) = 0
    rw [BSD_CN43_omega_OK_sq_eq]
    rfl
  rw [← hr] at hω
  have h11 : (11 : 𝓞 BSD_K43 ⧸ I) = ((11 : ℕ) : 𝓞 BSD_K43 ⧸ I) := Nat.cast_ofNat.symm
  rw [h11] at hω
  have hcontra : ∀ k : ℕ, ((k : ℕ) : 𝓞 BSD_K43 ⧸ I) = 0 → k % p = 1 → False := by
    intro k hk hkm
    rw [hmod k, hkm, Nat.cast_one] at hk
    exact h10 hk
  have hcontra2 : ∀ k : ℕ, ((k : ℕ) : 𝓞 BSD_K43 ⧸ I) = 0 → p = 3 → k % p = 2 → False := by
    intro k hk hp3 hkm
    rw [hmod k, hkm] at hk
    have hp0'' : ((3 : ℕ) : 𝓞 BSD_K43 ⧸ I) = 0 := by
      have hpp : ((p : ℕ) : 𝓞 BSD_K43 ⧸ I) = 0 := hp0
      rw [hp3] at hpp
      exact hpp
    have e : ((3 : ℕ) : 𝓞 BSD_K43 ⧸ I) =
        ((2 : ℕ) : 𝓞 BSD_K43 ⧸ I) + ((1 : ℕ) : 𝓞 BSD_K43 ⧸ I) := by
      rw [← Nat.cast_add]
    rw [hp0'', hk] at e
    have h1 : ((1 : ℕ) : 𝓞 BSD_K43 ⧸ I) = 0 := by
      rw [zero_add] at e
      exact e.symm
    rw [Nat.cast_one] at h1
    exact h10 h1
  rcases hp with rfl | rfl
  · interval_cases r
    · simp only [Nat.cast_zero, pow_two, mul_zero, sub_zero, zero_add] at hω
      exact hcontra 11 hω (by norm_num)
    · simp only [Nat.cast_one, pow_two, mul_one, sub_self, zero_add] at hω
      exact hcontra 11 hω (by norm_num)
  · interval_cases r
    · simp only [Nat.cast_zero, pow_two, mul_zero, sub_zero, zero_add] at hω
      exact hcontra2 11 hω rfl (by norm_num)
    · simp only [Nat.cast_one, pow_two, mul_one, sub_self, zero_add] at hω
      exact hcontra2 11 hω rfl (by norm_num)
    · have hk : ((13 : ℕ) : 𝓞 BSD_K43 ⧸ I) = 0 := by
        show ((2 ^ 2 - 2 + 11 : ℕ) : 𝓞 BSD_K43 ⧸ I) = 0
        rw [Nat.cast_add, Nat.cast_sub (show (2 : ℕ) ≤ 2 ^ 2 by norm_num), Nat.cast_pow]
        exact hω
      exact hcontra 13 hk (by norm_num)

theorem BSD_CN43_absNorm_ne_two (I : Ideal (𝓞 BSD_K43)) : Ideal.absNorm I ≠ 2 :=
  fun h => BSD_CN43_absNorm_ne_two_or_three I (Or.inl h)

theorem BSD_CN43_absNorm_ne_three (I : Ideal (𝓞 BSD_K43)) : Ideal.absNorm I ≠ 3 :=
  fun h => BSD_CN43_absNorm_ne_two_or_three I (Or.inr h)

theorem BSD_CN43_absNorm_four_principal (I : Ideal (𝓞 BSD_K43)) (hI0 : I ≠ ⊥)
    (hI : Ideal.absNorm I = 4) : I.IsPrincipal := by
  classical
  set s := UniqueFactorizationMonoid.normalizedFactors I with hs
  have hprod : s.prod = I := Ideal.prod_normalizedFactors_eq_self hI0
  have hmap : ∀ t : Multiset (Ideal (𝓞 BSD_K43)),
      Ideal.absNorm t.prod = (t.map Ideal.absNorm).prod := by
    intro t
    induction t using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, _root_.map_mul, ih]
  have hnorm_prod : (s.map Ideal.absNorm).prod = 4 := by rw [← hmap, hprod]; exact hI
  have hge : ∀ Q ∈ s, 2 ≤ Ideal.absNorm Q := by
    intro Q hQ
    have hQmem := (Ideal.mem_normalizedFactors_iff hI0).mp hQ
    have hQirr : Irreducible Q :=
      UniqueFactorizationMonoid.irreducible_of_normalized_factor Q
        (show Q ∈ UniqueFactorizationMonoid.normalizedFactors I from hQ)
    have hQ0 : Q ≠ ⊥ := by
      rintro rfl
      exact hI0 (le_antisymm hQmem.2 bot_le)
    have hQtop : Q ≠ ⊤ := fun hQtop => hQirr.not_isUnit (Ideal.isUnit_iff.mpr hQtop)
    have hne0 : Ideal.absNorm Q ≠ 0 := fun h => hQ0 (Ideal.absNorm_eq_zero_iff.mp h)
    have hne1 : Ideal.absNorm Q ≠ 1 := fun h => hQtop (Ideal.absNorm_eq_one_iff.mp h)
    omega
  have hpow : ∀ t : Multiset (Ideal (𝓞 BSD_K43)), (∀ Q ∈ t, 2 ≤ Ideal.absNorm Q) →
      2 ^ Multiset.card t ≤ (t.map Ideal.absNorm).prod := by
    intro t ht
    induction t using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ]
      have ha : 2 ≤ Ideal.absNorm a := ht a (by simp)
      have ih' := ih (fun Q hQ => ht Q (Multiset.mem_cons_of_mem hQ))
      calc 2 ^ Multiset.card t * 2 ≤ (t.map Ideal.absNorm).prod * Ideal.absNorm a :=
            Nat.mul_le_mul ih' ha
        _ = Ideal.absNorm a * (t.map Ideal.absNorm).prod := by rw [mul_comm]
  have hcardle : Multiset.card s ≤ 2 := by
    by_contra hgt
    push_neg at hgt
    have h1 : 2 ^ Multiset.card s ≤ (s.map Ideal.absNorm).prod := hpow s hge
    have h2 : (8 : ℕ) ≤ 2 ^ Multiset.card s := by
      have h3 : (2 : ℕ) ^ 3 ≤ 2 ^ Multiset.card s := Nat.pow_le_pow_right (by norm_num) hgt
      have h4 : (2 : ℕ) ^ 3 = 8 := by norm_num
      rwa [h4] at h3
    omega
  rcases (show Multiset.card s = 0 ∨ Multiset.card s = 1 ∨ Multiset.card s = 2 by omega)
    with hc | hc | hc
  · have hs0 : s = 0 := Multiset.card_eq_zero.mp hc
    rw [hs0] at hprod
    simp only [Multiset.prod_zero, Ideal.one_eq_top] at hprod
    rw [← hprod, Ideal.absNorm_top] at hI
    norm_num at hI
  · obtain ⟨Q, hQ⟩ := Multiset.card_eq_one.mp hc
    have hQI : I = Q := by rw [← hprod, hQ, Multiset.prod_singleton]
    have hQin : Q ∈ s := by rw [hQ]; exact Multiset.mem_singleton_self Q
    have hQprime : Q.IsPrime := ((Ideal.mem_normalizedFactors_iff hI0).mp hQin).1
    have hnormQ : Ideal.absNorm Q = 4 := by
      have h := hnorm_prod
      rw [hQ, Multiset.map_singleton, Multiset.prod_singleton] at h
      exact h
    have h4mem : ((4 : ℕ) : 𝓞 BSD_K43) ∈ Q := by
      have h := Ideal.absNorm_mem Q
      rw [hnormQ] at h
      exact h
    have h2mem : (2 : 𝓞 BSD_K43) ∈ Q := by
      have h4 : ((4 : ℕ) : 𝓞 BSD_K43) = (2 : 𝓞 BSD_K43) * (2 : 𝓞 BSD_K43) := by
        rw [Nat.cast_ofNat]; norm_num
      rw [h4] at h4mem
      exact (hQprime.mem_or_mem h4mem).elim id id
    have hle2 : Ideal.span ({(2 : 𝓞 BSD_K43)} : Set (𝓞 BSD_K43)) ≤ Q :=
      (Ideal.span_singleton_le_iff_mem Q).mpr h2mem
    have habs2 : Ideal.absNorm (Ideal.span ({(2 : 𝓞 BSD_K43)} : Set (𝓞 BSD_K43))) = 4 := by
      have h2alg : (2 : 𝓞 BSD_K43) = algebraMap ℤ (𝓞 BSD_K43) (2 : ℤ) :=
        (map_ofNat (algebraMap ℤ (𝓞 BSD_K43)) 2).symm
      have hfr : Module.finrank ℤ (𝓞 BSD_K43) = 2 := by
        rw [RingOfIntegers.rank]; exact BSD_CN43_finrank
      rw [Ideal.absNorm_span_singleton, h2alg,
        Algebra.norm_algebraMap_of_basis (Module.finBasisOfFinrankEq ℤ (𝓞 BSD_K43) hfr)]
      simp
    obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hle2
    have hJnorm : Ideal.absNorm J = 1 := by
      have hmul : Ideal.absNorm (Ideal.span ({(2 : 𝓞 BSD_K43)} : Set (𝓞 BSD_K43)))
          = Ideal.absNorm Q * Ideal.absNorm J := by rw [hJ, _root_.map_mul]
      rw [habs2, hnormQ] at hmul
      omega
    have hJtop : J = ⊤ := Ideal.absNorm_eq_one_iff.mp hJnorm
    have hQeq : Q = Ideal.span ({(2 : 𝓞 BSD_K43)} : Set (𝓞 BSD_K43)) := by
      rw [hJ, hJtop, Ideal.mul_top]
    rw [hQI, hQeq]
    exact (Submodule.isPrincipal_iff _).mpr ⟨2, rfl⟩
  · obtain ⟨Q, R, hQR⟩ := Multiset.card_eq_two.mp hc
    have hnormQR : Ideal.absNorm Q * Ideal.absNorm R = 4 := by
      have h := hnorm_prod
      rw [hQR, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Multiset.prod_cons, Multiset.prod_singleton] at h
      exact h
    have hQge : 2 ≤ Ideal.absNorm Q := hge Q (by rw [hQR]; simp)
    have hRge : 2 ≤ Ideal.absNorm R := hge R (by rw [hQR]; simp)
    have ha4 : Ideal.absNorm Q ≤ 4 :=
      Nat.le_of_dvd (by norm_num) ⟨Ideal.absNorm R, hnormQR.symm⟩
    have hQ2 : Ideal.absNorm Q = 2 := by
      rcases (show Ideal.absNorm Q = 2 ∨ Ideal.absNorm Q = 3 ∨ Ideal.absNorm Q = 4 by omega)
        with h2 | h3 | h4
      · exact h2
      · rw [h3] at hnormQR; omega
      · rw [h4] at hnormQR; omega
    exact (BSD_CN43_absNorm_ne_two Q hQ2).elim

theorem BSD_CN43_small_ideal_principal (I : Ideal (𝓞 BSD_K43)) (hI0 : I ≠ ⊥)
    (hI : Ideal.absNorm I ≤ 4) : I.IsPrincipal := by
  have hpos : 1 ≤ Ideal.absNorm I :=
    Nat.one_le_iff_ne_zero.mpr (fun h => hI0 (Ideal.absNorm_eq_zero_iff.mp h))
  rcases (show Ideal.absNorm I = 1 ∨ Ideal.absNorm I = 2 ∨ Ideal.absNorm I = 3 ∨
      Ideal.absNorm I = 4 by omega) with h1 | h2 | h3 | h4
  · have hItop : I = ⊤ := Ideal.absNorm_eq_one_iff.mp h1
    rw [hItop]
    exact top_isPrincipal
  · exact absurd h2 (BSD_CN43_absNorm_ne_two I)
  · exact absurd h3 (BSD_CN43_absNorm_ne_three I)
  · exact BSD_CN43_absNorm_four_principal I hI0 h4

theorem BSD_CN43_mk0_eq_one (I : (Ideal (𝓞 BSD_K43))⁰)
    (hI : Ideal.absNorm (I : Ideal (𝓞 BSD_K43)) ≤ 4) : ClassGroup.mk0 I = 1 := by
  have hmem : (I : Ideal (𝓞 BSD_K43)) ∈ (Ideal (𝓞 BSD_K43))⁰ := I.prop
  have h0 : (I : Ideal (𝓞 BSD_K43)) ≠ ⊥ :=
    fun h => nonZeroDivisors.coe_ne_zero I (show (I : Ideal (𝓞 BSD_K43)) = 0 from h)
  show ClassGroup.mk0 ⟨(I : Ideal (𝓞 BSD_K43)), hmem⟩ = 1
  rw [ClassGroup.mk0_eq_one_iff hmem]
  exact BSD_CN43_small_ideal_principal (I : Ideal (𝓞 BSD_K43)) h0 hI

theorem BSD_CN43_mk0_eq_one_ideal (I : Ideal (𝓞 BSD_K43)) (hI0 : I ≠ ⊥)
    (hI : Ideal.absNorm I ≤ 4) :
    ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr
      (show I ≠ (0 : Ideal (𝓞 BSD_K43)) from hI0)⟩ = 1 :=
  BSD_CN43_mk0_eq_one ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr
    (show I ≠ (0 : Ideal (𝓞 BSD_K43)) from hI0)⟩ hI

/-! Step 5: assembly -/

theorem BSD_CN43_classGroup_eq_one (C : ClassGroup (𝓞 BSD_K43)) : C = 1 := by
  obtain ⟨I, hI, hnorm⟩ := BSD_CN43_bound C
  rw [← hI]
  exact BSD_CN43_mk0_eq_one I hnorm

theorem BSD_CN43_card_classGroup : Fintype.card (ClassGroup (𝓞 BSD_K43)) = 1 :=
  Fintype.card_eq_one_of_forall_eq BSD_CN43_classGroup_eq_one

theorem BSD_CN43_classNumber : NumberField.classNumber BSD_K43 = 1 :=
  BSD_CN43_card_classGroup

theorem BSD_CN43_isPrincipalIdealRing : IsPrincipalIdealRing (𝓞 BSD_K43) :=
  NumberField.classNumber_eq_one_iff.mp BSD_CN43_classNumber

instance : IsPrincipalIdealRing (𝓞 BSD_K43) := BSD_CN43_isPrincipalIdealRing

end Towers.BSD
