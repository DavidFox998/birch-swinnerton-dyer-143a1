import Towers.BSD.BSD_HMW_Step2a_Inertia
import Towers.BSD.BSD_HMW_Step2a_TorsionFinite
import Mathlib.RingTheory.Ideal.Int

/-!
# BSD_HMW_Step2a_TorsionReduction — L4-B3: integrality and mod-𝔓 distinctness
of E[2] coordinates (David's fire 2026-12-30)

**Census correction, stated plainly.** The brief's first draft asserted the
x-coordinate `x` of an `E[2]` point is integral over `ℤ` as a root of
`twoTorsionPolynomial = ⟨4, −4, −4, −7⟩`. That polynomial is not monic, and
the assertion is false: the monic polynomial of `x` over `ℚ` is
`X³ − X² − X − 7/4 ∉ ℤ[X]`. What is integral, and banked here, is the scaled
coordinate `2x`: a root of the monic `X³ − 2X² − 4X − 14 ∈ ℤ[X]`
(discriminant `−7436 = −2²·11·13²`); likewise `2y = −(a₁x + a₃) = −1`.
At `𝔓` over `𝔭 ∉ S` (S = primes above `{2, 11, 13}`), `2` is a unit in the
residue ring, so the scaled coordinates carry the congruence content B4
consumes: `BSD_intCoord` (with `BSD_intCoord_isRoot`,
`BSD_intCoord_galois`); contraction `BSD_contractedPrimeK43` to `𝓞 BSD_K43`
and avoidance `BSD_3718_not_mem`, giving units `2`, `3718`, `16Δ` at `𝔓`;
separability `BSD_reducedScaledPoly_separable` via
`(48X − 265)·P + (−16X² + 99X − 2)·P′ = 3718` over `ℤ`; distinctness
`BSD_root_eq_of_congr`, in B4 form `BSD_inertia_fixes_root` /
`BSD_inertia_fixes_E2`.
-/

namespace Towers.BSD

open Polynomial WeierstrassCurve

-- §1. The 143a1 constants over K̄
theorem BSD_Ebar_b2 : BSD_Ebar.b₂ = -4 := by simp [BSD_Ebar, BSD_E143, WeierstrassCurve.b₂]
theorem BSD_Ebar_b4 : BSD_Ebar.b₄ = -2 := by simp [BSD_Ebar, BSD_E143, WeierstrassCurve.b₄]
theorem BSD_Ebar_b6 : BSD_Ebar.b₆ = -7 := by simp only [BSD_Ebar, BSD_E143, WeierstrassCurve.b₆]; norm_num
theorem BSD_Ebar_a1 : BSD_Ebar.a₁ = 0 := by simp [BSD_Ebar, BSD_E143]
theorem BSD_Ebar_a3 : BSD_Ebar.a₃ = 1 := by simp [BSD_Ebar, BSD_E143]
theorem BSD_Ebar_delta : BSD_Ebar.Δ = -1859 := by
  simp only [BSD_Ebar, BSD_E143, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num

/-- `disc (twoTorsionPolynomial) = 16Δ = −29744` for 143a1. -/
theorem BSD_twoTorsionPolynomial_discr_eq : BSD_Ebar.twoTorsionPolynomial.discr = -29744 := by
  rw [WeierstrassCurve.twoTorsionPolynomial_discr, BSD_Ebar_delta]; norm_num

-- §2. The scaled 2-torsion polynomial over ℤ
/-- The cubic `⟨1, −2, −4, −14⟩` over `ℤ`: roots are the `2x`. -/
def BSD_twoTorsionCubic : Cubic ℤ := ⟨1, -2, -4, -14⟩

/-- `X³ − 2X² − 4X − 14 ∈ ℤ[X]`, monic: integrality witness for `2x`. -/
noncomputable def BSD_twoTorsionScaledPoly : ℤ[X] := BSD_twoTorsionCubic.toPoly

theorem BSD_scaledPoly_eq : BSD_twoTorsionScaledPoly = X ^ 3 - C 2 * X ^ 2 - C 4 * X - C 14 := by
  ext n
  simp only [BSD_twoTorsionScaledPoly, BSD_twoTorsionCubic, Cubic.toPoly, coeff_sub,
    coeff_add, coeff_X_pow, coeff_C_mul, coeff_C, coeff_X]
  split <;> simp_all <;> omega

theorem BSD_scaledPoly_monic : BSD_twoTorsionScaledPoly.Monic := by
  refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one 3 ?_ ?_
  · show BSD_twoTorsionScaledPoly.natDegree ≤ 3
    simp only [BSD_twoTorsionScaledPoly, BSD_twoTorsionCubic, Cubic.toPoly]; compute_degree!
  · show BSD_twoTorsionScaledPoly.coeff 3 = 1
    simp [BSD_twoTorsionScaledPoly, BSD_twoTorsionCubic, Cubic.toPoly, Polynomial.coeff_X_pow, Polynomial.coeff_X]

theorem BSD_derivative_scaledPoly : derivative BSD_twoTorsionScaledPoly = C 3 * X ^ 2 - C 4 * X - C 4 := by
  rw [BSD_scaledPoly_eq]
  simp [derivative_sub, derivative_X_pow, derivative_C_mul, derivative_C, derivative_X]
  ring

/-- Bézout coefficients over `ℤ`: `A·P + B·P′ = 3718 = 2·11·13²`. -/
noncomputable def BSD_bezoutA : ℤ[X] := C 48 * X - C 265
noncomputable def BSD_bezoutB : ℤ[X] := -(C 16) * X ^ 2 + C 99 * X - C 2

theorem BSD_bezout : BSD_bezoutA * BSD_twoTorsionScaledPoly + BSD_bezoutB * derivative BSD_twoTorsionScaledPoly = C 3718 := by
  have hA : BSD_bezoutA = 48 * X - 265 := by simp [BSD_bezoutA, Polynomial.C_ofNat]
  have hB : BSD_bezoutB = -16 * X ^ 2 + 99 * X - 2 := by simp [BSD_bezoutB, Polynomial.C_ofNat]
  have hP : BSD_twoTorsionScaledPoly = X ^ 3 - 2 * X ^ 2 - 4 * X - 14 := by
    rw [BSD_scaledPoly_eq]; simp [Polynomial.C_ofNat]
  have hD : derivative BSD_twoTorsionScaledPoly = 3 * X ^ 2 - 4 * X - 4 := by
    rw [BSD_derivative_scaledPoly]; simp [Polynomial.C_ofNat]
  calc BSD_bezoutA * BSD_twoTorsionScaledPoly + BSD_bezoutB * derivative BSD_twoTorsionScaledPoly = 3718 := by
        rw [hD, hA, hB, hP]; ring
    _ = C 3718 := (Polynomial.C_ofNat 3718).symm

-- §3. Integrality of the scaled coordinates
/-- `2x` is a root of the scaled polynomial over `K̄` (nonzero `E[2]` point):
    `2 · (4x³ − 4x² − 4x − 7) = 0` from `BSD_isRoot_xCoord`. -/
theorem BSD_eval_scaled_two_mul_xCoord {P : BSD_E2} (h0 : P.1 ≠ 0) :
    (BSD_twoTorsionScaledPoly.map (algebraMap ℤ BSD_Kbar43)).eval (2 * BSD_xCoord P.1) = 0 := by
  have hroot := BSD_isRoot_xCoord P.2 h0
  rw [IsRoot.def, WeierstrassCurve.eval_toPoly_twoTorsionPolynomial, BSD_Ebar_b2,
    BSD_Ebar_b4, BSD_Ebar_b6] at hroot
  have h1 : (BSD_twoTorsionScaledPoly.map (algebraMap ℤ BSD_Kbar43)).eval (2 * BSD_xCoord P.1)
      = (2 * BSD_xCoord P.1) ^ 3 - 2 * (2 * BSD_xCoord P.1) ^ 2
        - 4 * (2 * BSD_xCoord P.1) - 14 := by
    rw [eval_map]
    simp [BSD_twoTorsionScaledPoly, BSD_twoTorsionCubic, Cubic.toPoly]
    ring
  rw [h1]
  linear_combination 2 * hroot

theorem BSD_isIntegral_two_mul_xCoord (P : BSD_E2) : IsIntegral ℤ (2 * BSD_xCoord P.1) := by
  by_cases h0 : P.1 = 0
  · have hx : BSD_xCoord P.1 = 0 := by
      cases hP : P.1 with
      | zero => rfl
      | some x y h => rw [hP] at h0; exact (Affine.Point.some_ne_zero h h0).elim
    rw [hx, mul_zero]; exact isIntegral_zero
  · exact ⟨BSD_twoTorsionScaledPoly, BSD_scaledPoly_monic, by
      rw [eval₂_eq_eval_map]; exact BSD_eval_scaled_two_mul_xCoord h0⟩

/-- The y-coordinate of a point of `E(K̄)`, read as `0` at infinity. -/
noncomputable def BSD_yCoord : BSD_E143Points BSD_Kbar43 → BSD_Kbar43
  | .zero => 0
  | .some _ y _ => y

open Classical in
theorem BSD_two_mul_yCoord_of_ne {P : BSD_E2} (h0 : P.1 ≠ 0) : 2 * BSD_yCoord P.1 = -1 := by
  obtain ⟨P, hP⟩ := P
  cases P with
  | zero => exact absurd Affine.Point.zero_def.symm h0
  | some x y h =>
    have hy : y = -y - BSD_Ebar.a₁ * x - BSD_Ebar.a₃ := by
      by_contra hne
      have hne' : y ≠ BSD_Ebar.negY x y := hne
      have h2 : (2 : ℕ) • Affine.Point.some x y h = 0 := BSD_mem_E2.mp hP
      rw [two_nsmul, Affine.Point.add_self_of_Y_ne hne'] at h2
      exact Affine.Point.some_ne_zero _ h2
    rw [BSD_Ebar_a1, BSD_Ebar_a3] at hy
    show 2 * y = -1
    linear_combination hy

theorem BSD_isIntegral_two_mul_yCoord (P : BSD_E2) : IsIntegral ℤ (2 * BSD_yCoord P.1) := by
  by_cases h0 : P.1 = 0
  · have hy : BSD_yCoord P.1 = 0 := by
      cases hP : P.1 with
      | zero => rfl
      | some x y h => rw [hP] at h0; exact (Affine.Point.some_ne_zero h h0).elim
    rw [hy, mul_zero]; exact isIntegral_zero
  · rw [BSD_two_mul_yCoord_of_ne h0]
    exact isIntegral_one.neg

/-- **B3 part 1 — integral coordinates** `(2x, 2y)` of an `E[2]` point. -/
noncomputable def BSD_intCoord (P : BSD_E2) : BSD_IntClosureK × BSD_IntClosureK :=
  (⟨2 * BSD_xCoord P.1, BSD_isIntegral_two_mul_xCoord P⟩,
    ⟨2 * BSD_yCoord P.1, BSD_isIntegral_two_mul_yCoord P⟩)

theorem BSD_intCoord_fst_val (P : BSD_E2) : (BSD_intCoord P).1.1 = 2 * BSD_xCoord P.1 := rfl

/-- The scaled polynomial over `BSD_IntClosureK`. -/
noncomputable def BSD_scaledPolyInt : BSD_IntClosureK[X] :=
  BSD_twoTorsionScaledPoly.map (algebraMap ℤ BSD_IntClosureK)

theorem BSD_scaledPolyInt_eval (u : BSD_IntClosureK) :
    BSD_scaledPolyInt.eval u = u ^ 3 - 2 * u ^ 2 - 4 * u - 14 := by
  rw [BSD_scaledPolyInt, eval_map]
  simp [BSD_twoTorsionScaledPoly, BSD_twoTorsionCubic, Cubic.toPoly]
  ring

/-- The first integral coordinate of a nonzero `E[2]` point is a root of the
    scaled polynomial over `BSD_IntClosureK`. -/
theorem BSD_intCoord_isRoot {P : BSD_E2} (h0 : P.1 ≠ 0) :
    BSD_scaledPolyInt.IsRoot (BSD_intCoord P).1 := by
  have hA : aeval (BSD_intCoord P).1 BSD_twoTorsionScaledPoly = 0 := by
    have hinj : Function.Injective (algebraMap BSD_IntClosureK BSD_Kbar43) :=
      fun a b h => Subtype.ext h
    apply hinj
    rw [map_zero]
    have h := aeval_algHom_apply (IsScalarTower.toAlgHom ℤ BSD_IntClosureK BSD_Kbar43) (BSD_intCoord P).1 BSD_twoTorsionScaledPoly
    rw [IsScalarTower.toAlgHom_apply, IsScalarTower.toAlgHom_apply] at h
    rw [← h]
    show aeval (2 * BSD_xCoord P.1) BSD_twoTorsionScaledPoly = 0
    rw [aeval_def, eval₂_eq_eval_map]
    exact BSD_eval_scaled_two_mul_xCoord h0
  rw [IsRoot.def]
  show (BSD_twoTorsionScaledPoly.map (algebraMap ℤ BSD_IntClosureK)).eval (BSD_intCoord P).1 = 0
  rw [← eval₂_eq_eval_map, ← aeval_def]
  exact hA

theorem BSD_xCoord_galois (σ : BSD_GK) (P : BSD_E143Points BSD_Kbar43) :
    BSD_xCoord (BSD_galoisAction σ P) = σ (BSD_xCoord P) := by
  cases P with
  | zero => simp [BSD_galoisAction, BSD_xCoord, ← Affine.Point.zero_def]
  | some x y h => rfl

theorem BSD_yCoord_galois (σ : BSD_GK) (P : BSD_E143Points BSD_Kbar43) :
    BSD_yCoord (BSD_galoisAction σ P) = σ (BSD_yCoord P) := by
  cases P with
  | zero => simp [BSD_galoisAction, BSD_yCoord, ← Affine.Point.zero_def]
  | some x y h => rfl

/-- **B3 part 1 (Galois form).** `BSD_galoisActionE2` corresponds, under
    `BSD_intCoord`, to `BSD_intClosureEquiv` on coordinates. -/
theorem BSD_intCoord_galois (σ : BSD_GK) (P : BSD_E2) :
    BSD_intCoord (BSD_galoisActionE2 σ P) =
      (BSD_intClosureEquiv σ (BSD_intCoord P).1, BSD_intClosureEquiv σ (BSD_intCoord P).2) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · show 2 * BSD_xCoord (BSD_galoisActionE2 σ P).1 = σ (2 * BSD_xCoord P.1)
    rw [BSD_galoisActionE2_apply, BSD_xCoord_galois, map_mul,
      show (σ : BSD_GK) (2 : BSD_Kbar43) = 2 from map_ofNat _ _]
  · show 2 * BSD_yCoord (BSD_galoisActionE2 σ P).1 = σ (2 * BSD_yCoord P.1)
    rw [BSD_galoisActionE2_apply, BSD_yCoord_galois, map_mul,
      show (σ : BSD_GK) (2 : BSD_Kbar43) = 2 from map_ofNat _ _]

-- §4. Contraction to 𝓞 K43, prime avoidance, units at 𝔓
/-- The inclusion `𝓞 BSD_K43 →+* BSD_IntClosureK` along `K43 ↪ K̄`: the
    minimum lying-over API over `K43` (the model had none). -/
noncomputable def BSD_OK43ToIntClosure :
    (NumberField.RingOfIntegers BSD_K43) →+* BSD_IntClosureK where
  toFun x := ⟨algebraMap BSD_K43 BSD_Kbar43 x.1, IsIntegral.map (IsScalarTower.toAlgHom ℤ BSD_K43 BSD_Kbar43) x.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' := fun x y => Subtype.ext (map_add _ _ _)

/-- The contraction of `𝔓` to `𝓞 BSD_K43`: the prime below `𝔓`. -/
noncomputable def BSD_contractedPrimeK43 (𝔓 : Ideal BSD_IntClosureK) :
    Ideal (NumberField.RingOfIntegers BSD_K43) := 𝔓.comap BSD_OK43ToIntClosure

instance (𝔓 : Ideal BSD_IntClosureK) [𝔓.IsPrime] : (BSD_contractedPrimeK43 𝔓).IsPrime :=
  inferInstanceAs (𝔓.comap BSD_OK43ToIntClosure).IsPrime

theorem BSD_mem_contractedPrimeK43_intCast (𝔓 : Ideal BSD_IntClosureK) (n : ℤ) :
    (n : NumberField.RingOfIntegers BSD_K43) ∈ BSD_contractedPrimeK43 𝔓 ↔
      (n : BSD_IntClosureK) ∈ 𝔓 := by
  simp [BSD_contractedPrimeK43, map_intCast]

theorem BSD_prime_mem_or_mem {R : Type*} [CommRing R] {𝔓 : Ideal R}
    (h𝔓 : 𝔓.IsPrime) {a b : R} (h : a * b ∈ 𝔓) : a ∈ 𝔓 ∨ b ∈ 𝔓 :=
  (Ideal.isPrime_iff.mp h𝔓).2 h

theorem BSD_mul_mem_of_mem_right {𝔓 : Ideal BSD_IntClosureK}
    (x : BSD_IntClosureK) {y : BSD_IntClosureK} (hy : y ∈ 𝔓) : x * y ∈ 𝔓 := by
  have h := Submodule.smul_mem 𝔓 x hy
  rwa [smul_eq_mul] at h

/-- Prime avoidance: if `𝔭` lies over none of `2, 11, 13` (`𝔭 ∉ S`), the
    rational prime, read in `𝓞 BSD_K43`, is not in `𝔭`. -/
theorem BSD_not_mem_of_not_primesOver {𝔭 : Ideal (NumberField.RingOfIntegers BSD_K43)}
    (h𝔭 : 𝔭.IsPrime)
    (h : ∀ p ∈ ({2, 11, 13} : Finset ℕ), 𝔭 ∉ Ideal.primesOver (Ideal.span {((p : ℤ))}) (NumberField.RingOfIntegers BSD_K43))
    (p : ℕ) (hp : p ∈ ({2, 11, 13} : Finset ℕ)) :
    ((p : ℤ) : NumberField.RingOfIntegers BSD_K43) ∉ 𝔭 := by
  intro hmem
  have hp2 : p = 2 ∨ p = 11 ∨ p = 13 := by simpa using hp
  have hmax : (Ideal.span {((p : ℤ))}).IsMaximal := by
    haveI : Fact (Nat.Prime p) := ⟨by rcases hp2 with rfl | rfl | rfl <;> decide⟩
    exact Int.ideal_span_isMaximal_of_prime p
  have hcomap : Ideal.span {((p : ℤ))}
      = 𝔭.comap (algebraMap ℤ (NumberField.RingOfIntegers BSD_K43)) := by
    refine hmax.eq_of_le ?_ ?_
    · haveI := h𝔭
      exact (inferInstance : (𝔭.comap (algebraMap ℤ (NumberField.RingOfIntegers BSD_K43))).IsPrime).ne_top'
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
      simpa using hmem
  exact h p hp ⟨h𝔭, ⟨hcomap⟩⟩

/-- `3718 = 2·11·13² ∉ 𝔓` when the contraction of `𝔓` lies over none of
    `2, 11, 13`. -/
theorem BSD_3718_not_mem {𝔓 : Ideal BSD_IntClosureK}
    (h𝔭 : (BSD_contractedPrimeK43 𝔓).IsPrime)
    (h : ∀ p ∈ ({2, 11, 13} : Finset ℕ),
      BSD_contractedPrimeK43 𝔓 ∉ Ideal.primesOver (Ideal.span {((p : ℤ))})
        (NumberField.RingOfIntegers BSD_K43)) :
    (3718 : BSD_IntClosureK) ∉ 𝔓 := by
  have havoid : ∀ p ∈ ({2, 11, 13} : Finset ℕ), ((p : ℤ) : NumberField.RingOfIntegers BSD_K43) ∉ BSD_contractedPrimeK43 𝔓 :=
    fun p hp => BSD_not_mem_of_not_primesOver h𝔭 h p hp
  intro hmem
  have hmem𝔭 : ((3718 : ℤ) : NumberField.RingOfIntegers BSD_K43) ∈ BSD_contractedPrimeK43 𝔓 :=
    (BSD_mem_contractedPrimeK43_intCast 𝔓 3718).mpr (by simpa using hmem)
  have hfact : ((3718 : ℤ) : NumberField.RingOfIntegers BSD_K43)
      = ((2 : ℤ) : NumberField.RingOfIntegers BSD_K43)
        * (((11 : ℤ) : NumberField.RingOfIntegers BSD_K43)
          * ((13 : ℤ) : NumberField.RingOfIntegers BSD_K43) ^ 2) := by
    norm_num [← Int.cast_mul, ← Int.cast_pow]
  rw [hfact] at hmem𝔭
  rcases BSD_prime_mem_or_mem h𝔭 hmem𝔭 with h2 | hrest
  · exact havoid 2 (by simp) h2
  · rcases BSD_prime_mem_or_mem h𝔭 hrest with h11 | h13sq
    · exact havoid 11 (by simp) h11
    · have h13 : ((13 : ℤ) : NumberField.RingOfIntegers BSD_K43)
          ∈ BSD_contractedPrimeK43 𝔓 := by
        have hmul : ((13 : ℤ) : NumberField.RingOfIntegers BSD_K43)
            * ((13 : ℤ) : NumberField.RingOfIntegers BSD_K43)
            ∈ BSD_contractedPrimeK43 𝔓 := by
          simpa [pow_two] using h13sq
        rcases BSD_prime_mem_or_mem h𝔭 hmul with h | h <;> exact h
      exact havoid 13 (by simp) h13

theorem BSD_isUnit_mk_of_not_mem {𝔓 : Ideal BSD_IntClosureK} [𝔓.IsMaximal]
    {x : BSD_IntClosureK} (hx : x ∉ 𝔓) : IsUnit (Ideal.Quotient.mk 𝔓 x) := by
  letI := Ideal.Quotient.field 𝔓
  rw [isUnit_iff_ne_zero, Ne, Ideal.Quotient.eq_zero_iff_mem]
  exact hx

/-- **B3 part 2 (units).** `3718` is a unit at `𝔓` (a nonzero prime of
    `BSD_IntClosureK` is maximal, by `DimensionLEOne`). -/
theorem BSD_isUnit_mk_3718 {𝔓 : Ideal BSD_IntClosureK}
    (h𝔓 : 𝔓.IsPrime) (h0 : 𝔓 ≠ ⊥) (h3718 : (3718 : BSD_IntClosureK) ∉ 𝔓) :
    IsUnit (Ideal.Quotient.mk 𝔓 (3718 : BSD_IntClosureK)) := by
  haveI := h𝔓.isMaximal h0
  exact BSD_isUnit_mk_of_not_mem h3718

/-- **B3 part 2 (units).** `2` is a unit at `𝔓`. -/
theorem BSD_isUnit_mk_two {𝔓 : Ideal BSD_IntClosureK}
    (h𝔓 : 𝔓.IsPrime) (h0 : 𝔓 ≠ ⊥) (h3718 : (3718 : BSD_IntClosureK) ∉ 𝔓) :
    IsUnit (Ideal.Quotient.mk 𝔓 (2 : BSD_IntClosureK)) := by
  haveI := h𝔓.isMaximal h0
  apply BSD_isUnit_mk_of_not_mem
  intro h2mem
  exact h3718 (by
    have heq : (3718 : BSD_IntClosureK) = 1859 * 2 := by norm_num
    rw [heq]; exact BSD_mul_mem_of_mem_right 1859 h2mem)

/-- **B3 part 2 (units).** `16Δ = −29744 = −(2³)·3718` is a unit at `𝔓`. -/
theorem BSD_isUnit_mk_discr {𝔓 : Ideal BSD_IntClosureK}
    (h𝔓 : 𝔓.IsPrime) (h0 : 𝔓 ≠ ⊥) (h3718 : (3718 : BSD_IntClosureK) ∉ 𝔓) :
    IsUnit (Ideal.Quotient.mk 𝔓 (-29744 : BSD_IntClosureK)) := by
  have heq : (-29744 : BSD_IntClosureK) = -(2 ^ 3) * 3718 := by norm_num
  rw [heq, map_mul, map_neg, map_pow]
  exact ((BSD_isUnit_mk_two h𝔓 h0 h3718).pow 3).neg.mul (BSD_isUnit_mk_3718 h𝔓 h0 h3718)

-- §5. Reduction, separability, distinctness mod 𝔓
/-- The reduced scaled polynomial over `BSD_IntClosureK ⧸ 𝔓`. -/
noncomputable def BSD_reducedScaledPoly (𝔓 : Ideal BSD_IntClosureK) :
    (BSD_IntClosureK ⧸ 𝔓)[X] := BSD_scaledPolyInt.map (Ideal.Quotient.mk 𝔓)

theorem BSD_bezoutInt : (BSD_bezoutA.map (algebraMap ℤ BSD_IntClosureK)) * BSD_scaledPolyInt
    + (BSD_bezoutB.map (algebraMap ℤ BSD_IntClosureK)) * derivative BSD_scaledPolyInt
    = C 3718 := by
  have h2 := congrArg (Polynomial.map (algebraMap ℤ BSD_IntClosureK)) BSD_bezout
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
    show (algebraMap ℤ BSD_IntClosureK) (3718 : ℤ) = 3718 from map_ofNat _ _] at h2
  have hD : derivative BSD_scaledPolyInt
      = (derivative BSD_twoTorsionScaledPoly).map (algebraMap ℤ BSD_IntClosureK) := derivative_map _ _
  rw [hD]
  exact h2

/-- **B3 part 3 (separability).** The reduced scaled polynomial is separable:
    the Bézout identity over `ℤ` reduces to `3718`, a unit at `𝔓`. -/
theorem BSD_reducedScaledPoly_separable {𝔓 : Ideal BSD_IntClosureK}
    (h𝔓 : 𝔓.IsPrime) (h0 : 𝔓 ≠ ⊥) (h3718 : (3718 : BSD_IntClosureK) ∉ 𝔓) :
    (BSD_reducedScaledPoly 𝔓).Separable := by
  haveI : 𝔓.IsMaximal := h𝔓.isMaximal h0
  haveI : Field (BSD_IntClosureK ⧸ 𝔓) := Ideal.Quotient.field 𝔓
  set q : ℤ →+* (BSD_IntClosureK ⧸ 𝔓) := (Ideal.Quotient.mk 𝔓).comp (algebraMap ℤ BSD_IntClosureK) with hq
  set c : BSD_IntClosureK ⧸ 𝔓 := Ideal.Quotient.mk 𝔓 3718 with hc
  have hred : (BSD_bezoutA.map q) * BSD_reducedScaledPoly 𝔓 + (BSD_bezoutB.map q) * derivative (BSD_reducedScaledPoly 𝔓) = C c := by
    have e1 : BSD_reducedScaledPoly 𝔓 = BSD_twoTorsionScaledPoly.map q := by
      show (BSD_twoTorsionScaledPoly.map (algebraMap ℤ BSD_IntClosureK)).map (Ideal.Quotient.mk 𝔓) = BSD_twoTorsionScaledPoly.map q
      rw [Polynomial.map_map, ← hq]
    have e2 : derivative (BSD_reducedScaledPoly 𝔓)
        = (derivative BSD_twoTorsionScaledPoly).map q := by rw [e1, derivative_map]
    rw [e2, e1]
    have h2 := congrArg (Polynomial.map q) BSD_bezout
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_C, RingHom.comp_apply,
      show (algebraMap ℤ BSD_IntClosureK) (3718 : ℤ) = 3718 from map_ofNat _ _] at h2
    exact h2
  obtain ⟨u, hu⟩ : IsUnit c := by
    rw [hc]
    exact BSD_isUnit_mk_of_not_mem h3718
  set w : BSD_IntClosureK ⧸ 𝔓 := ((u⁻¹ : (BSD_IntClosureK ⧸ 𝔓)ˣ) : BSD_IntClosureK ⧸ 𝔓) with hw
  have hwc : w * c = 1 := by
    rw [hw, ← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [Polynomial.separable_def']
  refine ⟨C w * (BSD_bezoutA.map q), C w * (BSD_bezoutB.map q), ?_⟩
  calc (C w * (BSD_bezoutA.map q)) * BSD_reducedScaledPoly 𝔓
        + (C w * (BSD_bezoutB.map q)) * derivative (BSD_reducedScaledPoly 𝔓)
      = C w * ((BSD_bezoutA.map q) * BSD_reducedScaledPoly 𝔓
          + (BSD_bezoutB.map q) * derivative (BSD_reducedScaledPoly 𝔓)) := by ring
    _ = C w * C c := by rw [hred]
    _ = 1 := by rw [← C_mul, hwc, C_1]

/-- **B3 part 3 (distinctness).** Distinct roots of the scaled polynomial in
    `BSD_IntClosureK` stay distinct mod `𝔓`. -/
theorem BSD_root_eq_of_congr {𝔓 : Ideal BSD_IntClosureK}
    (h3718 : (3718 : BSD_IntClosureK) ∉ 𝔓)
    {a b : BSD_IntClosureK} (ha : BSD_scaledPolyInt.IsRoot a)
    (hb : BSD_scaledPolyInt.IsRoot b) (hcong : b - a ∈ 𝔓) : b = a := by
  by_contra hne
  have ha' : a ^ 3 - 2 * a ^ 2 - 4 * a - 14 = 0 := by
    rwa [IsRoot.def, BSD_scaledPolyInt_eval] at ha
  have hb' : b ^ 3 - 2 * b ^ 2 - 4 * b - 14 = 0 := by
    rwa [IsRoot.def, BSD_scaledPolyInt_eval] at hb
  have hQ : b ^ 2 + b * a + a ^ 2 - 2 * (b + a) - 4 = 0 := by
    have hfact : (b - a) * (b ^ 2 + b * a + a ^ 2 - 2 * (b + a) - 4) = 0 := by
      linear_combination hb' - ha'
    rcases mul_eq_zero.mp hfact with h | h
    · exact absurd (sub_eq_zero.mp h) hne
    · exact h
  have hderiv : 3 * b ^ 2 - 4 * b - 4 ∈ 𝔓 := by
    have heq : 3 * b ^ 2 - 4 * b - 4 = (2 * b + a - 2) * (b - a) := by
      linear_combination hQ
    rw [heq]
    exact BSD_mul_mem_of_mem_right _ hcong
  have hdeval : (derivative BSD_scaledPolyInt).eval b = 3 * b ^ 2 - 4 * b - 4 := by
    have hd : derivative BSD_scaledPolyInt = ((C 3 * X ^ 2 - C 4 * X - C 4 : ℤ[X]).map (algebraMap ℤ BSD_IntClosureK)) := by
      show derivative (BSD_twoTorsionScaledPoly.map (algebraMap ℤ BSD_IntClosureK)) = _
      rw [derivative_map, BSD_derivative_scaledPoly]
    rw [hd, eval_map]
    simp only [eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X]
    simp only [map_ofNat]
  have hev := congrArg (fun p : BSD_IntClosureK[X] => p.eval b) BSD_bezoutInt
  simp only [eval_add, eval_mul, eval_C] at hev
  rw [show BSD_scaledPolyInt.eval b = 0 from hb, hdeval] at hev
  have hmem : (BSD_bezoutB.map (algebraMap ℤ BSD_IntClosureK)).eval b
      * (3 * b ^ 2 - 4 * b - 4) ∈ 𝔓 := BSD_mul_mem_of_mem_right _ hderiv
  have hzero : (BSD_bezoutA.map (algebraMap ℤ BSD_IntClosureK)).eval b * 0 ∈ 𝔓 := by
    rw [mul_zero]; exact Ideal.zero_mem _
  have h3718mem : (3718 : BSD_IntClosureK) ∈ 𝔓 := by
    rw [← hev]
    exact 𝔓.add_mem hzero hmem
  exact h3718 h3718mem

/-- **B3 part 3 (B4-facing).** Inertia sends a root of the scaled polynomial
    to a congruent root, hence to itself. -/
theorem BSD_inertia_fixes_root {𝔓 : Ideal BSD_IntClosureK}
    (h3718 : (3718 : BSD_IntClosureK) ∉ 𝔓)
    {σ : BSD_decompGroup 𝔓} (hσ : σ ∈ BSD_inertiaGroup 𝔓)
    {a : BSD_IntClosureK} (ha : BSD_scaledPolyInt.IsRoot a) :
    BSD_intClosureEquiv (σ : BSD_GK) a = a := by
  apply BSD_root_eq_of_congr h3718 ha
  · have h1 : aeval (BSD_intClosureEquiv (σ : BSD_GK) a) BSD_twoTorsionScaledPoly
        = BSD_intClosureEquiv (σ : BSD_GK) (aeval a BSD_twoTorsionScaledPoly) :=
      aeval_algHom_apply (BSD_intClosureEquiv (σ : BSD_GK)).toRingHom.toIntAlgHom a
        BSD_twoTorsionScaledPoly
    have h2 : aeval a BSD_twoTorsionScaledPoly = 0 := by
      rw [aeval_def, eval₂_eq_eval_map]
      exact ha
    rw [h2, map_zero] at h1
    rw [IsRoot.def]
    show (BSD_twoTorsionScaledPoly.map (algebraMap ℤ BSD_IntClosureK)).eval (BSD_intClosureEquiv (σ : BSD_GK) a) = 0
    rw [← eval₂_eq_eval_map, ← aeval_def]
    exact h1
  · have hmem := BSD_mem_inertiaGroup.mp hσ a
    rwa [BSD_intClosure_smul_def] at hmem

/-- **B3 part 3 (point form, for B4).** Inertia at `𝔓` (with `3718 ∉ 𝔓`)
    fixes every `BSD_E2` point. -/
theorem BSD_inertia_fixes_E2 {𝔓 : Ideal BSD_IntClosureK}
    (h3718 : (3718 : BSD_IntClosureK) ∉ 𝔓)
    {σ : BSD_decompGroup 𝔓} (hσ : σ ∈ BSD_inertiaGroup 𝔓) (P : BSD_E2) :
    BSD_galoisActionE2 (σ : BSD_GK) P = P := by
  by_cases h0 : P.1 = 0
  · apply Subtype.ext
    show BSD_galoisAction (σ : BSD_GK) P.1 = P.1
    rw [h0]; exact map_zero _
  · have hfix := BSD_inertia_fixes_root h3718 hσ (BSD_intCoord_isRoot h0)
    have hval : (σ : BSD_GK) (2 * BSD_xCoord P.1) = 2 * BSD_xCoord P.1 := by
      have h := congrArg Subtype.val hfix
      have h' : (σ : BSD_GK) ((BSD_intCoord P).1.1) = (BSD_intCoord P).1.1 := h
      rwa [BSD_intCoord_fst_val] at h'
    have hx : (σ : BSD_GK) (BSD_xCoord P.1) = BSD_xCoord P.1 := by
      have h2 : (σ : BSD_GK) (2 : BSD_Kbar43) = 2 := map_ofNat _ _
      have h3 : (σ : BSD_GK) 2 * (σ : BSD_GK) (BSD_xCoord P.1) = 2 * BSD_xCoord P.1 := by
        rw [← map_mul]; exact hval
      rw [h2] at h3
      exact mul_left_cancel₀ two_ne_zero h3
    have hne : BSD_galoisAction (σ : BSD_GK) P.1 ≠ 0 := by
      intro hg
      have hx0 : (σ : BSD_GK) (BSD_xCoord P.1) = 0 := by
        rw [← BSD_xCoord_galois, hg]
        simp [← Affine.Point.zero_def, BSD_xCoord]
      rw [hx] at hx0
      have hroot := BSD_isRoot_xCoord P.2 h0
      rw [hx0, IsRoot.def, WeierstrassCurve.eval_toPoly_twoTorsionPolynomial,
        BSD_Ebar_b2, BSD_Ebar_b4, BSD_Ebar_b6] at hroot
      norm_num at hroot
    apply Subtype.ext
    show BSD_galoisAction (σ : BSD_GK) P.1 = P.1
    exact BSD_xCoord_injOn_E2 (BSD_galoisAction_mem_E2 _ P.2) P.2 hne h0
      (by rw [BSD_xCoord_galois]; exact hx)

end Towers.BSD
