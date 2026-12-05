/-
# Stage 2a, first certificate: `E(K)[3] = 0` for `143a1` over `K = ℚ(√-43)`.

One of the two links of the Stage 2a gate-8 chain that Stage 2a
closes outright (the other is `yK_not_torsion`, in
`BSD_Stage2a_NonTorsion`): the `3`-torsion of `E(K)` is trivial.

If `T = (x, y) ∈ E(K)` satisfies `3T = 0` with `T ≠ 0`, then
`2T = -T`, so `x(2T) = x`; by the multiplied duplication formula
(`dup_x_mul` of Stage 1: `x(2T) · C₃ = X₂` with
`C₃ = 4x³ - 4x² - 4x - 7` and `X₂ = x⁴ + 2x² + 14x - 6`) this gives

  `x · C₃ - X₂ = 3x⁴ - 4x³ - 6x² - 21x + 6 = ψ₃(x) = 0`,

the `3`-division polynomial of `143a1`.  But `ψ₃` has no root in
`K`: its monic transform `Mpoly ψ₃ = X⁴ - 4X³ - 18X² - 189X + 162`
reduces mod `5` to `X⁴ + X³ + 2X² + X + 2`, which is *irreducible*
over `𝔽₅` (no roots — a decidable check over the 5 field elements;
and no quadratic factor — the factor equations have no solution
among the `5²` coefficient pairs, checked by `decide`), so the
root-exclusion machine of Stage 1 (`no_root_in_K43`) applies at
`p = 5`.

All polynomial identities are exact integer identities; the only
`decide` uses are kernel `Decidable` evaluations of explicit
finite checks over `ZMod 5`, as in Stage 1.  No `native_decide`,
no axioms beyond the classical trio.
-/

import Mathlib
import Towers.BSD.BSD_Stage1_Machine
import Towers.BSD.BSD_Stage1_Points

open Polynomial WeierstrassCurve.Affine

namespace Towers.BSD

/-- The `3`-division polynomial of `143a1`:
`ψ₃(X) = 3X⁴ - 4X³ - 6X² - 21X + 6`.  A point `T ≠ 0` of `E(K)`
with `3T = 0` would force `ψ₃(x_T) = 0` (via `x · C₃ - X₂ = ψ₃(x)`
for the duplication numerator/denominator of Stage 1). -/
noncomputable def T3poly : ℤ[X] :=
  C 3 * X ^ 4 - C 4 * X ^ 3 - C 6 * X ^ 2 - C 21 * X + C 6

theorem T3poly_natDegree : T3poly.natDegree = 4 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold T3poly; compute_degree!
  · have h4 : T3poly.coeff 4 = 3 := by
      simp [T3poly, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X]
    rw [h4]; norm_num

theorem T3poly_leadingCoeff : T3poly.leadingCoeff = 3 := by
  rw [← coeff_natDegree, T3poly_natDegree]
  simp [T3poly, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X]

theorem T3poly_ne_zero : T3poly ≠ 0 := by
  intro h
  have h4 : T3poly.coeff 4 = 3 := by
    simp [T3poly, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X]
  rw [h] at h4
  simp at h4

theorem aeval_T3poly (t : K43) : aeval t T3poly
    = 3 * t ^ 4 - 4 * t ^ 3 - 6 * t ^ 2 - 21 * t + 6 := by
  simp [T3poly, map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X,
    algebraMap_int_K43, map_ofNat]

/-- The reduction mod `5` of the monic transform of `ψ₃`:
`X⁴ + X³ + 2X² + X + 2 ∈ 𝔽₅[X]` (monomial form). -/
noncomputable def Mbar5 : (ZMod 5)[X] :=
  monomial 4 1 + monomial 3 1 + monomial 2 2 + monomial 1 1 + monomial 0 2

theorem Mbar5_natDegree : Mbar5.natDegree = 4 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold Mbar5; compute_degree!
  · have h4 : Mbar5.coeff 4 = 1 := by
      simp [Mbar5, coeff_add, coeff_monomial, coeff_C, coeff_X_pow, coeff_X,
        coeff_one]
    rw [h4]; decide

theorem Mbar5_monic : Mbar5.Monic := by
  rw [Monic, leadingCoeff, Mbar5_natDegree]
  simp [Mbar5, coeff_add, coeff_monomial, coeff_C, coeff_X_pow, coeff_X,
    coeff_one]

/-- The monic transform of `ψ₃` reduced mod `5` is `Mbar5`. -/
theorem Mpoly_T3poly_map :
    (Mpoly T3poly).map (Int.castRingHom (ZMod 5)) = Mbar5 := by
  ext k
  rcases Nat.lt_or_ge k 5 with hk | hk
  · interval_cases k <;>
      rw [coeff_map, Mpoly_coeff, T3poly_natDegree, T3poly_leadingCoeff] <;>
      simp [T3poly, Mbar5, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow,
        coeff_X, coeff_monomial, coeff_C, coeff_one] <;> decide
  · have hMk : (Mpoly T3poly).coeff k = 0 := by
      rw [Mpoly_coeff, T3poly_natDegree, T3poly_leadingCoeff,
        if_neg (show ¬ k = 4 by omega), if_neg (show ¬ k < 4 by omega)]
      simp
    have hR : Mbar5.coeff k = 0 :=
      coeff_eq_zero_of_natDegree_lt (by
        have hb : Mbar5.natDegree ≤ 4 := by
          unfold Mbar5; compute_degree!
        omega)
    rw [coeff_map, hMk, hR]
    simp

/-- `Mbar5` has no root in `𝔽₅` (a decidable check over the 5 field
elements). -/
theorem Mbar5_no_root (r : ZMod 5) : eval r Mbar5 ≠ 0 := by
  have h : ∀ s : ZMod 5, s ^ 4 + s ^ 3 + 2 * s ^ 2 + s + 2 ≠ 0 := by
    decide
  have hev : eval r Mbar5 = r ^ 4 + r ^ 3 + 2 * r ^ 2 + r + 2 := by
    simp only [Mbar5, eval_add, eval_monomial, pow_one, pow_zero, mul_one,
      one_mul]
  rw [hev]
  exact h r

/-- The finite remainder check behind `Mbar5_irreducible`: the system
`u(2 - v - u(1 - u)) + v(1 - u) = 1`, `v(2 - v - u(1 - u)) = 2` has no
solution in `𝔽₅²` (decidable; proved here, away from any local `Fact`
instance, which would otherwise leak into the `Decidable`
instance). -/
theorem quad_pair_check_5 : ∀ u v : ZMod 5,
    (u * (2 - v - u * (1 - u)) + v * (1 - u) = 1)
      → (v * (2 - v - u * (1 - u)) = 2) → False := by
  decide

/-- `Mbar5` is irreducible over `𝔽₅`: in any factorisation one factor
has degree `0` or `4` (roots are excluded by `Mbar5_no_root`), and a
degree-`2` factorisation leads to the coefficient system
`u(2 - v - u(1 - u)) + v(1 - u) = 1`, `v(2 - v - u(1 - u)) = 2` in
`u = a₁b₂`, `v = a₀b₂`, which has no solution among the `5²` pairs
(a decidable check). -/
theorem Mbar5_irreducible : Irreducible Mbar5 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine ⟨?_, ?_⟩
  · intro hu
    obtain ⟨r, -, hrC⟩ := Polynomial.isUnit_iff.mp hu
    have hd := Mbar5_natDegree
    rw [← hrC, natDegree_C] at hd
    exact (by norm_num : (0 : ℕ) ≠ 4) hd
  · intro a b hab
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hab
      exact Mbar5_monic.ne_zero hab
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hab
      exact Mbar5_monic.ne_zero hab
    have hdeg : a.natDegree + b.natDegree = 4 := by
      have h := congrArg natDegree hab
      rw [natDegree_mul ha0 hb0, Mbar5_natDegree] at h
      exact h.symm
    have root_of_deg1 : ∀ f : (ZMod 5)[X], f.natDegree = 1 → f ∣ Mbar5 → False := by
      intro f hf1 hfdiv
      have hf0 : f ≠ 0 := by
        rintro rfl
        simp at hf1
      have hc1 : f.coeff 1 ≠ 0 := by
        have h := leadingCoeff_ne_zero.mpr hf0
        rwa [← coeff_natDegree, hf1] at h
      set a5 : ZMod 5 := -f.coeff 0 / f.coeff 1 with ha5
      have hca : f.coeff 1 * a5 = -f.coeff 0 := by
        rw [ha5]
        field_simp [hc1]
      have hroot : eval a5 f = 0 := by
        have hsum := as_sum_range_C_mul_X_pow f
        rw [hf1] at hsum
        rw [hsum]
        simp only [Finset.sum_range_succ, eval_add, eval_mul, eval_C, eval_X,
          eval_pow, pow_one, mul_one, Finset.sum_range_zero, zero_add]
        rw [hca]
        simp
      exact Mbar5_no_root a5 (eval_eq_zero_of_dvd_of_eval_eq_zero hfdiv hroot)
    have deg0_unit : ∀ f : (ZMod 5)[X], f ≠ 0 → f.natDegree = 0 → IsUnit f := by
      intro f hf0 hfdeg
      have hC := eq_C_of_natDegree_eq_zero hfdeg
      have hc0 : f.coeff 0 ≠ 0 := by
        intro hc
        apply hf0
        rw [hC, hc]
        exact map_zero C
      rw [hC]
      exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
    rcases (by omega : a.natDegree = 0 ∨ a.natDegree = 1 ∨ a.natDegree = 2
        ∨ a.natDegree = 3 ∨ a.natDegree = 4) with h | h | h | h | h
    · exact Or.inl (deg0_unit a ha0 h)
    · exact (root_of_deg1 a h ⟨b, hab⟩).elim
    · -- The degree-2 × degree-2 case: coefficient extraction + decide.
      exfalso
      have hb2 : b.natDegree = 2 := by omega
      have ha_form : a = monomial 0 (a.coeff 0) + monomial 1 (a.coeff 1)
          + monomial 2 (a.coeff 2) := by
        have hsum := as_sum_range_C_mul_X_pow a
        rw [h] at hsum
        conv_lhs => rw [hsum]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          C_mul_X_pow_eq_monomial]
      have hb_form : b = monomial 0 (b.coeff 0) + monomial 1 (b.coeff 1)
          + monomial 2 (b.coeff 2) := by
        have hsum := as_sum_range_C_mul_X_pow b
        rw [hb2] at hsum
        conv_lhs => rw [hsum]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          C_mul_X_pow_eq_monomial]
      have e4 : a.coeff 2 * b.coeff 2 = 1 := by
        have e : Mbar5.coeff 4 = (a * b).coeff 4 :=
          congrArg (fun p : (ZMod 5)[X] => p.coeff 4) hab
        rw [ha_form, hb_form, coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => ((monomial 0 (a.coeff 0) + monomial 1 (a.coeff 1)
                + monomial 2 (a.coeff 2)).coeff i)
              * ((monomial 0 (b.coeff 0) + monomial 1 (b.coeff 1)
                + monomial 2 (b.coeff 2)).coeff j)) 4] at e
        simp only [Finset.sum_range_succ] at e
        simpa [Mbar5, coeff_add, coeff_monomial, coeff_C, coeff_X_pow,
          coeff_X, coeff_one] using e.symm
      have e3 : a.coeff 1 * b.coeff 2 + a.coeff 2 * b.coeff 1 = 1 := by
        have e : Mbar5.coeff 3 = (a * b).coeff 3 :=
          congrArg (fun p : (ZMod 5)[X] => p.coeff 3) hab
        rw [ha_form, hb_form, coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => ((monomial 0 (a.coeff 0) + monomial 1 (a.coeff 1)
                + monomial 2 (a.coeff 2)).coeff i)
              * ((monomial 0 (b.coeff 0) + monomial 1 (b.coeff 1)
                + monomial 2 (b.coeff 2)).coeff j)) 3] at e
        simp only [Finset.sum_range_succ] at e
        simpa [Mbar5, coeff_add, coeff_monomial, coeff_C, coeff_X_pow,
          coeff_X, coeff_one] using e.symm
      have e2 : a.coeff 0 * b.coeff 2 + a.coeff 1 * b.coeff 1
          + a.coeff 2 * b.coeff 0 = 2 := by
        have e : Mbar5.coeff 2 = (a * b).coeff 2 :=
          congrArg (fun p : (ZMod 5)[X] => p.coeff 2) hab
        rw [ha_form, hb_form, coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => ((monomial 0 (a.coeff 0) + monomial 1 (a.coeff 1)
                + monomial 2 (a.coeff 2)).coeff i)
              * ((monomial 0 (b.coeff 0) + monomial 1 (b.coeff 1)
                + monomial 2 (b.coeff 2)).coeff j)) 2] at e
        simp only [Finset.sum_range_succ] at e
        simpa [Mbar5, coeff_add, coeff_monomial, coeff_C, coeff_X_pow,
          coeff_X, coeff_one] using e.symm
      have e1 : a.coeff 0 * b.coeff 1 + a.coeff 1 * b.coeff 0 = 1 := by
        have e : Mbar5.coeff 1 = (a * b).coeff 1 :=
          congrArg (fun p : (ZMod 5)[X] => p.coeff 1) hab
        rw [ha_form, hb_form, coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => ((monomial 0 (a.coeff 0) + monomial 1 (a.coeff 1)
                + monomial 2 (a.coeff 2)).coeff i)
              * ((monomial 0 (b.coeff 0) + monomial 1 (b.coeff 1)
                + monomial 2 (b.coeff 2)).coeff j)) 1] at e
        simp only [Finset.sum_range_succ] at e
        simpa [Mbar5, coeff_add, coeff_monomial, coeff_C, coeff_X_pow,
          coeff_X, coeff_one] using e.symm
      have e0 : a.coeff 0 * b.coeff 0 = 2 := by
        have e : Mbar5.coeff 0 = (a * b).coeff 0 :=
          congrArg (fun p : (ZMod 5)[X] => p.coeff 0) hab
        rw [ha_form, hb_form, coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => ((monomial 0 (a.coeff 0) + monomial 1 (a.coeff 1)
                + monomial 2 (a.coeff 2)).coeff i)
              * ((monomial 0 (b.coeff 0) + monomial 1 (b.coeff 1)
                + monomial 2 (b.coeff 2)).coeff j)) 0] at e
        simp only [Finset.sum_range_succ] at e
        simpa [Mbar5, coeff_add, coeff_monomial, coeff_C, coeff_X_pow,
          coeff_X, coeff_one] using e.symm
      have g3 : (a.coeff 1 * b.coeff 2) + (b.coeff 1 * a.coeff 2) = 1 := by
        linear_combination e3
      have g2 : (a.coeff 0 * b.coeff 2)
          + (a.coeff 1 * b.coeff 2) * (b.coeff 1 * a.coeff 2)
          + (b.coeff 0 * a.coeff 2) = 2 := by
        linear_combination e2 + (a.coeff 1 * b.coeff 1) * e4
      have hγ : (b.coeff 1 * a.coeff 2) = 1 - (a.coeff 1 * b.coeff 2) := by
        linear_combination g3
      have hδ : (b.coeff 0 * a.coeff 2) = 2 - (a.coeff 0 * b.coeff 2)
          - (a.coeff 1 * b.coeff 2) * (b.coeff 1 * a.coeff 2) := by
        linear_combination g2
      have h1' : (a.coeff 1 * b.coeff 2) * (b.coeff 0 * a.coeff 2)
          + (a.coeff 0 * b.coeff 2) * (b.coeff 1 * a.coeff 2) = 1 := by
        linear_combination e1 + (a.coeff 1 * b.coeff 0 + a.coeff 0 * b.coeff 1) * e4
      have h0' : (a.coeff 0 * b.coeff 2) * (b.coeff 0 * a.coeff 2) = 2 := by
        linear_combination e0 + (a.coeff 0 * b.coeff 0) * e4
      rw [hγ] at hδ
      rw [hδ, hγ] at h1'
      rw [hδ] at h0'
      exact quad_pair_check_5 _ _ h1' h0'
    · have hb1 : b.natDegree = 1 := by omega
      exact (root_of_deg1 b hb1 ⟨a, by rw [hab, mul_comm]⟩).elim
    · exact Or.inr (deg0_unit b hb0 (by omega))

/-- The `hM` input for the root machine at `p = 5`: every irreducible
factor of the reduction of `Mpoly ψ₃` has degree `0` or `4` — in
particular never `1` or `2`. -/
theorem Mbar5_hM : ∀ r : (ZMod 5)[X], Irreducible r → r ∣ Mbar5
    → ¬ (r.natDegree = 1 ∨ r.natDegree = 2) := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  intro r _hr hdvd
  have hr0 : r.natDegree = 0 ∨ r.natDegree = 4 := by
    obtain ⟨c, hc⟩ := hdvd
    rcases Mbar5_irreducible.isUnit_or_isUnit hc with hu | hu
    · left
      obtain ⟨s, -, hsC⟩ := Polynomial.isUnit_iff.mp hu
      rw [← hsC]
      exact natDegree_C s
    · right
      obtain ⟨s, hsU, hsC⟩ := Polynomial.isUnit_iff.mp hu
      have hs0 : s ≠ 0 := by
        rintro rfl
        exact not_isUnit_zero hsU
      have hdeg := congrArg natDegree hc
      rw [← hsC, natDegree_mul_C hs0, Mbar5_natDegree] at hdeg
      exact hdeg.symm
  rintro (h1 | h2) <;> omega

/-- **`E(K)[3] = 0`.**  The only `3`-torsion point of `E(K)` is the
identity.  Stage 2a certificate: the `3`-primary companion of Stage
1's `E2_trivial`, proved by the `ψ₃` root-exclusion certificate
above.  Together with `E2_trivial` and `K6` it is the input to
`yK_not_torsion` (BSD_Stage2a_NonTorsion). -/
theorem E3_trivial (T : E143KPoints) (hT : (3 : ℕ) • T = 0) : T = 0 := by
  have h3 : (T + T) + T = 0 := by
    have h3' : (3 : ℕ) • T = (T + T) + T := by
      rw [show (3 : ℕ) • T = (2 : ℕ) • T + (1 : ℕ) • T from by
        rw [← add_nsmul], two_nsmul, one_nsmul]
    rwa [h3'] at hT
  cases T with
  | zero => rfl
  | some x y h =>
    have hcurve := E143K_equation h
    by_cases hy : y = WeierstrassCurve.Affine.negY E143K x y
    · have h20 : (Point.some _ _ h : E143KPoints) + Point.some _ _ h = 0 :=
        WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy
      simp only [h20, zero_add] at h3
      exact (WeierstrassCurve.Affine.Point.some_ne_zero _ h3).elim
    · have hQQ : (Point.some _ _ h : E143KPoints) + Point.some _ _ h
          = Point.some _ _ (WeierstrassCurve.Affine.nonsingular_add h h (fun hxy ↦ hy hxy.2)) :=
        WeierstrassCurve.Affine.Point.add_of_Y_ne hy
      rw [hQQ] at h3
      by_cases hx2 : WeierstrassCurve.Affine.addX E143K x x
            (WeierstrassCurve.Affine.slope E143K x x y y) = x
      · by_cases hy2 : WeierstrassCurve.Affine.addY E143K x x y
              (WeierstrassCurve.Affine.slope E143K x x y y)
            = WeierstrassCurve.Affine.negY E143K x y
        · -- The genuine case: `2T = -T`, so `x(2T) = x`, and the
          -- multiplied duplication formula gives `ψ₃(x) = 0` — excluded
          -- by the root machine at `p = 5`.
          have hpsi : aeval x T3poly = 0 := by
            rw [aeval_T3poly]
            have h := dup_x_mul hcurve hy
            rw [hx2] at h
            linear_combination h
          exact (no_root_in_K43 T3poly_ne_zero (by norm_num)
            (fun r hr hdvd => Mbar5_hM r hr (by
              rwa [Mpoly_T3poly_map] at hdvd)) x hpsi).elim
        · -- Here `2T = T` as points; cancellation gives `T = 0`,
          -- contradicting `some ≠ 0`.
          have hy2y : WeierstrassCurve.Affine.addY E143K x x y
                (WeierstrassCurve.Affine.slope E143K x x y y) = y :=
            WeierstrassCurve.Affine.Y_eq_of_Y_ne
              (WeierstrassCurve.Affine.nonsingular_add h h (fun hxy ↦ hy hxy.2)).1 h.1 hx2 hy2
          have h2T : (Point.some _ _ h : E143KPoints) + Point.some _ _ h
              = Point.some _ _ h := by
            rw [hQQ]
            exact some_eq_some_of_coords hx2 hy2y
          have hT0 : (Point.some _ _ h : E143KPoints) = 0 := by
            rw [← hQQ] at h3
            rw [h2T] at h3
            exact (h3.symm.trans h2T).symm
          exact (WeierstrassCurve.Affine.Point.some_ne_zero _ hT0).elim
      · rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx2] at h3
        exact (WeierstrassCurve.Affine.Point.some_ne_zero _ h3).elim

end Towers.BSD
