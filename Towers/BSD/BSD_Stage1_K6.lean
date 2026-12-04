/-
# Stage 1, K6 certificate: `y_K ∉ 3E(K)` for `143a1` over `K = ℚ(√-43)`.

The tripling certificate (Angle 1 / Step 6 of the Kolyvagin scope).  If
`3Q = y_K` for some `Q = (x, y) ∈ E(K)`, then, writing `x₃` for the
`x`-coordinate of `3Q` computed by the two doubling/addition steps, the
identity `x₃ = 2` (the `x`-coordinate of `y_K`) forces, after clearing the
denominators `C₃ = (2y + 1)²` and `X_d = (x(2Q) - x)·C₃` (both nonzero),
the relation `5 · n(x - 1/3) · C₃ · X_d² = (3W_a - C₃·X_d²) · 5 · d(x - 1/3)`
between the two halves `n, d` of the short-form tripling rational function
`x(3Q) - 2 = n(x - 1/3) / d(x - 1/3)` of Step 6.  Cancelling the nonzero
factor `5 · C₃ · X_d²` gives `n(x - 1/3) = d(x - 1/3)`, hence
`P(x - 1/3) = 0` for the primitive tripling polynomial
`P = 3n - 5d` (as integer polynomials, `Ppoly = 3 • P₀` below).  But `P₀`
has no root in `K`: its monic transform `Mpoly P₀` reduces mod `2` to
`X⁹ + X⁸ + X³ + X² + 1`, and the explicit Bézout identity over `𝔽₂`

  `M̄ · 1 + (X⁵ + X⁴ + X² + X)(X⁴ - X) = 1`

shows `M̄` shares no factor with `X⁴ - X`, hence has no irreducible factor
of degree `1` or `2` over `𝔽₂` — so no element of the quadratic field `K`
can be a root of `P₀` (the `no_root_in_K43_of_bezout` machine).

All polynomial identities are exact integer/rational identities checked by
`ring` in `K43`; no `native_decide`, no axioms beyond the classical trio.
-/

import Mathlib
import Towers.BSD.BSD_Stage1_Machine
import Towers.BSD.BSD_Stage1_Points

open Polynomial WeierstrassCurve.Affine

namespace Towers.BSD

/-- The primitive tripling polynomial of `143a1` (Step 6): the primitive
part of `3·n - 5·d` for the short-form tripling function; leading
coefficient `19683 = 3⁹`.  A root of `P₀` at `x - 1/3` is what a point
`Q` with `3Q = y_K` would force. -/
noncomputable def P0z : ℤ[X] :=
  C 19683 * X ^ 9 - C 295245 * X ^ 8 + C 314928 * X ^ 7 + C 5651208 * X ^ 6
    + C 6145470 * X ^ 5 - C 3108456 * X ^ 4 - C 10870767 * X ^ 3
    - C 26543781 * X ^ 2 - C 14186232 * X - C 11947769

/-- `3 • n`, where `n` is the numerator of the short-form tripling
rational function `x(3Q) - 2 = n/d` (Step 6). -/
noncomputable def nR3poly : ℤ[X] :=
  C 59049 * X ^ 9 + C 944784 * X ^ 7 + C 12229704 * X ^ 6 + C 3149280 * X ^ 5
    - C 4076568 * X ^ 4 + C 8153379 * X ^ 3 - C 10870848 * X ^ 2
    - C 33499656 * X - C 35532267

/-- `5 • d`, where `d` is the denominator of the short-form tripling
rational function `x(3Q) - 2 = n/d` (Step 6). -/
noncomputable def dR5poly : ℤ[X] :=
  C 885735 * X ^ 8 - C 4723920 * X ^ 6 - C 15287130 * X ^ 5 + C 5248800 * X ^ 4
    + C 40765680 * X ^ 3 + C 68760495 * X ^ 2 + C 9059040 * X + C 311040

/-- The combination `3 • n - 5 • d`, equal to `3 • P₀`. -/
noncomputable def Ppoly : ℤ[X] :=
  C 59049 * X ^ 9 - C 885735 * X ^ 8 + C 944784 * X ^ 7 + C 16953624 * X ^ 6
    + C 18436410 * X ^ 5 - C 9325368 * X ^ 4 - C 32612301 * X ^ 3
    - C 79631343 * X ^ 2 - C 42558696 * X - C 35843307

theorem P0z_natDegree : P0z.natDegree = 9 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold P0z; compute_degree!
  · have h9 : P0z.coeff 9 = 19683 := by
      simp [P0z, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X]
    rw [h9]; norm_num

theorem P0z_leadingCoeff : P0z.leadingCoeff = 19683 := by
  rw [← coeff_natDegree, P0z_natDegree]
  simp [P0z, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X]

theorem P0z_ne_zero : P0z ≠ 0 := by
  intro h
  have h9 : P0z.coeff 9 = 19683 := by
    simp [P0z, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X]
  rw [h] at h9
  simp at h9

theorem nR3poly_natDegree_le : nR3poly.natDegree ≤ 9 := by
  unfold nR3poly; compute_degree!

theorem dR5poly_natDegree_le : dR5poly.natDegree ≤ 9 := by
  unfold dR5poly; compute_degree!

theorem Ppoly_natDegree_le : Ppoly.natDegree ≤ 9 := by
  unfold Ppoly; compute_degree!

theorem Ppoly_eq : Ppoly = nR3poly - dR5poly := by
  ext k
  rcases Nat.lt_or_ge k 10 with hk | hk
  · interval_cases k <;>
      simp [Ppoly, nR3poly, dR5poly, coeff_add, coeff_sub, coeff_C_mul,
        coeff_X_pow, coeff_X] <;> decide
  · have hP : Ppoly.coeff k = 0 :=
      coeff_eq_zero_of_natDegree_lt (by have := Ppoly_natDegree_le; omega)
    have h1 : nR3poly.coeff k = 0 :=
      coeff_eq_zero_of_natDegree_lt (by have := nR3poly_natDegree_le; omega)
    have h2 : dR5poly.coeff k = 0 :=
      coeff_eq_zero_of_natDegree_lt (by have := dR5poly_natDegree_le; omega)
    rw [hP, coeff_sub, h1, h2, sub_zero]

theorem Ppoly_eq3 : Ppoly = C 3 * P0z := by
  ext k
  rcases Nat.lt_or_ge k 10 with hk | hk
  · interval_cases k <;>
      simp [Ppoly, P0z, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow,
        coeff_X] <;> decide
  · have hP : Ppoly.coeff k = 0 :=
      coeff_eq_zero_of_natDegree_lt (by have := Ppoly_natDegree_le; omega)
    have hQ : (C 3 * P0z).coeff k = 0 := by
      rw [coeff_C_mul,
        coeff_eq_zero_of_natDegree_lt (by rw [P0z_natDegree]; omega), mul_zero]
    rw [hP, hQ]

/-- Evaluation of `3 • n` at a point of `K`, as a plain expression. -/
theorem aeval_nR3 (t : K43) : aeval t nR3poly
    = 59049 * t ^ 9 + 944784 * t ^ 7 + 12229704 * t ^ 6 + 3149280 * t ^ 5
      - 4076568 * t ^ 4 + 8153379 * t ^ 3 - 10870848 * t ^ 2
      - 33499656 * t - 35532267 := by
  simp [nR3poly, map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X,
    algebraMap_int_K43, map_ofNat]

/-- Evaluation of `5 • d` at a point of `K`, as a plain expression. -/
theorem aeval_dR5 (t : K43) : aeval t dR5poly
    = 885735 * t ^ 8 - 4723920 * t ^ 6 - 15287130 * t ^ 5 + 5248800 * t ^ 4
      + 40765680 * t ^ 3 + 68760495 * t ^ 2 + 9059040 * t + 311040 := by
  simp [dR5poly, map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X,
    algebraMap_int_K43, map_ofNat]

/-- The monic transform of `P₀` reduced mod `2` is `X⁹ + X⁸ + X³ + X² + 1`. -/
theorem Mpoly_P0z_map :
    (Mpoly P0z).map (Int.castRingHom (ZMod 2)) = X ^ 9 + X ^ 8 + X ^ 3 + X ^ 2 + 1 := by
  ext k
  rcases Nat.lt_or_ge k 10 with hk | hk
  · interval_cases k <;>
      rw [coeff_map, Mpoly_coeff, P0z_natDegree, P0z_leadingCoeff] <;>
      simp [P0z, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X,
        coeff_one] <;> decide
  · have hMk : (Mpoly P0z).coeff k = 0 := by
      rw [Mpoly_coeff, P0z_natDegree, P0z_leadingCoeff,
        if_neg (show ¬ k < 9 by omega), if_neg (show ¬ k = 9 by omega)]
      simp
    have hR : (X ^ 9 + X ^ 8 + X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]).coeff k = 0 :=
      coeff_eq_zero_of_natDegree_lt (by
        have hb : (X ^ 9 + X ^ 8 + X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]).natDegree ≤ 9 := by
          compute_degree!
        omega)
    rw [coeff_map, hMk, hR]
    simp

/-- The Bézout identity over `𝔽₂`: the reduction of the monic transform of
`P₀` is coprime to `X⁴ - X = X^(2²) - X`, so it has no irreducible factor
of degree `1` or `2` over `𝔽₂`. -/
theorem bezout_F2 :
    (1 : (ZMod 2)[X]) * (Mpoly P0z).map (Int.castRingHom (ZMod 2))
      + (X ^ 5 + X ^ 4 + X ^ 2 + X) * (X ^ (2 ^ 2) - X) = 1 := by
  rw [Mpoly_P0z_map]
  have h22 : (2 : ℕ) ^ 2 = 4 := rfl
  rw [h22]
  ext n
  rcases Nat.lt_or_ge n 10 with hn | hn
  · interval_cases n <;>
      simp [coeff_add, coeff_sub, coeff_mul, coeff_X_pow, coeff_X, coeff_one,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ, Finset.sum_range_succ] <;>
      decide
  · have hb : (1 * (X ^ 9 + X ^ 8 + X ^ 3 + X ^ 2 + 1)
        + (X ^ 5 + X ^ 4 + X ^ 2 + X) * (X ^ 4 - X) : (ZMod 2)[X]).natDegree ≤ 9 := by
      compute_degree!
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hb hn), coeff_one,
      if_neg (show n ≠ 0 by omega)]

/-- The scaled tripling identity in `K`: for `x` the `x`-coordinate of a
point of `E(K)`, with `C₃ = 4x³ - 4x² - 4x - 7`, `X_d` the denominator
factor below and `W_a` the numerator of `x(3Q)` in long form,

  `(3W_a - C₃·X_d²) · 5d(x - 1/3) = 5 · 3n(x - 1/3) · C₃ · X_d²`,

an exact polynomial identity (the Step 6 tripling relation, scaled by the
factors `3` and `5` used in `nR3poly`/`dR5poly`). -/
theorem key_identity (x : K43) :
    (3 * (4 * x ^ 12 - 4 * x ^ 11 + 44 * x ^ 10 + 585 * x ^ 9 - 2080 * x ^ 8
          + 1652 * x ^ 7 + 132 * x ^ 6 - 304 * x ^ 5 - 3550 * x ^ 4
          - 377 * x ^ 3 + 5200 * x ^ 2 + 5026 * x + 2989)
        - (4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7)
          * (-3 * x ^ 4 + 4 * x ^ 3 + 6 * x ^ 2 + 21 * x - 6) ^ 2)
      * aeval (x - 1 / 3) dR5poly
    = 5 * aeval (x - 1 / 3) nR3poly
      * ((4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7)
        * (-3 * x ^ 4 + 4 * x ^ 3 + 6 * x ^ 2 + 21 * x - 6) ^ 2) := by
  rw [aeval_nR3, aeval_dR5]
  ring

/-- The `x`-coordinate of `2Q + Q`, cleared of denominators: if `Q = (x, y)`
lies on `E`, `2Q = (x₂, y₂)` is given by the duplication formulas
(`hx2v`, `hy2v`), and `x₂ ≠ x`, then `x(2Q + Q) · (C₃ · X_d²) = W_a`,
where `C₃ = 4x³ - 4x² - 4x - 7`, `X_d = -3x⁴ + 4x³ + 6x² + 21x - 6` and
`W_a` is the long-form numerator of `x(3Q)`. -/
theorem trip_x_mul {x y x2 y2 : K43}
    (hcurve : y ^ 2 + y = x ^ 3 - x ^ 2 - x - 2)
    (hy : y ≠ WeierstrassCurve.Affine.negY E143K x y)
    (hx2v : x2 = (x ^ 4 + 2 * x ^ 2 + 14 * x - 6)
      / (4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7))
    (hy2v : y2 = ((x ^ 6 - 2 * x ^ 5 - 5 * x ^ 4 - 37 * x ^ 3 + 32 * x ^ 2
        - 17 * x - 27) - y * (4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7))
      / ((2 * y + 1) * (4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7)))
    (hx2 : x2 ≠ x) :
    WeierstrassCurve.Affine.addX E143K x2 x
        (WeierstrassCurve.Affine.slope E143K x2 x y2 y)
      * ((4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7)
        * (-3 * x ^ 4 + 4 * x ^ 3 + 6 * x ^ 2 + 21 * x - 6) ^ 2)
    = 4 * x ^ 12 - 4 * x ^ 11 + 44 * x ^ 10 + 585 * x ^ 9 - 2080 * x ^ 8
      + 1652 * x ^ 7 + 132 * x ^ 6 - 304 * x ^ 5 - 3550 * x ^ 4
      - 377 * x ^ 3 + 5200 * x ^ 2 + 5026 * x + 2989 := by
  have hD : (2 : K43) * y + 1 ≠ 0 := by
    intro h2
    apply hy
    rw [E143K_negY]
    linear_combination h2
  have hD2 : (2 * y + 1) ^ 2 = 4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7 :=
    sq_two_y_add_one hcurve
  have hC3 : (4 : K43) * x ^ 3 - 4 * x ^ 2 - 4 * x - 7 ≠ 0 := by
    rw [← hD2]
    exact pow_ne_zero 2 hD
  have hx2' : x2 * (4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7)
      = x ^ 4 + 2 * x ^ 2 + 14 * x - 6 := by
    rw [hx2v]
    exact div_mul_cancel₀ _ hC3
  have hXd : (-3 * x ^ 4 + 4 * x ^ 3 + 6 * x ^ 2 + 21 * x - 6)
      = (x2 - x) * (4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7) := by
    linear_combination -hx2'
  have hXd0 : (-3 * x ^ 4 + 4 * x ^ 3 + 6 * x ^ 2 + 21 * x - 6) ≠ 0 := by
    rw [hXd]
    exact mul_ne_zero (sub_ne_zero.mpr hx2) hC3
  have hx2d : x2 - x = (-3 * x ^ 4 + 4 * x ^ 3 + 6 * x ^ 2 + 21 * x - 6)
      / (4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7) := by
    rw [hXd, mul_div_cancel_right₀ _ hC3]
  have hYs : y * (2 * y + 1) = (2 * x ^ 3 - 2 * x ^ 2 - 2 * x - 4) - y := by
    linear_combination 2 * hcurve
  have hy2' : y2 * ((2 * y + 1) * (4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7))
      = (x ^ 6 - 2 * x ^ 5 - 5 * x ^ 4 - 37 * x ^ 3 + 32 * x ^ 2 - 17 * x - 27)
        - y * (4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7) := by
    rw [hy2v]
    exact div_mul_cancel₀ _ (mul_ne_zero hD hC3)
  have hy2d : y2 - y = (-7 * x ^ 6 + 14 * x ^ 5 + 3 * x ^ 4 - 23 * x ^ 3
        - 6 * x ^ 2 - 47 * x - 55)
      / ((2 * y + 1) * (4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7)) := by
    rw [eq_div_iff (mul_ne_zero hD hC3)]
    linear_combination hy2' - (4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7) * hYs
  have hL' : WeierstrassCurve.Affine.slope E143K x2 x y2 y
        * ((2 * y + 1) * (-3 * x ^ 4 + 4 * x ^ 3 + 6 * x ^ 2 + 21 * x - 6))
      = -7 * x ^ 6 + 14 * x ^ 5 + 3 * x ^ 4 - 23 * x ^ 3 - 6 * x ^ 2
        - 47 * x - 55 := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx2, hy2d, hx2d, div_div_div_eq]
    have hden : ((2 * y + 1) * (4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7))
          * (-3 * x ^ 4 + 4 * x ^ 3 + 6 * x ^ 2 + 21 * x - 6)
        = ((2 * y + 1) * (-3 * x ^ 4 + 4 * x ^ 3 + 6 * x ^ 2 + 21 * x - 6))
          * (4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7) := by ring
    rw [hden, mul_div_mul_right _ _ hC3, div_mul_cancel₀ _ (mul_ne_zero hD hXd0)]
  rw [E143K_addX]
  linear_combination
    (WeierstrassCurve.Affine.slope E143K x2 x y2 y
        * ((2 * y + 1) * (-3 * x ^ 4 + 4 * x ^ 3 + 6 * x ^ 2 + 21 * x - 6))
      + (-7 * x ^ 6 + 14 * x ^ 5 + 3 * x ^ 4 - 23 * x ^ 3 - 6 * x ^ 2
        - 47 * x - 55)) * hL'
    - (WeierstrassCurve.Affine.slope E143K x2 x y2 y ^ 2
        * (-3 * x ^ 4 + 4 * x ^ 3 + 6 * x ^ 2 + 21 * x - 6) ^ 2) * hD2
    - ((-3 * x ^ 4 + 4 * x ^ 3 + 6 * x ^ 2 + 21 * x - 6) ^ 2) * hx2'

set_option maxHeartbeats 400000 in
/-- **K6 certificate.** `y_K ∉ 3E(K)`: no point of `E(K)` triples to
`y_K = (2, 0)`.  This is the `3 ∤ m_K` input of Angle 1 (Step 6 of the
Kolyvagin scope), upgraded from COMPUTED to PROVED-in-Lean. -/
theorem K6 : ¬ ∃ Q : E143KPoints, (3 : ℕ) • Q = yK := by
  rintro ⟨Q, hQ⟩
  have h3 : (Q + Q) + Q = yK := by
    have h3' : (3 : ℕ) • Q = (Q + Q) + Q := by
      rw [show (3 : ℕ) • Q = (2 : ℕ) • Q + (1 : ℕ) • Q from by
        rw [← add_nsmul], two_nsmul, one_nsmul]
    rwa [h3'] at hQ
  cases Q with
  | zero => simp only [add_zero] at h3; exact yK_ne_zero h3.symm
  | some h =>
    rename_i x y
    have hcurve := E143K_equation h
    by_cases hy : y = WeierstrassCurve.Affine.negY E143K x y
    · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy] at h3
      change Point.some h = yK at h3
      obtain ⟨hx, hy0⟩ := coords_of_some_eq_yK h3
      rw [hx, hy0, E143K_negY] at hy
      norm_num at hy
    · have hD : (2 : K43) * y + 1 ≠ 0 := by
        intro h2
        apply hy
        rw [E143K_negY]
        linear_combination h2
      have hD2 : (2 * y + 1) ^ 2 = 4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7 :=
        sq_two_y_add_one hcurve
      have hC3 : (4 : K43) * x ^ 3 - 4 * x ^ 2 - 4 * x - 7 ≠ 0 := by
        rw [← hD2]
        exact pow_ne_zero 2 hD
      have hQQ : (Point.some h : E143KPoints) + Point.some h
          = Point.some (WeierstrassCurve.Affine.nonsingular_add h h (fun _ ↦ hy)) :=
        WeierstrassCurve.Affine.Point.add_of_Y_ne hy
      rw [hQQ] at h3
      by_cases hx2 : WeierstrassCurve.Affine.addX E143K x x
            (WeierstrassCurve.Affine.slope E143K x x y y) = x
      · by_cases hy2 : WeierstrassCurve.Affine.addY E143K x x y
              (WeierstrassCurve.Affine.slope E143K x x y y)
            = WeierstrassCurve.Affine.negY E143K x y
        · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hx2 hy2] at h3
          exact yK_ne_zero h3.symm
        · -- Here `2Q = Q` as points; then `X_d(x) = 0` and `Y₃(x) = 0`,
          -- contradicting the Bézout identity `U·X_d + V·Y₃ = 3455881`.
          have hy2y : WeierstrassCurve.Affine.addY E143K x x y
                (WeierstrassCurve.Affine.slope E143K x x y y) = y :=
            WeierstrassCurve.Affine.Y_eq_of_Y_ne
              (WeierstrassCurve.Affine.nonsingular_add h h (fun _ ↦ hy)).1 h.1 hx2 hy2
          have hxC : x * (4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7)
              = x ^ 4 + 2 * x ^ 2 + 14 * x - 6 := by
            have h := dup_x_mul hcurve hy
            rwa [hx2] at h
          have hXd0' : (-3 * x ^ 4 + 4 * x ^ 3 + 6 * x ^ 2 + 21 * x - 6) = 0 := by
            linear_combination -hxC
          have hY0 : (-7 * x ^ 6 + 14 * x ^ 5 + 3 * x ^ 4 - 23 * x ^ 3
              - 6 * x ^ 2 - 47 * x - 55) = 0 := by
            have hsub := sub_y_mul hcurve hy
            rw [hy2y] at hsub
            simpa using hsub.symm
          have hBezXY : (-13048 * x ^ 5 + 24136 * x ^ 4 + 3856 * x ^ 3
                - 22131 * x ^ 2 - 19862 * x - 138391)
              * (-3 * x ^ 4 + 4 * x ^ 3 + 6 * x ^ 2 + 21 * x - 6)
              + (5592 * x ^ 3 - 6616 * x ^ 2 - 9880 * x - 47737)
              * (-7 * x ^ 6 + 14 * x ^ 5 + 3 * x ^ 4 - 23 * x ^ 3 - 6 * x ^ 2
                - 47 * x - 55) = 3455881 := by ring
          rw [hXd0', hY0] at hBezXY
          simp only [mul_zero, add_zero] at hBezXY
          norm_num at hBezXY
      · -- The generic case: `x(3Q) = 2` forces `P₀(x - 1/3) = 0`.
        have hx2v : WeierstrassCurve.Affine.addX E143K x x
              (WeierstrassCurve.Affine.slope E143K x x y y)
            = (x ^ 4 + 2 * x ^ 2 + 14 * x - 6)
              / (4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7) := by
          rw [eq_div_iff hC3]
          exact dup_x_mul hcurve hy
        have hy2v : WeierstrassCurve.Affine.addY E143K x x y
              (WeierstrassCurve.Affine.slope E143K x x y y)
            = ((x ^ 6 - 2 * x ^ 5 - 5 * x ^ 4 - 37 * x ^ 3 + 32 * x ^ 2
                - 17 * x - 27) - y * (4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7))
              / ((2 * y + 1) * (4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7)) := by
          rw [eq_div_iff (mul_ne_zero hD hC3)]
          exact dup_y_mul hcurve hy
        rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx2] at h3
        obtain ⟨hx3, -⟩ := coords_of_some_eq_yK h3
        have hWa := trip_x_mul hcurve hy hx2v hy2v hx2
        rw [hx3] at hWa
        have hId := key_identity x
        have hsub : 3 * (4 * x ^ 12 - 4 * x ^ 11 + 44 * x ^ 10 + 585 * x ^ 9
              - 2080 * x ^ 8 + 1652 * x ^ 7 + 132 * x ^ 6 - 304 * x ^ 5
              - 3550 * x ^ 4 - 377 * x ^ 3 + 5200 * x ^ 2 + 5026 * x + 2989)
            - (4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7)
              * (-3 * x ^ 4 + 4 * x ^ 3 + 6 * x ^ 2 + 21 * x - 6) ^ 2
          = 5 * ((4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7)
              * (-3 * x ^ 4 + 4 * x ^ 3 + 6 * x ^ 2 + 21 * x - 6) ^ 2) := by
          linear_combination -3 * hWa
        rw [hsub] at hId
        have hne : (5 : K43) * ((4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7)
            * (-3 * x ^ 4 + 4 * x ^ 3 + 6 * x ^ 2 + 21 * x - 6) ^ 2) ≠ 0 :=
          mul_ne_zero (by norm_num) (mul_ne_zero hC3 (pow_ne_zero 2 (by
            rw [show (-3 * x ^ 4 + 4 * x ^ 3 + 6 * x ^ 2 + 21 * x - 6)
                = (WeierstrassCurve.Affine.addX E143K x x
                    (WeierstrassCurve.Affine.slope E143K x x y y) - x)
                  * (4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7) from by
              have hx2' : WeierstrassCurve.Affine.addX E143K x x
                    (WeierstrassCurve.Affine.slope E143K x x y y)
                  * (4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7)
                  = x ^ 4 + 2 * x ^ 2 + 14 * x - 6 := dup_x_mul hcurve hy
              linear_combination -hx2']
            exact mul_ne_zero (sub_ne_zero.mpr hx2) hC3)))
        have hEq : aeval (x - 1 / 3) dR5poly = aeval (x - 1 / 3) nR3poly := by
          apply mul_left_cancel₀ hne
          linear_combination hId
        have hP : aeval (x - 1 / 3) Ppoly = 0 := by
          rw [Ppoly_eq, map_sub, hEq]
          exact sub_self _
        have hP0 : aeval (x - 1 / 3) P0z = 0 := by
          have h3ne : ((3 : ℤ) : K43) ≠ 0 := by norm_num
          have hPP := hP
          rw [Ppoly_eq3, map_mul, aeval_C, algebraMap_int_K43] at hPP
          exact (mul_eq_zero.mp hPP).resolve_left h3ne
        exact no_root_in_K43_of_bezout P0z_ne_zero (by norm_num) 1
          (X ^ 5 + X ^ 4 + X ^ 2 + X) bezout_F2 _ hP0

end Towers.BSD
