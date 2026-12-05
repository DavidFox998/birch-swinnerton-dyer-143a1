import Mathlib
import Towers.BSD.BSD_Stage0_Grounded

/-!
# BSD_Stage1_Points — point-level certificates for Stage 1

Stage 1 of the GZ + Kolyvagin formalization plan (signed 2026-12-03).

Contents:
- coordinate normalizations for the curve `E143K` (143a1 over `K43`),
- the point `P0 = (4, 6)`,
- **K7**: the in-Lean identity `yK = -(2 • P0)`,
- the duplication closed forms (x- and y-coordinates of `2Q` in
  multiplied-out form), the raw input for the K6 tripling certificate
  and for the halving certificate.
-/

open WeierstrassCurve.Affine

namespace Towers.BSD

/-- Negation y-coordinate on 143a1: `negY x y = -y - 1`. -/
theorem E143K_negY (x y : K43) :
    WeierstrassCurve.Affine.negY E143K x y = -y - 1 := by
  simp only [WeierstrassCurve.Affine.negY, E143K]
  ring

/-- Addition x-coordinate on 143a1: `addX x₁ x₂ L = L² + 1 - x₁ - x₂`. -/
theorem E143K_addX (x₁ x₂ L : K43) :
    WeierstrassCurve.Affine.addX E143K x₁ x₂ L = L ^ 2 + 1 - x₁ - x₂ := by
  simp only [WeierstrassCurve.Affine.addX, E143K]
  ring

/-- Addition y-coordinate on 143a1:
`addY x₁ x₂ y₁ L = -(L * (addX x₁ x₂ L - x₁) + y₁) - 1`. -/
theorem E143K_addY (x₁ x₂ y₁ L : K43) :
    WeierstrassCurve.Affine.addY E143K x₁ x₂ y₁ L
      = -(L * (WeierstrassCurve.Affine.addX E143K x₁ x₂ L - x₁) + y₁) - 1 := by
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.negY, E143K]
  ring

/-- The Weierstrass equation of 143a1 in normalized form, extracted
from a nonsingularity hypothesis. -/
theorem E143K_equation {x y : K43}
    (h : WeierstrassCurve.Affine.Nonsingular E143K x y) :
    y ^ 2 + y = x ^ 3 - x ^ 2 - x - 2 := by
  have h1 := h.1
  rw [WeierstrassCurve.Affine.equation_iff'] at h1
  simp [E143K] at h1
  linear_combination h1

/-- Two affine points with equal coordinates are equal. -/
theorem some_eq_some_of_coords {x₁ y₁ x₂ y₂ : K43}
    {h₁ : WeierstrassCurve.Affine.Nonsingular E143K x₁ y₁}
    {h₂ : WeierstrassCurve.Affine.Nonsingular E143K x₂ y₂}
    (hx : x₁ = x₂) (hy : y₁ = y₂) :
    (Point.some _ _ h₁ : E143KPoints) = Point.some _ _ h₂ := by
  cases hx
  cases hy
  rfl

/-- Coordinates of a point equal to `yK` are `(2, 0)`. -/
theorem coords_of_some_eq_yK {x y : K43}
    {h : WeierstrassCurve.Affine.Nonsingular E143K x y}
    (heq : Point.some _ _ h = yK) : x = 2 ∧ y = 0 := by
  obtain ⟨_, hyK⟩ := (show ∃ h : WeierstrassCurve.Affine.Nonsingular E143K 2 0,
    yK = Point.some _ _ h from ⟨_, rfl⟩)
  rw [hyK] at heq
  cases heq
  exact ⟨rfl, rfl⟩

/-- Nonsingularity of `(4, 6)` on 143a1: the equation is `42 = 42`, and
`2y + a₁x + a₃ = 13 ≠ 0`. -/
noncomputable def P0_proof : WeierstrassCurve.Affine.Nonsingular E143K 4 6 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  refine ⟨?_, Or.inr ?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff']
    norm_num [E143K]
  · norm_num [E143K]

/-- The point `P₀ = (4, 6) ∈ E(K)` of the Angle 1 inventory. -/
noncomputable def P0 : E143KPoints := Point.some _ _ P0_proof

theorem P0_ne_zero : P0 ≠ 0 :=
  Point.some_ne_zero P0_proof

/-- Coordinates of a point equal to `P0` are `(4, 6)`. -/
theorem coords_of_some_eq_P0 {x y : K43}
    {h : WeierstrassCurve.Affine.Nonsingular E143K x y}
    (heq : Point.some _ _ h = P0) : x = 4 ∧ y = 6 := by
  obtain ⟨_, hP⟩ := (show ∃ h : WeierstrassCurve.Affine.Nonsingular E143K 4 6,
    P0 = Point.some _ _ h from ⟨_, rfl⟩)
  rw [hP] at heq
  cases heq
  exact ⟨rfl, rfl⟩

/-- **K7** (Stage 1 certificate): `y_K = -2 · (4, 6)` as an in-Lean
identity in `E(K)`. The doubling slope at `(4, 6)` is `3`, and
`2 · (4, 6) = (2, -1) = -(2, 0)`. -/
theorem K7 : yK = -(2 • P0) := by
  have hP0ne : (6 : K43) ≠ WeierstrassCurve.Affine.negY E143K 4 6 := by
    rw [E143K_negY]
    norm_num
  have hL : WeierstrassCurve.Affine.slope E143K 4 4 6 6 = 3 := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hP0ne, E143K_negY]
    have hnum : 3 * (4 : K43) ^ 2 + 2 * E143K.a₂ * 4 + E143K.a₄ - E143K.a₁ * 6
        = 39 := by
      show 3 * (4 : K43) ^ 2 + 2 * (-1) * 4 + (-1) - 0 * 6 = 39
      norm_num
    have hden : (6 : K43) - (-6 - 1) = 13 := by norm_num
    rw [hnum, hden, div_eq_iff (by norm_num : (13 : K43) ≠ 0)]
    norm_num
  have h2 : (2 : ℕ) • P0 = -yK := by
    rw [two_nsmul]
    show Point.some _ _ P0_proof + Point.some _ _ P0_proof = -yK
    rw [Point.add_of_Y_ne hP0ne]
    obtain ⟨_, hyK⟩ := (show ∃ h : WeierstrassCurve.Affine.Nonsingular E143K 2 0,
      yK = Point.some _ _ h from ⟨_, rfl⟩)
    rw [hyK, Point.neg_some]
    apply some_eq_some_of_coords
    · rw [hL, E143K_addX]
      norm_num
    · rw [hL, E143K_addY, E143K_addX, E143K_negY]
      norm_num
  rw [h2, neg_neg]

/-- The slope of the doubling tangent at a point of 143a1, in closed
form (for `y ≠ negY x y`, i.e. `2y + 1 ≠ 0`). -/
theorem E143K_slope_self {x y : K43}
    (hy : y ≠ WeierstrassCurve.Affine.negY E143K x y) :
    WeierstrassCurve.Affine.slope E143K x x y y
      = (3 * x ^ 2 - 2 * x - 1) / (2 * y + 1) := by
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy, E143K_negY]
  congr 1
  · show 3 * x ^ 2 + 2 * (-1 : K43) * x + (-1) - 0 * y = 3 * x ^ 2 - 2 * x - 1
    ring
  · ring

/-- `(2y + 1)²` on the curve is the cubic `4x³ - 4x² - 4x - 7`
(this is the 2-division polynomial `ψ₂²` of 143a1, up to the factor
conventions of the long Weierstrass form). -/
theorem sq_two_y_add_one {x y : K43}
    (hcurve : y ^ 2 + y = x ^ 3 - x ^ 2 - x - 2) :
    (2 * y + 1) ^ 2 = 4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7 := by
  linear_combination 4 * hcurve

/-- **Duplication, x-coordinate (multiplied form).** For a point
`(x, y)` on 143a1 with `2y + 1 ≠ 0`, the x-coordinate `x₂` of `2(x, y)`
satisfies `x₂ · (4x³ - 4x² - 4x - 7) = x⁴ + 2x² + 14x - 6`. -/
theorem dup_x_mul {x y : K43}
    (hcurve : y ^ 2 + y = x ^ 3 - x ^ 2 - x - 2)
    (hy : y ≠ WeierstrassCurve.Affine.negY E143K x y) :
    WeierstrassCurve.Affine.addX E143K x x
        (WeierstrassCurve.Affine.slope E143K x x y y)
      * (4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7)
      = x ^ 4 + 2 * x ^ 2 + 14 * x - 6 := by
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
  have hN : (3 * x ^ 2 - 2 * x - 1) ^ 2
      + (1 - x - x) * (4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7)
      = x ^ 4 + 2 * x ^ 2 + 14 * x - 6 := by ring
  have hdiv : (3 * x ^ 2 - 2 * x - 1) ^ 2 / (4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7)
      + 1 - x - x
      = (x ^ 4 + 2 * x ^ 2 + 14 * x - 6) / (4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7) := by
    rw [eq_div_iff hC3, sub_mul, sub_mul, add_mul,
      div_mul_cancel₀ _ hC3]
    linear_combination hN
  rw [E143K_slope_self hy, E143K_addX, div_pow, hD2, hdiv,
    div_mul_cancel₀ _ hC3]

/-- **Duplication, y-coordinate (multiplied form).** For a point
`(x, y)` on 143a1 with `2y + 1 ≠ 0`, the y-coordinate `y₂` of `2(x, y)`
satisfies
`y₂ · ((2y + 1)(4x³ - 4x² - 4x - 7))`
`= (x⁶ - 2x⁵ - 5x⁴ - 37x³ + 32x² - 17x - 27) - y · (4x³ - 4x² - 4x - 7)`. -/
theorem dup_y_mul {x y : K43}
    (hcurve : y ^ 2 + y = x ^ 3 - x ^ 2 - x - 2)
    (hy : y ≠ WeierstrassCurve.Affine.negY E143K x y) :
    WeierstrassCurve.Affine.addY E143K x x y
        (WeierstrassCurve.Affine.slope E143K x x y y)
      * ((2 * y + 1) * (4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7))
      = (x ^ 6 - 2 * x ^ 5 - 5 * x ^ 4 - 37 * x ^ 3 + 32 * x ^ 2 - 17 * x - 27)
        - y * (4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7) := by
  have hD : (2 : K43) * y + 1 ≠ 0 := by
    intro h2
    apply hy
    rw [E143K_negY]
    linear_combination h2
  have hL2 : WeierstrassCurve.Affine.slope E143K x x y y * (2 * y + 1)
      = 3 * x ^ 2 - 2 * x - 1 := by
    rw [E143K_slope_self hy]
    exact div_mul_cancel₀ _ hD
  have hXd : (WeierstrassCurve.Affine.addX E143K x x
        (WeierstrassCurve.Affine.slope E143K x x y y) - x)
      * (4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7)
      = -3 * x ^ 4 + 4 * x ^ 3 + 6 * x ^ 2 + 21 * x - 6 := by
    have h := dup_x_mul hcurve hy
    linear_combination h
  have hYr : (y + 1) * (2 * y + 1)
      = (2 * x ^ 3 - 2 * x ^ 2 - 2 * x - 3) + y := by
    linear_combination 2 * hcurve
  rw [E143K_addY]
  linear_combination
    -(-3 * x ^ 4 + 4 * x ^ 3 + 6 * x ^ 2 + 21 * x - 6) * hL2
    - (WeierstrassCurve.Affine.slope E143K x x y y * (2 * y + 1)) * hXd
    - (4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7) * hYr

/-- **Duplication, y-difference (multiplied form).** With the same
hypotheses, `(y₂ - y) · ((2y + 1)(4x³ - 4x² - 4x - 7))` is the explicit
polynomial `-7x⁶ + 14x⁵ + 3x⁴ - 23x³ - 6x² - 47x - 55` in `x` alone
(the `y`-terms cancel identically on the curve). -/
theorem sub_y_mul {x y : K43}
    (hcurve : y ^ 2 + y = x ^ 3 - x ^ 2 - x - 2)
    (hy : y ≠ WeierstrassCurve.Affine.negY E143K x y) :
    (WeierstrassCurve.Affine.addY E143K x x y
        (WeierstrassCurve.Affine.slope E143K x x y y) - y)
      * ((2 * y + 1) * (4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7))
      = -7 * x ^ 6 + 14 * x ^ 5 + 3 * x ^ 4 - 23 * x ^ 3 - 6 * x ^ 2
        - 47 * x - 55 := by
  have hYs : y * (2 * y + 1) = (2 * x ^ 3 - 2 * x ^ 2 - 2 * x - 4) - y := by
    linear_combination 2 * hcurve
  have h := dup_y_mul hcurve hy
  linear_combination h - (4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7) * hYs

end Towers.BSD
