import Towers.BSD.BSD_HMW_Step2a_FixedPoints
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula

/-!
# BSD_HMW_Step2a_Halving — K3 sprint, Item 2b: every E(K̄)-point is halvable

Sprint: K3 (David's word 2026-12-29). Multiplication by 2 on the
point group of E over the algebraic closure `BSD_Kbar43` is
surjective: every point has a half. The proof is the duplication
formula read backwards. For a target point with affine
coordinates `(x₀, y₀)`, a half `Q = (x₁, y₁)` must satisfy the
single-variable equation `F(x₁) = 0`, where
`F(X) = (X⁴ − b₄X² − 2b₆X − b₈) − x₀·(4X³ + b₂X² + 2b₄X + b₆)`
is the numerator-minus-x₀·denominator of Mathlib's duplication
formula `Affine.addX_self_of_Y_ne` (both polynomials are in `x`
alone, and the denominator polynomial is `(2y + a₁x + a₃)²` on
the curve, by `Affine.den_duplication_eq`). `F` is monic of
degree 4, so it has a root `x₁` in the algebraic closure; the
curve equation at `x₁` is a quadratic in `y` whose discriminant
is the denominator value, a square in `K̄`, giving `y₁`. The
denominator does not vanish at the constructed point: if it
did, `F(x₁) = 0` would force the numerator to vanish too,
contradicting Mathlib's
`den_duplication_ne_zero_or_num_duplication_ne_zero` at the
(nonsingular, since `Δ ≠ 0`) constructed point. Hence `2Q` has
x-coordinate `x₀` by the duplication formula, so `2Q = ±P` by
the x-coordinate classification of points (`Point.X_eq_iff`),
and `2(−Q) = −(2Q)` settles the sign. The point at infinity is
`2 · 0`. Together with Item 2a's identification this says the
⊤-fixed points of E(K̄) — the model's global Kummer domain —
are all halvable, which is Item 2c's input.
-/

namespace Towers.BSD

open Polynomial WeierstrassCurve

/-- The curve of this module: E base-changed to `K̄`. -/
noncomputable abbrev BSD_Ebar : WeierstrassCurve.Affine BSD_Kbar43 :=
  BSD_E143.baseChange BSD_Kbar43

namespace Halving

/-- The numerator polynomial of the duplication formula, in the
    x-coordinate alone: `X⁴ − b₄X² − 2b₆X − b₈`. -/
noncomputable abbrev numPoly : BSD_Kbar43[X] :=
  X ^ 4 - C BSD_Ebar.b₄ * X ^ 2 - C (2 * BSD_Ebar.b₆) * X - C BSD_Ebar.b₈

/-- The denominator polynomial of the duplication formula, in
    the x-coordinate alone: `4X³ + b₂X² + 2b₄X + b₆`. On the
    curve it equals `(2y + a₁x + a₃)²`. -/
noncomputable abbrev denPoly : BSD_Kbar43[X] :=
  C 4 * X ^ 3 + C BSD_Ebar.b₂ * X ^ 2 + C (2 * BSD_Ebar.b₄) * X + C BSD_Ebar.b₆

/-- The halving polynomial for a target x-coordinate `x₀`:
    a root `x₁` of it is the x-coordinate of a half of any point
    over `x₀`. -/
noncomputable abbrev F (x₀ : BSD_Kbar43) : BSD_Kbar43[X] :=
  numPoly - C x₀ * denPoly

theorem eval_numPoly (x : BSD_Kbar43) :
    numPoly.eval x = x ^ 4 - BSD_Ebar.b₄ * x ^ 2 - 2 * BSD_Ebar.b₆ * x - BSD_Ebar.b₈ := by
  simp [numPoly]

theorem eval_denPoly (x : BSD_Kbar43) :
    denPoly.eval x = 4 * x ^ 3 + BSD_Ebar.b₂ * x ^ 2 + 2 * BSD_Ebar.b₄ * x + BSD_Ebar.b₆ := by
  simp [denPoly]

theorem eval_F (x₀ x : BSD_Kbar43) :
    (F x₀).eval x = (x ^ 4 - BSD_Ebar.b₄ * x ^ 2 - 2 * BSD_Ebar.b₆ * x - BSD_Ebar.b₈)
      - x₀ * (4 * x ^ 3 + BSD_Ebar.b₂ * x ^ 2 + 2 * BSD_Ebar.b₄ * x + BSD_Ebar.b₆) := by
  simp [F, eval_numPoly, eval_denPoly]

theorem degree_F (x₀ : BSD_Kbar43) : (F x₀).degree = 4 := by
  have h1 : (numPoly : BSD_Kbar43[X]).degree = 4 := by
    show (X ^ 4 - C BSD_Ebar.b₄ * X ^ 2 - C (2 * BSD_Ebar.b₆) * X
      - C BSD_Ebar.b₈ : BSD_Kbar43[X]).degree = 4
    compute_degree!
  have h2 : (C x₀ * denPoly : BSD_Kbar43[X]).degree ≤ 3 := by
    refine degree_le_of_natDegree_le ?_
    refine le_trans (natDegree_C_mul_le _ _) ?_
    show (C 4 * X ^ 3 + C BSD_Ebar.b₂ * X ^ 2 + C (2 * BSD_Ebar.b₄) * X
      + C BSD_Ebar.b₆ : BSD_Kbar43[X]).natDegree ≤ 3
    compute_degree!
  have h2' : (C x₀ * denPoly : BSD_Kbar43[X]).degree < numPoly.degree := by
    rw [h1]
    exact lt_of_le_of_lt h2 (by exact_mod_cast (show (3 : ℕ) < 4 by norm_num))
  exact (degree_sub_eq_left_of_degree_lt h2').trans h1

theorem monic_F (x₀ : BSD_Kbar43) : (F x₀).Monic := by
  have hle : (F x₀).natDegree ≤ 4 := by
    refine le_trans (natDegree_sub_le numPoly (C x₀ * denPoly)) ?_
    refine max_le ?_ ?_
    · show (X ^ 4 - C BSD_Ebar.b₄ * X ^ 2 - C (2 * BSD_Ebar.b₆) * X
        - C BSD_Ebar.b₈ : BSD_Kbar43[X]).natDegree ≤ 4
      compute_degree!
    · refine le_trans (natDegree_C_mul_le _ _) ?_
      show (C 4 * X ^ 3 + C BSD_Ebar.b₂ * X ^ 2 + C (2 * BSD_Ebar.b₄) * X
        + C BSD_Ebar.b₆ : BSD_Kbar43[X]).natDegree ≤ 4
      compute_degree!
  have hcoeff : (F x₀).coeff 4 = 1 := by
    rw [coeff_sub]
    have h1 : numPoly.coeff 4 = 1 := by
      show (X ^ 4 - C BSD_Ebar.b₄ * X ^ 2 - C (2 * BSD_Ebar.b₆) * X
        - C BSD_Ebar.b₈ : BSD_Kbar43[X]).coeff 4 = 1
      simp [coeff_X_pow]
    have h2 : (C x₀ * denPoly).coeff 4 = 0 := by
      refine coeff_eq_zero_of_natDegree_lt ?_
      have hd : (C x₀ * denPoly).natDegree ≤ 3 :=
        le_trans (natDegree_C_mul_le _ _) (by
          show (C 4 * X ^ 3 + C BSD_Ebar.b₂ * X ^ 2 + C (2 * BSD_Ebar.b₄) * X
            + C BSD_Ebar.b₆ : BSD_Kbar43[X]).natDegree ≤ 3
          compute_degree!)
      exact lt_of_le_of_lt hd (by norm_num)
    rw [h1, h2, sub_zero]
  exact monic_of_natDegree_le_of_coeff_eq_one 4 hle hcoeff

theorem F_ne_zero (x₀ : BSD_Kbar43) : F x₀ ≠ 0 :=
  (monic_F x₀).ne_zero

/-- A root of the halving polynomial at `x₀`. -/
theorem exists_root_F (x₀ : BSD_Kbar43) :
    ∃ x₁ : BSD_Kbar43, (F x₀).IsRoot x₁ :=
  IsAlgClosed.exists_root (F x₀)
    (by rw [degree_F]; exact_mod_cast (show (4 : ℕ) ≠ 0 by norm_num))

/-- The discriminant of E over `K̄` is nonzero: it is the image
    of `Δ(E/ℚ) = −1859` under `algebraMap`. -/
theorem delta_ne_zero : BSD_Ebar.Δ ≠ 0 := by
  have hQ : BSD_E143.Δ ≠ 0 := by
    show (⟨0, -1, 1, -1, -2⟩ : WeierstrassCurve ℚ).Δ ≠ 0
    norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  have hmap : BSD_Ebar.Δ = algebraMap ℚ BSD_Kbar43 BSD_E143.Δ := by
    show (BSD_E143.map (algebraMap ℚ BSD_Kbar43)).Δ = _
    rw [WeierstrassCurve.map_Δ]
  rw [hmap]
  intro h
  exact hQ ((algebraMap ℚ BSD_Kbar43).injective
    (show algebraMap ℚ BSD_Kbar43 BSD_E143.Δ = algebraMap ℚ BSD_Kbar43 0 by
      rw [h, map_zero]))

/-- The curve equation at `x₁`, as a quadratic in `y`, has a
    root: its discriminant is the denominator value at `x₁`,
    a square in `K̄`. -/
theorem exists_y (x₁ : BSD_Kbar43) :
    ∃ y₁ : BSD_Kbar43, BSD_Ebar.Equation x₁ y₁ := by
  obtain ⟨s, hs⟩ := (isSquare_iff_exists_sq _).mp
    (IsAlgClosed.isSquare (denPoly.eval x₁))
  refine ⟨(s - (BSD_Ebar.a₁ * x₁ + BSD_Ebar.a₃)) / 2, ?_⟩
  have hs2 : s ^ 2 = 4 * x₁ ^ 3 + BSD_Ebar.b₂ * x₁ ^ 2
      + 2 * BSD_Ebar.b₄ * x₁ + BSD_Ebar.b₆ := by
    rw [← hs, eval_denPoly]
  rw [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] at hs2
  rw [Affine.equation_iff]
  linear_combination hs2 / 4

end Halving

open Halving in
open Classical in
/-- **Item 2b — halvability on E(K̄)**: multiplication by 2 on
    the point group of E over `BSD_Kbar43` is surjective. -/
theorem BSD_two_surjective :
    Function.Surjective (fun P : BSD_E143Points BSD_Kbar43 => 2 • P) := by
  intro P
  cases P with
  | zero =>
    refine ⟨0, ?_⟩
    show (2 : ℕ) • (0 : BSD_E143Points BSD_Kbar43) =
      WeierstrassCurve.Affine.Point.zero
    rw [two_nsmul, add_zero]
    exact Affine.Point.zero_def
  | some x₀ y₀ h₀ =>
    obtain ⟨x₁, hx₁⟩ := exists_root_F x₀
    have hF : (x₁ ^ 4 - BSD_Ebar.b₄ * x₁ ^ 2 - 2 * BSD_Ebar.b₆ * x₁ - BSD_Ebar.b₈)
        - x₀ * (4 * x₁ ^ 3 + BSD_Ebar.b₂ * x₁ ^ 2 + 2 * BSD_Ebar.b₄ * x₁
          + BSD_Ebar.b₆) = 0 := by
      have h := Polynomial.IsRoot.def.mp hx₁
      rwa [eval_F] at h
    obtain ⟨y₁, hy₁⟩ := exists_y x₁
    have hns₁ : BSD_Ebar.Nonsingular x₁ y₁ :=
      (Affine.equation_iff_nonsingular_of_Δ_ne_zero delta_ne_zero).mp hy₁
    have hden : (4 * x₁ ^ 3 + BSD_Ebar.b₂ * x₁ ^ 2 + 2 * BSD_Ebar.b₄ * x₁
        + BSD_Ebar.b₆) ≠ 0 := by
      intro hd
      have hnum0 : (x₁ ^ 4 - BSD_Ebar.b₄ * x₁ ^ 2 - 2 * BSD_Ebar.b₆ * x₁
          - BSD_Ebar.b₈) = 0 := by
        rw [hd, mul_zero, sub_zero] at hF
        exact hF
      rcases Affine.den_duplication_ne_zero_or_num_duplication_ne_zero hns₁ with h | h
      · exact h hd
      · exact h hnum0
    have hyne : y₁ ≠ BSD_Ebar.negY x₁ y₁ := by
      intro hy
      exact hden ((Affine.den_duplication_eq_zero_iff hy₁).mpr hy)
    have hX : BSD_Ebar.addX x₁ x₁ (BSD_Ebar.slope x₁ x₁ y₁ y₁) = x₀ := by
      rw [Affine.addX_self_of_Y_ne hy₁ hyne]
      have hnum : (x₁ ^ 4 - BSD_Ebar.b₄ * x₁ ^ 2 - 2 * BSD_Ebar.b₆ * x₁ - BSD_Ebar.b₈)
          = x₀ * (4 * x₁ ^ 3 + BSD_Ebar.b₂ * x₁ ^ 2 + 2 * BSD_Ebar.b₄ * x₁
            + BSD_Ebar.b₆) :=
        sub_eq_zero.mp hF
      rw [hnum]
      exact mul_div_cancel_right₀ x₀ hden
    have hdisj := (Affine.Point.X_eq_iff
      (h₁ := Affine.nonsingular_add hns₁ hns₁ (fun hxy => hyne hxy.2))
      (h₂ := h₀)).mp hX
    have h2 : (2 : ℕ) • Affine.Point.some x₁ y₁ hns₁
        = Affine.Point.some (BSD_Ebar.addX x₁ x₁ (BSD_Ebar.slope x₁ x₁ y₁ y₁))
            (BSD_Ebar.addY x₁ x₁ y₁ (BSD_Ebar.slope x₁ x₁ y₁ y₁))
            (Affine.nonsingular_add hns₁ hns₁ (fun hxy => hyne hxy.2)) := by
      rw [two_nsmul]
      exact Affine.Point.add_self_of_Y_ne hyne
    rcases hdisj with hcase | hcase
    · exact ⟨Affine.Point.some x₁ y₁ hns₁, h2.trans hcase⟩
    · refine ⟨-Affine.Point.some x₁ y₁ hns₁, ?_⟩
      have hneg : (2 : ℕ) • (-Affine.Point.some x₁ y₁ hns₁)
          = -((2 : ℕ) • Affine.Point.some x₁ y₁ hns₁) := by
        rw [two_nsmul, two_nsmul, ← neg_add]
      show (2 : ℕ) • (-Affine.Point.some x₁ y₁ hns₁) =
        Affine.Point.some x₀ y₀ h₀
      rw [hneg, h2, hcase, neg_neg]

end Towers.BSD
