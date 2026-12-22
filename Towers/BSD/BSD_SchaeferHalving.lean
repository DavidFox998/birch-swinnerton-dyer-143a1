import Towers.BSD.BSD_SchaeferPhiKernel

namespace Towers.BSD

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-! # B-L1: halving over ℚ̄

Every `ℚ̄`-point of `E` is a double. The x-coordinate
of a halving is a root of the duplication quartic
`x⁴ + 2x² + 14x − 6 = x_P · (4x³ − 4x² − 4x − 7)`,
whose denominator factor is the 2-division cubic;
the denominator is nonzero at the root (resultant
1859 ≠ 0 against the numerator's derivative factor),
and the same-x finish flips the halving's sign in
the second case. Selmer-free; no hypotheses.
Model-internal. B-I1 OPEN. (KLG)/(GEN₂) OPEN both
directions; bypassed. No finiteness claim. -/

open Classical in
/-- **B-L1**: every point is a double. -/
theorem BSD_exists_two_nsmul_Q
    (P : BSD_E143Points BSD_KbarQ) :
    ∃ Q, 2 • Q = P := by
  by_cases hP0 : P = 0
  · subst hP0
    exact ⟨0, by simp⟩
  · obtain ⟨xP, yP, hPns, hPeq⟩ : ∃ x y, ∃ h :
        WeierstrassCurve.Affine.Nonsingular
          (BSD_E143.baseChange BSD_KbarQ) x y,
        P = WeierstrassCurve.Affine.Point.some x y h := by
      cases h : P with
      | zero => exact absurd h hP0
      | some x y hh => exact ⟨x, y, hh, rfl⟩
    subst hPeq
    obtain ⟨x, hx⟩ : ∃ x : BSD_KbarQ,
        x ^ 4 + 2 * x ^ 2 + 14 * x - 6
          = xP * (4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7) := by
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_root
        (Polynomial.X ^ 4 - Polynomial.C xP
          * (4 * Polynomial.X ^ 3 - 4 * Polynomial.X ^ 2
            - 4 * Polynomial.X - 7)
          + (2 * Polynomial.X ^ 2 + 14 * Polynomial.X - 6))
        (by
          have hdeg : (Polynomial.X ^ 4 - Polynomial.C xP
              * (4 * Polynomial.X ^ 3 - 4 * Polynomial.X ^ 2
                - 4 * Polynomial.X - 7)
              + (2 * Polynomial.X ^ 2 + 14 * Polynomial.X
                - 6)).degree = 4 := by compute_degree!
          rw [hdeg]; norm_num)
      refine ⟨x, ?_⟩
      have h := hx
      simp only [Polynomial.IsRoot, Polynomial.eval_add,
        Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_ofNat] at h
      linear_combination h
    obtain ⟨y, hy⟩ : ∃ y : BSD_KbarQ,
        y ^ 2 + y = x ^ 3 - x ^ 2 - x - 2 := by
      obtain ⟨y, hy⟩ := IsAlgClosed.exists_root
        (Polynomial.X ^ 2 + Polynomial.X
          - Polynomial.C (x ^ 3 - x ^ 2 - x - 2))
        (by
          have hdeg : (Polynomial.X ^ 2 + Polynomial.X
              - Polynomial.C (x ^ 3 - x ^ 2 - x - 2)).degree
              = 2 := by compute_degree!
          rw [hdeg]; norm_num)
      refine ⟨y, ?_⟩
      have h := hy
      simp only [Polynomial.IsRoot, Polynomial.eval_add,
        Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_ofNat] at h
      linear_combination h
    have h1 : (2 * y + 1) ^ 2
        = 4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7 := by
      linear_combination 4 * hy
    have hnum : (3 * x ^ 2 - 2 * x - 1) ^ 2
        + (1 - 2 * x) * (4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7)
        = x ^ 4 + 2 * x ^ 2 + 14 * x - 6 := by ring
    have hns : WeierstrassCurve.Affine.Nonsingular
        (BSD_E143.baseChange BSD_KbarQ) x y :=
      (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero BSD_E143_baseChange_delta_ne_zero_Q).mp (by
        rw [WeierstrassCurve.Affine.equation_iff]
        simp only [WeierstrassCurve.baseChange,
          WeierstrassCurve.map, BSD_E143, map_zero, map_one,
          map_neg, map_ofNat]
        linear_combination hy)
    have hden : 4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7 ≠ 0 := by
      intro hd
      have hq0 : x ^ 4 + 2 * x ^ 2 + 14 * x - 6 = 0 := by
        rw [hx, hd, mul_zero]
      have hsq : (3 * x ^ 2 - 2 * x - 1) ^ 2 = 0 := by
        linear_combination hnum + hq0 - (1 - 2 * x) * hd
      have hs : 3 * x ^ 2 - 2 * x - 1 = 0 :=
        (pow_eq_zero_iff (show (2 : ℕ) ≠ 0 by norm_num)).mp hsq
      have h1eq : (1 : BSD_KbarQ) = 0 := by
        linear_combination ((96 * x - 265) / 1859) * hd
          + ((-128 * x ^ 2) / 1859 + 36 * x / 169
            - 4 / 1859) * hs
      exact one_ne_zero h1eq
    have h2y : 2 * y + 1 ≠ 0 := by
      intro h
      apply hden
      rw [h] at h1
      simpa using h1.symm
    have hX : BSD_pointX_Q
        (2 • WeierstrassCurve.Affine.Point.some x y hns)
        = xP := by
      rw [two_nsmul, BSD_pointX_double_Q h2y]
      have h2 : ((3 * x ^ 2 - 2 * x - 1) / (2 * y + 1)) ^ 2
          + 1 - 2 * x
          = (x ^ 4 + 2 * x ^ 2 + 14 * x - 6)
            / (4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7) := by
        rw [div_pow, h1, ← hnum]
        rw [add_div, mul_div_cancel_right₀ _ hden]
        ring
      rw [h2, hx, mul_div_cancel_right₀ _ hden]
    have h2R : 2 • WeierstrassCurve.Affine.Point.some x y hns
        = WeierstrassCurve.Affine.Point.some xP yP hPns
        ∨ 2 • WeierstrassCurve.Affine.Point.some x y hns
        = -WeierstrassCurve.Affine.Point.some xP yP hPns := by
      cases h2 : (2 • WeierstrassCurve.Affine.Point.some
          x y hns) with
      | zero =>
        exfalso
        rw [two_nsmul] at h2
        have hroot := WeierstrassCurve.Affine.Point.isRoot_twoTorsionPolynomial_of_add_self hns h2
        rw [Polynomial.IsRoot.def, BSD_eval_twoTorsion_Q]
          at hroot
        exact hden hroot
      | some x2 y2 h2ns =>
        have hx2 : x2 = xP := by
          have hxx := hX
          rw [h2, BSD_pointX_some_Q] at hxx
          exact hxx
        have hx2' : xP = x2 := hx2.symm
        subst hx2'
        have eqP : yP ^ 2 + yP
            = xP ^ 3 - xP ^ 2 - xP - 2 := by
          have h := (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero BSD_E143_baseChange_delta_ne_zero_Q).mpr hPns
          rw [WeierstrassCurve.Affine.equation_iff] at h
          simp only [WeierstrassCurve.baseChange,
            WeierstrassCurve.map, BSD_E143, map_zero, map_one,
            map_neg, map_ofNat] at h
          linear_combination h
        have eq2 : y2 ^ 2 + y2
            = xP ^ 3 - xP ^ 2 - xP - 2 := by
          have h := (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero BSD_E143_baseChange_delta_ne_zero_Q).mpr h2ns
          rw [WeierstrassCurve.Affine.equation_iff] at h
          simp only [WeierstrassCurve.baseChange,
            WeierstrassCurve.map, BSD_E143, map_zero, map_one,
            map_neg, map_ofNat] at h
          linear_combination h
        have hfac : (y2 - yP) * (y2 + yP + 1) = 0 := by
          linear_combination eq2 - eqP
        rcases mul_eq_zero.mp hfac with h | h
        · left
          have hy2 : y2 = yP := by linear_combination h
          subst hy2
          rfl
        · right
          have hy2 : y2 = -yP - 1 := by linear_combination h
          subst hy2
          rw [WeierstrassCurve.Affine.Point.neg_some]
          congr 1
          simp only [WeierstrassCurve.Affine.negY,
            WeierstrassCurve.baseChange, WeierstrassCurve.map,
            BSD_E143, map_zero, map_one, map_neg, map_ofNat]
          ring
    rcases h2R with h | h
    · exact ⟨_, h⟩
    · refine ⟨-WeierstrassCurve.Affine.Point.some x y hns, ?_⟩
      rw [two_nsmul] at h ⊢
      rw [← neg_add, h, neg_neg]

end Towers.BSD
