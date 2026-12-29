import Towers.BSD.BSD_SchaeferPhiCont

namespace Towers.BSD

open Polynomial TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-! # C1-3b1: stage 1 of the compatibility — point API and
the h-function machinery

First brick of the severed C1-3b (severance ruled
2026-12-21, option (b)). Contents: the §4 point-addition
API over `BSD_KbarQ` and the square identity
`BSD_hfun_sq_Q` for `h(e, X) = X² − (e/2)X + (1 + e/2 −
e²/8)` — the components of the explicit square root `β`
of `4x(P) − θ` are `2h(e, x_Q)/(2y_Q + 1)`; the
auxiliaries `BSD_root_cube_eq_Q`, `BSD_pointEquation_Q`,
`BSD_two_pointY_add_one_ne_zero_Q`; and the discharge
machinery for the sign identity: the hλ-glue
`BSD_hfun_glue_Q` and the cleared-numerator forms
`BSD_hfun_numD_Q` / `BSD_hfun_numU_Q`.

Compatibility NOT in this brick: `Φ_cont ∘
kummerClassGlobal = δ_alg` is owed at C1-3c, which
consumes this file (ratio lemma, β unit, cocycle
equality, continuity, assembly). It was owed, not
claimed, at C1-3, and is not claimed here.

Certificate correction (2026-12-21): the ceiling-600
session's banked cofactors CD0/AD0 certified a reduced
polynomial — its script took the cleared numerator from
sympy's `together()`, which returns lowest terms and
cancelled a common factor. The superseded CD0/AD0 were
never used in any landed proof. True numerators by
canonical elimination: R_D (72 terms), R_U (144 terms);
regenerated certificates in certs2.txt, sha256
4ff18286…, every division check exactly 0 (CD0′/AD0′
20/16 terms; DU′/CU′/AU′ 26/14/14). The glue and
numerator lemmas below are stated against the true
numerators and were probe-verified green before landing
(glue-probe.lean, sha256 4c6b8a43…).

Honesty lines. Model-internal, continuous part, global
classes. B-I1 OPEN, standard-form identification owed.
(KLG)/(GEN₂) OPEN both directions; bypassed. ker δ_Fix
contains [−11]; uniqueness only inside ker(N), R2(i) form
exact. δ_Fix injectivity FALSE, never stated. Φ_cont
surjective onto ker(N): NOT claimed. Missing arrows: 1,
Φ-kernel inclusion at B-L4. Pricing lesson recorded:
proof-body estimates in this file family are multiplied
by ~1.6 for statements/docs/glue before a ceiling is
set. No finiteness / Sel² = 0 / Ш[2] = 0 claim. -/


open Classical in
/-- x-coordinate of a sum with distinct x-coordinates. -/
theorem BSD_pointX_add_of_X_ne_Q {x₁ y₁ x₂ y₂ : BSD_KbarQ}
    {h₁ : WeierstrassCurve.Affine.Nonsingular
      (BSD_E143.baseChange BSD_KbarQ) x₁ y₁}
    {h₂ : WeierstrassCurve.Affine.Nonsingular
      (BSD_E143.baseChange BSD_KbarQ) x₂ y₂}
    (hx : x₁ ≠ x₂) :
    BSD_pointX_Q (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁
      + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)
      = ((y₁ - y₂) / (x₁ - x₂)) ^ 2 + 1 - x₁ - x₂ := by
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  show WeierstrassCurve.Affine.addX
      (BSD_E143.baseChange BSD_KbarQ) x₁ x₂
      (WeierstrassCurve.Affine.slope
        (BSD_E143.baseChange BSD_KbarQ) x₁ x₂ y₁ y₂) = _
  rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
  simp only [WeierstrassCurve.Affine.addX,
    WeierstrassCurve.baseChange, WeierstrassCurve.map,
    BSD_E143, map_zero, map_one, map_neg, map_ofNat]
  ring

open Classical in
/-- y-coordinate of a sum with distinct x-coordinates. -/
theorem BSD_pointY_add_of_X_ne_Q {x₁ y₁ x₂ y₂ : BSD_KbarQ}
    {h₁ : WeierstrassCurve.Affine.Nonsingular
      (BSD_E143.baseChange BSD_KbarQ) x₁ y₁}
    {h₂ : WeierstrassCurve.Affine.Nonsingular
      (BSD_E143.baseChange BSD_KbarQ) x₂ y₂}
    (hx : x₁ ≠ x₂) :
    BSD_pointY_Q (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁
      + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)
      = ((y₁ - y₂) / (x₁ - x₂))
        * (x₁ - (((y₁ - y₂) / (x₁ - x₂)) ^ 2 + 1 - x₁ - x₂))
        - y₁ - 1 := by
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  show WeierstrassCurve.Affine.addY
      (BSD_E143.baseChange BSD_KbarQ) x₁ x₂ y₁
      (WeierstrassCurve.Affine.slope
        (BSD_E143.baseChange BSD_KbarQ) x₁ x₂ y₁ y₂) = _
  rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
  simp only [WeierstrassCurve.Affine.addY,
    WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY,
    WeierstrassCurve.baseChange, WeierstrassCurve.map,
    BSD_E143, map_zero, map_one, map_neg, map_ofNat]
  ring

open Classical in
/-- x-coordinate of a double, off the 2-torsion locus. -/
theorem BSD_pointX_double_Q {x y : BSD_KbarQ}
    {h : WeierstrassCurve.Affine.Nonsingular
      (BSD_E143.baseChange BSD_KbarQ) x y}
    (hy : 2 * y + 1 ≠ 0) :
    BSD_pointX_Q (WeierstrassCurve.Affine.Point.some x y h
      + WeierstrassCurve.Affine.Point.some x y h)
      = ((3 * x ^ 2 - 2 * x - 1) / (2 * y + 1)) ^ 2
        + 1 - 2 * x := by
  have hy' : y ≠ WeierstrassCurve.Affine.negY
      (BSD_E143.baseChange BSD_KbarQ) x y := by
    simp only [WeierstrassCurve.Affine.negY,
      WeierstrassCurve.baseChange, WeierstrassCurve.map,
      BSD_E143, map_zero, map_one, map_neg, map_ofNat]
    intro hh
    apply hy
    linear_combination hh
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy']
  show WeierstrassCurve.Affine.addX
      (BSD_E143.baseChange BSD_KbarQ) x x
      (WeierstrassCurve.Affine.slope
        (BSD_E143.baseChange BSD_KbarQ) x x y y) = _
  have hslope : WeierstrassCurve.Affine.slope
      (BSD_E143.baseChange BSD_KbarQ) x x y y
      = (3 * x ^ 2 - 2 * x - 1) / (2 * y + 1) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy']
    simp only [WeierstrassCurve.Affine.negY,
      WeierstrassCurve.baseChange, WeierstrassCurve.map,
      BSD_E143, map_zero, map_one, map_neg, map_ofNat]
    ring
  rw [hslope]
  simp only [WeierstrassCurve.Affine.addX,
    WeierstrassCurve.baseChange, WeierstrassCurve.map,
    BSD_E143, map_zero, map_one, map_neg, map_ofNat]
  ring

open Classical in
/-- Coordinates of a sum with distinct x-coordinates. -/
theorem BSD_pointXY_add_of_X_ne_Q {x₁ y₁ x₂ y₂ : BSD_KbarQ}
    {h₁ : WeierstrassCurve.Affine.Nonsingular
      (BSD_E143.baseChange BSD_KbarQ) x₁ y₁}
    {h₂ : WeierstrassCurve.Affine.Nonsingular
      (BSD_E143.baseChange BSD_KbarQ) x₂ y₂}
    (hx : x₁ ≠ x₂) :
    BSD_pointX_Q (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁
      + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)
      = ((y₁ - y₂) / (x₁ - x₂)) ^ 2 + 1 - x₁ - x₂
    ∧ BSD_pointY_Q (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁
      + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)
      = ((y₁ - y₂) / (x₁ - x₂))
        * (x₁ - (((y₁ - y₂) / (x₁ - x₂)) ^ 2 + 1 - x₁ - x₂))
        - y₁ - 1 := by
  refine ⟨BSD_pointX_add_of_X_ne_Q hx,
    BSD_pointY_add_of_X_ne_Q hx⟩

open Classical in
/-- The polynomial `h(e, X) = X² − (e/2)X + (1 + e/2 − e²/8)`
    whose doubling identity gives the square root of the
    descent element: `(2h(e, x_Q)/(2y_Q+1))² = 4x_P − e`. -/
theorem BSD_hfun_sq_Q (P : BSD_kummerDomain_Q ⊤) (hP : P ≠ 0)
    (R : BSD_E143Points BSD_KbarQ) (hR : R ≠ 0)
    (hR2 : 2 • R = P.1) (r : BSD_SchaeferRootSet_Q) :
    (2 * (BSD_pointX_Q R ^ 2 - (r.1 / 2) * BSD_pointX_Q R
        + (1 + r.1 / 2 - r.1 ^ 2 / 8))
      / (2 * BSD_pointY_Q R + 1)) ^ 2
      = BSD_embAt_Q r (BSD_SchaeferDescentElt_Q
          (4 * BSD_pointXrat_Q P)) := by
  have hP1 : P.1 ≠ 0 := fun hh => hP (Subtype.ext hh)
  obtain ⟨x, y, hns, hRt⟩ : ∃ x y, ∃ h :
      WeierstrassCurve.Affine.Nonsingular
        (BSD_E143.baseChange BSD_KbarQ) x y,
      R = WeierstrassCurve.Affine.Point.some x y h := by
    cases h : R with
    | zero => exact absurd h hR
    | some x y hh => exact ⟨x, y, hh, rfl⟩
  have hC : y ^ 2 + y = x ^ 3 - x ^ 2 - x - 2 := by
    have h1 := (WeierstrassCurve.Affine.equation_iff x y).mp hns.1
    simp only [WeierstrassCurve.baseChange,
      WeierstrassCurve.map, BSD_E143] at h1
    norm_num at h1
    linear_combination h1
  have hC0 : y ^ 2 + y - (x ^ 3 - x ^ 2 - x - 2) = 0 := by
    linear_combination hC
  have hy1 : 2 * y + 1 ≠ 0 := by
    intro hh
    have hRR : R + R = 0 := by
      rw [hRt, WeierstrassCurve.Affine.Point.add_self_of_Y_eq]
      show y = WeierstrassCurve.Affine.negY
        (BSD_E143.baseChange BSD_KbarQ) x y
      simp only [WeierstrassCurve.Affine.negY,
        WeierstrassCurve.baseChange, WeierstrassCurve.map,
        BSD_E143, map_zero, map_one, map_neg, map_ofNat]
      linear_combination hh
    have h2R : 2 • R = 0 := by rw [two_nsmul]; exact hRR
    rw [hR2] at h2R
    exact hP1 h2R
  set m : BSD_KbarQ := (3 * x ^ 2 - 2 * x - 1) / (2 * y + 1)
    with hm_def
  have hm0 : 3 * x ^ 2 - 2 * x - 1 - m * (2 * y + 1) = 0 := by
    rw [hm_def, div_mul_cancel₀ _ hy1, sub_self]
  have hdouble : BSD_pointX_Q P.1 = m ^ 2 + 1 - 2 * x := by
    have h1 : BSD_pointX_Q (R + R) = BSD_pointX_Q P.1 := by
      rw [← two_nsmul, hR2]
    rw [hRt, BSD_pointX_double_Q hy1] at h1
    rw [← hm_def] at h1
    exact h1.symm
  have he0 : r.1 ^ 3 - 4 * r.1 ^ 2 - 16 * r.1 - 112 = 0 := by
    have hr : Polynomial.aeval r.1 BSD_SchaeferCubic_Q = 0 := by
      have hmem : r.1 ∈ (BSD_SchaeferCubic_Q.aroots
          BSD_KbarQ).toFinset := r.2
      rw [Multiset.mem_toFinset] at hmem
      exact (Polynomial.mem_aroots.mp hmem).2
    have hfm : BSD_SchaeferCubic_Q.map (algebraMap ℚ BSD_KbarQ)
        = X ^ 3 - 4 * X ^ 2 - 16 * X - 112 := by
      simp [BSD_SchaeferCubic_Q]
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
      hfm] at hr
    simpa [Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X] using hr
  have hRHS : BSD_embAt_Q r (BSD_SchaeferDescentElt_Q
        (4 * BSD_pointXrat_Q P))
      = 4 * BSD_pointX_Q P.1 - r.1 := by
    rw [BSD_SchaeferDescentElt_Q, map_sub, AlgHom.commutes,
      BSD_embAt_theta_Q, map_mul, BSD_pointXrat_spec_Q]
    norm_num
  rw [hRHS, hRt, BSD_pointX_some_Q, BSD_pointY_some_Q,
    div_pow, div_eq_iff (pow_ne_zero 2 hy1), hdouble]
  linear_combination (r.1 / 16 + x / 2 - 1 / 4) * he0
    - 4 * (4 - 8 * x - r.1) * hC0
    + (4 * (3 * x ^ 2 - 2 * x - 1) + 4 * m * (2 * y + 1)) * hm0

open Classical in
/-- The Schaefer cubic at a root, expanded:
    `e³ − 4e² − 16e − 112 = 0`. -/
theorem BSD_root_cube_eq_Q (r : BSD_SchaeferRootSet_Q) :
    r.1 ^ 3 - 4 * r.1 ^ 2 - 16 * r.1 - 112 = 0 := by
  have hr : Polynomial.aeval r.1 BSD_SchaeferCubic_Q = 0 := by
    have hmem : r.1 ∈ (BSD_SchaeferCubic_Q.aroots
        BSD_KbarQ).toFinset := r.2
    rw [Multiset.mem_toFinset] at hmem
    exact (Polynomial.mem_aroots.mp hmem).2
  have hfm : BSD_SchaeferCubic_Q.map (algebraMap ℚ BSD_KbarQ)
      = X ^ 3 - 4 * X ^ 2 - 16 * X - 112 := by
    simp [BSD_SchaeferCubic_Q]
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
    hfm] at hr
  simpa [Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X] using hr

open Classical in
/-- The curve equation in coordinate form, as a vanishing
    combination: `y² + y − (x³ − x² − x − 2) = 0`. -/
theorem BSD_pointEquation_Q (R : BSD_E143Points BSD_KbarQ)
    (hR : R ≠ 0) :
    BSD_pointY_Q R ^ 2 + BSD_pointY_Q R
      - (BSD_pointX_Q R ^ 3 - BSD_pointX_Q R ^ 2
        - BSD_pointX_Q R - 2) = 0 := by
  obtain ⟨x, y, hns, hRt⟩ : ∃ x y, ∃ h :
      WeierstrassCurve.Affine.Nonsingular
        (BSD_E143.baseChange BSD_KbarQ) x y,
      R = WeierstrassCurve.Affine.Point.some x y h := by
    cases h : R with
    | zero => exact absurd h hR
    | some x y hh => exact ⟨x, y, hh, rfl⟩
  have h1 := (WeierstrassCurve.Affine.equation_iff x y).mp hns.1
  simp only [WeierstrassCurve.baseChange,
    WeierstrassCurve.map, BSD_E143] at h1
  norm_num at h1
  rw [hRt, BSD_pointX_some_Q, BSD_pointY_some_Q]
  linear_combination h1

open Classical in
/-- For a halving `R` of a nonzero global point,
    `2y_R + 1 ≠ 0`: otherwise `2 • R = 0`. -/
theorem BSD_two_pointY_add_one_ne_zero_Q
    (P : BSD_kummerDomain_Q ⊤) (hP : P ≠ 0)
    (R : BSD_E143Points BSD_KbarQ) (hR : R ≠ 0)
    (hR2 : 2 • R = P.1) :
    2 * BSD_pointY_Q R + 1 ≠ 0 := by
  have hP1 : P.1 ≠ 0 := fun hh => hP (Subtype.ext hh)
  obtain ⟨x, y, hns, hRt⟩ : ∃ x y, ∃ h :
      WeierstrassCurve.Affine.Nonsingular
        (BSD_E143.baseChange BSD_KbarQ) x y,
      R = WeierstrassCurve.Affine.Point.some x y h := by
    cases h : R with
    | zero => exact absurd h hR
    | some x y hh => exact ⟨x, y, hh, rfl⟩
  rw [hRt, BSD_pointY_some_Q]
  intro hh
  have hRR : R + R = 0 := by
    rw [hRt, WeierstrassCurve.Affine.Point.add_self_of_Y_eq]
    show y = WeierstrassCurve.Affine.negY
      (BSD_E143.baseChange BSD_KbarQ) x y
    simp only [WeierstrassCurve.Affine.negY,
      WeierstrassCurve.baseChange, WeierstrassCurve.map,
      BSD_E143, map_zero, map_one, map_neg, map_ofNat]
    linear_combination hh
  have h2R : 2 • R = 0 := by rw [two_nsmul]; exact hRR
  rw [hR2] at h2R
  exact hP1 h2R

/-- The hλ-glue: with `λ(x − xt) = y + 1/2`, the two cleared
    forms of the addition expressions. -/
theorem BSD_hfun_glue_Q (x y xs ys xt lam : BSD_KbarQ)
    (hlam : lam * (x - xt) = y - -1 / 2)
    (hxs : xs = lam ^ 2 + 1 - x - xt)
    (hys : ys = lam * (x - xs) - y - 1) :
    xs * (x - xt) ^ 2
      = (y - -1 / 2) ^ 2 + (1 - x - xt) * (x - xt) ^ 2
    ∧ (2 * ys + 1) * (x - xt) ^ 4
      = 2 * (y - -1 / 2) * (x * (x - xt) ^ 3
          - (xs * (x - xt) ^ 2) * (x - xt))
        - (2 * y + 1) * (x - xt) ^ 4 := by
  constructor
  · have e1 : lam ^ 2 * (x - xt) ^ 2
        = (y - -1 / 2) ^ 2 := by
      rw [← mul_pow, hlam]
    rw [hxs]
    linear_combination e1
  · rw [hys]
    linear_combination (2 * (x - xs) * (x - xt) ^ 3) * hlam

/-- The D numerator, cleared: `D · (x − xt)⁴` in controlled
    form, for `D = h(e, xs)(2y+1) − h(e, x)(2ys+1)`. -/
theorem BSD_hfun_numD_Q (x y xs ys xt e : BSD_KbarQ)
    (hysA : (2 * ys + 1) * (x - xt) ^ 4
      = 2 * (y - -1 / 2) * (x * (x - xt) ^ 3
          - (xs * (x - xt) ^ 2) * (x - xt))
        - (2 * y + 1) * (x - xt) ^ 4) :
    ((xs ^ 2 - (e / 2) * xs + (1 + e / 2 - e ^ 2 / 8))
        * (2 * y + 1)
      - (x ^ 2 - (e / 2) * x + (1 + e / 2 - e ^ 2 / 8))
        * (2 * ys + 1)) * (x - xt) ^ 4
    = (2 * y + 1) * ((xs * (x - xt) ^ 2) ^ 2
        - (e / 2) * (xs * (x - xt) ^ 2) * (x - xt) ^ 2
        + (1 + e / 2 - e ^ 2 / 8) * (x - xt) ^ 4)
      - (x ^ 2 - (e / 2) * x + (1 + e / 2 - e ^ 2 / 8))
        * (2 * (y - -1 / 2) * (x * (x - xt) ^ 3
            - (xs * (x - xt) ^ 2) * (x - xt))
          - (2 * y + 1) * (x - xt) ^ 4) := by
  linear_combination
    (-(x ^ 2 - (e / 2) * x + (1 + e / 2 - e ^ 2 / 8))) * hysA

/-- The U numerator, cleared: `U · (x − xt)⁴` in controlled
    form, for `U = h(e, xs)(2y+1) + h(e, x)(2ys+1)`. -/
theorem BSD_hfun_numU_Q (x y xs ys xt e : BSD_KbarQ)
    (hysA : (2 * ys + 1) * (x - xt) ^ 4
      = 2 * (y - -1 / 2) * (x * (x - xt) ^ 3
          - (xs * (x - xt) ^ 2) * (x - xt))
        - (2 * y + 1) * (x - xt) ^ 4) :
    ((xs ^ 2 - (e / 2) * xs + (1 + e / 2 - e ^ 2 / 8))
        * (2 * y + 1)
      + (x ^ 2 - (e / 2) * x + (1 + e / 2 - e ^ 2 / 8))
        * (2 * ys + 1)) * (x - xt) ^ 4
    = (2 * y + 1) * ((xs * (x - xt) ^ 2) ^ 2
        - (e / 2) * (xs * (x - xt) ^ 2) * (x - xt) ^ 2
        + (1 + e / 2 - e ^ 2 / 8) * (x - xt) ^ 4)
      + (x ^ 2 - (e / 2) * x + (1 + e / 2 - e ^ 2 / 8))
        * (2 * (y - -1 / 2) * (x * (x - xt) ^ 3
            - (xs * (x - xt) ^ 2) * (x - xt))
          - (2 * y + 1) * (x - xt) ^ 4) := by
  linear_combination
    ((x ^ 2 - (e / 2) * x + (1 + e / 2 - e ^ 2 / 8))) * hysA
