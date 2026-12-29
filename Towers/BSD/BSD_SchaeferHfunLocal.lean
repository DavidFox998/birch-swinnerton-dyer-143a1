import Towers.BSD.BSD_SchaeferHfunRatio

namespace Towers.BSD

open Polynomial TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-! # The local h-function identities (MISSING-1)

Track 2 of the 2026-12-24 T-MEP (squares via the
Fix ⊓ D channel). This brick lands (MISSING-1) of
STOPPED-G4-RECORD-2026-12-23.md (bank
landing-B-L5/landing-gamma/layer/): the h-function
square identity in Kbar form, for a point
`P : BSD_kummerDomain_Q D` at an arbitrary subgroup
`D`, with the right side `4 * BSD_pointX_Q P.1 - r.1`
in place of the global descent-element evaluation.

The proof is the global `BSD_hfun_sq_Q` script with
the one global step removed: globality of `P` entered
that proof only through `BSD_pointXrat_spec_Q`,
rewriting the descent element's evaluation to
`4 * BSD_pointX_Q P.1 - r.1`. Here that form is the
statement itself; every remaining step (doubling
formula at the halving `R`, the root cubic, the curve
equation) uses only `2 • R = P.1` and `P.1 ≠ 0`.

Also landed: the local form of
`BSD_two_pointY_add_one_ne_zero_Q` (same script; its
global proof likewise uses only `2 • R = P.1`).

NOT in this brick: (MISSING-2), the local ratio
identity. Its banked ratio form is false as stated —
at a root `r` with `r.1 = 4 * BSD_pointX_Q P.1` both
h-values vanish by the square identity above, the
ratio is `0 / 0 = 0`, and `BSD_signVec_Q T r = ±1`;
the configuration occurs (a 2-torsion point lies in
`BSD_kummerDomain_Q BSD_FixSubgroup_Q`). The brick
STOPPED on that statement diff; the diff and the true
multiplicative form are banked in the track record
(TRACK2-RECORD-2026-12-24.md, same bank directory).
No statement was substituted here.

Honesty lines. Model-internal, continuous part.
Local classes at a general subgroup `D`; no readout,
no row identity, no Φ-square is claimed in this
brick. B-I1 OPEN. No finiteness / Sel² = 0 / Ш[2] = 0
claim. Fenced routes are not used anywhere in this
file. -/

open Classical in
/-- For a halving `R` of a nonzero local point `P`,
    `2y_R + 1 ≠ 0`: otherwise `2 • R = 0`. Local form
    of `BSD_two_pointY_add_one_ne_zero_Q`. -/
theorem BSD_two_pointY_add_one_ne_zero_local_Q
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (P : BSD_kummerDomain_Q D) (hP : P ≠ 0)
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

open Classical in
/-- **(MISSING-1) Local hfun square, Kbar form**: for
    `P` in the Kummer domain at an arbitrary subgroup
    `D` and a halving `R` of `P.1`, the h-value at
    `R` squares to `4 * BSD_pointX_Q P.1 - r.1`. -/
theorem BSD_hfun_sq_local_Q
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (P : BSD_kummerDomain_Q D) (hP : P ≠ 0)
    (R : BSD_E143Points BSD_KbarQ) (hR : R ≠ 0)
    (hR2 : 2 • R = P.1) (r : BSD_SchaeferRootSet_Q) :
    BSD_hfun_Q R r ^ 2 = 4 * BSD_pointX_Q P.1 - r.1 := by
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
  have he0 : r.1 ^ 3 - 4 * r.1 ^ 2 - 16 * r.1 - 112 = 0 :=
    BSD_root_cube_eq_Q r
  show (2 * (BSD_pointX_Q R ^ 2 - (r.1 / 2) * BSD_pointX_Q R
        + (1 + r.1 / 2 - r.1 ^ 2 / 8))
      / (2 * BSD_pointY_Q R + 1)) ^ 2
      = 4 * BSD_pointX_Q P.1 - r.1
  rw [hRt, BSD_pointX_some_Q, BSD_pointY_some_Q,
    div_pow, div_eq_iff (pow_ne_zero 2 hy1), hdouble]
  linear_combination (r.1 / 16 + x / 2 - 1 / 4) * he0
    - 4 * (4 - 8 * x - r.1) * hC0
    + (4 * (3 * x ^ 2 - 2 * x - 1) + 4 * m * (2 * y + 1)) * hm0

end Towers.BSD
