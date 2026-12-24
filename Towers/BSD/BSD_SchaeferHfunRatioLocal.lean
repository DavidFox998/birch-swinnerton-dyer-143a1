import Towers.BSD.BSD_SchaeferHfunLocal

namespace Towers.BSD

open Polynomial TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-! # (MISSING-2) The local h-function ratio,
    multiplicative form

RULING 1 (David Fox, T-MEP 2026-12-24): the banked
ratio form of (MISSING-2) is FALSE and dead; this
module lands its approved replacement, the
multiplicative form `BSD_hfun_mul_local_Q`, together
with the ratio form recovered exactly where it was
defined (`BSD_hfun_ratio_local_Q`, under the added
hypothesis `BSD_hfun_Q Q r ≠ 0`).

Why the ratio form died. By (MISSING-1)
(`BSD_hfun_sq_local_Q`, BSD_SchaeferHfunLocal), at a
root `r` with `r.1 = 4 * BSD_pointX_Q P.1` both
h-values vanish, the ratio is `0 / 0 = 0`, and
`BSD_signVec_Q T r = ±1`. The configuration is
inhabited: at `D = BSD_FixSubgroup_Q` (the pointwise
fixer of E[2]), take `P.1` a nonzero 2-torsion point,
`Q = S` a halving, `T = 0`, and `r` the root with
`r.1 = 4 * BSD_pointX_Q P.1` (a root by
`BSD_pointX_mem_E2_iff_Q`); the ratio form then
demands `0 = BSD_signVec_Q 0 r = 1`
(`BSD_signVec_zero_Q`). The global
`BSD_hfun_ratio_Q` escapes only through
`BSD_SchaeferCubic_no_root_Q` — a rational-root
input no local point has.

The proof is the global ratio script with its two
division steps replaced: the case `S = Q` closes by
`1 * h = h`; the case `S = −Q` — vacuous globally,
real here — closes by `h(−Q) = −h(Q)` together with
(MISSING-1) at the vanishing root; the two main
cases close by the same numerator identities
(hDeq/hUeq) read multiplicatively.

Consumers, checked against the new form exact
(RULING 1, condition 3): the T1-shadow leg of the
generator step consumes only the multiplicative
identity — satisfied. The β-unit leg
(`BSD_beta_component_Q` pattern, localized) consumes
the ratio through `div_eq_iff` and needs
`BSD_hfun_Q (halving) r ≠ 0` at EVERY root `r`; that
fails at `r.1 = 4 * BSD_pointX_Q P.1`, where the
h-value itself vanishes — the leg STOPs there,
named, not adapted (banked in
TRACK2-RECORD-2026-12-24.md). The global
`BSD_beta_component_Q` consumes the global
`BSD_hfun_ratio_Q` at `⊤` and is untouched by this
brick.

Honesty lines. Model-internal, continuous part,
local classes at a general subgroup `D`. B-I1 OPEN.
No finiteness / Sel² = 0 / Ш[2] = 0 claim. Fenced
routes are not used anywhere in this file. -/

open Classical in
/-- **(MISSING-2), multiplicative form** (RULING 1
    replacement for the dead ratio form): for two
    halvings `Q, S` of the same nonzero local point
    `P` at an arbitrary subgroup `D`, and
    `T = S − Q` in E[2], the h-value at `S` is the
    sign vector of `T` times the h-value at `Q`.
    True also at the roots where both h-values
    vanish, where the ratio form was `0 / 0`. -/
theorem BSD_hfun_mul_local_Q
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (P : BSD_kummerDomain_Q D) (hP : P ≠ 0)
    (Q S : BSD_E143Points BSD_KbarQ) (hQ : Q ≠ 0)
    (hS : S ≠ 0) (hQ2 : 2 • Q = P.1) (hS2 : 2 • S = P.1)
    (T : BSD_E2_Q) (hT : T.1 = S - Q)
    (r : BSD_SchaeferRootSet_Q) :
    BSD_hfun_Q S r = BSD_signVec_Q T r * BSD_hfun_Q Q r := by
  have hP1 : P.1 ≠ 0 := fun hh => hP (Subtype.ext hh)
  obtain ⟨x, y, hq, rfl⟩ : ∃ x y, ∃ h :
      WeierstrassCurve.Affine.Nonsingular
        (BSD_E143.baseChange BSD_KbarQ) x y,
      Q = WeierstrassCurve.Affine.Point.some x y h := by
    cases h : Q with
    | zero => exact absurd h hQ
    | some x y hh => exact ⟨x, y, hh, rfl⟩
  obtain ⟨xs, ys, hs, rfl⟩ : ∃ x y, ∃ h :
      WeierstrassCurve.Affine.Nonsingular
        (BSD_E143.baseChange BSD_KbarQ) x y,
      S = WeierstrassCurve.Affine.Point.some x y h := by
    cases h : S with
    | zero => exact absurd h hS
    | some x y hh => exact ⟨x, y, hh, rfl⟩
  have hC0 : y ^ 2 + y - (x ^ 3 - x ^ 2 - x - 2) = 0 :=
    BSD_pointEquation_Q _ hQ
  have hCS0 : ys ^ 2 + ys - (xs ^ 3 - xs ^ 2 - xs - 2) = 0 :=
    BSD_pointEquation_Q _ hS
  have hdenQ : 2 * y + 1 ≠ 0 :=
    BSD_two_pointY_add_one_ne_zero_local_Q D P hP _ hQ hQ2
  have hdenS : 2 * ys + 1 ≠ 0 :=
    BSD_two_pointY_add_one_ne_zero_local_Q D P hP _ hS hS2
  by_cases hxy : xs = x
  · -- The case `x_S = x_Q`: `S = Q` or `S = −Q`.
    have hmul : (ys - y) * (ys + y + 1) = 0 := by
      rw [hxy] at hCS0
      linear_combination hCS0 - hC0
    rcases mul_eq_zero.mp hmul with h1 | h1
    · -- `S = Q`: the sign vector is `1`.
      have hys : ys = y := sub_eq_zero.mp h1
      have hSeq : (WeierstrassCurve.Affine.Point.some xs ys hs)
          = (WeierstrassCurve.Affine.Point.some x y hq) := by
        rw [WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨hxy, hys⟩
      have hT0 : T = 0 := by
        apply Subtype.ext
        rw [hT, hSeq, sub_self]
        rfl
      have hsign : BSD_signVec_Q T r = 1 := by
        rw [hT0]
        have h := congrFun BSD_signVec_zero_Q r
        simpa using h
      rw [hsign, hSeq, one_mul]
    · -- `S = −Q`: vacuous globally, real here. Then
      -- `T.1 = P.1`, `h(S) = −h(Q)`, and at the root
      -- `r.1 = 4 * x(P)` both sides vanish by
      -- (MISSING-1); elsewhere the sign is `−1`.
      have hys : ys = -y - 1 := by linear_combination h1
      have hneg : -(WeierstrassCurve.Affine.Point.some x y hq
            : BSD_E143Points BSD_KbarQ)
          = (WeierstrassCurve.Affine.Point.some xs ys hs) := by
        rw [WeierstrassCurve.Affine.Point.neg_some hq,
          WeierstrassCurve.Affine.Point.some.injEq]
        refine ⟨hxy.symm, ?_⟩
        simp only [WeierstrassCurve.Affine.negY,
          WeierstrassCurve.baseChange, WeierstrassCurve.map,
          BSD_E143, map_zero, map_one, map_neg, map_ofNat]
        linear_combination -hys
      have hT1 : T.1 = P.1 := by
        have hsub : (WeierstrassCurve.Affine.Point.some xs ys hs)
            - (WeierstrassCurve.Affine.Point.some x y hq)
            = 2 • (WeierstrassCurve.Affine.Point.some xs ys hs) := by
          have hQn : (WeierstrassCurve.Affine.Point.some x y hq)
              = -(WeierstrassCurve.Affine.Point.some xs ys hs) := by
            rw [← hneg, neg_neg]
          rw [hQn, sub_neg_eq_add, ← two_nsmul]
        rw [hT, hsub, hS2]
      have hT0 : T ≠ 0 := fun hh =>
        hP1 (by rw [← hT1, hh]; rfl)
      have hnegval : BSD_hfun_Q
            (WeierstrassCurve.Affine.Point.some xs ys hs) r
          = - BSD_hfun_Q
            (WeierstrassCurve.Affine.Point.some x y hq) r := by
        have hd : (2 : BSD_KbarQ) * ys + 1 = -(2 * y + 1) := by
          rw [hys]; ring
        show 2 * (xs ^ 2 - (r.1 / 2) * xs
              + (1 + r.1 / 2 - r.1 ^ 2 / 8)) / (2 * ys + 1)
            = - (2 * (x ^ 2 - (r.1 / 2) * x
              + (1 + r.1 / 2 - r.1 ^ 2 / 8)) / (2 * y + 1))
        rw [hxy, hd, div_neg]
      have hsign : BSD_signVec_Q T r
          = if r.1 = 4 * BSD_pointX_Q T.1 then 1 else -1 := by
        by_cases hr : r.1 = 4 * BSD_pointX_Q T.1 <;>
          simp [BSD_signVec_Q, hT0, hr]
      rw [hT1] at hsign
      rw [hsign]
      by_cases hr : r.1 = 4 * BSD_pointX_Q P.1
      · rw [if_pos hr]
        have hQ0 : BSD_hfun_Q
            (WeierstrassCurve.Affine.Point.some x y hq) r = 0 := by
          have h3 : BSD_hfun_Q
              (WeierstrassCurve.Affine.Point.some x y hq) r ^ 2
              = 0 := by
            rw [BSD_hfun_sq_local_Q D P hP _ hQ hQ2 r, hr,
              sub_self]
          rw [pow_two] at h3
          exact (mul_eq_zero.mp h3).elim id id
        rw [hnegval, hQ0]
        simp
      · rw [if_neg hr, hnegval, neg_one_mul]
  · -- Main case: `x_S ≠ x_Q`.
    have hT0 : T ≠ 0 := by
      intro hh
      apply hxy
      have hT1 : T.1 = 0 := by rw [hh]; rfl
      rw [hT] at hT1
      have hSQ := sub_eq_zero.mp hT1
      have h := congrArg BSD_pointX_Q hSQ
      rw [BSD_pointX_some_Q hs, BSD_pointX_some_Q hq] at h
      exact h
    have het : Polynomial.aeval (4 * BSD_pointX_Q T.1)
        BSD_SchaeferCubic_Q = 0 :=
      (BSD_pointX_mem_E2_iff_Q T).mp hT0
    have hT1ne : T.1 ≠ 0 := fun hh => hT0 (Subtype.ext hh)
    have hTy : BSD_pointY_Q T.1 = -1 / 2 := by
      have hval := BSD_pointOfRoot_val_eq_Q
        (4 * BSD_pointX_Q T.1) het T.1 T.2 hT1ne rfl
      rw [← hval, BSD_pointOfRoot_pointY_Q]
    obtain ⟨a, b, hns, hTform⟩ : ∃ a b, ∃ h :
        WeierstrassCurve.Affine.Nonsingular
          (BSD_E143.baseChange BSD_KbarQ) a b,
        T.1 = WeierstrassCurve.Affine.Point.some a b h := by
      cases h : T.1 with
      | zero => exact absurd h hT1ne
      | some a b hh => exact ⟨a, b, hh, rfl⟩
    have ha : a = BSD_pointX_Q T.1 := by
      rw [hTform]; exact (BSD_pointX_some_Q hns).symm
    have hb : b = -1 / 2 := by
      have h := hTy
      rw [hTform, BSD_pointY_some_Q hns] at h
      exact h
    have hns' : WeierstrassCurve.Affine.Nonsingular
        (BSD_E143.baseChange BSD_KbarQ) (BSD_pointX_Q T.1)
        (-1 / 2) := by
      rw [← ha, ← hb]; exact hns
    have hTform2 : T.1 = (WeierstrassCurve.Affine.Point.some
          (BSD_pointX_Q T.1) (-1 / 2) hns') := by
      conv_lhs => rw [hTform]
      rw [WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨ha, hb⟩
    have hxyT : x ≠ BSD_pointX_Q T.1 := by
      intro hxx
      have hCT0 : BSD_pointY_Q T.1 ^ 2 + BSD_pointY_Q T.1
          - (BSD_pointX_Q T.1 ^ 3 - BSD_pointX_Q T.1 ^ 2
            - BSD_pointX_Q T.1 - 2) = 0 :=
        BSD_pointEquation_Q T.1 hT1ne
      rw [hTy, ← hxx] at hCT0
      have hpow : (y + 1 / 2) ^ 2 = 0 := by
        linear_combination hC0 - hCT0
      have hy : y + 1 / 2 = 0 := by
        rw [pow_two] at hpow
        rcases mul_eq_zero.mp hpow with h | h <;> exact h
      have hh : 2 * y + 1 = 0 := by linear_combination 2 * hy
      have hQQ : (WeierstrassCurve.Affine.Point.some x y hq)
          + (WeierstrassCurve.Affine.Point.some x y hq) = 0 := by
        rw [WeierstrassCurve.Affine.Point.add_self_of_Y_eq]
        show y = WeierstrassCurve.Affine.negY
          (BSD_E143.baseChange BSD_KbarQ) x y
        simp only [WeierstrassCurve.Affine.negY,
          WeierstrassCurve.baseChange, WeierstrassCurve.map,
          BSD_E143, map_zero, map_one, map_neg, map_ofNat]
        linear_combination hh
      have h2Q : 2 • (WeierstrassCurve.Affine.Point.some x y hq
          : BSD_E143Points BSD_KbarQ) = 0 := by
        rw [two_nsmul]; exact hQQ
      rw [hQ2] at h2Q
      exact hP1 h2Q
    have hSeq : (WeierstrassCurve.Affine.Point.some xs ys hs)
        = (WeierstrassCurve.Affine.Point.some x y hq) + T.1 := by
      rw [hT, add_comm, sub_add_cancel]
    have hsum : (WeierstrassCurve.Affine.Point.some x y hq)
        + (WeierstrassCurve.Affine.Point.some
            (BSD_pointX_Q T.1) (-1 / 2) hns')
        = (WeierstrassCurve.Affine.Point.some xs ys hs) := by
      rw [← hTform2, ← hSeq]
    have hadd := BSD_pointXY_add_of_X_ne_Q (h₁ := hq)
      (h₂ := hns') hxyT
    have hxs : xs = ((y - -1 / 2) / (x - BSD_pointX_Q T.1)) ^ 2
        + 1 - x - BSD_pointX_Q T.1 := by
      have h1 := hadd.1
      rw [hsum] at h1
      exact h1
    have hys : ys = ((y - -1 / 2) / (x - BSD_pointX_Q T.1))
        * (x - xs) - y - 1 := by
      have h2 := hadd.2
      rw [hsum, ← hxs] at h2
      exact h2
    have hlam : ((y - -1 / 2) / (x - BSD_pointX_Q T.1))
        * (x - BSD_pointX_Q T.1) = y - -1 / 2 :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr hxyT)
    obtain ⟨hxsA2, hysA⟩ := BSD_hfun_glue_Q x y xs ys
      (BSD_pointX_Q T.1) ((y - -1 / 2) / (x - BSD_pointX_Q T.1))
      hlam hxs hys
    have hfet : (4 * BSD_pointX_Q T.1) ^ 3
        - 4 * (4 * BSD_pointX_Q T.1) ^ 2
        - 16 * (4 * BSD_pointX_Q T.1) - 112 = 0 :=
      BSD_root_cube_eq_Q ⟨4 * BSD_pointX_Q T.1,
        Polynomial.mem_rootSet.mpr
          ⟨BSD_SchaeferCubic_monic_Q.ne_zero, het⟩⟩
    have hGxt : 4 * BSD_pointX_Q T.1 ^ 3
        - 4 * BSD_pointX_Q T.1 ^ 2 - 4 * BSD_pointX_Q T.1
        - 7 = 0 := by
      linear_combination hfet / 16
    have hsign : BSD_signVec_Q T r
        = if r.1 = 4 * BSD_pointX_Q T.1 then 1 else -1 := by
      by_cases hr : r.1 = 4 * BSD_pointX_Q T.1 <;>
        simp [BSD_signVec_Q, hT0, hr]
    by_cases hr : r.1 = 4 * BSD_pointX_Q T.1
    · -- D-case: the sign is `1`, the h-values agree.
      have hnumD := BSD_hfun_numD_Q x y xs ys
        (BSD_pointX_Q T.1) r.1 hysA
      have hD0 : ((xs ^ 2 - (r.1 / 2) * xs
            + (1 + r.1 / 2 - r.1 ^ 2 / 8)) * (2 * y + 1)
          - (x ^ 2 - (r.1 / 2) * x
            + (1 + r.1 / 2 - r.1 ^ 2 / 8)) * (2 * ys + 1))
          * (x - BSD_pointX_Q T.1) ^ 4 = 0 := by
        rw [hr] at hnumD ⊢
        rw [hnumD, hxsA2]
        linear_combination
          ((BSD_pointX_Q T.1) ^ 3 * (-3 * y / 2 - 3 / 4)
            + (BSD_pointX_Q T.1) ^ 2 * (3 * x * y + 3 * x / 2 + y / 2 + 1 / 4)
            + (BSD_pointX_Q T.1) * (-3 * x ^ 2 * y / 2 - 3 * x ^ 2 / 4 - x * y - x / 2)
            + 3 * x ^ 3 * y / 2 + 3 * x ^ 3 / 4 - x ^ 2 * y - x ^ 2 / 2
            - 3 * x * y / 2 - 3 * x / 4 - y ^ 3 - 3 * y ^ 2 / 2 - 27 * y / 8 - 23 / 16)
          * hGxt
          + (6 * (BSD_pointX_Q T.1) ^ 2 * x - 2 * (BSD_pointX_Q T.1) ^ 2
            - 3 * (BSD_pointX_Q T.1) * x ^ 2 - 2 * (BSD_pointX_Q T.1) * x
            - 3 * (BSD_pointX_Q T.1) + x ^ 2 + 2 * y ^ 3 + 3 * y ^ 2
            + y * (12 * (BSD_pointX_Q T.1) ^ 2 * x - 4 * (BSD_pointX_Q T.1) ^ 2
              - 6 * (BSD_pointX_Q T.1) * x ^ 2 - 4 * (BSD_pointX_Q T.1) * x
              - 6 * (BSD_pointX_Q T.1) + 2 * x ^ 2 - 9) - 5)
          * hC0
      have hDeq : (xs ^ 2 - (r.1 / 2) * xs
            + (1 + r.1 / 2 - r.1 ^ 2 / 8)) * (2 * y + 1)
          = (x ^ 2 - (r.1 / 2) * x
            + (1 + r.1 / 2 - r.1 ^ 2 / 8)) * (2 * ys + 1) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hD0).resolve_right
          (pow_ne_zero 4 (sub_ne_zero.mpr hxyT)))
      rw [hsign, if_pos hr, one_mul]
      show 2 * (xs ^ 2 - (r.1 / 2) * xs
          + (1 + r.1 / 2 - r.1 ^ 2 / 8)) / (2 * ys + 1)
        = 2 * (x ^ 2 - (r.1 / 2) * x
          + (1 + r.1 / 2 - r.1 ^ 2 / 8)) / (2 * y + 1)
      rw [div_eq_div_iff hdenS hdenQ]
      linear_combination 2 * hDeq
    · -- U-case: the sign is `−1`, the h-values negate.
      have hprod : (r.1 - 4 * BSD_pointX_Q T.1)
          * (r.1 ^ 2 + (4 * BSD_pointX_Q T.1 - 4) * r.1
            + ((4 * BSD_pointX_Q T.1) ^ 2
              - 4 * (4 * BSD_pointX_Q T.1) - 16)) = 0 := by
        linear_combination (BSD_root_cube_eq_Q r) - hfet
      have hQpoly : r.1 ^ 2 + (4 * BSD_pointX_Q T.1 - 4) * r.1
          + ((4 * BSD_pointX_Q T.1) ^ 2
            - 4 * (4 * BSD_pointX_Q T.1) - 16) = 0 :=
        (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hr)
      have hQe : (r.1 / 4) ^ 2
          + (BSD_pointX_Q T.1 - 1) * (r.1 / 4)
          + (BSD_pointX_Q T.1 ^ 2 - BSD_pointX_Q T.1 - 1)
          = 0 := by
        linear_combination hQpoly / 16
      have hnumU := BSD_hfun_numU_Q x y xs ys
        (BSD_pointX_Q T.1) r.1 hysA
      have hU0 : ((xs ^ 2 - (r.1 / 2) * xs
            + (1 + r.1 / 2 - r.1 ^ 2 / 8)) * (2 * y + 1)
          + (x ^ 2 - (r.1 / 2) * x
            + (1 + r.1 / 2 - r.1 ^ 2 / 8)) * (2 * ys + 1))
          * (x - BSD_pointX_Q T.1) ^ 4 = 0 := by
        rw [hnumU, hxsA2]
        linear_combination
          (4 * (BSD_pointX_Q T.1) ^ 4 * y + 2 * (BSD_pointX_Q T.1) ^ 4
            - 4 * (BSD_pointX_Q T.1) ^ 3 * x * y - 2 * (BSD_pointX_Q T.1) ^ 3 * x
            - 4 * (BSD_pointX_Q T.1) ^ 3 * y - 2 * (BSD_pointX_Q T.1) ^ 3
            - 12 * (BSD_pointX_Q T.1) ^ 2 * x ^ 2 * y - 6 * (BSD_pointX_Q T.1) ^ 2 * x ^ 2
            + 12 * (BSD_pointX_Q T.1) ^ 2 * x * y + 6 * (BSD_pointX_Q T.1) ^ 2 * x
            + 20 * (BSD_pointX_Q T.1) * x ^ 3 * y + 10 * (BSD_pointX_Q T.1) * x ^ 3
            - 12 * (BSD_pointX_Q T.1) * x ^ 2 * y - 6 * (BSD_pointX_Q T.1) * x ^ 2
            - 4 * (BSD_pointX_Q T.1) * y ^ 3 - 6 * (BSD_pointX_Q T.1) * y ^ 2
            - 3 * (BSD_pointX_Q T.1) * y - (BSD_pointX_Q T.1) / 2
            - 8 * x ^ 4 * y - 4 * x ^ 4 + 4 * x ^ 3 * y + 2 * x ^ 3
            + 4 * x * y ^ 3 + 6 * x * y ^ 2 + 3 * x * y + x / 2)
          * hQe
          + ((BSD_pointX_Q T.1) ^ 3 * (-y / 2 - 1 / 4)
            + (BSD_pointX_Q T.1) ^ 2 * (y / 2 + 1 / 4)
            + (BSD_pointX_Q T.1) * (3 * x ^ 2 * y / 2 + 3 * x ^ 2 / 4 - x * y - x / 2)
            - x ^ 3 * y / 2 - x ^ 3 / 4 - x * y / 2 - x / 4 - 7 * y / 8 - 7 / 16)
          * hGxt
          + (3 * (BSD_pointX_Q T.1) * x ^ 2 - 2 * (BSD_pointX_Q T.1) * x
            - (BSD_pointX_Q T.1) - 2 * x ^ 3 + x ^ 2 + 2 * y ^ 3 + 3 * y ^ 2
            + y * (6 * (BSD_pointX_Q T.1) * x ^ 2 - 4 * (BSD_pointX_Q T.1) * x
              - 2 * (BSD_pointX_Q T.1) - 4 * x ^ 3 + 2 * x ^ 2 - 2) - 3 / 2)
          * hC0
      have hUeq : (xs ^ 2 - (r.1 / 2) * xs
            + (1 + r.1 / 2 - r.1 ^ 2 / 8)) * (2 * y + 1)
          = -((x ^ 2 - (r.1 / 2) * x
            + (1 + r.1 / 2 - r.1 ^ 2 / 8)) * (2 * ys + 1)) :=
        eq_neg_of_add_eq_zero_left
          ((mul_eq_zero.mp hU0).resolve_right
            (pow_ne_zero 4 (sub_ne_zero.mpr hxyT)))
      rw [hsign, if_neg hr]
      have hfin : BSD_hfun_Q
            (WeierstrassCurve.Affine.Point.some xs ys hs) r
          = - BSD_hfun_Q
            (WeierstrassCurve.Affine.Point.some x y hq) r := by
        show 2 * (xs ^ 2 - (r.1 / 2) * xs
            + (1 + r.1 / 2 - r.1 ^ 2 / 8)) / (2 * ys + 1)
          = - (2 * (x ^ 2 - (r.1 / 2) * x
            + (1 + r.1 / 2 - r.1 ^ 2 / 8)) / (2 * y + 1))
        rw [← neg_div, div_eq_div_iff hdenS hdenQ]
        linear_combination 2 * hUeq
      rw [hfin, neg_one_mul]

open Classical in
/-- **(MISSING-2), ratio form recovered where
    defined** (RULING 1, condition 2): the banked
    ratio identity, under the added hypothesis
    `BSD_hfun_Q Q r ≠ 0` — exactly the locus where
    the ratio was defined. Proved from the
    multiplicative form by cancelling the h-value;
    the implication is a genuine cancellation, not
    vacuous (the hypothesis holds at every root with
    `r.1 ≠ 4 * BSD_pointX_Q P.1`, by (MISSING-1)). -/
theorem BSD_hfun_ratio_local_Q
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (P : BSD_kummerDomain_Q D) (hP : P ≠ 0)
    (Q S : BSD_E143Points BSD_KbarQ) (hQ : Q ≠ 0)
    (hS : S ≠ 0) (hQ2 : 2 • Q = P.1) (hS2 : 2 • S = P.1)
    (T : BSD_E2_Q) (hT : T.1 = S - Q)
    (r : BSD_SchaeferRootSet_Q)
    (hQ0 : BSD_hfun_Q Q r ≠ 0) :
    BSD_hfun_Q S r / BSD_hfun_Q Q r = BSD_signVec_Q T r := by
  rw [BSD_hfun_mul_local_Q D P hP Q S hQ hS hQ2 hS2 T hT r,
    mul_div_cancel_right₀ _ hQ0]

end Towers.BSD
