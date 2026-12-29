import Towers.BSD.BSD_SchaeferHfun

namespace Towers.BSD

open Polynomial TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-! # C1-3c1: the ratio lemma for the compatibility

First brick of the twice-severed C1-3b compatibility
(severance ruled 2026-12-21, option (b) at both cuts);
stage 1 is `BSD_SchaeferHfun` (C1-3b1). Contents: the
h-value `BSD_hfun_Q R r = 2h(r.1, x_R)/(2y_R + 1)` and
the ratio lemma `BSD_hfun_ratio_Q`: for two halvings
`Q, S` of the same nonzero global point and
`T = S − Q` in E[2], the ratio of h-values is the sign
vector of `T`. Both cases are proved: `x_S = x_Q` is
vacuous (it forces a rational root of the Schaefer
cubic), and `x_S ≠ x_Q` goes through the hλ-glue of
stage 1 into the regenerated certificates (certs2.txt,
sha256 4ff18286…; CD0′/AD0′ 20/16 terms, DU′/CU′/AU′
26/14/14; the superseded ceiling-600 CD0/AD0 are never
used; the `field_simp` discharge route is dead and was
not retried).

Compatibility NOT in this brick: `Φ_cont ∘
kummerClassGlobal = δ_alg` is owed at C1-3c2, which
consumes this file (β unit, sign identity, continuity,
packaging, assembly). It was owed, not claimed, at
C1-3, C1-3b1, and is not claimed here.

Honesty lines. Model-internal, continuous part, global
classes. B-I1 OPEN, standard-form identification owed.
(KLG)/(GEN₂) OPEN both directions; bypassed. ker δ_Fix
contains [−11]; uniqueness only inside ker(N), R2(i)
form exact. δ_Fix injectivity FALSE, never stated.
Φ_cont surjective onto ker(N): NOT claimed. Missing
arrows: 1, Φ-kernel inclusion at B-L4. No finiteness /
Sel² = 0 / Ш[2] = 0 claim. -/

/-- The h-value at a point `R` and root `r`:
    `2h(r.1, x_R)/(2y_R + 1)`. -/
noncomputable def BSD_hfun_Q (R : BSD_E143Points BSD_KbarQ)
    (r : BSD_SchaeferRootSet_Q) : BSD_KbarQ :=
  2 * (BSD_pointX_Q R ^ 2 - (r.1 / 2) * BSD_pointX_Q R
      + (1 + r.1 / 2 - r.1 ^ 2 / 8)) / (2 * BSD_pointY_Q R + 1)

open Classical in
/-- **Ratio lemma**: for two halvings `Q, S` of the same
    nonzero global point and `T = S − Q` in E[2], the
    ratio of h-values is the sign vector of `T`. -/
theorem BSD_hfun_ratio_Q (P : BSD_kummerDomain_Q ⊤) (hP : P ≠ 0)
    (Q S : BSD_E143Points BSD_KbarQ) (hQ : Q ≠ 0) (hS : S ≠ 0)
    (hQ2 : 2 • Q = P.1) (hS2 : 2 • S = P.1)
    (T : BSD_E2_Q) (hT : T.1 = S - Q) (r : BSD_SchaeferRootSet_Q) :
    BSD_hfun_Q S r / BSD_hfun_Q Q r = BSD_signVec_Q T r := by
  have hP1 : P.1 ≠ 0 := fun hh => hP (Subtype.ext hh)
  have hne : ∀ R : BSD_E143Points BSD_KbarQ, R ≠ 0 →
      2 • R = P.1 → BSD_hfun_Q R r ≠ 0 := by
    intro R hR hR2 h0
    have hsq : (BSD_hfun_Q R r) ^ 2 = BSD_embAt_Q r
        (BSD_SchaeferDescentElt_Q (4 * BSD_pointXrat_Q P)) :=
      BSD_hfun_sq_Q P hP R hR hR2 r
    rw [h0, zero_pow (two_ne_zero)] at hsq
    have h2 : (BSD_schaeferEmbEquivRoots_Q.symm r)
        (BSD_SchaeferDescentElt_Q (4 * BSD_pointXrat_Q P)) = 0 :=
      hsq.symm
    have h3 : BSD_SchaeferDescentElt_Q (4 * BSD_pointXrat_Q P)
        = 0 :=
      (BSD_schaeferEmbEquivRoots_Q.symm r).injective
        (by rw [map_zero]; exact h2)
    exact BSD_descentElt_ne_zero_Q _ h3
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
    BSD_two_pointY_add_one_ne_zero_Q P hP _ hQ hQ2
  have hdenS : 2 * ys + 1 ≠ 0 :=
    BSD_two_pointY_add_one_ne_zero_Q P hP _ hS hS2
  have hneQ : BSD_hfun_Q
      (WeierstrassCurve.Affine.Point.some x y hq) r ≠ 0 :=
    hne _ hQ hQ2
  by_cases hxy : xs = x
  · -- The case `x_S = x_Q` is vacuous, except `S = Q`.
    have hmul : (ys - y) * (ys + y + 1) = 0 := by
      rw [hxy] at hCS0
      linear_combination hCS0 - hC0
    rcases mul_eq_zero.mp hmul with h1 | h1
    · have hys : ys = y := sub_eq_zero.mp h1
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
      rw [hsign, hSeq, div_self hneQ]
    · have hys : ys = -y - 1 := by linear_combination h1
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
      exfalso
      have hT0 : T ≠ 0 := fun hh =>
        hP1 (by rw [← hT1, hh]; rfl)
      have haev := (BSD_pointX_mem_E2_iff_Q T).mp hT0
      rw [hT1, ← BSD_pointXrat_spec_Q P] at haev
      have haev2 : Polynomial.aeval (algebraMap ℚ BSD_KbarQ
            (4 * BSD_pointXrat_Q P)) BSD_SchaeferCubic_Q = 0 := by
        have h4 : algebraMap ℚ BSD_KbarQ (4 * BSD_pointXrat_Q P)
            = 4 * algebraMap ℚ BSD_KbarQ (BSD_pointXrat_Q P) := by
          rw [map_mul, map_ofNat]
        rw [h4]; exact haev
      rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
        at haev2
      exact BSD_SchaeferCubic_no_root_Q _
        ((algebraMap ℚ BSD_KbarQ).injective
          (by rw [haev2, map_zero]))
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
    · -- D-case: the ratio is 1.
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
      rw [hsign, if_pos hr, div_eq_one_iff_eq hneQ]
      show 2 * (xs ^ 2 - (r.1 / 2) * xs
          + (1 + r.1 / 2 - r.1 ^ 2 / 8)) / (2 * ys + 1)
        = 2 * (x ^ 2 - (r.1 / 2) * x
          + (1 + r.1 / 2 - r.1 ^ 2 / 8)) / (2 * y + 1)
      rw [div_eq_div_iff hdenS hdenQ]
      linear_combination 2 * hDeq
    · -- U-case: the ratio is −1.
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
      rw [hfin, neg_div_self hneQ]
