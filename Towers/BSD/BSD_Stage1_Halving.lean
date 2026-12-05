/-
# Stage 1, halving certificate: `v₂(m_K) = 1` for `143a1` over `K = ℚ(√-43)`.

The `2`-primary part of the Angle 1 saturation computation.  Three
ingredients, each a finite certificate:

* `E2_trivial`: `E(K)[2] = 0`.  A point `T = (x, y)` with `2T = 0` and
  `y ≠ negY(x, y)` would satisfy `2T ≠ 0` outright; the remaining case
  `y = negY(x, y)` gives `(2y + 1)² = C(x) = 0` for
  `C = 4X³ - 4X² - 4X - 7`, so `x` would be a root of `C` in `K`.  The
  monic transform of `C` reduces mod `3` to `X³ + 2X² + 2X + 2`, and the
  explicit Bézout identity over `𝔽₃`

    `(2X⁸ + X⁷ + X⁴ + X³ + 2X² + X + 2)·M̄ + (X² + X)(X⁹ - X) = 1`

  shows `M̄` is coprime to `X⁹ - X`, hence has no factor of degree `1` or
  `2` over `𝔽₃` — so `C` has no root in the quadratic field `K`.

* `P0_not_two_mul`: `P₀ = (4, 6) ∉ 2E(K)`.  A half `S = (x, y)` of `P₀`
  would have `x(2S) = 4`, i.e. `X₂(x) = 4·C(x)` by the duplication
  formula; the exact identity `81·(X₂ - 4C) = H(x - 1/3)` for
  `H = 81X⁴ - 1188X³ + 216X² + 2982X + 2707` then forces
  `H(x - 1/3) = 0`.  But the monic transform of `H` reduces mod `17` to
  `X⁴ + 2X³ + 3X² - 7X - 1`, which is *irreducible* over `𝔽₁₇` (no roots,
  and no quadratic factor — the factor equations have no solution among
  the `17²` coefficient pairs, checked by `decide`), so `H` has no root
  in `K` either.

* `yK_not_four_mul`: `y_K ∉ 4E(K)`.  If `4R = y_K`, then with
  `S = 2R`, `2•(S + P₀) = 2•S + 2•P₀ = y_K + (-y_K) = 0` (using `K7`),
  so `S + P₀ = 0` by `E2_trivial`, i.e. `P₀ = 2•(-R) ∈ 2E(K)` —
  contradicting `P0_not_two_mul`.

Together with `K7` (`y_K = 2•(-P₀) ∈ 2E(K)`), this pins `v₂(m_K) = 1`,
i.e. `m_K = 2` on the nose for the `2`-part.  No `native_decide`
anywhere: the only `decide` uses are kernel `Decidable` evaluations of
explicit finite checks — the per-coefficient `ZMod 3` identities inside
the Bézout computation, and the `ZMod 17` root/remainder checks.  Plain
`decide` contributes no axioms beyond the classical trio; the
irreducibility and Bézout statements themselves are proved by the
displayed arguments.
-/

import Mathlib
import Towers.BSD.BSD_Stage1_Machine
import Towers.BSD.BSD_Stage1_Points

open Polynomial WeierstrassCurve.Affine

namespace Towers.BSD

/-- The cubic `C(X) = 4X³ - 4X² - 4X - 7`, i.e. `(2y + 1)²` on the curve:
a `2`-torsion point of `E(K)` would force a root of `C` in `K`. -/
noncomputable def Cpoly : ℤ[X] :=
  C 4 * X ^ 3 - C 4 * X ^ 2 - C 4 * X - C 7

theorem Cpoly_natDegree : Cpoly.natDegree = 3 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold Cpoly; compute_degree!
  · have h3 : Cpoly.coeff 3 = 4 := by
      simp [Cpoly, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X]
    rw [h3]; norm_num

theorem Cpoly_leadingCoeff : Cpoly.leadingCoeff = 4 := by
  rw [← coeff_natDegree, Cpoly_natDegree]
  simp [Cpoly, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X]

theorem Cpoly_ne_zero : Cpoly ≠ 0 := by
  intro h
  have h3 : Cpoly.coeff 3 = 4 := by
    simp [Cpoly, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X]
  rw [h] at h3
  simp at h3

theorem aeval_Cpoly (t : K43) : aeval t Cpoly
    = 4 * t ^ 3 - 4 * t ^ 2 - 4 * t - 7 := by
  simp [Cpoly, map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X,
    algebraMap_int_K43, map_ofNat]

/-- The monic transform of `C` reduced mod `3` is `X³ + 2X² + 2X + 2`
(written in monomial form). -/
theorem Mpoly_Cpoly_map :
    (Mpoly Cpoly).map (Int.castRingHom (ZMod 3))
      = monomial 3 1 + monomial 2 2 + monomial 1 2 + monomial 0 2 := by
  ext k
  rcases Nat.lt_or_ge k 4 with hk | hk
  · interval_cases k <;>
      rw [coeff_map, Mpoly_coeff, Cpoly_natDegree, Cpoly_leadingCoeff] <;>
      simp [Cpoly, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X,
        coeff_monomial, coeff_one] <;> decide
  · have hMk : (Mpoly Cpoly).coeff k = 0 := by
      rw [Mpoly_coeff, Cpoly_natDegree, Cpoly_leadingCoeff,
        if_neg (show ¬ k = 3 by omega), if_neg (show ¬ k < 3 by omega)]
      simp
    have hR : (monomial 3 1 + monomial 2 2 + monomial 1 2 + monomial 0 2 :
        (ZMod 3)[X]).coeff k = 0 :=
      coeff_eq_zero_of_natDegree_lt (by
        have hb : (monomial 3 1 + monomial 2 2 + monomial 1 2 + monomial 0 2 :
            (ZMod 3)[X]).natDegree ≤ 3 := by
          compute_degree!
        omega)
    rw [coeff_map, hMk, hR]
    simp

/-- The Bézout identity over `𝔽₃`: the reduction of the monic transform
of `C` is coprime to `X⁹ - X = X^(3²) - X`. -/
theorem bezout_F3 :
    (monomial 8 2 + monomial 7 1 + monomial 4 1 + monomial 3 1 + monomial 2 2
          + monomial 1 1 + monomial 0 2 : (ZMod 3)[X])
        * (Mpoly Cpoly).map (Int.castRingHom (ZMod 3))
      + (X ^ 2 + X) * (X ^ (3 ^ 2) - X) = 1 := by
  rw [Mpoly_Cpoly_map]
  have h32 : (3 : ℕ) ^ 2 = 9 := rfl
  rw [h32]
  ext n
  rcases Nat.lt_or_ge n 12 with hn | hn
  · interval_cases n <;>
      simp [coeff_add, coeff_sub, coeff_mul, coeff_monomial, coeff_C,
        coeff_X_pow, coeff_X, coeff_one, Finsupp.single_apply,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ,
        Finset.sum_range_succ] <;> decide
  · have hb : ((monomial 8 2 + monomial 7 1 + monomial 4 1 + monomial 3 1
            + monomial 2 2 + monomial 1 1 + monomial 0 2)
          * (monomial 3 1 + monomial 2 2 + monomial 1 2 + monomial 0 2)
        + (X ^ 2 + X) * (X ^ 9 - X) : (ZMod 3)[X]).natDegree ≤ 11 := by
      compute_degree!
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hb hn), coeff_one,
      if_neg (show n ≠ 0 by omega)]

/-- **`E(K)[2] = 0`.**  The only `2`-torsion point of `E(K)` is the
identity.  Part of the halving certificate (`v₂(m_K) = 1`). -/
theorem E2_trivial (T : E143KPoints) (hT : (2 : ℕ) • T = 0) : T = 0 := by
  have hTT : T + T = 0 := by
    have h2 : (2 : ℕ) • T = T + T := two_nsmul T
    rwa [h2] at hT
  cases T with
  | zero => rfl
  | some x y h =>
    have hcurve := E143K_equation h
    by_cases hy : y = WeierstrassCurve.Affine.negY E143K x y
    · have hD2 : (2 * y + 1) ^ 2 = 4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7 :=
        sq_two_y_add_one hcurve
      have h20 : (2 : K43) * y + 1 = 0 := by
        rw [E143K_negY] at hy
        linear_combination hy
      have hC0 : aeval x Cpoly = 0 := by
        rw [aeval_Cpoly, ← hD2, h20]
        exact zero_pow (show (2 : ℕ) ≠ 0 by norm_num)
      exact (no_root_in_K43_of_bezout Cpoly_ne_zero (by norm_num)
        (monomial 8 2 + monomial 7 1 + monomial 4 1 + monomial 3 1 + monomial 2 2
          + monomial 1 1 + monomial 0 2) (X ^ 2 + X)
        bezout_F3 x hC0).elim
    · rw [WeierstrassCurve.Affine.Point.add_of_Y_ne hy] at hTT
      exact (WeierstrassCurve.Affine.Point.some_ne_zero _ hTT).elim

/-- The halving polynomial `H = 81X⁴ - 1188X³ + 216X² + 2982X + 2707`:
`81·(x(2S) numerator data)` — precisely, `81·(X₂(x) - 4C(x)) = H(x - 1/3)`
for the duplication numerator `X₂` and the cubic `C` above. -/
noncomputable def Hpoly : ℤ[X] :=
  C 81 * X ^ 4 - C 1188 * X ^ 3 + C 216 * X ^ 2 + C 2982 * X + C 2707

theorem Hpoly_natDegree : Hpoly.natDegree = 4 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold Hpoly; compute_degree!
  · have h4 : Hpoly.coeff 4 = 81 := by
      simp [Hpoly, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X]
    rw [h4]; norm_num

theorem Hpoly_leadingCoeff : Hpoly.leadingCoeff = 81 := by
  rw [← coeff_natDegree, Hpoly_natDegree]
  simp [Hpoly, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X]

theorem Hpoly_ne_zero : Hpoly ≠ 0 := by
  intro h
  have h4 : Hpoly.coeff 4 = 81 := by
    simp [Hpoly, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X]
  rw [h] at h4
  simp at h4

theorem aeval_Hpoly (t : K43) : aeval t Hpoly
    = 81 * t ^ 4 - 1188 * t ^ 3 + 216 * t ^ 2 + 2982 * t + 2707 := by
  simp [Hpoly, map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X,
    algebraMap_int_K43, map_ofNat]

/-- The exact halving identity in `K`: `81·(X₂(x) - 4C(x)) = H(x - 1/3)`. -/
theorem halving_identity (x : K43) :
    (81 : K43) * ((x ^ 4 + 2 * x ^ 2 + 14 * x - 6)
        - 4 * (4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7))
      = aeval (x - 1 / 3) Hpoly := by
  rw [aeval_Hpoly]
  ring

/-- The reduction mod `17` of the monic transform of `H`:
`X⁴ + 2X³ + 3X² - 7X - 1 ∈ 𝔽₁₇[X]` (monomial form). -/
noncomputable def Mbar17 : (ZMod 17)[X] :=
  monomial 4 1 + monomial 3 2 + monomial 2 3 + monomial 1 (-7) + monomial 0 (-1)

theorem Mbar17_natDegree : Mbar17.natDegree = 4 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold Mbar17; compute_degree!
  · have h4 : Mbar17.coeff 4 = 1 := by
      simp [Mbar17, coeff_add, coeff_monomial, coeff_C, coeff_X_pow, coeff_X,
        coeff_one]
    rw [h4]; decide

theorem Mbar17_monic : Mbar17.Monic := by
  rw [Monic, leadingCoeff, Mbar17_natDegree]
  simp [Mbar17, coeff_add, coeff_monomial, coeff_C, coeff_X_pow, coeff_X,
    coeff_one]

/-- The monic transform of `H` reduced mod `17` is `Mbar17`. -/
theorem Mpoly_Hpoly_map :
    (Mpoly Hpoly).map (Int.castRingHom (ZMod 17)) = Mbar17 := by
  ext k
  rcases Nat.lt_or_ge k 5 with hk | hk
  · interval_cases k <;>
      rw [coeff_map, Mpoly_coeff, Hpoly_natDegree, Hpoly_leadingCoeff] <;>
      simp [Hpoly, Mbar17, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow,
        coeff_X, coeff_monomial, coeff_C, coeff_one] <;> decide
  · have hMk : (Mpoly Hpoly).coeff k = 0 := by
      rw [Mpoly_coeff, Hpoly_natDegree, Hpoly_leadingCoeff,
        if_neg (show ¬ k = 4 by omega), if_neg (show ¬ k < 4 by omega)]
      simp
    have hR : Mbar17.coeff k = 0 :=
      coeff_eq_zero_of_natDegree_lt (by
        have hb : Mbar17.natDegree ≤ 4 := by
          unfold Mbar17; compute_degree!
        omega)
    rw [coeff_map, hMk, hR]
    simp

/-- `Mbar17` has no root in `𝔽₁₇` (a decidable check over the 17 field
elements). -/
theorem Mbar17_no_root (r : ZMod 17) : eval r Mbar17 ≠ 0 := by
  have h : ∀ s : ZMod 17, s ^ 4 + 2 * s ^ 3 + 3 * s ^ 2 - 7 * s - 1 ≠ 0 := by
    decide
  have hev : eval r Mbar17 = r ^ 4 + 2 * r ^ 3 + 3 * r ^ 2 - 7 * r - 1 := by
    simp only [Mbar17, eval_add, eval_monomial, pow_one, pow_zero, mul_one,
      one_mul]
    ring
  rw [hev]
  exact h r

/-- The finite remainder check behind `Mbar17_irreducible`: the system
`u(3 - v - u(2 - u)) + v(2 - u) = -7`, `v(3 - v - u(2 - u)) = -1` has no
solution in `𝔽₁₇²` (decidable; proved here, away from any local `Fact`
instance, which would otherwise leak into the `Decidable` instance). -/
theorem quad_pair_check : ∀ u v : ZMod 17,
    (u * (3 - v - u * (2 - u)) + v * (2 - u) = -7)
      → (v * (3 - v - u * (2 - u)) = -1) → False := by
  decide

/-- `Mbar17` is irreducible over `𝔽₁₇`: in any factorisation one factor
has degree `0` or `4` (roots are excluded by `Mbar17_no_root`), and a
degree-`2` factorisation leads to the coefficient system
`u(3 - v - u(2 - u)) + v(2 - u) = -7`, `v(3 - v - u(2 - u)) = -1` in
`u = a₁b₂`, `v = a₀b₂`, which has no solution among the `17²` pairs
(a decidable check). -/
theorem Mbar17_irreducible : Irreducible Mbar17 := by
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  refine ⟨?_, ?_⟩
  · intro hu
    obtain ⟨r, -, hrC⟩ := Polynomial.isUnit_iff.mp hu
    have hd := Mbar17_natDegree
    rw [← hrC, natDegree_C] at hd
    exact (by norm_num : (0 : ℕ) ≠ 4) hd
  · intro a b hab
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hab
      exact Mbar17_monic.ne_zero hab
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hab
      exact Mbar17_monic.ne_zero hab
    have hdeg : a.natDegree + b.natDegree = 4 := by
      have h := congrArg natDegree hab
      rw [natDegree_mul ha0 hb0, Mbar17_natDegree] at h
      exact h.symm
    have root_of_deg1 : ∀ f : (ZMod 17)[X], f.natDegree = 1 → f ∣ Mbar17 → False := by
      intro f hf1 hfdiv
      have hf0 : f ≠ 0 := by
        rintro rfl
        simp at hf1
      have hc1 : f.coeff 1 ≠ 0 := by
        have h := leadingCoeff_ne_zero.mpr hf0
        rwa [← coeff_natDegree, hf1] at h
      set a17 : ZMod 17 := -f.coeff 0 / f.coeff 1 with ha17
      have hca : f.coeff 1 * a17 = -f.coeff 0 := by
        rw [ha17]
        field_simp [hc1]
      have hroot : eval a17 f = 0 := by
        have hsum := as_sum_range_C_mul_X_pow f
        rw [hf1] at hsum
        rw [hsum]
        simp only [Finset.sum_range_succ, eval_add, eval_mul, eval_C, eval_X,
          eval_pow, pow_one, mul_one, Finset.sum_range_zero, zero_add]
        rw [hca]
        simp
      exact Mbar17_no_root a17 (eval_eq_zero_of_dvd_of_eval_eq_zero hfdiv hroot)
    have deg0_unit : ∀ f : (ZMod 17)[X], f ≠ 0 → f.natDegree = 0 → IsUnit f := by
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
        have e : Mbar17.coeff 4 = (a * b).coeff 4 :=
          congrArg (fun p : (ZMod 17)[X] => p.coeff 4) hab
        rw [ha_form, hb_form, coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => ((monomial 0 (a.coeff 0) + monomial 1 (a.coeff 1)
                + monomial 2 (a.coeff 2)).coeff i)
              * ((monomial 0 (b.coeff 0) + monomial 1 (b.coeff 1)
                + monomial 2 (b.coeff 2)).coeff j)) 4] at e
        simp only [Finset.sum_range_succ] at e
        simpa [Mbar17, coeff_add, coeff_monomial, coeff_C, coeff_X_pow,
          coeff_X, coeff_one] using e.symm
      have e3 : a.coeff 1 * b.coeff 2 + a.coeff 2 * b.coeff 1 = 2 := by
        have e : Mbar17.coeff 3 = (a * b).coeff 3 :=
          congrArg (fun p : (ZMod 17)[X] => p.coeff 3) hab
        rw [ha_form, hb_form, coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => ((monomial 0 (a.coeff 0) + monomial 1 (a.coeff 1)
                + monomial 2 (a.coeff 2)).coeff i)
              * ((monomial 0 (b.coeff 0) + monomial 1 (b.coeff 1)
                + monomial 2 (b.coeff 2)).coeff j)) 3] at e
        simp only [Finset.sum_range_succ] at e
        simpa [Mbar17, coeff_add, coeff_monomial, coeff_C, coeff_X_pow,
          coeff_X, coeff_one] using e.symm
      have e2 : a.coeff 0 * b.coeff 2 + a.coeff 1 * b.coeff 1
          + a.coeff 2 * b.coeff 0 = 3 := by
        have e : Mbar17.coeff 2 = (a * b).coeff 2 :=
          congrArg (fun p : (ZMod 17)[X] => p.coeff 2) hab
        rw [ha_form, hb_form, coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => ((monomial 0 (a.coeff 0) + monomial 1 (a.coeff 1)
                + monomial 2 (a.coeff 2)).coeff i)
              * ((monomial 0 (b.coeff 0) + monomial 1 (b.coeff 1)
                + monomial 2 (b.coeff 2)).coeff j)) 2] at e
        simp only [Finset.sum_range_succ] at e
        simpa [Mbar17, coeff_add, coeff_monomial, coeff_C, coeff_X_pow,
          coeff_X, coeff_one] using e.symm
      have e1 : a.coeff 0 * b.coeff 1 + a.coeff 1 * b.coeff 0 = -7 := by
        have e : Mbar17.coeff 1 = (a * b).coeff 1 :=
          congrArg (fun p : (ZMod 17)[X] => p.coeff 1) hab
        rw [ha_form, hb_form, coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => ((monomial 0 (a.coeff 0) + monomial 1 (a.coeff 1)
                + monomial 2 (a.coeff 2)).coeff i)
              * ((monomial 0 (b.coeff 0) + monomial 1 (b.coeff 1)
                + monomial 2 (b.coeff 2)).coeff j)) 1] at e
        simp only [Finset.sum_range_succ] at e
        simpa [Mbar17, coeff_add, coeff_monomial, coeff_C, coeff_X_pow,
          coeff_X, coeff_one] using e.symm
      have e0 : a.coeff 0 * b.coeff 0 = -1 := by
        have e : Mbar17.coeff 0 = (a * b).coeff 0 :=
          congrArg (fun p : (ZMod 17)[X] => p.coeff 0) hab
        rw [ha_form, hb_form, coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => ((monomial 0 (a.coeff 0) + monomial 1 (a.coeff 1)
                + monomial 2 (a.coeff 2)).coeff i)
              * ((monomial 0 (b.coeff 0) + monomial 1 (b.coeff 1)
                + monomial 2 (b.coeff 2)).coeff j)) 0] at e
        simp only [Finset.sum_range_succ] at e
        simpa [Mbar17, coeff_add, coeff_monomial, coeff_C, coeff_X_pow,
          coeff_X, coeff_one] using e.symm
      have g3 : (a.coeff 1 * b.coeff 2) + (b.coeff 1 * a.coeff 2) = 2 := by
        linear_combination e3
      have g2 : (a.coeff 0 * b.coeff 2)
          + (a.coeff 1 * b.coeff 2) * (b.coeff 1 * a.coeff 2)
          + (b.coeff 0 * a.coeff 2) = 3 := by
        linear_combination e2 + (a.coeff 1 * b.coeff 1) * e4
      have hγ : (b.coeff 1 * a.coeff 2) = 2 - (a.coeff 1 * b.coeff 2) := by
        linear_combination g3
      have hδ : (b.coeff 0 * a.coeff 2) = 3 - (a.coeff 0 * b.coeff 2)
          - (a.coeff 1 * b.coeff 2) * (b.coeff 1 * a.coeff 2) := by
        linear_combination g2
      have h1' : (a.coeff 1 * b.coeff 2) * (b.coeff 0 * a.coeff 2)
          + (a.coeff 0 * b.coeff 2) * (b.coeff 1 * a.coeff 2) = -7 := by
        linear_combination e1 + (a.coeff 1 * b.coeff 0 + a.coeff 0 * b.coeff 1) * e4
      have h0' : (a.coeff 0 * b.coeff 2) * (b.coeff 0 * a.coeff 2) = -1 := by
        linear_combination e0 + (a.coeff 0 * b.coeff 0) * e4
      rw [hγ] at hδ
      rw [hδ, hγ] at h1'
      rw [hδ] at h0'
      exact quad_pair_check _ _ h1' h0'
    · have hb1 : b.natDegree = 1 := by omega
      exact (root_of_deg1 b hb1 ⟨a, by rw [hab, mul_comm]⟩).elim
    · exact Or.inr (deg0_unit b hb0 (by omega))

/-- The `hM` input for the root machine at `p = 17`: every irreducible
factor of the reduction of `Mpoly Hpoly` has degree `0` or `4` — in
particular never `1` or `2`. -/
theorem Mbar17_hM : ∀ r : (ZMod 17)[X], Irreducible r → r ∣ Mbar17
    → ¬ (r.natDegree = 1 ∨ r.natDegree = 2) := by
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  intro r _hr hdvd
  have hr0 : r.natDegree = 0 ∨ r.natDegree = 4 := by
    obtain ⟨c, hc⟩ := hdvd
    rcases Mbar17_irreducible.isUnit_or_isUnit hc with hu | hu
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
      rw [← hsC, natDegree_mul_C hs0, Mbar17_natDegree] at hdeg
      exact hdeg.symm
  rintro (h1 | h2) <;> omega

/-- **`P₀ ∉ 2E(K)`.**  The point `P₀ = (4, 6)` is not a double in `E(K)`:
the second half of the halving certificate. -/
theorem P0_not_two_mul : ¬ ∃ S : E143KPoints, (2 : ℕ) • S = P0 := by
  rintro ⟨S, hS⟩
  have hSS : S + S = P0 := by
    have h2 : (2 : ℕ) • S = S + S := two_nsmul S
    rwa [h2] at hS
  cases S with
  | zero =>
    change (0 : E143KPoints) = P0 at hSS
    exact P0_ne_zero hSS.symm
  | some x y h =>
    have hcurve := E143K_equation h
    by_cases hy : y = WeierstrassCurve.Affine.negY E143K x y
    · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy] at hSS
      exact P0_ne_zero hSS.symm
    · rw [WeierstrassCurve.Affine.Point.add_of_Y_ne hy] at hSS
      obtain ⟨hx2, -⟩ := coords_of_some_eq_P0 hSS
      have hxC : (4 : K43) * (4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7)
          = x ^ 4 + 2 * x ^ 2 + 14 * x - 6 := by
        have h := dup_x_mul hcurve hy
        rwa [hx2] at h
      have hH0 : aeval (x - 1 / 3) Hpoly = 0 := by
        rw [← halving_identity x]
        have hsub0 : (x ^ 4 + 2 * x ^ 2 + 14 * x - 6)
            - 4 * (4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7) = 0 := by
          rw [hxC]
          exact sub_self _
        rw [hsub0, mul_zero]
      exact (no_root_in_K43 Hpoly_ne_zero (by norm_num)
        (fun r hr hdvd => Mbar17_hM r hr (by
          rwa [Mpoly_Hpoly_map] at hdvd))
        (x - 1 / 3) hH0).elim

/-- **`y_K ∉ 4E(K)`.**  Together with `K7` (`y_K = 2•(-P₀) ∈ 2E(K)`),
this pins `v₂(m_K) = 1`: the halving certificate proper. -/
theorem yK_not_four_mul : ¬ ∃ R : E143KPoints, (4 : ℕ) • R = yK := by
  rintro ⟨R, hR⟩
  have hS2 : (2 : ℕ) • ((2 : ℕ) • R) = yK := by
    rw [← mul_nsmul]
    exact hR
  have h2P : (2 : ℕ) • P0 = -yK := by
    rw [K7]
    exact (neg_neg ((2 : ℕ) • P0)).symm
  have hS2' : (2 : ℕ) • R + (2 : ℕ) • R = yK := by
    have h2 : (2 : ℕ) • ((2 : ℕ) • R) = (2 : ℕ) • R + (2 : ℕ) • R :=
      two_nsmul ((2 : ℕ) • R)
    rw [h2] at hS2
    exact hS2
  have h2P' : P0 + P0 = -yK := by
    have h2 : (2 : ℕ) • P0 = P0 + P0 := two_nsmul P0
    rw [h2] at h2P
    exact h2P
  have hSP : (2 : ℕ) • ((2 : ℕ) • R + P0) = 0 := by
    rw [two_nsmul ((2 : ℕ) • R + P0)]
    have hswap : ((2 : ℕ) • R + P0) + ((2 : ℕ) • R + P0)
        = ((2 : ℕ) • R + (2 : ℕ) • R) + (P0 + P0) :=
      add_add_add_comm ((2 : ℕ) • R) P0 ((2 : ℕ) • R) P0
    rw [hswap, hS2', h2P']
    exact add_neg_cancel yK
  have hSP0 : (2 : ℕ) • R + P0 = 0 := E2_trivial _ hSP
  have hSeq : (2 : ℕ) • R = -P0 := by
    have h1 : (2 : ℕ) • R + P0 + -P0 = -P0 := by
      rw [hSP0]
      exact zero_add (-P0)
    have h2 : (2 : ℕ) • R = (2 : ℕ) • R + P0 + -P0 :=
      ((add_zero ((2 : ℕ) • R)).symm.trans
        (congrArg (fun z => (2 : ℕ) • R + z) (add_neg_cancel P0).symm)).trans
        (add_assoc ((2 : ℕ) • R) P0 (-P0)).symm
    exact h2.trans h1
  refine P0_not_two_mul ⟨-R, ?_⟩
  have h1 : (2 : ℕ) • (-R) = -((2 : ℕ) • R) := by
    rw [two_nsmul (-R), two_nsmul R]
    exact (neg_add R R).symm
  rw [h1, hSeq]
  exact neg_neg P0

end Towers.BSD
