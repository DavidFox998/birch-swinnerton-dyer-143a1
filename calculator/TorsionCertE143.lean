/-
BSD Calculator — Layer 3 (Torsion) certificate for E143a1.
Curve: y^2 + y = x^3 - x^2 - x - 2 over Q. Toolchain: Lean 4.12.0
/ Mathlib v4.12.0 (declared for the suite).

Certified in this module (finite facts, all proved):
1. Exhaustiveness of the Nagell-Lutz candidate list: every
   integral point (x, y) on the curve with (2y + 1)^2 | 1859 is
   one of (2, 0), (2, -1), (4, 6), (4, -7) — proved by explicit
   bounds (|2y + 1| <= 43 from the divisibility, |x| <= 9 from
   the equation) plus a finite check over the box.
2. Each candidate is on the curve, and its third multiple —
   computed by the rational chord/tangent law defined below —
   has x-coordinate 4489/1936 (for (2, 0) and (2, -1)) or 29/4
   (for (4, 6) and (4, -7)), neither of which is an integer.

The conclusion |E(Q)_tors| = 1 then follows by Nagell-Lutz
(cited, not proved here — it is not in Mathlib): a torsion point
on this minimal integral model is integral with (2y+1)^2 | Delta,
and every multiple of a torsion point is again a torsion point,
hence integral; a candidate whose third multiple is non-integral
is therefore not torsion. The four candidates are exactly the
non-identity points the divisibility allows, so the torsion
subgroup is trivial.
-/
import Mathlib

namespace BSDCalc

/-- On-curve predicate over Q for E143a1. -/
def onE (x y : ℚ) : Prop := y ^ 2 + y = x ^ 3 - x ^ 2 - x - 2

/-- Negation on E143a1: -(x, y) = (x, -y - 1). -/
def negE (P : ℚ × ℚ) : ℚ × ℚ := (P.1, -P.2 - 1)

/-- Doubling on E143a1 by the tangent law for a = [0,-1,1,-1,-2]:
slope lam = (3x^2 - 2x - 1) / (2y + 1). -/
def dblE (P : ℚ × ℚ) : ℚ × ℚ :=
  let lam := (3 * P.1 ^ 2 - 2 * P.1 - 1) / (2 * P.2 + 1)
  let x' := lam ^ 2 + 1 - 2 * P.1
  (x', lam * (P.1 - x') - P.2 - 1)

/-- Addition on E143a1 (chord law; doubling when x-coordinates
agree). -/
def addE (P Q : ℚ × ℚ) : ℚ × ℚ :=
  if P.1 = Q.1 then dblE P
  else
    let lam := (Q.2 - P.2) / (Q.1 - P.1)
    let x' := lam ^ 2 + 1 - P.1 - Q.1
    (x', lam * (P.1 - x') - P.2 - 1)

theorem onE_20 : onE 2 0 := by norm_num [onE]
theorem onE_2m1 : onE 2 (-1) := by norm_num [onE]
theorem onE_46 : onE 4 6 := by norm_num [onE]
theorem onE_4m7 : onE 4 (-7) := by norm_num [onE]

/-- The addition chains disposing of each candidate at 3P. -/
theorem dbl_20 : dblE (2, 0) = (46, -309) := by norm_num [dblE]
theorem three_20 : addE (46, -309) (2, 0) = (4489 / 1936, 105469 / 85184) := by
  norm_num [addE, dblE]
theorem dbl_2m1 : dblE (2, -1) = (46, 308) := by norm_num [dblE]
theorem three_2m1 : addE (46, 308) (2, -1) = (4489 / 1936, -190653 / 85184) := by
  norm_num [addE, dblE]
theorem dbl_46 : dblE (4, 6) = (2, -1) := by norm_num [dblE]
theorem three_46 : addE (2, -1) (4, 6) = (29 / 4, -147 / 8) := by
  norm_num [addE, dblE]
theorem dbl_4m7 : dblE (4, -7) = (2, 0) := by norm_num [dblE]
theorem three_4m7 : addE (2, 0) (4, -7) = (29 / 4, 139 / 8) := by
  norm_num [addE, dblE]

/-- A rational A / B with B ∤ A is not an integer. -/
theorem rat_not_int {A B : ℤ} (hB : 0 < B) (h : ¬ B ∣ A) (n : ℤ) :
    (A / B : ℚ) ≠ n := by
  intro hn
  apply h
  have hB' : (B : ℚ) ≠ 0 := by exact_mod_cast hB.ne'
  have h2 : (A : ℚ) = (B : ℚ) * n := by
    rw [div_eq_iff hB'] at hn
    rw [hn]; ring
  have h3 : A = B * n := by exact_mod_cast h2
  exact ⟨n, h3⟩

theorem x_three_20_not_int (n : ℤ) : (4489 / 1936 : ℚ) ≠ n :=
  rat_not_int (by norm_num) (by norm_num) n
theorem x_three_46_not_int (n : ℤ) : (29 / 4 : ℚ) ≠ n :=
  rat_not_int (by norm_num) (by norm_num) n

/-- Bounds from the equation and the NL divisibility. -/
theorem nl_bounds {x y : ℤ} (hcurve : y ^ 2 + y = x ^ 3 - x ^ 2 - x - 2)
    (hdiv : (2 * y + 1) ^ 2 ∣ 1859) :
    -9 ≤ x ∧ x ≤ 9 ∧ -22 ≤ y ∧ y ≤ 21 := by
  have hsq : (2 * y + 1) ^ 2 ≤ 1859 := by
    apply Int.le_of_dvd (by norm_num) hdiv
  have hodd : (2 * y + 1) ^ 2 ≥ 1 := by
    have h : 2 * y + 1 ≥ 1 ∨ 2 * y + 1 ≤ -1 := by omega
    rcases h with h | h
    · nlinarith [mul_nonneg (show (0 : ℤ) ≤ (2 * y + 1) - 1 by linarith)
        (show (0 : ℤ) ≤ (2 * y + 1) + 1 by linarith)]
    · nlinarith [mul_nonneg (show (0 : ℤ) ≤ -(2 * y + 1) - 1 by linarith)
        (show (0 : ℤ) ≤ -(2 * y + 1) + 1 by linarith)]
  have hy : -43 ≤ 2 * y + 1 ∧ 2 * y + 1 ≤ 43 := by
    constructor <;> nlinarith [sq_nonneg (2 * y + 1 - 43), sq_nonneg (2 * y + 1 + 43)]
  have hyb : -22 ≤ y ∧ y ≤ 21 := by constructor <;> linarith
  have hysq : y ^ 2 + y ≤ 462 := by nlinarith [sq_nonneg (y - 21), sq_nonneg (y + 22)]
  have hx : -9 ≤ x ∧ x ≤ 9 := by
    constructor
    · by_contra h
      push_neg at h
      have hx10 : x ≤ -10 := by omega
      nlinarith [sq_nonneg (x + 10), mul_nonneg (show (0 : ℤ) ≤ -(x + 10) by omega)
        (show (0 : ℤ) ≤ x ^ 2 - 81 by nlinarith)]
    · by_contra h
      push_neg at h
      have hx10 : x ≥ 10 := by omega
      nlinarith [sq_nonneg (x - 10), mul_nonneg (show (0 : ℤ) ≤ x - 10 by omega)
        (show (0 : ℤ) ≤ x ^ 2 - 81 by nlinarith)]
  exact ⟨hx.1, hx.2, hyb.1, hyb.2⟩

/-- The finite check over the box. -/
theorem nl_finite : ∀ x ∈ Finset.Icc (-9 : ℤ) 9, ∀ y ∈ Finset.Icc (-22 : ℤ) 21,
    y ^ 2 + y = x ^ 3 - x ^ 2 - x - 2 → (2 * y + 1) ^ 2 ∣ 1859 →
    (x = 2 ∧ y = 0) ∨ (x = 2 ∧ y = -1) ∨ (x = 4 ∧ y = 6) ∨ (x = 4 ∧ y = -7) := by
  decide

/-- Main exhaustiveness theorem: the NL candidate list for
E143a1 is exactly {(2, 0), (2, -1), (4, 6), (4, -7)}. -/
theorem nl_candidates {x y : ℤ} (hcurve : y ^ 2 + y = x ^ 3 - x ^ 2 - x - 2)
    (hdiv : (2 * y + 1) ^ 2 ∣ 1859) :
    (x = 2 ∧ y = 0) ∨ (x = 2 ∧ y = -1) ∨ (x = 4 ∧ y = 6) ∨ (x = 4 ∧ y = -7) := by
  have hb := nl_bounds hcurve hdiv
  exact nl_finite x (Finset.mem_Icc.mpr ⟨hb.1, hb.2.1⟩)
    y (Finset.mem_Icc.mpr ⟨hb.2.2.1, hb.2.2.2⟩) hcurve hdiv

end BSDCalc

#print axioms BSDCalc.nl_candidates
#print axioms BSDCalc.three_20
#print axioms BSDCalc.x_three_20_not_int
