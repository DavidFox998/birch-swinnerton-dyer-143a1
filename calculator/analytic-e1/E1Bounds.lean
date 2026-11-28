import Mathlib

/-!
# E1Bounds — Rung 1 of the Stage 2 Lean certificate

The Stage 2 kernel prices L'(E,1) for 143a1 through
F(x) = e^x * E1(x), E1(x) = ∫_x^∞ e^{-t}/t dt, evaluated by the
continued fraction

  F(x) = 1/(x + 1/(1 + 1/(x + 2/(1 + 2/(x + ...)))))

(the S-fraction of the Stieltjes integral
F(x) = ∫_0^∞ e^{-xs}/(1+s) ds).

WHAT IS PROVED HERE (classical trio): the convergent recurrence
is set up on ℚ; the determinant identity
  A_{d+1} B_d - A_d B_{d+1} = (-1)^{d} * ∏_{i<=d} a_i
(up to the (-1)^2 normalization stated in `det_id`); positivity
of the denominators for x > 0; and the gap formula for
consecutive convergents, which makes them alternate around any
common limit with an exactly computed gap.

WHAT IS CITED, NOT PROVED (named, same typing as Nagell-Lutz in
Stage 1): the identification of the limit of these convergents
with e^x * E1(x) — the Stieltjes-fraction theorem for the
integral above. The Python gate (e1_bounds.py) verifies the
identification numerically at 8 rational points against
mpmath's independent ei, all contained in the brackets.

THE RECIPROCAL TRAP (named + tested): folding the leading level
as b0 = x (computing x + 1/(1 + ...) instead of 1/(x + ...))
produces a fraction converging to 1/F(x), not F(x). Stage 2's
first Python CF draft had exactly this bug; it was caught by
the mpmath cross-check before production use. The trap sequence
is defined here too (trapA/trapB), and `test_trap_separation`
proves in Lean that at x = 5/2 its depth-41 value exceeds 3
while the true convergent is below 1 (F(5/2) = 0.30352...,
1/F(5/2) = 3.29461...) — the two constructions are different
objects, and the certificate uses the right one.

TEST THEOREMS use native_decide and therefore carry the
Lean.ofReduceBool footprint; the structural theorems above are
classical trio only. Toolchain: Lean 4.12.0.
-/

namespace E1Cert

/-- Level coefficients of the S-fraction, 1-indexed.
    Level 1: (a, b) = (1, x). Level n >= 2: a = max 1 (n/2),
    b = x if n odd else 1. (cfA is uniform: at n = 1 it also
    gives max 1 (1/2) = 1.) -/
def cfA (n : ℕ) : ℚ := ((max 1 (n / 2) : ℕ) : ℚ)

def cfB (x : ℚ) (n : ℕ) : ℚ := if n % 2 = 1 then x else 1

/-- Convergent numerators: A_0 = 0, A_1 = 1,
    A_{n+2} = b_{n+2} A_{n+1} + a_{n+2} A_n. -/
def convA (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | n + 2 => cfB x (n + 2) * convA x (n + 1) + cfA (n + 2) * convA x n

/-- Convergent denominators: B_0 = 1, B_1 = x, same recurrence. -/
def convB (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => x
  | n + 2 => cfB x (n + 2) * convB x (n + 1) + cfA (n + 2) * convB x n

/-- The determinant identity: for every d,
    A_{d+1} B_d - A_d B_{d+1} = (-1)^{d+2} * ∏_{i<d+1} a_{i+1}.
    Pure algebra of the recurrence; holds for every x. -/
theorem det_id (x : ℚ) (d : ℕ) :
    convA x (d + 1) * convB x d - convA x d * convB x (d + 1)
      = (-1) ^ (d + 2) * ∏ i ∈ Finset.range (d + 1), cfA (i + 1) := by
  induction d with
  | zero => norm_num [convA, convB, cfA, cfB]
  | succ d ih =>
    have hA : convA x (d + 2) = cfB x (d + 2) * convA x (d + 1) + cfA (d + 2) * convA x d := rfl
    have hB : convB x (d + 2) = cfB x (d + 2) * convB x (d + 1) + cfA (d + 2) * convB x d := rfl
    rw [hA, hB, Finset.prod_range_succ]
    linear_combination (-cfA (d + 2)) * ih

/-- Every level numerator is at least 1. -/
theorem cfA_ge_one (n : ℕ) : 1 ≤ cfA n := by
  unfold cfA
  exact_mod_cast Nat.le_max_left 1 (n / 2)

/-- Denominators are positive for x > 0. -/
theorem convB_pos (x : ℚ) (hx : 0 < x) : ∀ d, 0 < convB x d := by
  have step : ∀ d, 0 < convB x d ∧ 0 < convB x (d + 1) := by
    intro d
    induction d with
    | zero => exact ⟨by norm_num [convB], by simpa [convB] using hx⟩
    | succ d ih =>
      refine ⟨ih.2, ?_⟩
      have hB : convB x (d + 2) = cfB x (d + 2) * convB x (d + 1) + cfA (d + 2) * convB x d := rfl
      rw [hB]
      have hb : 0 < cfB x (d + 2) := by
        unfold cfB
        split_ifs
        · exact hx
        · norm_num
      exact add_pos (mul_pos hb ih.2) (mul_pos (lt_of_lt_of_le one_pos (cfA_ge_one _)) ih.1)
  intro d
  exact (step d).1

/-- The product of level numerators is positive. -/
theorem prod_cfA_pos (d : ℕ) : 0 < ∏ i ∈ Finset.range d, cfA (i + 1) :=
  Finset.prod_pos (fun i _ => lt_of_lt_of_le one_pos (cfA_ge_one _))

/-- The gap formula: consecutive convergents differ by
    (-1)^d * (∏ a) / (B_{d+1} B_d) — the sign alternates, the
    magnitude is the exact bracket width for any common limit
    of the even and odd subsequences. -/
theorem conv_gap (x : ℚ) (hx : 0 < x) (d : ℕ) :
    convA x (d + 1) / convB x (d + 1) - convA x d / convB x d
      = (-1) ^ d * (∏ i ∈ Finset.range (d + 1), cfA (i + 1))
        / (convB x (d + 1) * convB x d) := by
  have h1 : convB x (d + 1) ≠ 0 := ne_of_gt (convB_pos x hx _)
  have h2 : convB x d ≠ 0 := ne_of_gt (convB_pos x hx _)
  field_simp
  have hd := det_id x d
  have hpow : (-1 : ℚ) ^ (d + 2) = (-1) ^ d := by
    rw [pow_add]; norm_num
  rw [hpow] at hd
  linear_combination hd

/-! ## The reciprocal trap, as Lean objects -/

/-- Trap level coefficients: the b0-folded (reciprocal)
    fraction's levels (1,1), (1,x), (2,1), (2,x), ... -/
def cfA' (n : ℕ) : ℚ := ((max 1 ((n + 1) / 2) : ℕ) : ℚ)

def cfB' (x : ℚ) (n : ℕ) : ℚ := if n % 2 = 0 then x else 1

/-- Trap numerators: A'_0 = x (the folded leading level),
    A'_1 = x + 1 (phantom A'_{-1} = 1), then the recurrence. -/
def trapA (x : ℚ) : ℕ → ℚ
  | 0 => x
  | 1 => x + 1
  | n + 2 => cfB' x (n + 2) * trapA x (n + 1) + cfA' (n + 2) * trapA x n

def trapB (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => 1
  | n + 2 => cfB' x (n + 2) * trapB x (n + 1) + cfA' (n + 2) * trapB x n

/-! ## Tests (native_decide; Lean.ofReduceBool footprint) -/

/-- The depth-40/41 bracket at x = 5/2 is narrower than 1e-9
    (exact value 4.19e-11, computed in e1_bounds.py). -/
theorem test_gap_40_41 :
    |(convA (5 / 2) 41 / convB (5 / 2) 41)
      - (convA (5 / 2) 40 / convB (5 / 2) 40)| < 1 / 10 ^ 9 := by
  native_decide

/-- Trap separation at x = 5/2, depth 41: the true convergent
    is below 1 (F(5/2) = 0.30352...), the trap convergent
    exceeds 3 (1/F(5/2) = 3.29461...). The certificate's
    fraction is the first one. -/
theorem test_trap_separation :
    convA (5 / 2) 41 / convB (5 / 2) 41 < 1
      ∧ 3 < trapA (5 / 2) 41 / trapB (5 / 2) 41 := by
  native_decide

#print axioms det_id
#print axioms conv_gap
#print axioms test_gap_40_41
#print axioms test_trap_separation

end E1Cert
