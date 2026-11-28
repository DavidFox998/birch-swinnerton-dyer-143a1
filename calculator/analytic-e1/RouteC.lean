import Mathlib

open MeasureTheory Filter Topology
open scoped Topology ENNReal

namespace MeasureTheory

/-- Compatibility shim: the pinned Mathlib (4.12.0) has no
`integral_const_mul` for the Bochner integral; it is `integral_smul`
with `smul_eq_mul`. Added 2026-11-28 (mechanical fix-and-rerun). -/
theorem integral_const_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (c : ℝ) (f : α → ℝ) : ∫ a, c * f a ∂μ = c * ∫ a, f a ∂μ := by
  simp_rw [← smul_eq_mul]
  exact integral_smul c f

end MeasureTheory

/-!
# Stieltjes CF limit for E1 — shared base

Goal (all routes): for x > 0, the convergents of the S-fraction
  F(x) = 1/(x + 1/(1 + 1/(x + 2/(1 + 2/(x + ...)))))
converge to e^x * E1(x), where E1(x) = ∫_x^∞ e^{-t}/t dt and
F(x) = ∫_0^∞ e^{-t}/(x+t) dt is its Stieltjes form.

This base proves, trio-only: the determinant identity, the gap
formula, gap -> 0 (elementary factorial/harmonic bounds),
monotone bracketing and existence of the CF limit L with
|L - C_d| <= gap_d, the integral theory of F (integrability,
0 < F < 1/x, U_1 = 1 - xF, F = e^x E1), the Möbius composition
formula, and the difference formula F - C_n in terms of the
fraction tail. The routes differ in how they identify L = F.
-/

namespace StieltjesE1

noncomputable def E1 (x : ℝ) : ℝ := ∫ t in Set.Ioi x, Real.exp (-t) / t

noncomputable def F (x : ℝ) : ℝ := ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) / (x + t)

/-- Level coefficients of the S-fraction, 1-indexed. -/
def cfA (n : ℕ) : ℝ := ((max 1 (n / 2) : ℕ) : ℝ)

def cfB (x : ℝ) (n : ℕ) : ℝ := if n % 2 = 1 then x else 1

/-- Convergent numerators: A_0 = 0, A_1 = 1,
    A_{n+2} = b_{n+2} A_{n+1} + a_{n+2} A_n. -/
def convA (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => cfB x (n + 2) * convA x (n + 1) + cfA (n + 2) * convA x n

/-- Convergent denominators: B_0 = 1, B_1 = x, same recurrence. -/
def convB (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | n + 2 => cfB x (n + 2) * convB x (n + 1) + cfA (n + 2) * convB x n

/-- The bracket width |C_{d+1} - C_d|. -/
noncomputable def gap (x : ℝ) (d : ℕ) : ℝ :=
  (∏ i ∈ Finset.range (d + 1), cfA (i + 1)) / (convB x (d + 1) * convB x d)

/-- The determinant identity. -/
theorem det_id (x : ℝ) (d : ℕ) :
    convA x (d + 1) * convB x d - convA x d * convB x (d + 1)
      = (-1) ^ (d + 2) * ∏ i ∈ Finset.range (d + 1), cfA (i + 1) := by
  induction d with
  | zero => norm_num [convA, convB, cfA, cfB]
  | succ d ih =>
    have hA : convA x (d + 2) = cfB x (d + 2) * convA x (d + 1) + cfA (d + 2) * convA x d := rfl
    have hB : convB x (d + 2) = cfB x (d + 2) * convB x (d + 1) + cfA (d + 2) * convB x d := rfl
    rw [hA, hB, Finset.prod_range_succ]
    linear_combination (-cfA (d + 2)) * ih

theorem cfA_ge_one (n : ℕ) : 1 ≤ cfA n := by
  unfold cfA
  exact_mod_cast Nat.le_max_left 1 (n / 2)

theorem convB_pos (x : ℝ) (hx : 0 < x) : ∀ d, 0 < convB x d := by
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

theorem prod_cfA_pos (d : ℕ) : 0 < ∏ i ∈ Finset.range d, cfA (i + 1) :=
  Finset.prod_pos (fun i _ => lt_of_lt_of_le one_pos (cfA_ge_one _))

/-- The gap formula: C_{d+1} - C_d = (-1)^d * gap_d. -/
theorem conv_gap (x : ℝ) (hx : 0 < x) (d : ℕ) :
    convA x (d + 1) / convB x (d + 1) - convA x d / convB x d
      = (-1) ^ d * gap x d := by
  have h1 : convB x (d + 1) ≠ 0 := ne_of_gt (convB_pos x hx _)
  have h2 : convB x d ≠ 0 := ne_of_gt (convB_pos x hx _)
  have hd := det_id x d
  have hpow : (-1 : ℝ) ^ (d + 2) = (-1) ^ d := by
    rw [pow_add]; norm_num
  rw [hpow] at hd
  unfold gap
  field_simp
  linear_combination hd

theorem gap_pos (x : ℝ) (hx : 0 < x) (d : ℕ) : 0 < gap x d := by
  unfold gap
  exact div_pos (prod_cfA_pos _) (mul_pos (convB_pos x hx _) (convB_pos x hx _))

/-- The gap strictly decreases. -/
theorem gap_antitone_step (x : ℝ) (hx : 0 < x) (d : ℕ) : gap x (d + 1) < gap x d := by
  have hprod : 0 < ∏ i ∈ Finset.range (d + 1), cfA (i + 1) := prod_cfA_pos _
  have hrec : convB x (d + 2) = cfB x (d + 2) * convB x (d + 1) + cfA (d + 2) * convB x d := rfl
  have hcfB : 0 < cfB x (d + 2) := by
    unfold cfB
    split_ifs
    · exact hx
    · norm_num
  have hkey : cfA (d + 2) * convB x d < convB x (d + 2) := by
    rw [hrec]
    nlinarith [mul_pos hcfB (convB_pos x hx (d + 1)), cfA_ge_one (d + 2),
      convB_pos x hx d, convB_pos x hx (d + 1)]
  have hmul := mul_lt_mul_of_pos_left hkey (mul_pos hprod (convB_pos x hx (d + 1)))
  unfold gap
  rw [Finset.prod_range_succ,
    div_lt_div_iff (mul_pos (convB_pos x hx (d + 2)) (convB_pos x hx (d + 1)))
      (mul_pos (convB_pos x hx (d + 1)) (convB_pos x hx d))]
  nlinarith [hmul, hprod, convB_pos x hx (d + 1), convB_pos x hx (d + 2), convB_pos x hx d]

theorem cfB_even (x : ℝ) (m : ℕ) : cfB x (2 * m) = 1 := by
  unfold cfB
  have h : (2 * m) % 2 ≠ 1 := by omega
  rw [if_neg h]

theorem cfB_odd (x : ℝ) (m : ℕ) : cfB x (2 * m + 1) = x := by
  unfold cfB
  have h : (2 * m + 1) % 2 = 1 := by omega
  rw [if_pos h]

theorem cfA_two_mul (m : ℕ) : cfA (2 * m) = ((max 1 m : ℕ) : ℝ) := by
  unfold cfA
  have h : (2 * m) / 2 = m := by omega
  rw [h]

theorem cfA_two_mul_add_one (m : ℕ) : cfA (2 * m + 1) = ((max 1 m : ℕ) : ℝ) := by
  unfold cfA
  have h : (2 * m + 1) / 2 = m := by omega
  rw [h]

theorem cfA_two_mul_add_two (m : ℕ) : cfA (2 * m + 2) = ((m : ℝ) + 1) := by
  have e : 2 * m + 2 = 2 * (m + 1) := by ring
  rw [e, cfA_two_mul]
  have h : max 1 (m + 1) = m + 1 := Nat.max_eq_right (by omega)
  rw [h]
  push_cast
  ring

/-- Product of the first 2(k+1) level numerators: (k+1)! * k!. -/
theorem prod_cfA_two_mul : ∀ k : ℕ,
    ∏ i ∈ Finset.range (2 * (k + 1)), cfA (i + 1) = (Nat.factorial (k + 1) : ℝ) * (Nat.factorial k : ℝ) := by
  intro k
  induction k with
  | zero => norm_num [Finset.prod_range_succ, cfA]
  | succ k ih =>
    have h1 : 2 * (k + 2) = 2 * (k + 1) + 2 := by ring
    rw [h1, Finset.prod_range_succ, Finset.prod_range_succ, ih]
    have e1 : cfA (2 * (k + 1) + 1) = ((k : ℝ) + 1) := by
      rw [cfA_two_mul_add_one]
      have h : max 1 (k + 1) = k + 1 := Nat.max_eq_right (by omega)
      rw [h]
      push_cast
      ring
    have e2 : cfA (2 * (k + 1) + 1 + 1) = ((k : ℝ) + 2) := by
      have e : 2 * (k + 1) + 1 + 1 = 2 * (k + 1) + 2 := by ring
      rw [e, cfA_two_mul_add_two]
      push_cast
      ring
    rw [e1, e2]
    simp only [Nat.factorial_succ]
    push_cast
    ring

/-- Factorial lower bound, even denominators. -/
theorem convB_even_ge (x : ℝ) (hx : 0 < x) : ∀ m, (Nat.factorial m : ℝ) ≤ convB x (2 * m) := by
  intro m
  induction m with
  | zero => simp [convB]
  | succ m ih =>
    have hrec : convB x (2 * (m + 1)) = cfB x (2 * m + 2) * convB x (2 * m + 1)
        + cfA (2 * m + 2) * convB x (2 * m) := by
      have e : 2 * (m + 1) = (2 * m) + 2 := by ring
      rw [e]
      rfl
    have hb : cfB x (2 * m + 2) = 1 := by
      have e : 2 * m + 2 = 2 * (m + 1) := by ring
      rw [e]
      exact cfB_even x (m + 1)
    have ha : cfA (2 * m + 2) = ((m : ℝ) + 1) := cfA_two_mul_add_two m
    have hterm : 0 ≤ cfB x (2 * m + 2) * convB x (2 * m + 1) :=
      mul_nonneg (by rw [hb]; norm_num) (le_of_lt (convB_pos x hx _))
    rw [Nat.factorial_succ]
    push_cast
    rw [hrec, ha]
    nlinarith [ih, hterm, convB_pos x hx (2 * m), Nat.factorial_pos (n := m)]

/-- Factorial lower bound, odd denominators. -/
theorem convB_odd_ge (x : ℝ) (hx : 0 < x) : ∀ m, (Nat.factorial m : ℝ) * x ≤ convB x (2 * m + 1) := by
  intro m
  induction m with
  | zero => simp [convB]
  | succ m ih =>
    have hrec : convB x (2 * (m + 1) + 1) = cfB x (2 * m + 3) * convB x (2 * m + 2)
        + cfA (2 * m + 3) * convB x (2 * m + 1) := by
      have e : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by ring
      rw [e]
      rfl
    have hb : cfB x (2 * m + 3) = x := by
      have e : 2 * m + 3 = 2 * (m + 1) + 1 := by ring
      rw [e]
      exact cfB_odd x (m + 1)
    have ha : cfA (2 * m + 3) = ((m : ℝ) + 1) := by
      have e : 2 * m + 3 = 2 * (m + 1) + 1 := by ring
      rw [e, cfA_two_mul_add_one]
      have h : max 1 (m + 1) = m + 1 := Nat.max_eq_right (by omega)
      rw [h]
      push_cast
      ring
    have hterm : 0 ≤ cfB x (2 * m + 3) * convB x (2 * m + 2) :=
      mul_nonneg (by rw [hb]; exact le_of_lt hx) (le_of_lt (convB_pos x hx _))
    rw [Nat.factorial_succ]
    push_cast
    rw [hrec, ha]
    nlinarith [ih, hterm, hx, Nat.factorial_pos (n := m)]

/-- The harmonic numbers. -/
noncomputable def harm (m : ℕ) : ℝ := ∑ i ∈ Finset.range m, (1 / (i + 1) : ℝ)

/-- Denominator growth with the harmonic correction: the
    beta_m = B_{2m}/m! grows at least like 1 + x (H_m - 1). -/
theorem convB_even_ge_harm (x : ℝ) (hx : 0 < x) :
    ∀ m, (Nat.factorial m : ℝ) * (1 + x * (harm m - 1)) ≤ convB x (2 * m) := by
  intro m
  induction m with
  | zero =>
    simp [harm, convB]
    nlinarith [hx]
  | succ m ih =>
    have hrec : convB x (2 * (m + 1)) = cfB x (2 * m + 2) * convB x (2 * m + 1)
        + cfA (2 * m + 2) * convB x (2 * m) := by
      have e : 2 * (m + 1) = (2 * m) + 2 := by ring
      rw [e]
      rfl
    have hb : cfB x (2 * m + 2) = 1 := by
      have e : 2 * m + 2 = 2 * (m + 1) := by ring
      rw [e]
      exact cfB_even x (m + 1)
    have ha : cfA (2 * m + 2) = ((m : ℝ) + 1) := cfA_two_mul_add_two m
    have hodd := convB_odd_ge x hx m
    have hharm : harm (m + 1) = harm m + 1 / ((m : ℝ) + 1) := by
      unfold harm
      rw [Finset.sum_range_succ]
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hS : ((m : ℝ) + 1) * (harm (m + 1) - 1) = ((m : ℝ) + 1) * (harm m - 1) + 1 := by
      rw [hharm]
      field_simp
      ring
    have h3 : ((m : ℝ) + 1) * ((Nat.factorial m : ℝ) * (1 + x * (harm m - 1)))
        ≤ ((m : ℝ) + 1) * convB x (2 * m) :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    have hS' : (Nat.factorial m : ℝ) * x * (((m : ℝ) + 1) * (harm (m + 1) - 1))
        = (Nat.factorial m : ℝ) * x * (((m : ℝ) + 1) * (harm m - 1) + 1) :=
      congrArg (fun y => (Nat.factorial m : ℝ) * x * y) hS
    rw [Nat.factorial_succ]
    push_cast
    rw [hrec, hb, ha]
    nlinarith [hodd, h3, hS, hS', hx, (Nat.cast_nonneg (Nat.factorial m) : (0 : ℝ) ≤ (Nat.factorial m : ℝ))]

/-- The even gap bound: gap_{2m} <= 1 / (x (1 + x (H_m - 1))). -/
theorem gap_even_le (x : ℝ) (hx : 0 < x) : ∀ k,
    gap x (2 * (k + 1)) ≤ 1 / (x * (1 + x * (harm (k + 1) - 1))) := by
  intro k
  have hH : (1:ℝ) ≤ harm (k + 1) := by
    have hfun : harm (k + 1) = ∑ i ∈ Finset.range (k + 1), (1:ℝ) / ((i:ℝ) + 1) := rfl
    rw [hfun]
    have hterm : (1:ℝ) / (((0:ℕ) : ℝ) + 1) ≤ ∑ i ∈ Finset.range (k + 1), (1:ℝ) / ((i:ℝ) + 1) := by
      apply Finset.single_le_sum (f := fun i : ℕ => (1:ℝ) / ((i:ℝ) + 1))
      · intro i _
        positivity
      · exact Finset.mem_range.mpr (Nat.succ_pos k)
    have e0 : (1:ℝ) / (((0:ℕ) : ℝ) + 1) = 1 := by norm_num
    rw [e0] at hterm
    exact hterm
  have hnum : ∏ i ∈ Finset.range (2 * (k + 1) + 1), cfA (i + 1)
      = ((Nat.factorial (k + 1) : ℝ)) ^ 2 := by
    rw [Finset.prod_range_succ, prod_cfA_two_mul]
    have e1 : cfA (2 * (k + 1) + 1) = ((k : ℝ) + 1) := by
      rw [cfA_two_mul_add_one]
      have h : max 1 (k + 1) = k + 1 := Nat.max_eq_right (by omega)
      rw [h]
      push_cast
      ring
    rw [e1, Nat.factorial_succ]
    push_cast
    ring
  have hden : convB x (2 * (k + 1) + 1) * convB x (2 * (k + 1))
      ≥ (Nat.factorial (k + 1) : ℝ) * x * ((Nat.factorial (k + 1) : ℝ) * (1 + x * (harm (k + 1) - 1))) :=
    mul_le_mul (convB_odd_ge x hx (k + 1)) (convB_even_ge_harm x hx (k + 1))
      (mul_nonneg (Nat.cast_nonneg _) (by
        have hnn : (0:ℝ) ≤ x * (harm (k + 1) - 1) :=
          mul_nonneg hx.le (sub_nonneg.mpr hH)
        linarith))
      (le_of_lt (convB_pos x hx _))
  have hpos1 : (0:ℝ) < (Nat.factorial (k + 1) : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
  have hgap : gap x (2 * (k + 1))
      = (∏ i ∈ Finset.range (2 * (k + 1) + 1), cfA (i + 1))
        / (convB x (2 * (k + 1) + 1) * convB x (2 * (k + 1))) := rfl
  rw [hgap, hnum]
  have h2 : ((Nat.factorial (k + 1) : ℝ)) ^ 2
      / ((Nat.factorial (k + 1) : ℝ) * x * ((Nat.factorial (k + 1) : ℝ) * (1 + x * (harm (k + 1) - 1))))
      = 1 / (x * (1 + x * (harm (k + 1) - 1))) := by
    have hne : (1:ℝ) + x * (harm (k + 1) - 1) ≠ 0 := by
      have hnn : (0:ℝ) ≤ x * (harm (k + 1) - 1) :=
        mul_nonneg hx.le (sub_nonneg.mpr hH)
      exact ne_of_gt (by linarith)
    field_simp [hx.ne', hpos1.ne', hne]
    ring
  rw [← h2]
  have hDbound : (0:ℝ) < (Nat.factorial (k + 1) : ℝ) * x * ((Nat.factorial (k + 1) : ℝ) * (1 + x * (harm (k + 1) - 1))) :=
    mul_pos (mul_pos hpos1 hx)
      (mul_pos hpos1 (lt_of_lt_of_le one_pos (le_add_of_nonneg_right
        (mul_nonneg (le_of_lt hx) (by linarith)))))
  have hDact : (0:ℝ) < convB x (2 * (k + 1) + 1) * convB x (2 * (k + 1)) :=
    mul_pos (convB_pos x hx _) (convB_pos x hx _)
  rw [div_le_div_left (pow_pos hpos1 2) hDact hDbound]
  exact hden

/-- The gap tends to 0. -/
theorem gap_tendsto_zero (x : ℝ) (hx : 0 < x) : Tendsto (gap x) atTop (𝓝 0) := by
  have hanti : Antitone (gap x) :=
    antitone_nat_of_succ_le (fun d => le_of_lt (gap_antitone_step x hx d))
  have hharm : Tendsto harm atTop atTop := by
    have h := Real.tendsto_sum_range_one_div_nat_succ_atTop
    exact h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := (Filter.tendsto_atTop_atTop.mp hharm) (1 + 1 / (x ^ 2 * ε))
  refine ⟨2 * (M + 2), fun d hd => ?_⟩
  have hM2 : harm (M + 2) - 1 ≥ 1 / (x ^ 2 * ε) := by
    have h1 : harm (M + 2) ≥ harm M := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : M ≤ M + 2))
      intro i _ _
      positivity
    linarith [hM M le_rfl]
  have hbound : gap x d ≤ 1 / (x ^ 2 * (harm (M + 2) - 1)) := by
    calc gap x d ≤ gap x (2 * (M + 2)) := hanti (by omega)
    _ ≤ 1 / (x * (1 + x * (harm (M + 2) - 1))) := gap_even_le x hx (M + 1)
    _ ≤ 1 / (x ^ 2 * (harm (M + 2) - 1)) := by
      apply one_div_le_one_div_of_le (by
        have h3 : (0:ℝ) < harm (M + 2) - 1 := lt_of_lt_of_le (by positivity) hM2
        positivity)
      nlinarith [hx, hM2, mul_self_nonneg (harm (M + 2) - 1)]
  have hs2 : harm (M + 2) = harm M + 1 / ((M : ℝ) + 1) + 1 / ((M : ℝ) + 2) := by
    have g1 : harm (M + 1) = harm M + 1 / ((M : ℝ) + 1) := by
      unfold harm
      rw [Finset.sum_range_succ]
    have g2 : harm (M + 2) = harm (M + 1) + 1 / ((M : ℝ) + 2) := by
      have e : M + 2 = (M + 1) + 1 := by omega
      rw [e]
      unfold harm
      rw [Finset.sum_range_succ]
      push_cast
      ring
    rw [g2, g1]
  have hM2s : harm (M + 2) - 1 > 1 / (x ^ 2 * ε) := by
    have hM' := hM M le_rfl
    have hp1 : (0:ℝ) < 1 / ((M : ℝ) + 1) := by positivity
    have hp2 : (0:ℝ) < 1 / ((M : ℝ) + 2) := by positivity
    linarith
  have hfin : 1 / (x ^ 2 * (harm (M + 2) - 1)) < ε := by
    rw [div_lt_iff (by
      have h3 : (0:ℝ) < harm (M + 2) - 1 :=
        lt_trans (by positivity : (0:ℝ) < 1 / (x ^ 2 * ε)) hM2s
      positivity)]
    have h4 : ε * (x ^ 2 * (harm (M + 2) - 1)) > ε * (x ^ 2 * (1 / (x ^ 2 * ε))) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hM2s (by positivity)) hε
    have h5 : ε * (x ^ 2 * (1 / (x ^ 2 * ε))) = 1 := by
      field_simp
      ring
    linarith [h4, h5]
  rw [Real.dist_eq, sub_zero, abs_of_pos (gap_pos x hx d)]
  exact lt_of_le_of_lt hbound hfin

/-- The CF limit exists and every convergent lies within one gap
    of it. -/
theorem conv_tendsto (x : ℝ) (hx : 0 < x) :
    ∃ L, Tendsto (fun d => convA x d / convB x d) atTop (𝓝 L) ∧
      ∀ d, |L - convA x d / convB x d| ≤ gap x d := by
  have hstep : ∀ d, convA x (d + 1) / convB x (d + 1) - convA x d / convB x d
      = (-1) ^ d * gap x d := fun d => conv_gap x hx d
  have hgap_pos : ∀ d, 0 < gap x d := fun d => gap_pos x hx d
  have hgap_anti : Antitone (gap x) :=
    antitone_nat_of_succ_le (fun d => le_of_lt (gap_antitone_step x hx d))
  have hstep_even : ∀ m, convA x (2 * m + 1) / convB x (2 * m + 1)
      - convA x (2 * m) / convB x (2 * m) = gap x (2 * m) := by
    intro m
    have h := hstep (2 * m)
    rwa [Even.neg_one_pow ⟨m, two_mul m⟩, one_mul] at h
  have hstep_odd : ∀ m, convA x (2 * m + 2) / convB x (2 * m + 2)
      - convA x (2 * m + 1) / convB x (2 * m + 1) = - gap x (2 * m + 1) := by
    intro m
    have h : convA x (2 * m + 1 + 1) / convB x (2 * m + 1 + 1)
        - convA x (2 * m + 1) / convB x (2 * m + 1)
        = - gap x (2 * m + 1) := by
      have h0 := hstep (2 * m + 1)
      rwa [Odd.neg_one_pow ⟨m, rfl⟩, neg_one_mul] at h0
    exact h
  have hev_mono : Monotone (fun m => convA x (2 * m) / convB x (2 * m)) := by
    apply monotone_nat_of_le_succ
    intro m
    have e : 2 * (m + 1) = 2 * m + 2 := by ring
    rw [e]
    have h1 := hstep_even m
    have h2 := hstep_odd m
    have h3 : gap x (2 * m + 1) ≤ gap x (2 * m) := hgap_anti (by omega)
    linarith [hgap_pos (2 * m), hgap_pos (2 * m + 1)]
  have hodd_anti : Antitone (fun m => convA x (2 * m + 1) / convB x (2 * m + 1)) := by
    apply antitone_nat_of_succ_le
    intro m
    have e : 2 * (m + 1) + 1 = 2 * m + 3 := by ring
    rw [e]
    have h1 : convA x (2 * m + 3) / convB x (2 * m + 3)
        - convA x (2 * m + 2) / convB x (2 * m + 2) = gap x (2 * m + 2) := by
      have h0 : convA x (2 * m + 2 + 1) / convB x (2 * m + 2 + 1)
          - convA x (2 * m + 2) / convB x (2 * m + 2)
          = gap x (2 * m + 2) := by
        have hs := hstep (2 * m + 2)
        rwa [Even.neg_one_pow ⟨m + 1, by ring⟩, one_mul] at hs
      exact h0
    have h2 := hstep_odd m
    have h3 : gap x (2 * m + 2) ≤ gap x (2 * m + 1) := hgap_anti (by omega)
    linarith [hgap_pos (2 * m + 1), hgap_pos (2 * m + 2)]
  have hbdd : BddAbove (Set.range (fun m => convA x (2 * m) / convB x (2 * m))) := by
    refine ⟨convA x 1 / convB x 1, ?_⟩
    rintro _ ⟨m, rfl⟩
    have h1 : convA x (2 * m) / convB x (2 * m)
        ≤ convA x (2 * m + 1) / convB x (2 * m + 1) := by
      have h := hstep_even m
      linarith [hgap_pos (2 * m)]
    have h2 : convA x (2 * m + 1) / convB x (2 * m + 1)
        ≤ convA x 1 / convB x 1 := by
      have h := hodd_anti (Nat.zero_le m)
      simpa using h
    linarith
  refine ⟨⨆ m, convA x (2 * m) / convB x (2 * m), ?_, ?_⟩
  · have hL : ∀ M, convA x (2 * M) / convB x (2 * M)
        ≤ ⨆ m, convA x (2 * m) / convB x (2 * m)
        ∧ ⨆ m, convA x (2 * m) / convB x (2 * m)
        ≤ convA x (2 * M + 1) / convB x (2 * M + 1) := by
      intro M
      constructor
      · exact le_ciSup hbdd M
      · apply ciSup_le
        intro m
        rcases le_or_lt m M with h | h
        · have h1 := hev_mono h
          have h2 : convA x (2 * M) / convB x (2 * M)
              ≤ convA x (2 * M + 1) / convB x (2 * M + 1) := by
            have hs := hstep_even M
            linarith [hgap_pos (2 * M)]
          linarith
        · obtain ⟨k, hk⟩ : ∃ k, m = M + 1 + k := ⟨m - M - 1, by omega⟩
          have hj : M ≤ m - 1 := by omega
          have hC : convA x (2 * (m - 1) + 2) / convB x (2 * (m - 1) + 2)
              - convA x (2 * (m - 1) + 1) / convB x (2 * (m - 1) + 1)
              = - gap x (2 * (m - 1) + 1) := hstep_odd (m - 1)
          have ei : 2 * (m - 1) + 2 = 2 * m := by omega
          rw [ei] at hC
          have hodd : convA x (2 * (m - 1) + 1) / convB x (2 * (m - 1) + 1)
              ≤ convA x (2 * M + 1) / convB x (2 * M + 1) := hodd_anti hj
          linarith [hgap_pos (2 * (m - 1) + 1)]
    have hCb : ∀ M d, 2 * M ≤ d →
        convA x (2 * M) / convB x (2 * M) ≤ convA x d / convB x d
        ∧ convA x d / convB x d ≤ convA x (2 * M + 1) / convB x (2 * M + 1) := by
      intro M d hd
      rcases Nat.even_or_odd d with ⟨j, hj⟩ | ⟨j, hj⟩
      · have hj' : d = 2 * j := by omega
        have hjM : M ≤ j := by omega
        constructor
        · rw [hj']
          exact hev_mono hjM
        · rw [hj']
          have h1 : convA x (2 * j) / convB x (2 * j)
              ≤ convA x (2 * j + 1) / convB x (2 * j + 1) := by
            have hs := hstep_even j
            linarith [hgap_pos (2 * j)]
          have h2 : convA x (2 * j + 1) / convB x (2 * j + 1)
              ≤ convA x (2 * M + 1) / convB x (2 * M + 1) := hodd_anti hjM
          linarith
      · have hj' : d = 2 * j + 1 := hj
        have hjM : M ≤ j := by omega
        constructor
        · rw [hj']
          have h1 : convA x (2 * j) / convB x (2 * j)
              ≤ convA x (2 * j + 1) / convB x (2 * j + 1) := by
            have hs := hstep_even j
            linarith [hgap_pos (2 * j)]
          have h2 : convA x (2 * M) / convB x (2 * M)
              ≤ convA x (2 * j) / convB x (2 * j) := hev_mono hjM
          linarith
        · rw [hj']
          exact hodd_anti hjM
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M0, hM0⟩ := (Metric.tendsto_atTop.mp (gap_tendsto_zero x hx)) ε hε
    refine ⟨2 * M0, fun d hd => ?_⟩
    have hLd := (hL M0).1
    have hLu := (hL M0).2
    have hCd := (hCb M0 d hd).1
    have hCu := (hCb M0 d hd).2
    have hgapM : dist (gap x (2 * M0)) 0 < ε := hM0 (2 * M0) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_pos (hgap_pos _)] at hgapM
    have hstepM := hstep_even M0
    rw [Real.dist_eq]
    rw [abs_sub_lt_iff]
    constructor <;> linarith [hgap_pos (2 * M0)]
  · intro d
    rcases Nat.even_or_odd d with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hj' : d = 2 * j := by omega
      have hle : convA x (2 * j) / convB x (2 * j)
          ≤ ⨆ m, convA x (2 * m) / convB x (2 * m) := le_ciSup hbdd j
      have hub : ⨆ m, convA x (2 * m) / convB x (2 * m)
          ≤ convA x (2 * j + 1) / convB x (2 * j + 1) := by
        apply ciSup_le
        intro m
        rcases le_or_lt m j with h | h
        · have h1 := hev_mono h
          have h2 : convA x (2 * j) / convB x (2 * j)
              ≤ convA x (2 * j + 1) / convB x (2 * j + 1) := by
            have hs := hstep_even j
            linarith [hgap_pos (2 * j)]
          linarith
        · obtain ⟨k, hk⟩ : ∃ k, m = j + 1 + k := ⟨m - j - 1, by omega⟩
          have hjm : j ≤ m - 1 := by omega
          have hC : convA x (2 * (m - 1) + 2) / convB x (2 * (m - 1) + 2)
              - convA x (2 * (m - 1) + 1) / convB x (2 * (m - 1) + 1)
              = - gap x (2 * (m - 1) + 1) := hstep_odd (m - 1)
          have ei : 2 * (m - 1) + 2 = 2 * m := by omega
          rw [ei] at hC
          have hodd : convA x (2 * (m - 1) + 1) / convB x (2 * (m - 1) + 1)
              ≤ convA x (2 * j + 1) / convB x (2 * j + 1) := hodd_anti hjm
          linarith [hgap_pos (2 * (m - 1) + 1)]
      have hs := hstep_even j
      rw [hj', abs_le]
      constructor <;> linarith [hgap_pos (2 * j)]
    · have hj' : d = 2 * j + 1 := hj
      have hub : ⨆ m, convA x (2 * m) / convB x (2 * m)
          ≤ convA x (2 * j + 1) / convB x (2 * j + 1) := by
        apply ciSup_le
        intro m
        rcases le_or_lt m j with h | h
        · have h1 := hev_mono h
          have h2 : convA x (2 * j) / convB x (2 * j)
              ≤ convA x (2 * j + 1) / convB x (2 * j + 1) := by
            have hs := hstep_even j
            linarith [hgap_pos (2 * j)]
          linarith
        · obtain ⟨k, hk⟩ : ∃ k, m = j + 1 + k := ⟨m - j - 1, by omega⟩
          have hjm : j ≤ m - 1 := by omega
          have hC : convA x (2 * (m - 1) + 2) / convB x (2 * (m - 1) + 2)
              - convA x (2 * (m - 1) + 1) / convB x (2 * (m - 1) + 1)
              = - gap x (2 * (m - 1) + 1) := hstep_odd (m - 1)
          have ei : 2 * (m - 1) + 2 = 2 * m := by omega
          rw [ei] at hC
          have hodd : convA x (2 * (m - 1) + 1) / convB x (2 * (m - 1) + 1)
              ≤ convA x (2 * j + 1) / convB x (2 * j + 1) := hodd_anti hjm
          linarith [hgap_pos (2 * (m - 1) + 1)]
      have hle : convA x (2 * (j + 1)) / convB x (2 * (j + 1))
          ≤ ⨆ m, convA x (2 * m) / convB x (2 * m) := le_ciSup hbdd (j + 1)
      have hC : convA x (2 * (j + 1)) / convB x (2 * (j + 1))
          = convA x (2 * j + 2) / convB x (2 * j + 2) := by
        have e : 2 * (j + 1) = 2 * j + 2 := by ring
        rw [e]
      have hs := hstep_odd j
      rw [hj', abs_le]
      rw [hC] at hle
      constructor <;> linarith [hgap_pos (2 * j + 1)]

/-! ## Integral theory of F -/

theorem int_exp_neg_pow (k : ℕ) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ k) (Set.Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := (k : ℝ) + 1) (by positivity)
  have hfun : (fun t : ℝ => Real.exp (-t) * t ^ ((k : ℝ) + 1 - 1))
      = (fun t : ℝ => Real.exp (-t) * t ^ k) := by
    funext t
    have e : ((k : ℝ) + 1 - 1) = (k : ℝ) := by ring
    rw [e, Real.rpow_natCast]
  rwa [hfun] at h

theorem int_exp_neg : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi 0) := by
  simpa using int_exp_neg_pow 0

theorem int_exp_neg_Ioi0 : ∫ t in Set.Ioi (0:ℝ), Real.exp (-t) = 1 := by
  have h := Real.Gamma_eq_integral (s := 1) (by norm_num)
  have hG : Real.Gamma 1 = 1 := by
    simpa using Real.Gamma_nat_eq_factorial 0
  rw [hG] at h
  have hfun : (∫ t in Set.Ioi (0:ℝ), Real.exp (-t) * t ^ ((1:ℝ) - 1))
      = ∫ t in Set.Ioi (0:ℝ), Real.exp (-t) := by
    apply MeasureTheory.setIntegral_congr measurableSet_Ioi
    intro t _
    show Real.exp (-t) * t ^ ((1:ℝ) - 1) = Real.exp (-t)
    rw [show (1:ℝ) - 1 = 0 by norm_num, Real.rpow_zero, mul_one]
  rw [hfun] at h
  exact h.symm

/-- An integral over Ioi 0 of an everywhere-positive integrable
    function is positive. -/
theorem integral_pos_of_pos_on_Ioi {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioi 0))
    (hpos : ∀ t ∈ Set.Ioi (0:ℝ), 0 < g t) :
    0 < ∫ t in Set.Ioi (0:ℝ), g t := by
  have hf : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Set.Ioi 0)] g := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    exact le_of_lt (hpos t ht)
  have hsupp : Set.Ioi (0:ℝ) ⊆ Function.support g :=
    fun t ht => (hpos t ht).ne'
  have hmeas : (0 : ℝ≥0∞) < (volume.restrict (Set.Ioi (0:ℝ))) (Function.support g) := by
    calc (0 : ℝ≥0∞) < volume (Set.Ioi (0:ℝ)) := by
          rw [Real.volume_Ioi]; simp
      _ = (volume.restrict (Set.Ioi (0:ℝ))) (Set.Ioi (0:ℝ)) := by
          rw [Measure.restrict_apply measurableSet_Ioi, Set.inter_self]
      _ ≤ (volume.restrict (Set.Ioi (0:ℝ))) (Function.support g) := measure_mono hsupp
  exact (MeasureTheory.integral_pos_iff_support_of_nonneg_ae hf hg).mpr hmeas

theorem F_integrable (x : ℝ) (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) / (x + t)) (Set.Ioi 0) := by
  have hg : IntegrableOn (fun t : ℝ => Real.exp (-t) / x) (Set.Ioi 0) :=
    Integrable.div_const int_exp_neg x
  refine Integrable.mono' hg ?_ ?_
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    apply ContinuousOn.div
    · exact (Real.continuous_exp.comp continuous_neg).continuousOn
    · exact continuousOn_const.add continuousOn_id
    · intro t ht
      exact ne_of_gt (add_pos hx ht)
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0:ℝ) < t := ht
    have h1 : ‖Real.exp (-t) / (x + t)‖ = Real.exp (-t) / (x + t) :=
      Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) (le_of_lt (add_pos hx ht0)))
    rw [h1, div_le_div_iff (add_pos hx ht0) hx]
    nlinarith [Real.exp_pos (-t), ht0, hx]

theorem F_pos (x : ℝ) (hx : 0 < x) : 0 < F x := by
  unfold F
  apply integral_pos_of_pos_on_Ioi (F_integrable x hx)
  intro t ht
  exact div_pos (Real.exp_pos _) (add_pos hx ht)

theorem F_lt (x : ℝ) (hx : 0 < x) : F x < 1 / x := by
  have hdiff : (0:ℝ) < ∫ t in Set.Ioi (0:ℝ),
      (Real.exp (-t) / x - Real.exp (-t) / (x + t)) := by
    apply integral_pos_of_pos_on_Ioi
    · exact Integrable.sub (Integrable.div_const int_exp_neg x) (F_integrable x hx)
    · intro t ht
      have ht0 : (0:ℝ) < t := ht
      have he : Real.exp (-t) / x - Real.exp (-t) / (x + t)
          = Real.exp (-t) * t / (x * (x + t)) := by
        field_simp
        ring
      rw [he]
      exact div_pos (mul_pos (Real.exp_pos _) ht0) (mul_pos hx (add_pos hx ht0))
  have hsub : ∫ t in Set.Ioi (0:ℝ), (Real.exp (-t) / x - Real.exp (-t) / (x + t))
      = (∫ t in Set.Ioi (0:ℝ), Real.exp (-t) / x) - F x := by
    exact MeasureTheory.integral_sub (Integrable.div_const int_exp_neg x) (F_integrable x hx)
  have h1 : ∫ t in Set.Ioi (0:ℝ), Real.exp (-t) / x = 1 / x := by
    rw [MeasureTheory.integral_div, int_exp_neg_Ioi0]
  rw [hsub, h1] at hdiff
  linarith

theorem U1_integrable (x : ℝ) (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) * t / (x + t)) (Set.Ioi 0) := by
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-t) * t) (Set.Ioi 0) := by
    have h := int_exp_neg_pow 1
    rwa [show (fun t : ℝ => Real.exp (-t) * t ^ 1)
      = (fun t : ℝ => Real.exp (-t) * t) from funext fun t => by rw [pow_one]] at h
  have hg : IntegrableOn (fun t : ℝ => Real.exp (-t) * t / x) (Set.Ioi 0) :=
    Integrable.div_const h1 x
  refine Integrable.mono' hg ?_ ?_
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    apply ContinuousOn.div
    · exact (Real.continuous_exp.comp continuous_neg).continuousOn.mul continuousOn_id
    · exact continuousOn_const.add continuousOn_id
    · intro t ht
      exact ne_of_gt (add_pos hx ht)
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0:ℝ) < t := ht
    have h1' : ‖Real.exp (-t) * t / (x + t)‖ = Real.exp (-t) * t / (x + t) :=
      Real.norm_of_nonneg (div_nonneg (mul_nonneg (Real.exp_nonneg _) (le_of_lt ht0))
        (le_of_lt (add_pos hx ht0)))
    rw [h1', div_le_div_iff (add_pos hx ht0) hx]
    have hprod : (0:ℝ) ≤ Real.exp (-t) * t * t :=
      mul_nonneg (mul_nonneg (Real.exp_nonneg _) (le_of_lt ht0)) (le_of_lt ht0)
    nlinarith [hprod]

/-- U_1 = ∫_0^∞ t e^{-t}/(x+t) dt = 1 - x F(x). -/
theorem U1_eq (x : ℝ) (hx : 0 < x) :
    ∫ t in Set.Ioi (0:ℝ), Real.exp (-t) * t / (x + t) = 1 - x * F x := by
  have hcong : (∫ t in Set.Ioi (0:ℝ), Real.exp (-t) * t / (x + t))
      = ∫ t in Set.Ioi (0:ℝ), (Real.exp (-t) - x * (Real.exp (-t) / (x + t))) := by
    apply MeasureTheory.setIntegral_congr measurableSet_Ioi
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    have hxt : (x + t) ≠ 0 := ne_of_gt (add_pos hx ht0)
    field_simp
    ring
  rw [hcong, MeasureTheory.integral_sub int_exp_neg
    (Integrable.const_mul (F_integrable x hx) x), MeasureTheory.integral_const_mul,
    int_exp_neg_Ioi0]
  rfl

/-- The W-integrals W(k,e) = ∫_0^∞ e^{-t} t^k / (x+t)^e dt are
    integrable. -/
theorem WI_integrable (x : ℝ) (hx : 0 < x) (k e : ℕ) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ k / (x + t) ^ e) (Set.Ioi 0) := by
  have hg : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ k / x ^ e) (Set.Ioi 0) :=
    Integrable.div_const (int_exp_neg_pow k) (x ^ e)
  refine Integrable.mono' hg ?_ ?_
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    apply ContinuousOn.div
    · exact (Real.continuous_exp.comp continuous_neg).continuousOn.mul
        (continuousOn_id.pow k)
    · exact (continuousOn_const.add continuousOn_id).pow e
    · intro t ht
      exact pow_ne_zero e (ne_of_gt (add_pos hx ht))
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0:ℝ) < t := ht
    have hxt : (0:ℝ) < x + t := add_pos hx ht0
    have h1 : ‖Real.exp (-t) * t ^ k / (x + t) ^ e‖
        = Real.exp (-t) * t ^ k / (x + t) ^ e :=
      Real.norm_of_nonneg (div_nonneg
        (mul_nonneg (Real.exp_nonneg _) (pow_nonneg (le_of_lt ht0) k))
        (pow_nonneg (le_of_lt hxt) e))
    rw [h1, div_le_div_iff (pow_pos hxt e) (pow_pos hx e)]
    have h3 : (x:ℝ) ^ e ≤ (x + t) ^ e :=
      pow_le_pow_left (le_of_lt hx) (le_add_of_nonneg_right (le_of_lt ht0)) e
    have h4 : (0:ℝ) ≤ Real.exp (-t) * t ^ k :=
      mul_nonneg (Real.exp_nonneg _) (pow_nonneg (le_of_lt ht0) k)
    exact mul_le_mul_of_nonneg_left h3 h4

/-- The substitution t = s + x: F(x) = e^x E1(x). -/
theorem F_eq_exp_mul_E1 (x : ℝ) (hx : 0 < x) : F x = Real.exp x * E1 x := by
  have himg : (fun s : ℝ => s + x) '' Set.Ioi 0 = Set.Ioi x := by
    rw [Set.image_add_const_Ioi, zero_add]
  have hsub : ∫ t in Set.Ioi x, Real.exp (-t) / t
      = ∫ s in Set.Ioi (0:ℝ), Real.exp (-(s + x)) / (s + x) := by
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (f := fun s : ℝ => s + x) (f' := fun _ => (1:ℝ))]
    · simp
    · intro s _
      exact ((hasDerivAt_id s).add_const x).hasDerivWithinAt
    · intro a _ b _ h
      exact add_right_cancel_iff.mp h
  have hF : ∫ s in Set.Ioi (0:ℝ), Real.exp (-(s + x)) / (s + x)
      = Real.exp (-x) * F x := by
    have hfun : (fun s : ℝ => Real.exp (-(s + x)) / (s + x))
        = (fun s => Real.exp (-x) * (Real.exp (-s) / (x + s))) := by
      funext s
      rw [show -(s + x) = -x + -s by ring, Real.exp_add]
      ring
    rw [hfun, MeasureTheory.integral_const_mul]
    rfl
  have hexp : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]
    simp
  unfold E1
  rw [hsub, hF, ← mul_assoc, hexp, one_mul]

/-! ## Möbius composition and the difference formula -/

/-- If the tails satisfy the CF tail recursion, the value is the
    Möbius composition of the convergents with the tail. -/
theorem mobius (x : ℝ) (τ : ℕ → ℝ)
    (hτ : ∀ n, τ n = cfA (n + 1) / (cfB x (n + 1) + τ (n + 1)))
    (hden : ∀ n, cfB x (n + 1) + τ (n + 1) ≠ 0)
    (hcomp : ∀ n, convB x n * τ (n + 1) + convB x (n + 1) ≠ 0) :
    ∀ n, τ 0 = (convA x n * τ (n + 1) + convA x (n + 1))
      / (convB x n * τ (n + 1) + convB x (n + 1)) := by
  intro n
  induction n with
  | zero =>
    have e1 : cfA 1 = 1 := by norm_num [cfA]
    have e2 : cfB x 1 = x := cfB_odd x 0
    show τ 0 = (0 * τ 1 + 1) / (1 * τ 1 + x)
    rw [hτ 0, e1, e2, zero_mul, zero_add, one_mul, add_comm x (τ 1)]
    norm_num
  | succ n ih =>
    have hA : convA x (n + 2)
        = cfB x (n + 2) * convA x (n + 1) + cfA (n + 2) * convA x n := rfl
    have hB : convB x (n + 2)
        = cfB x (n + 2) * convB x (n + 1) + cfA (n + 2) * convB x n := rfl
    have hden2 : convB x n * (cfA (n + 2) / (cfB x (n + 2) + τ (n + 2)))
        + convB x (n + 1)
        = (convB x (n + 1) * τ (n + 2) + convB x (n + 2))
          / (cfB x (n + 2) + τ (n + 2)) := by
      rw [hB]
      field_simp [hden (n + 1)]
      ring
    rw [ih, hτ (n + 1), hden2, hA, hB]
    field_simp [hden (n + 1), hcomp n, hcomp (n + 1)]
    ring

/-- The difference formula: the sign of τ_0 - C_{n+1} is the sign
    of (-1)^{n+1} * τ (n+1), all other factors being positive
    once τ (n+1) > 0 and the composed denominator is positive. -/
theorem diff_formula (x : ℝ) (hx : 0 < x) (τ : ℕ → ℝ)
    (hτ : ∀ n, τ n = cfA (n + 1) / (cfB x (n + 1) + τ (n + 1)))
    (hden : ∀ n, cfB x (n + 1) + τ (n + 1) ≠ 0)
    (hcomp : ∀ n, convB x n * τ (n + 1) + convB x (n + 1) ≠ 0) (n : ℕ) :
    τ 0 - convA x (n + 1) / convB x (n + 1)
      = τ (n + 1) * ((-1) ^ (n + 1) * ∏ i ∈ Finset.range (n + 1), cfA (i + 1))
        / ((convB x n * τ (n + 1) + convB x (n + 1)) * convB x (n + 1)) := by
  have hm := mobius x τ hτ hden hcomp n
  have hd := det_id x n
  have hB1 : convB x (n + 1) ≠ 0 := ne_of_gt (convB_pos x hx _)
  have hform : (convA x n * τ (n + 1) + convA x (n + 1))
        / (convB x n * τ (n + 1) + convB x (n + 1))
      - convA x (n + 1) / convB x (n + 1)
      = (τ (n + 1) * (convA x n * convB x (n + 1) - convA x (n + 1) * convB x n))
        / ((convB x n * τ (n + 1) + convB x (n + 1)) * convB x (n + 1)) := by
    field_simp [hcomp n, hB1]
    ring
  have hdet : convA x n * convB x (n + 1) - convA x (n + 1) * convB x n
      = (-1) ^ (n + 1) * ∏ i ∈ Finset.range (n + 1), cfA (i + 1) := by
    have hpow : (-1 : ℝ) ^ (n + 2) = - ((-1) ^ (n + 1)) := by
      rw [pow_succ]
      ring
    rw [hpow] at hd
    linarith [hd]
  rw [hm, hform, hdet]

/-! ## R-form coefficients and the P-integrals -/

/-- The R-form coefficient pairs: R_n(t) = (α_n t + β_n)/(x + t)
    is the remainder kernel at depth n. -/
def alphaBeta (x : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | 1 => (1, 0)
  | n + 2 => let p := alphaBeta x n
             let q := alphaBeta x (n + 1)
             (cfA (n + 2) * p.1 - cfB x (n + 2) * q.1,
              cfA (n + 2) * p.2 - cfB x (n + 2) * q.2)

theorem alphaBeta_fst_succ_succ (x : ℝ) (n : ℕ) :
    (alphaBeta x (n + 2)).1 = cfA (n + 2) * (alphaBeta x n).1
      - cfB x (n + 2) * (alphaBeta x (n + 1)).1 := rfl

theorem alphaBeta_snd_succ_succ (x : ℝ) (n : ℕ) :
    (alphaBeta x (n + 2)).2 = cfA (n + 2) * (alphaBeta x n).2
      - cfB x (n + 2) * (alphaBeta x (n + 1)).2 := rfl

/-- P_n = ∫_0^∞ e^{-t} R_n(t) dt. -/
noncomputable def P (x : ℝ) (n : ℕ) : ℝ :=
  ∫ t in Set.Ioi (0:ℝ),
    Real.exp (-t) * ((alphaBeta x n).1 * t + (alphaBeta x n).2) / (x + t)

/-- Integrability of a general R-form integrand. -/
theorem R_integrable (x : ℝ) (hx : 0 < x) (α β : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) * (α * t + β) / (x + t))
      (Set.Ioi 0) := by
  have hfun : (fun t : ℝ => Real.exp (-t) * (α * t + β) / (x + t))
      = (fun t => α * (Real.exp (-t) * t / (x + t))
        + β * (Real.exp (-t) / (x + t))) := by
    funext t
    by_cases h : x + t = 0
    · rw [h]
      simp
    · field_simp
      ring
  rw [hfun]
  exact Integrable.add (Integrable.const_mul (U1_integrable x hx) α)
    (Integrable.const_mul (F_integrable x hx) β)

theorem P_integrable (x : ℝ) (hx : 0 < x) (n : ℕ) :
    IntegrableOn (fun t : ℝ => Real.exp (-t)
      * ((alphaBeta x n).1 * t + (alphaBeta x n).2) / (x + t)) (Set.Ioi 0) :=
  R_integrable x hx _ _

/-- P_n in terms of F: P_n = α_n (1 - xF) + β_n F. -/
theorem P_eq (x : ℝ) (hx : 0 < x) (n : ℕ) :
    P x n = (alphaBeta x n).1 * (1 - x * F x) + (alphaBeta x n).2 * F x := by
  have hfun : (fun t : ℝ => Real.exp (-t)
        * ((alphaBeta x n).1 * t + (alphaBeta x n).2) / (x + t))
      = (fun t => (alphaBeta x n).1 * (Real.exp (-t) * t / (x + t))
        + (alphaBeta x n).2 * (Real.exp (-t) / (x + t))) := by
    funext t
    by_cases h : x + t = 0
    · rw [h]
      simp
    · field_simp
      ring
  have hFint : ∫ t in Set.Ioi (0:ℝ),
        (alphaBeta x n).2 * (Real.exp (-t) / (x + t))
      = (alphaBeta x n).2 * F x :=
    MeasureTheory.integral_const_mul _ _
  have hUint : ∫ t in Set.Ioi (0:ℝ),
        (alphaBeta x n).1 * (Real.exp (-t) * t / (x + t))
      = (alphaBeta x n).1 * (1 - x * F x) := by
    rw [MeasureTheory.integral_const_mul, U1_eq x hx]
  unfold P
  rw [hfun, MeasureTheory.integral_add
    (Integrable.const_mul (U1_integrable x hx) _)
    (Integrable.const_mul (F_integrable x hx) _), hUint, hFint]

/-- The first component of the R-form pair: α_n = (-1)^{n+1} A_n. -/
theorem alpha_component (x : ℝ) :
    ∀ n, (alphaBeta x n).1 = (-1) ^ (n + 1) * convA x n := by
  have key : ∀ n, (alphaBeta x n).1 = (-1) ^ (n + 1) * convA x n
      ∧ (alphaBeta x (n + 1)).1 = (-1) ^ (n + 2) * convA x (n + 1) := by
    intro n
    induction n with
    | zero =>
      constructor <;> norm_num [alphaBeta, convA]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hA : convA x (n + 2)
          = cfB x (n + 2) * convA x (n + 1) + cfA (n + 2) * convA x n := rfl
      rw [alphaBeta_fst_succ_succ, ih.1, ih.2, hA]
      ring
  exact fun n => (key n).1

/-- The second component: β_n = (-1)^n (B_n - x A_n). -/
theorem beta_component (x : ℝ) :
    ∀ n, (alphaBeta x n).2 = (-1) ^ n * (convB x n - x * convA x n) := by
  have key : ∀ n, (alphaBeta x n).2 = (-1) ^ n * (convB x n - x * convA x n)
      ∧ (alphaBeta x (n + 1)).2
        = (-1) ^ (n + 1) * (convB x (n + 1) - x * convA x (n + 1)) := by
    intro n
    induction n with
    | zero =>
      constructor <;> norm_num [alphaBeta, convA, convB]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hA : convA x (n + 2)
          = cfB x (n + 2) * convA x (n + 1) + cfA (n + 2) * convA x n := rfl
      have hB : convB x (n + 2)
          = cfB x (n + 2) * convB x (n + 1) + cfA (n + 2) * convB x n := rfl
      rw [alphaBeta_snd_succ_succ, ih.1, ih.2, hA, hB]
      ring
  exact fun n => (key n).1

/-- P_n is, up to sign, the bracket numerator A_n - B_n F. -/
theorem P_eq_bracket (x : ℝ) (hx : 0 < x) (n : ℕ) :
    P x n = (-1) ^ (n + 1) * (convA x n - convB x n * F x) := by
  rw [P_eq x hx n, alpha_component x n, beta_component x n]
  ring

/-- The P-integrals satisfy the same three-term recurrence. -/
theorem P_recurrence (x : ℝ) (hx : 0 < x) (n : ℕ) :
    P x (n + 2) = cfA (n + 2) * P x n - cfB x (n + 2) * P x (n + 1) := by
  rw [P_eq x hx (n + 2), P_eq x hx n, P_eq x hx (n + 1),
    alphaBeta_fst_succ_succ, alphaBeta_snd_succ_succ]
  ring

/-! ## Route C — direct error bound from the integral representation

F - C_n = (-1)^n P_n / B_n exactly (F_sub_C), so the whole
question is the sign of the R-form integrals P_n — the same wall
as Route A, reached without the tail recursion. The second
solution sequence D_n = B_n - x A_n of the continuant recurrence
is verified against its closed form. The one-step integration
by parts identity (C_ibp_identity) is the step the W-tower
iterates: it trades the R-form integral for a W-form integral
plus the boundary term (α + β)/x.
-/

/-- The second solution of the continuant recurrence. -/
def convD (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | n + 2 => cfB x (n + 2) * convD x (n + 1) + cfA (n + 2) * convD x n

theorem convD_eq (x : ℝ) : ∀ n, convD x n = convB x n - x * convA x n := by
  have key : ∀ n, convD x n = convB x n - x * convA x n
      ∧ convD x (n + 1) = convB x (n + 1) - x * convA x (n + 1) := by
    intro n
    induction n with
    | zero =>
      constructor <;> simp [convD, convA, convB] <;> ring
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hD : convD x (n + 2)
          = cfB x (n + 2) * convD x (n + 1) + cfA (n + 2) * convD x n := rfl
      have hB : convB x (n + 2)
          = cfB x (n + 2) * convB x (n + 1) + cfA (n + 2) * convB x n := rfl
      have hA : convA x (n + 2)
          = cfB x (n + 2) * convA x (n + 1) + cfA (n + 2) * convA x n := rfl
      rw [hD, hB, hA, ih.1, ih.2]
      ring
  exact fun n => (key n).1

/-- The exact error formula: F - C_n = (-1)^n P_n / B_n. -/
theorem F_sub_C (x : ℝ) (hx : 0 < x) (n : ℕ) :
    F x - convA x n / convB x n = (-1) ^ n * P x n / convB x n := by
  have hB : convB x n ≠ 0 := ne_of_gt (convB_pos x hx _)
  rw [P_eq_bracket x hx n]
  field_simp
  rw [← mul_assoc, show (-1 : ℝ) ^ n * (-1) ^ (n + 1) = -1 from by
    rw [← pow_add]; exact Odd.neg_one_pow ⟨n, by ring⟩]
  ring

/-- Integrability of a general W-form integrand numerator. -/
theorem R2_integrable (x : ℝ) (hx : 0 < x) (α β : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) * (α * t + β) / (x + t) ^ 2)
      (Set.Ioi 0) := by
  have hfun : (fun t : ℝ => Real.exp (-t) * (α * t + β) / (x + t) ^ 2)
      = (fun t => α * (Real.exp (-t) * t / (x + t) ^ 2)
        + β * (Real.exp (-t) * 1 / (x + t) ^ 2)) := by
    funext t
    by_cases h : x + t = 0
    · rw [h]
      simp
    · field_simp
      ring
  have h2 : IntegrableOn (fun t : ℝ => Real.exp (-t) * 1 / (x + t) ^ 2)
      (Set.Ioi 0) := by
    have h := WI_integrable x hx 0 2
    apply IntegrableOn.congr_fun h _ measurableSet_Ioi
    intro t _
    simp only [pow_zero]
  have hW : IntegrableOn (fun t : ℝ => Real.exp (-t) * t / (x + t) ^ 2)
      (Set.Ioi 0) := by
    simpa using WI_integrable x hx 1 2
  rw [hfun]
  exact Integrable.add (Integrable.const_mul hW α)
    (Integrable.const_mul h2 β)

/-- One integration by parts: the R-form integral plus the
    shifted W-form integral equals the boundary term. -/
theorem C_ibp_identity (x : ℝ) (hx : 0 < x) (α β : ℝ) :
    (∫ t in Set.Ioi (0:ℝ), Real.exp (-t) * (α * t + β) / (x + t))
      + (∫ t in Set.Ioi (0:ℝ), Real.exp (-t) * (α * t + α + β) / (x + t) ^ 2)
      = (α + β) / x := by
  have hderiv : ∀ t ∈ Set.Ici (0:ℝ), HasDerivAt
      (fun s => -(α * s + α + β) * Real.exp (-s) / (x + s))
      (Real.exp (-t) * (α * t + β) / (x + t)
        + Real.exp (-t) * (α * t + α + β) / (x + t) ^ 2) t := by
    intro t ht
    have ht0 : (0:ℝ) ≤ t := ht
    have hxt : (x + t) ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg hx ht0)
    have hnum : HasDerivAt (fun s => -(α * s + α + β) * Real.exp (-s))
        (Real.exp (-t) * (α * t + β)) t := by
      have h1 : HasDerivAt (fun s => α * s + α + β) α t := by
        have h := ((hasDerivAt_id t).const_mul α).add_const (α + β)
        simpa only [mul_one, ← add_assoc] using h
      have h2 : HasDerivAt (fun s => Real.exp (-s)) (- Real.exp (-t)) t := by
        have h := (Real.hasDerivAt_exp (-t)).comp t ((hasDerivAt_id t).neg)
        simpa using h
      have h3 := (h1.mul h2).neg
      convert h3 using 1
      · funext s
        ring
      · ring
    have hden : HasDerivAt (fun s => x + s) 1 t := by
      have h := (hasDerivAt_const t x).add (hasDerivAt_id t)
      simpa using h
    convert hnum.div hden hxt using 1
    field_simp
    ring
  have htend : Tendsto (fun s => -(α * s + α + β) * Real.exp (-s) / (x + s))
      atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
    have hcomb : Tendsto (fun s => (|α| * s + (|α| + |β|)) * Real.exp (-s) / x)
        atTop (𝓝 0) := by
      have h2 : Tendsto (fun s => |α| * (s ^ 1 * Real.exp (-s))
          + (|α| + |β|) * (s ^ 0 * Real.exp (-s))) atTop
          (𝓝 (|α| * 0 + (|α| + |β|) * 0)) :=
        (h1.const_mul |α|).add (h0.const_mul (|α| + |β|))
      rw [show (|α| * 0 + (|α| + |β|) * 0) = 0 by ring] at h2
      have h3 := h2.div_const x
      rw [show ((0:ℝ) / x) = 0 by simp] at h3
      apply h3.congr
      intro s
      ring
    refine squeeze_zero_norm' ?_ hcomb
    filter_upwards [eventually_ge_atTop 0] with s hs
    have hs0 : (0:ℝ) ≤ s := hs
    have hxs : (0:ℝ) < x + s := add_pos_of_pos_of_nonneg hx hs0
    have hnorm : ‖-(α * s + α + β) * Real.exp (-s) / (x + s)‖
        = |α * s + α + β| * Real.exp (-s) / (x + s) := by
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_neg,
        abs_of_nonneg (Real.exp_nonneg _), abs_of_pos hxs]
    rw [hnorm]
    have hnum : |α * s + α + β| ≤ |α| * s + (|α| + |β|) := by
      calc |α * s + α + β| = |α * s + (α + β)| := by ring_nf
        _ ≤ |α * s| + |α + β| := abs_add _ _
        _ ≤ |α| * s + (|α| + |β|) := by
          have e1 : |α * s| = |α| * s := by
            rw [abs_mul, abs_of_nonneg hs0]
          have e2 : |α + β| ≤ |α| + |β| := abs_add _ _
          linarith [e1.le, e2]
    exact div_le_div (by positivity) (mul_le_mul_of_nonneg_right hnum
      (Real.exp_nonneg _)) hx (le_add_of_nonneg_right hs0)
  have hR2 : IntegrableOn (fun t : ℝ => Real.exp (-t) * (α * t + α + β) / (x + t) ^ 2)
      (Set.Ioi 0) := by
    apply IntegrableOn.congr_fun (R2_integrable x hx α (α + β)) _ measurableSet_Ioi
    intro t _
    show Real.exp (-t) * (α * t + (α + β)) / (x + t) ^ 2
      = Real.exp (-t) * (α * t + α + β) / (x + t) ^ 2
    ring
  have hInt : ∫ t in Set.Ioi (0:ℝ), (Real.exp (-t) * (α * t + β) / (x + t)
      + Real.exp (-t) * (α * t + α + β) / (x + t) ^ 2) = (α + β) / x := by
    have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      (Integrable.add (R_integrable x hx α β) hR2)
      htend
    have hf0 : -(α * (0:ℝ) + α + β) * Real.exp (-(0:ℝ)) / (x + 0) = -(α + β) / x := by
      simp
    rw [hf0] at h
    have : (0:ℝ) - -(α + β) / x = (α + β) / x := by ring
    rw [this] at h
    exact h
  rw [MeasureTheory.integral_add (R_integrable x hx α β) hR2] at hInt
  exact hInt

/-- Route C deliverables: the exact error formula, the
    second-solution closed form, and the one-step IBP identity.
    Together they reduce the limit identification to the sign
    of P_n, the same wall as Route A. -/
theorem routeC_main (x : ℝ) (hx : 0 < x) :
    (∀ n, F x - convA x n / convB x n = (-1) ^ n * P x n / convB x n)
    ∧ (∀ n, convD x n = convB x n - x * convA x n)
    ∧ (∀ α β : ℝ, (∫ t in Set.Ioi (0:ℝ), Real.exp (-t) * (α * t + β) / (x + t))
      + (∫ t in Set.Ioi (0:ℝ), Real.exp (-t) * (α * t + α + β) / (x + t) ^ 2)
      = (α + β) / x) :=
  ⟨fun n => F_sub_C x hx n, convD_eq x, fun α β => C_ibp_identity x hx α β⟩

end StieltjesE1

#print axioms StieltjesE1.routeC_main
