
def MLo : ℚ := 2483943954593796647646432581381753 / 2500000000000000000000000000000000

def MHi : ℚ := 158972413094002985449371685211189423 / 160000000000000000000000000000000000

theorem agmLimit_trap : (MLo : ℝ) ≤ agmLimit ∧ agmLimit ≤ (MHi : ℝ) := by
  refine ⟨le_trans ?_ (agm_b_le_limit 6), le_trans (agm_limit_le_a 6) ?_⟩
  · show ((2483943954593796647646432581381753 / 2500000000000000000000000000000000 : ℚ) : ℝ)
      ≤ (agmPair 6).2
    exact agm_trap6.2.2.1
  · show (agmPair 6).1
      ≤ ((158972413094002985449371685211189423 / 160000000000000000000000000000000000 : ℚ) : ℝ)
    exact agm_trap6.2.1

section Pi

theorem one_add_tan_sq {θ : ℝ} (hc : Real.cos θ ≠ 0) :
    1 + Real.tan θ ^ 2 = 1 / Real.cos θ ^ 2 := by
  rw [Real.tan_eq_sin_div_cos, div_pow]
  field_simp

theorem sqrt_one_add_tan_sq {θ : ℝ} (hθ : θ ∈ Set.Ioo (-(π / 2)) (π / 2)) :
    Real.sqrt (1 + Real.tan θ ^ 2) = 1 / Real.cos θ := by
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
  have h2 : Real.sqrt (1 / Real.cos θ ^ 2) = Real.sqrt ((1 / Real.cos θ) ^ 2) := by
    rw [div_pow, one_pow]
  rw [one_add_tan_sq hc.ne', h2, Real.sqrt_sq (one_div_nonneg.mpr hc.le)]

/-- The tan half-angle step in the stable form:
tan(θ/2) = tan θ / (√(1 + tan²θ) + 1). -/
theorem tan_half {θ : ℝ} (hθ0 : 0 < θ) (hθ2 : θ < π / 2) :
    Real.tan (θ / 2) = Real.tan θ / (Real.sqrt (1 + Real.tan θ ^ 2) + 1) := by
  have hmem : θ ∈ Set.Ioo (-(π / 2)) (π / 2) := ⟨by linarith [Real.pi_pos], hθ2⟩
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hmem
  have hc2 : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h := Real.sin_two_mul (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at h
  have hcos : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    have h := Real.cos_two_mul (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at h
  have key : Real.sin (θ / 2) * (1 + Real.cos θ)
      = Real.cos (θ / 2) * Real.sin θ := by
    rw [hsin, hcos]; ring
  have hsqrt : Real.sqrt (1 + Real.tan θ ^ 2) = 1 / Real.cos θ :=
    sqrt_one_add_tan_sq hmem
  rw [hsqrt, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  have e1 : (Real.sin θ / Real.cos θ) / (1 / Real.cos θ + 1)
      = Real.sin θ / (1 + Real.cos θ) := by
    field_simp [hc.ne']
  rw [e1, eq_div_iff (ne_of_gt (by linarith [hc] : (0 : ℝ) < 1 + Real.cos θ)),
    div_mul_eq_mul_div, div_eq_iff hc2.ne']
  linear_combination key

/-- The real tan iterates: tanSeq n = tan(π / 2^(n+2)). -/
noncomputable def tanSeq : ℕ → ℝ := fun n => Real.tan (π / 2 ^ (n + 2))

theorem tanSeq_zero : tanSeq 0 = 1 := by
  have h : tanSeq 0 = Real.tan (π / 4) := by
    show Real.tan (π / 2 ^ (0 + 2)) = Real.tan (π / 4)
    congr 1
    norm_num
  rw [h, Real.tan_pi_div_four]

theorem tanSeq_succ (n : ℕ) :
    tanSeq (n + 1) = tanSeq n / (Real.sqrt (1 + tanSeq n ^ 2) + 1) := by
  have hθ : (π : ℝ) / 2 ^ (n + 1 + 2) = (π / 2 ^ (n + 2)) / 2 := by
    rw [show n + 1 + 2 = (n + 2) + 1 by ring, pow_succ]
    field_simp
  have hpos : (0 : ℝ) < π / 2 ^ (n + 2) :=
    div_pos Real.pi_pos (by positivity)
  have hlt : π / 2 ^ (n + 2) < π / 2 := by
    have h1 : (π : ℝ) / 2 ^ (n + 2) ≤ π / 4 := by
      rw [show n + 2 = 2 + n by ring, pow_add,
        div_le_div_iff (by positivity : (0 : ℝ) < 2 ^ 2 * 2 ^ n)
          (by norm_num : (0 : ℝ) < 4)]
      have h2 : (1 : ℝ) ≤ 2 ^ n := by
        have hh := Nat.one_le_pow n 2 (by norm_num)
        exact_mod_cast hh
      nlinarith [Real.pi_pos, h2]
    linarith [Real.pi_pos]
  show Real.tan (π / 2 ^ (n + 1 + 2)) = tanSeq n / (Real.sqrt (1 + tanSeq n ^ 2) + 1)
  rw [hθ]
  exact tan_half hpos hlt

/-- One tan step, trapped: if t lies in the rational box and the
rational u-box traps √(1 + t²) (via the squared side conditions),
then t/(√(1+t²)+1) lies in the next rational box. -/
theorem tan_trap_step {t tlo thi tlo' thi' ulo uhi : ℝ}
    (ht : tlo ≤ t ∧ t ≤ thi) (hpos : 0 < tlo)
    (hsq_lo : ulo ^ 2 ≤ 1 + tlo ^ 2) (hsq_hi : 1 + thi ^ 2 ≤ uhi ^ 2)
    (hulo : 0 ≤ ulo) (huhi : 0 ≤ uhi)
    (hlo' : tlo' ≤ tlo / (uhi + 1)) (hhi' : thi / (ulo + 1) ≤ thi') :
    tlo' ≤ t / (Real.sqrt (1 + t ^ 2) + 1)
      ∧ t / (Real.sqrt (1 + t ^ 2) + 1) ≤ thi' := by
  have hu_lo : ulo ≤ Real.sqrt (1 + t ^ 2) :=
    le_sqrt_of_sq_le hulo
      (le_trans hsq_lo (by
        have h := pow_le_pow_left hpos.le ht.1 2
        linarith))
  have hu_hi : Real.sqrt (1 + t ^ 2) ≤ uhi :=
    sqrt_le_of_le_sq huhi
      (le_trans (by
        have h := pow_le_pow_left (le_trans hpos.le ht.1) ht.2 2
        linarith) hsq_hi)
  have hupos : (0 : ℝ) < Real.sqrt (1 + t ^ 2) + 1 := by
    linarith [Real.sqrt_nonneg (1 + t ^ 2)]
  refine ⟨le_trans hlo' ?_, le_trans ?_ hhi'⟩
  · exact div_le_div (le_trans hpos.le ht.1) ht.1 hupos (by linarith [hu_hi])
  · exact div_le_div (le_trans (le_trans hpos.le ht.1) ht.2) ht.2 (by linarith [hulo])
      (by linarith [hu_lo])

def tLo42 : ℚ := 892894335490209766266685681067390305713 / 5000000000000000000000000000000000000000000000000000

def tHi42 : ℚ := 1785788670980419532533371362134780611431 / 10000000000000000000000000000000000000000000000000000

def uLoF : ℚ := 100000000000000000000000001594520588701 / 100000000000000000000000000000000000000

def uHiF : ℚ := 10000000000000000000000000159452058870101 / 10000000000000000000000000000000000000000

def piLo : ℚ := 2556634646476068716196812676330618490069851308032 / 813802083333333333333333346309575103361083984375

def piHi : ℚ := 1785788670980419532533371362134780611431 / 568434188608080148696899414062500000000

theorem tan_trap0 : (1 : ℝ) ≤ tanSeq 0 ∧ tanSeq 0 ≤ 1 := by
  rw [tanSeq_zero]
  exact ⟨le_refl 1, le_refl 1⟩

end Pi
