
theorem pi_trap : (piLo : ℝ) ≤ π ∧ π ≤ (piHi : ℝ) := by
  have ht := tan_trap42
  have hθpos : (0 : ℝ) < π / 2 ^ (42 + 2) :=
    div_pos Real.pi_pos (by positivity)
  have hθlt : π / 2 ^ (42 + 2) < π / 2 := by
    have h1 : (π : ℝ) / 2 ^ (42 + 2) ≤ π / 4 := by
      rw [div_le_div_iff (by positivity : (0 : ℝ) < 2 ^ (42 + 2))
        (by norm_num : (0 : ℝ) < 4)]
      have h4 : (4 : ℝ) ≤ 2 ^ (42 + 2) := by norm_num [pow_succ]
      nlinarith [Real.pi_pos, h4]
    linarith [Real.pi_pos]
  have hcos : 0 < Real.cos (π / 2 ^ (42 + 2)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθlt⟩
  have hsin : Real.sin (π / 2 ^ (42 + 2))
      = tanSeq 42 / Real.sqrt (1 + tanSeq 42 ^ 2) := by
    have h1 : tanSeq 42 = Real.tan (π / 2 ^ (42 + 2)) := rfl
    rw [h1, sqrt_one_add_tan_sq (θ := π / 2 ^ (42 + 2))
      ⟨by linarith [Real.pi_pos], hθlt⟩, Real.tan_eq_sin_div_cos]
    field_simp [hcos.ne']
  have huF : Real.sqrt (1 + tanSeq 42 ^ 2) ≤ (uHiF : ℝ) := by
    apply sqrt_le_of_le_sq (y := (uHiF : ℝ))
    · have h : (0 : ℚ) ≤ uHiF := by norm_num [tLo42, tHi42, uHiF, piLo, piHi, MLo, MHi, rLo, rHi]
      exact_mod_cast h
    · have hnn : (0 : ℝ) ≤ tanSeq 42 := le_trans (by
        have h : (0 : ℚ) ≤ tLo42 := by norm_num [tLo42, tHi42, uHiF, piLo, piHi, MLo, MHi, rLo, rHi]
        exact_mod_cast h) ht.1
      have hsq : 1 + tanSeq 42 ^ 2 ≤ 1 + (tHi42 : ℝ) ^ 2 := by
        have h := pow_le_pow_left hnn ht.2 2
        linarith
      have h2 : ((1 + tHi42 ^ 2 : ℚ) : ℝ) = 1 + (tHi42 : ℝ) ^ 2 := by push_cast; ring
      have h3 : (1 : ℚ) + tHi42 ^ 2 ≤ uHiF ^ 2 := by
        norm_num [tLo42, tHi42, uHiF, piLo, piHi, MLo, MHi, rLo, rHi]
      have h4 : ((1 + tHi42 ^ 2 : ℚ) : ℝ) ≤ ((uHiF ^ 2 : ℚ) : ℝ) := by exact_mod_cast h3
      have h5 : ((uHiF ^ 2 : ℚ) : ℝ) = (uHiF : ℝ) ^ 2 := by push_cast; ring
      exact le_trans hsq (le_trans (le_of_eq h2.symm) (le_trans h4 (le_of_eq h5)))
  have hsin_lo : ((tLo42 : ℚ) : ℝ) / ((uHiF : ℚ) : ℝ)
      ≤ Real.sin (π / 2 ^ (42 + 2)) := by
    rw [hsin]
    exact div_le_div (le_trans (by
      have h : (0 : ℚ) ≤ tLo42 := by norm_num [tLo42, tHi42, uHiF, piLo, piHi, MLo, MHi, rLo, rHi]
      exact_mod_cast h) ht.1) ht.1
      (Real.sqrt_pos_of_pos (by linarith [sq_nonneg (tanSeq 42)])) huF
  have hpi_eq : (2 : ℝ) ^ (42 + 2) * (π / 2 ^ (42 + 2)) = π := by
    field_simp
  constructor
  · have e1 : (piLo : ℝ)
        = (2 : ℝ) ^ (42 + 2) * (((tLo42 : ℚ) : ℝ) / ((uHiF : ℚ) : ℝ)) := by
      have h : piLo = 2 ^ (42 + 2) * (tLo42 / uHiF) := by norm_num [tLo42, tHi42, uHiF, piLo, piHi, MLo, MHi, rLo, rHi]
      have h2 : ((piLo : ℚ) : ℝ)
          = ((2 ^ (42 + 2) * (tLo42 / uHiF) : ℚ) : ℝ) := by rw [h]
      rw [h2]; push_cast; ring
    have s1 : (2 : ℝ) ^ (42 + 2) * (((tLo42 : ℚ) : ℝ) / ((uHiF : ℚ) : ℝ))
        ≤ (2 : ℝ) ^ (42 + 2) * Real.sin (π / 2 ^ (42 + 2)) :=
      mul_le_mul_of_nonneg_left hsin_lo (by positivity)
    have s2 : (2 : ℝ) ^ (42 + 2) * Real.sin (π / 2 ^ (42 + 2))
        ≤ (2 : ℝ) ^ (42 + 2) * (π / 2 ^ (42 + 2)) :=
      mul_le_mul_of_nonneg_left (le_of_lt (Real.sin_lt hθpos)) (by positivity)
    exact le_trans (le_of_eq e1) (le_trans s1 (le_trans s2 (le_of_eq hpi_eq)))
  · have e2 : (piHi : ℝ)
        = (2 : ℝ) ^ (42 + 2) * ((tHi42 : ℚ) : ℝ) := by
      have h : piHi = 2 ^ (42 + 2) * tHi42 := by norm_num [tLo42, tHi42, uHiF, piLo, piHi, MLo, MHi, rLo, rHi]
      have h2 : ((piHi : ℚ) : ℝ)
          = ((2 ^ (42 + 2) * tHi42 : ℚ) : ℝ) := by rw [h]
      rw [h2]; push_cast; ring
    have s1 : (2 : ℝ) ^ (42 + 2) * (π / 2 ^ (42 + 2))
        ≤ (2 : ℝ) ^ (42 + 2) * tanSeq 42 :=
      mul_le_mul_of_nonneg_left (le_of_lt (Real.lt_tan hθpos hθlt)) (by positivity)
    have s2 : (2 : ℝ) ^ (42 + 2) * tanSeq 42
        ≤ (2 : ℝ) ^ (42 + 2) * ((tHi42 : ℚ) : ℝ) :=
      mul_le_mul_of_nonneg_left ht.2 (by positivity)
    exact le_trans (le_of_eq hpi_eq.symm)
      (le_trans s1 (le_trans s2 (le_of_eq e2.symm)))

section Assembly

def omLoDec : ℚ := 196992316457207040302168482 / 100000000000000000000000000

def omHiDec : ℚ := 196992316457207040302168486 / 100000000000000000000000000

/-- The period expression built from the certified quantities:
Ω = π / (M · r) with M = agmLimit and r = rReal. The identification
of this expression with the period integral is the header citation
(DLMF §19.8, §19.12). -/
noncomputable def omegaExpr : ℝ := π / (agmLimit * rReal)

theorem omega_trap : (omLoDec : ℝ) ≤ omegaExpr ∧ omegaExpr ≤ (omHiDec : ℝ) := by
  obtain ⟨hMlo, hMhi⟩ := agmLimit_trap
  obtain ⟨hplo, hphi⟩ := pi_trap
  obtain ⟨hrlo, hrhi⟩ := r_trap
  have hMlo0 : (0 : ℝ) < (MLo : ℝ) := by
    have h : (0 : ℚ) < MLo := by norm_num [tLo42, tHi42, uHiF, piLo, piHi, MLo, MHi, rLo, rHi, omLoDec, omHiDec]
    exact_mod_cast h
  have hrlo0 : (0 : ℝ) < (rLo : ℝ) := by
    have h : (0 : ℚ) < rLo := by norm_num [tLo42, tHi42, uHiF, piLo, piHi, MLo, MHi, rLo, rHi, omLoDec, omHiDec]
    exact_mod_cast h
  have hMpos : 0 < agmLimit := lt_of_lt_of_le hMlo0 hMlo
  have hrpos : 0 < rReal := lt_of_lt_of_le hrlo0 hrlo
  have hpiHi0 : (0 : ℝ) ≤ (piHi : ℝ) := by
    have h : (0 : ℚ) ≤ piHi := by norm_num [tLo42, tHi42, uHiF, piLo, piHi, MLo, MHi, rLo, rHi, omLoDec, omHiDec]
    exact_mod_cast h
  have h1 : ((piLo : ℚ) : ℝ) / ((MHi : ℝ) * (rHi : ℝ)) ≤ omegaExpr := by
    unfold omegaExpr
    exact div_le_div Real.pi_pos.le hplo (mul_pos hMpos hrpos)
      (mul_le_mul hMhi hrhi hrpos.le (le_trans hMlo0.le (le_trans hMlo hMhi)))
  have h2 : omegaExpr ≤ ((piHi : ℚ) : ℝ) / ((MLo : ℝ) * (rLo : ℝ)) := by
    unfold omegaExpr
    exact div_le_div hpiHi0 hphi (mul_pos hMlo0 hrlo0)
      (mul_le_mul hMlo hrlo hrlo0.le hMpos.le)
  refine ⟨le_trans ?_ h1, le_trans h2 ?_⟩
  · have h : omLoDec ≤ piLo / (MHi * rHi) := by norm_num [tLo42, tHi42, uHiF, piLo, piHi, MLo, MHi, rLo, rHi, omLoDec, omHiDec]
    exact_mod_cast h
  · have h : piHi / (MLo * rLo) ≤ omHiDec := by norm_num [tLo42, tHi42, uHiF, piLo, piHi, MLo, MHi, rLo, rHi, omLoDec, omHiDec]
    exact_mod_cast h

/-- The certified interval has width below 10⁻²⁴ — tighter than the
Stage 2 L'(E,1) interval width (2.8·10⁻²²), so the tolerance target
is met, not widened. -/
theorem omega_width : (omHiDec : ℝ) - (omLoDec : ℝ) ≤ 1 / 10 ^ 24 := by
  have h : omHiDec - omLoDec ≤ (1 : ℚ) / 10 ^ 24 := by norm_num [tLo42, tHi42, uHiF, piLo, piHi, MLo, MHi, rLo, rHi, omLoDec, omHiDec]
  have h2 : ((omHiDec - omLoDec : ℚ) : ℝ) ≤ ((1 / 10 ^ 24 : ℚ) : ℝ) := by
    exact_mod_cast h
  push_cast at h2
  exact h2

end Assembly

end OmegaCert

#print axioms OmegaCert.omega_trap
#print axioms OmegaCert.agmLimit_trap
#print axioms OmegaCert.pi_trap
