import Towers.BSD.BSD_SchaeferPhiKernelData
import Towers.BSD.BSD_SchaeferSelmerCont

/-!
# B-L4a2b — the Φ-kernel descent assembly

If `Φ_cont c = 0` then `c = 0`: a representative cocycle
is adjusted by a coboundary to vanish at the 3-cycle `ρ`
of B-L4a2a and on `Fix`; it is then determined by its
root action, the six root permutations are exhausted by
the words `1, ρ, ρ², s, sρ, sρ²`, and every word value
vanishes — in the transposition case because a value
fixed by two distinct transpositions would have its root
fixed by both. Model-internal, continuous part, global
classes; B-I1 OPEN; (KLG)/(GEN₂) OPEN both directions,
bypassed. Φ_cont surjective onto ker(N) NOT claimed.
No finiteness / Sel² = 0 / Ш[2] = 0 claim.
-/

namespace Towers.BSD

attribute [local instance] Algebra.TensorProduct.rightAlgebra

open Classical in
/-- Negation is trivial on `E[2]`. -/
theorem BSD_neg_eq_self_Q (T : BSD_E2_Q) : -T = T := by
  apply Subtype.ext
  have h2 : 2 • T.1 = 0 := BSD_mem_E2_Q.mp T.2
  rw [two_nsmul] at h2
  show (-T).1 = T.1
  rw [AddSubgroup.coe_neg]
  exact (eq_neg_of_add_eq_zero_left h2).symm

/-- **The Φ-kernel is zero**: a continuous class killed
    by the comparison map is zero. -/
theorem BSD_PhiCont_eq_zero_Q (c : BSD_H1_contQ)
    (hc : BSD_comparison_Q c = 0) : c = 0 := by
  classical
  obtain ⟨f, hf⟩ := QuotientAddGroup.mk'_surjective
    (AddMonoidHom.range BSD_coboundaryE2_Q) c.1
  have hvan : ∀ σ : BSD_FixSubgroup_Q, f.1 σ.1 = 0 :=
    fun σ => BSD_PhiCont_eq_zero_vanish_Fix_Q c hc f hf σ
  obtain ⟨ρ, a, b, cc, hab, hbc, hac, hρa, hρb, hρc⟩ :=
    BSD_exists_rootAct_cycle_Q
  have hsurj : Function.Surjective
      (fun T : BSD_E2_Q => BSD_galoisActionE2_Q ρ T - T) := by
    apply Finite.surjective_of_injective
    intro T1 T2 h12
    have h12' : BSD_galoisActionE2_Q ρ T1 - T1
        = BSD_galoisActionE2_Q ρ T2 - T2 := h12
    have h0 : BSD_galoisActionE2_Q ρ (T1 - T2) - (T1 - T2)
        = 0 := by
      have h3 : (BSD_galoisActionE2_Q ρ T1
          - BSD_galoisActionE2_Q ρ T2) - (T1 - T2)
          = (BSD_galoisActionE2_Q ρ T1 - T1)
          - (BSD_galoisActionE2_Q ρ T2 - T2) := by abel
      rw [map_sub, h3, h12', sub_self]
    have hfix : BSD_galoisActionE2_Q ρ (T1 - T2) = T1 - T2 :=
      sub_eq_zero.mp h0
    have h5 : T1 - T2 = 0 :=
      BSD_galoisActionE2_cycle_fixed_Q hab hbc hac
        hρa hρb hρc _ hfix
    exact sub_eq_zero.mp h5
  obtain ⟨bb, hbb⟩ := hsurj (f.1 ρ)
  have hbb' : BSD_galoisActionE2_Q ρ bb - bb = f.1 ρ := hbb
  set f' := f - BSD_coboundaryE2_Q bb with hf'def
  have hcb : ∀ σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ,
      (BSD_coboundaryE2_Q bb).1 σ
        = BSD_galoisActionE2_Q σ bb - bb := fun σ => rfl
  have hf'ρ : f'.1 ρ = 0 := by
    have e : f'.1 ρ
        = f.1 ρ - (BSD_coboundaryE2_Q bb).1 ρ := rfl
    rw [e, hcb, hbb', sub_self]
  have hf'van : ∀ σ : BSD_FixSubgroup_Q, f'.1 σ.1 = 0 := by
    intro σ
    have e : f'.1 σ.1
        = f.1 σ.1 - (BSD_coboundaryE2_Q bb).1 σ.1 := rfl
    rw [e, hcb, σ.2 bb, sub_self, hvan σ, sub_zero]
  have hdet : ∀ {σ τ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ},
      BSD_rootAct_Q σ = BSD_rootAct_Q τ →
      f'.1 σ = f'.1 τ := by
    intro σ τ hστ
    have hmem : τ⁻¹ * σ ∈ BSD_FixSubgroup_Q :=
      BSD_mem_Fix_of_rootAct_eq_Q hστ
    have h2 : f'.1 (τ⁻¹ * σ) = 0 :=
      hf'van ⟨τ⁻¹ * σ, hmem⟩
    have h1 := f'.2 τ (τ⁻¹ * σ)
    rw [mul_inv_cancel_left, h2, map_zero, add_zero] at h1
    exact h1
  have hf'1 : f'.1 1 = 0 := by
    have h1 := f'.2 1 1
    rw [mul_one, BSD_galoisActionE2_Q_one] at h1
    exact add_eq_left.mp h1.symm
  have hf'ρ2 : f'.1 (ρ * ρ) = 0 := by
    have h1 := f'.2 ρ ρ
    rw [hf'ρ, map_zero, add_zero] at h1
    exact h1
  have hfix_of : ∀ (u : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)
      (w : BSD_E2_Q), f'.1 (u * u) = 0 → f'.1 u = w →
      BSD_galoisActionE2_Q u w = w := by
    intro u w hu hw
    have h2 := f'.2 u u
    rw [hu, hw] at h2
    have h4 : BSD_galoisActionE2_Q u w + w = 0 := by
      rw [add_comm]; exact h2.symm
    have h3 : BSD_galoisActionE2_Q u w = -w :=
      eq_neg_of_add_eq_zero_left h4
    rw [h3, BSD_neg_eq_self_Q]
  have hzero : ∀ σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ,
      f'.1 σ = 0 := by
    intro σ
    by_cases hS3 : ∃ s : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ,
        BSD_rootAct_Q s ≠ BSD_rootAct_Q 1 ∧
        BSD_rootAct_Q s ≠ BSD_rootAct_Q ρ ∧
        BSD_rootAct_Q s ≠ BSD_rootAct_Q (ρ * ρ)
    · obtain ⟨s, hs1, hsρ, hsρ2⟩ := hS3
      have hbijs := (BSD_rootAct_bijective_Q s).1
      have hρ2a : BSD_rootAct_Q (ρ * ρ) a = cc := by
        rw [BSD_rootAct_mul_Q, hρa, hρb]
      have hρ2b : BSD_rootAct_Q (ρ * ρ) b = a := by
        rw [BSD_rootAct_mul_Q, hρb, hρc]
      have hρ2c : BSD_rootAct_Q (ρ * ρ) cc = b := by
        rw [BSD_rootAct_mul_Q, hρc, hρa]
      have hf'sρ : f'.1 (s * ρ) = f'.1 s := by
        have h2 := f'.2 s ρ
        rw [hf'ρ, map_zero, add_zero] at h2
        exact h2
      have hf'sρ2 : f'.1 (s * (ρ * ρ)) = f'.1 s := by
        have h2 := f'.2 s (ρ * ρ)
        rw [hf'ρ2, map_zero, add_zero] at h2
        exact h2
      have hblock : ∀ {x y z x' y' z' :
            BSD_SchaeferRootSet_Q},
          BSD_rootAct_Q s a = x → BSD_rootAct_Q s b = y →
          BSD_rootAct_Q s cc = z →
          BSD_rootAct_Q s x = a → BSD_rootAct_Q s y = b →
          BSD_rootAct_Q s z = cc →
          BSD_rootAct_Q (s * ρ) a = x' →
          BSD_rootAct_Q (s * ρ) b = y' →
          BSD_rootAct_Q (s * ρ) cc = z' →
          BSD_rootAct_Q (s * ρ) x' = a →
          BSD_rootAct_Q (s * ρ) y' = b →
          BSD_rootAct_Q (s * ρ) z' = cc →
          (x ≠ a ∨ x' ≠ a) → (y ≠ b ∨ y' ≠ b) →
          (z ≠ cc ∨ z' ≠ cc) → f'.1 s = 0 := by
        intro x y z x' y' z' hx hy hz hxi hyi hzi
          hx' hy' hz' hxi' hyi' hzi' hd1 hd2 hd3
        have hss : BSD_rootAct_Q (s * s)
            = BSD_rootAct_Q 1 := by
          funext r
          rcases BSD_mem_three_roots_Q hab hbc hac r
            with rfl | rfl | rfl <;>
            rw [BSD_rootAct_mul_Q] <;>
            first
              | rw [hx, hxi, BSD_rootAct_one_Q]
              | rw [hy, hyi, BSD_rootAct_one_Q]
              | rw [hz, hzi, BSD_rootAct_one_Q]
        have hssρ : BSD_rootAct_Q ((s * ρ) * (s * ρ))
            = BSD_rootAct_Q 1 := by
          funext r
          rcases BSD_mem_three_roots_Q hab hbc hac r
            with rfl | rfl | rfl <;>
            rw [BSD_rootAct_mul_Q] <;>
            first
              | rw [hx', hxi', BSD_rootAct_one_Q]
              | rw [hy', hyi', BSD_rootAct_one_Q]
              | rw [hz', hzi', BSD_rootAct_one_Q]
        have h1 : f'.1 (s * s) = 0 := by
          rw [← hf'1]; exact hdet hss
        have hfs : BSD_galoisActionE2_Q s (f'.1 s)
            = f'.1 s := hfix_of s (f'.1 s) h1 rfl
        have hf'sρ' : f'.1 (s * ρ) = f'.1 s := by
          have h2 := f'.2 s ρ
          rw [hf'ρ, map_zero, add_zero] at h2
          exact h2
        have h1ρ : f'.1 ((s * ρ) * (s * ρ)) = 0 := by
          rw [← hf'1]; exact hdet hssρ
        have hfsρ : BSD_galoisActionE2_Q (s * ρ) (f'.1 s)
            = f'.1 s :=
          hfix_of (s * ρ) (f'.1 s) h1ρ hf'sρ'
        by_contra hs0
        have hroot : Polynomial.aeval
            (4 * BSD_pointX_Q (f'.1 s).1)
            BSD_SchaeferCubic_Q = 0 :=
          (BSD_pointX_mem_E2_iff_Q (f'.1 s)).mp hs0
        set rT : BSD_SchaeferRootSet_Q :=
          ⟨4 * BSD_pointX_Q (f'.1 s).1,
          (Polynomial.mem_rootSet_of_ne
            BSD_SchaeferCubic_monic_Q.ne_zero).mpr
            hroot⟩ with hrT
        have hfr1 :=
          BSD_rootAct_fix_of_galoisActionE2_fix_Q s
            (f'.1 s) hfs rT (congrArg Subtype.val hrT)
        have hfr2 :=
          BSD_rootAct_fix_of_galoisActionE2_fix_Q (s * ρ)
            (f'.1 s) hfsρ rT (congrArg Subtype.val hrT)
        rcases BSD_mem_three_roots_Q hab hbc hac rT
          with h | h | h
        · rw [h] at hfr1 hfr2
          rcases hd1 with hd | hd
          · exact hd (hfr1.symm.trans hx).symm
          · exact hd (hfr2.symm.trans hx').symm
        · rw [h] at hfr1 hfr2
          rcases hd2 with hd | hd
          · exact hd (hfr1.symm.trans hy).symm
          · exact hd (hfr2.symm.trans hy').symm
        · rw [h] at hfr1 hfr2
          rcases hd3 with hd | hd
          · exact hd (hfr1.symm.trans hz).symm
          · exact hd (hfr2.symm.trans hz').symm
      have hassembly : ∀ τ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ,
          f'.1 τ = 0 := by
        have hw : ∀ (w τ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)
            (p q t : BSD_SchaeferRootSet_Q),
            BSD_rootAct_Q w a = p → BSD_rootAct_Q w b = q →
            BSD_rootAct_Q w cc = t → f'.1 w = 0 →
            BSD_rootAct_Q τ a = p → BSD_rootAct_Q τ b = q →
            f'.1 τ = 0 := by
          intro w τ p q t hwa hwb hwc hw0 hτa hτb
          have hbijw := (BSD_rootAct_bijective_Q w).1
          have hbijτ := (BSD_rootAct_bijective_Q τ).1
          have hpq : p ≠ q := fun h =>
            hab (hbijτ (hτa.trans (h.trans hτb.symm)))
          have hqt : q ≠ t := fun h =>
            hbc (hbijw (hwb.trans (h.trans hwc.symm)))
          have hpt : p ≠ t := fun h =>
            hac (hbijw (hwa.trans (h.trans hwc.symm)))
          have hτc : BSD_rootAct_Q τ cc = t :=
            BSD_rootAct_pig_Q hbijτ hbc hac hpq hqt hpt
              hτa hτb (BSD_mem_three_roots_Q hab hbc hac)
              (BSD_mem_three_roots_Q hpq hqt hpt)
          have hfun : BSD_rootAct_Q τ
              = BSD_rootAct_Q w := by
            funext r
            rcases BSD_mem_three_roots_Q hab hbc hac r
              with rfl | rfl | rfl
            · rw [hτa, hwa]
            · rw [hτb, hwb]
            · rw [hτc, hwc]
          rw [← hw0]; exact hdet hfun
        intro τ
        have hbijτ := (BSD_rootAct_bijective_Q τ).1
        rcases BSD_mem_three_roots_Q hab hbc hac
          (BSD_rootAct_Q s a) with hα | hα | hα
        · rcases BSD_mem_three_roots_Q hab hbc hac
            (BSD_rootAct_Q s b) with hβ | hβ | hβ
          · exact (hab (hbijs (hα.trans hβ.symm))).elim
          · have hγ : BSD_rootAct_Q s cc = cc :=
              BSD_rootAct_pig_Q hbijs hbc hac hab hbc hac
                hα hβ (BSD_mem_three_roots_Q hab hbc hac)
                (BSD_mem_three_roots_Q hab hbc hac)
            have hfun : BSD_rootAct_Q s
                = BSD_rootAct_Q 1 := by
              funext r
              rcases BSD_mem_three_roots_Q hab hbc hac r
                with rfl | rfl | rfl <;>
                simp only [hα, hβ, hγ, BSD_rootAct_one_Q]
            exact absurd hfun hs1
          · have hγ : BSD_rootAct_Q s cc = b :=
              BSD_rootAct_pig_Q hbijs hbc hac hac
                hbc.symm hab hα hβ
                (BSD_mem_three_roots_Q hab hbc hac)
                (BSD_mem_three_roots_Q hac hbc.symm hab)
            have t1 : BSD_rootAct_Q (s * ρ) a = cc := by
              rw [BSD_rootAct_mul_Q, hρa]; exact hβ
            have t2 : BSD_rootAct_Q (s * ρ) b = b := by
              rw [BSD_rootAct_mul_Q, hρb]; exact hγ
            have t3 : BSD_rootAct_Q (s * ρ) cc = a := by
              rw [BSD_rootAct_mul_Q, hρc]; exact hα
            have hf's : f'.1 s = 0 := hblock hα hβ hγ
              hα hγ hβ t1 t2 t3 t3 t2 t1
              (Or.inr hac.symm) (Or.inl hbc.symm)
              (Or.inl hbc)
            rcases BSD_mem_three_roots_Q hab hbc hac
              (BSD_rootAct_Q τ a) with hA | hA | hA
            · rcases BSD_mem_three_roots_Q hab hbc hac
                (BSD_rootAct_Q τ b) with hB | hB | hB
              · exact (hab (hbijτ (hA.trans hB.symm))).elim
              · exact hw 1 τ a b cc (BSD_rootAct_one_Q a)
                  (BSD_rootAct_one_Q b)
                  (BSD_rootAct_one_Q cc) hf'1 hA hB
              · exact hw s τ a cc b hα hβ hγ hf's hA hB
            · rcases BSD_mem_three_roots_Q hab hbc hac
                (BSD_rootAct_Q τ b) with hB | hB | hB
              · exact hw (s * (ρ * ρ)) τ b a cc
                  (by rw [BSD_rootAct_mul_Q, hρ2a]; exact hγ)
                  (by rw [BSD_rootAct_mul_Q, hρ2b]; exact hα)
                  (by rw [BSD_rootAct_mul_Q, hρ2c]; exact hβ)
                  (hf'sρ2.trans hf's) hA hB
              · exact (hab (hbijτ (hA.trans hB.symm))).elim
              · exact hw ρ τ b cc a hρa hρb hρc hf'ρ hA hB
            · rcases BSD_mem_three_roots_Q hab hbc hac
                (BSD_rootAct_Q τ b) with hB | hB | hB
              · exact hw (ρ * ρ) τ cc a b hρ2a hρ2b hρ2c
                  hf'ρ2 hA hB
              · exact hw (s * ρ) τ cc b a t1 t2 t3
                  (hf'sρ.trans hf's) hA hB
              · exact (hab (hbijτ (hA.trans hB.symm))).elim
        · rcases BSD_mem_three_roots_Q hab hbc hac
            (BSD_rootAct_Q s b) with hβ | hβ | hβ
          · have hγ : BSD_rootAct_Q s cc = cc :=
              BSD_rootAct_pig_Q hbijs hbc hac hab.symm hac
                hbc hα hβ
                (BSD_mem_three_roots_Q hab hbc hac)
                (BSD_mem_three_roots_Q hab.symm hac hbc)
            have t1 : BSD_rootAct_Q (s * ρ) a = a := by
              rw [BSD_rootAct_mul_Q, hρa]; exact hβ
            have t2 : BSD_rootAct_Q (s * ρ) b = cc := by
              rw [BSD_rootAct_mul_Q, hρb]; exact hγ
            have t3 : BSD_rootAct_Q (s * ρ) cc = b := by
              rw [BSD_rootAct_mul_Q, hρc]; exact hα
            have hf's : f'.1 s = 0 := hblock hα hβ hγ
              hβ hα hγ t1 t2 t3 t1 t3 t2
              (Or.inl hab.symm) (Or.inl hab)
              (Or.inr hbc)
            rcases BSD_mem_three_roots_Q hab hbc hac
              (BSD_rootAct_Q τ a) with hA | hA | hA
            · rcases BSD_mem_three_roots_Q hab hbc hac
                (BSD_rootAct_Q τ b) with hB | hB | hB
              · exact (hab (hbijτ (hA.trans hB.symm))).elim
              · exact hw 1 τ a b cc (BSD_rootAct_one_Q a)
                  (BSD_rootAct_one_Q b)
                  (BSD_rootAct_one_Q cc) hf'1 hA hB
              · exact hw (s * ρ) τ a cc b t1 t2 t3
                  (hf'sρ.trans hf's) hA hB
            · rcases BSD_mem_three_roots_Q hab hbc hac
                (BSD_rootAct_Q τ b) with hB | hB | hB
              · exact hw s τ b a cc hα hβ hγ hf's hA hB
              · exact (hab (hbijτ (hA.trans hB.symm))).elim
              · exact hw ρ τ b cc a hρa hρb hρc hf'ρ hA hB
            · rcases BSD_mem_three_roots_Q hab hbc hac
                (BSD_rootAct_Q τ b) with hB | hB | hB
              · exact hw (ρ * ρ) τ cc a b hρ2a hρ2b hρ2c
                  hf'ρ2 hA hB
              · exact hw (s * (ρ * ρ)) τ cc b a
                  (by rw [BSD_rootAct_mul_Q, hρ2a]; exact hγ)
                  (by rw [BSD_rootAct_mul_Q, hρ2b]; exact hα)
                  (by rw [BSD_rootAct_mul_Q, hρ2c]; exact hβ)
                  (hf'sρ2.trans hf's) hA hB
              · exact (hab (hbijτ (hA.trans hB.symm))).elim
          · exact (hab (hbijs (hα.trans hβ.symm))).elim
          · have hγ : BSD_rootAct_Q s cc = a :=
              BSD_rootAct_pig_Q hbijs hbc hac hbc hac.symm
                hab.symm hα hβ
                (BSD_mem_three_roots_Q hab hbc hac)
                (BSD_mem_three_roots_Q hbc hac.symm
                  hab.symm)
            have hfun : BSD_rootAct_Q s
                = BSD_rootAct_Q ρ := by
              funext r
              rcases BSD_mem_three_roots_Q hab hbc hac r
                with rfl | rfl | rfl <;>
                simp only [hα, hβ, hγ, hρa, hρb, hρc]
            exact absurd hfun hsρ
        · rcases BSD_mem_three_roots_Q hab hbc hac
            (BSD_rootAct_Q s b) with hβ | hβ | hβ
          · have hγ : BSD_rootAct_Q s cc = b :=
              BSD_rootAct_pig_Q hbijs hbc hac hac.symm hab
                hbc.symm hα hβ
                (BSD_mem_three_roots_Q hab hbc hac)
                (BSD_mem_three_roots_Q hac.symm hab
                  hbc.symm)
            have hfun : BSD_rootAct_Q s
                = BSD_rootAct_Q (ρ * ρ) := by
              funext r
              rcases BSD_mem_three_roots_Q hab hbc hac r
                with rfl | rfl | rfl <;>
                simp only [hα, hβ, hγ, hρ2a, hρ2b, hρ2c]
            exact absurd hfun hsρ2
          · have hγ : BSD_rootAct_Q s cc = a :=
              BSD_rootAct_pig_Q hbijs hbc hac hbc.symm
                hab.symm hac.symm hα hβ
                (BSD_mem_three_roots_Q hab hbc hac)
                (BSD_mem_three_roots_Q hbc.symm hab.symm
                  hac.symm)
            have t1 : BSD_rootAct_Q (s * ρ) a = b := by
              rw [BSD_rootAct_mul_Q, hρa]; exact hβ
            have t2 : BSD_rootAct_Q (s * ρ) b = a := by
              rw [BSD_rootAct_mul_Q, hρb]; exact hγ
            have t3 : BSD_rootAct_Q (s * ρ) cc = cc := by
              rw [BSD_rootAct_mul_Q, hρc]; exact hα
            have hf's : f'.1 s = 0 := hblock hα hβ hγ
              hγ hβ hα t1 t2 t3 t2 t1 t3
              (Or.inl hac.symm) (Or.inr hab)
              (Or.inl hac)
            rcases BSD_mem_three_roots_Q hab hbc hac
              (BSD_rootAct_Q τ a) with hA | hA | hA
            · rcases BSD_mem_three_roots_Q hab hbc hac
                (BSD_rootAct_Q τ b) with hB | hB | hB
              · exact (hab (hbijτ (hA.trans hB.symm))).elim
              · exact hw 1 τ a b cc (BSD_rootAct_one_Q a)
                  (BSD_rootAct_one_Q b)
                  (BSD_rootAct_one_Q cc) hf'1 hA hB
              · exact hw (s * (ρ * ρ)) τ a cc b
                  (by rw [BSD_rootAct_mul_Q, hρ2a]; exact hγ)
                  (by rw [BSD_rootAct_mul_Q, hρ2b]; exact hα)
                  (by rw [BSD_rootAct_mul_Q, hρ2c]; exact hβ)
                  (hf'sρ2.trans hf's) hA hB
            · rcases BSD_mem_three_roots_Q hab hbc hac
                (BSD_rootAct_Q τ b) with hB | hB | hB
              · exact hw (s * ρ) τ b a cc t1 t2 t3
                  (hf'sρ.trans hf's) hA hB
              · exact (hab (hbijτ (hA.trans hB.symm))).elim
              · exact hw ρ τ b cc a hρa hρb hρc hf'ρ hA hB
            · rcases BSD_mem_three_roots_Q hab hbc hac
                (BSD_rootAct_Q τ b) with hB | hB | hB
              · exact hw (ρ * ρ) τ cc a b hρ2a hρ2b hρ2c
                  hf'ρ2 hA hB
              · exact hw s τ cc b a hα hβ hγ hf's hA hB
              · exact (hab (hbijτ (hA.trans hB.symm))).elim
          · exact (hab (hbijs (hα.trans hβ.symm))).elim
      exact hassembly σ
    · push_neg at hS3
      by_cases h1 : BSD_rootAct_Q σ = BSD_rootAct_Q 1
      · rw [← hf'1]; exact hdet h1
      · by_cases hρ' : BSD_rootAct_Q σ = BSD_rootAct_Q ρ
        · rw [← hf'ρ]; exact hdet hρ'
        · have h3 := hS3 σ h1 hρ'
          rw [← hf'ρ2]; exact hdet h3
  have hf' : f' = 0 := by
    apply Subtype.ext
    funext σ
    exact hzero σ
  have hfc : f = BSD_coboundaryE2_Q bb := by
    have h2 : f = f' + BSD_coboundaryE2_Q bb := by
      rw [hf'def]; exact (sub_add_cancel f _).symm
    rw [hf', zero_add] at h2
    exact h2
  have hc1 : c.1 = 0 := by
    rw [← hf, hfc]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨bb, rfl⟩
  exact Subtype.ext hc1

/-- **A3b, final form**: a continuous class in the
    transported Selmer group killed by `Φ_cont` lies in
    the Kummer range. -/
theorem BSD_PhiCont_ker_le_kummer_range_Q
    (LC : AddSubgroup (Additive BSD_SchaeferSqClasses_Q))
    (c : BSD_H1_contQ)
    (hc : BSD_comparison_Q c = 0)
    (hcS : c ∈ BSD_Selmer2Cont_Q LC) :
    c ∈ Set.range BSD_kummerClassCont_Q := by
  show ∃ x, BSD_kummerClassCont_Q x = c
  refine ⟨0, ?_⟩
  rw [BSD_PhiCont_eq_zero_Q c hc]
  exact Subtype.ext BSD_kummerClassGlobal_Q_zero

end Towers.BSD
