import Towers.BSD.BSD_SchaeferKummerLift

/-!
# B-L4a2a — finite quotient data for the Φ-kernel descent

Root-action machinery the descent consumes: the action on
the three roots of the Schaefer cubic is transitive (via
`isConjRoot_iff_exists_algEquiv`), some element acts as a
3-cycle, a 3-cycle moves every nonzero `E[2]` point, and
automorphisms with the same root action differ by an
element of `Fix`. The descent conclusion (ker Φ_cont =
{0}) is NOT in this brick; it is owed to B-L4a2b.
Model-internal, continuous part, global classes; B-I1
OPEN; (KLG)/(GEN₂) OPEN both directions, bypassed. No
finiteness / Sel² = 0 / Ш[2] = 0 claim.
-/

namespace Towers.BSD

attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem BSD_rootAct_bijective_Q
    (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ) :
    Function.Bijective (BSD_rootAct_Q σ) := by
  have hL : Function.LeftInverse (BSD_rootAct_Q σ.symm) (BSD_rootAct_Q σ) := by
    intro r
    apply Subtype.ext
    rw [BSD_rootAct_val_Q, BSD_rootAct_val_Q]
    exact σ.symm_apply_apply r.1
  have hR : Function.RightInverse (BSD_rootAct_Q σ.symm) (BSD_rootAct_Q σ) := by
    intro r
    apply Subtype.ext
    rw [BSD_rootAct_val_Q, BSD_rootAct_val_Q]
    exact σ.apply_symm_apply r.1
  exact ⟨hL.injective, hR.surjective⟩

/-- Every root is one of three distinct roots. -/
theorem BSD_mem_three_roots_Q
    {a b c : BSD_SchaeferRootSet_Q}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (r : BSD_SchaeferRootSet_Q) :
    r = a ∨ r = b ∨ r = c := by
  classical
  have hcard : Finset.card ({a, b, c} :
      Finset BSD_SchaeferRootSet_Q) = 3 := by
    rw [Finset.card_insert_of_notMem (by
      simp [Finset.mem_insert, Finset.mem_singleton,
        hab, hac]),
      Finset.card_insert_of_notMem (by
      simp [Finset.mem_singleton, hbc]),
      Finset.card_singleton]
  have huniv : ({a, b, c} : Finset BSD_SchaeferRootSet_Q) = Finset.univ :=
    Finset.eq_univ_of_card _ (by
      rw [hcard, BSD_rootSet_card_Q])
  have hmem : r ∈ ({a, b, c} : Finset BSD_SchaeferRootSet_Q) := by
    rw [huniv]
    exact Finset.mem_univ r
  simpa [Finset.mem_insert, Finset.mem_singleton] using hmem

/-- Pigeonhole: an injective self-map of the roots
    is determined by two values. -/
theorem BSD_rootAct_pig_Q
    {f : BSD_SchaeferRootSet_Q → BSD_SchaeferRootSet_Q}
    (hf : Function.Injective f)
    {a b c u v w : BSD_SchaeferRootSet_Q}
    (hbc : b ≠ c) (hac : a ≠ c) (huv : u ≠ v)
    (hvw : v ≠ w) (huw : u ≠ w) (hfa : f a = u) (hfb : f b = v)
    (hmem : ∀ r, r = a ∨ r = b ∨ r = c)
    (hmem' : ∀ r, r = u ∨ r = v ∨ r = w) :
    f c = w := by
  have h1 : f c ≠ u := fun h =>
    hac (hf (h.trans hfa.symm)).symm
  have h2 : f c ≠ v := fun h =>
    hbc (hf (h.trans hfb.symm)).symm
  rcases hmem' (f c) with h | h | h
  · exact absurd h h1
  · exact absurd h h2
  · exact h

theorem BSD_exists_rootAct_cycle_Q :
    ∃ (ρ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)
      (a b c : BSD_SchaeferRootSet_Q),
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      BSD_rootAct_Q ρ a = b ∧ BSD_rootAct_Q ρ b = c ∧
      BSD_rootAct_Q ρ c = a := by
  classical
  haveI : Normal ℚ BSD_KbarQ :=
    inferInstanceAs (Normal ℚ (AlgebraicClosure ℚ))
  have htrans : ∀ r s : BSD_KbarQ,
      Polynomial.aeval r BSD_SchaeferCubic_Q = 0 →
      Polynomial.aeval s BSD_SchaeferCubic_Q = 0 →
      ∃ τ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ, τ r = s := by
    intro r s hr hs
    have hm : ∀ z : BSD_KbarQ,
        Polynomial.aeval z BSD_SchaeferCubic_Q = 0 →
        minpoly ℚ z = BSD_SchaeferCubic_Q := fun z hz =>
      (minpoly.eq_of_irreducible_of_monic
        BSD_SchaeferCubic_irreducible_Q hz
        BSD_SchaeferCubic_monic_Q).symm
    obtain ⟨τ, hτ⟩ := isConjRoot_iff_exists_algEquiv.mp
      (show IsConjRoot ℚ s r by
        rw [isConjRoot_def, hm s hs, hm r hr])
    exact ⟨τ, hτ⟩
  set r0 : BSD_SchaeferRootSet_Q := ⟨BSD_schaeferRoot0_Q,
    (Polynomial.mem_rootSet_of_ne
      BSD_SchaeferCubic_monic_Q.ne_zero).mpr
      BSD_schaeferRoot0_spec_Q⟩ with hr0def
  have haeval : ∀ r : BSD_SchaeferRootSet_Q,
      Polynomial.aeval r.1 BSD_SchaeferCubic_Q = 0 :=
    fun r => (Polynomial.mem_rootSet.mp r.2).2
  obtain ⟨r1, hr1⟩ : ∃ r : BSD_SchaeferRootSet_Q,
      r ≠ r0 := by
    have h13 : 1 < Fintype.card BSD_SchaeferRootSet_Q := by
      rw [BSD_rootSet_card_Q]; norm_num
    exact Fintype.exists_ne_of_one_lt_card h13 r0
  obtain ⟨τ, hτ⟩ := htrans r0.1 r1.1 (haeval r0) (haeval r1)
  have hτa : BSD_rootAct_Q τ r0 = r1 :=
    Subtype.ext (by rw [BSD_rootAct_val_Q]; exact hτ)
  have hbij := (BSD_rootAct_bijective_Q τ).1
  by_cases hcase : BSD_rootAct_Q τ r1 = r0
  · obtain ⟨r2, hr20, hr21⟩ : ∃ r : BSD_SchaeferRootSet_Q,
        r ≠ r0 ∧ r ≠ r1 := by
      by_contra h
      push_neg at h
      have hsub : (Finset.univ :
          Finset BSD_SchaeferRootSet_Q) ⊆ {r0, r1} := by
        intro r _
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hr0 : r = r0
        · exact Or.inl hr0
        · exact Or.inr (h r hr0)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ, BSD_rootSet_card_Q] at hle
      have hle2 : Finset.card ({r0, r1} :
          Finset BSD_SchaeferRootSet_Q) ≤ 2 := by
        simpa using Finset.card_insert_le r0
          ({r1} : Finset BSD_SchaeferRootSet_Q)
      exact (by norm_num : ¬ (3 : ℕ) ≤ 2) (hle.trans hle2)
    have hr12 : r1 ≠ r2 := fun h => hr21 h.symm
    have hr02 : r0 ≠ r2 := fun h => hr20 h.symm
    have hτfix : BSD_rootAct_Q τ r2 = r2 :=
      BSD_rootAct_pig_Q hbij hr12 hr02
        hr1 hr02 hr12 hτa hcase
        (BSD_mem_three_roots_Q (Ne.symm hr1) hr12 hr02)
        (BSD_mem_three_roots_Q hr1 hr02 hr12)
    obtain ⟨τ2, hτ2⟩ := htrans r2.1 r0.1 (haeval r2)
      (haeval r0)
    have hτ2a : BSD_rootAct_Q τ2 r2 = r0 :=
      Subtype.ext (by rw [BSD_rootAct_val_Q]; exact hτ2)
    have hbij2 := (BSD_rootAct_bijective_Q τ2).1
    by_cases hcase2 : BSD_rootAct_Q τ2 r0 = r1
    · have hτ2b : BSD_rootAct_Q τ2 r1 = r2 :=
        BSD_rootAct_pig_Q hbij2 (Ne.symm hr1) hr21
          (Ne.symm hr1) hr12 hr02 hτ2a hcase2
          (BSD_mem_three_roots_Q hr20 (Ne.symm hr1)
            hr21)
          (BSD_mem_three_roots_Q (Ne.symm hr1) hr12 hr02)
      exact ⟨τ2, r2, r0, r1, hr20, Ne.symm hr1,
        hr21, hτ2a, hcase2, hτ2b⟩
    · have hτ2c : BSD_rootAct_Q τ2 r0 = r2 := by
        rcases BSD_mem_three_roots_Q (Ne.symm hr1) hr12
          hr02 (BSD_rootAct_Q τ2 r0) with h | h | h
        · exact (hr20 (hbij2 (h.trans hτ2a.symm)).symm).elim
        · exact absurd h hcase2
        · exact h
      have hτ2d : BSD_rootAct_Q τ2 r1 = r1 :=
        BSD_rootAct_pig_Q hbij2 (Ne.symm hr1) hr21
          hr02 hr21 (Ne.symm hr1) hτ2a hτ2c
          (BSD_mem_three_roots_Q hr20 (Ne.symm hr1)
            hr21)
          (BSD_mem_three_roots_Q hr02 hr21
            (Ne.symm hr1))
      refine ⟨τ * τ2, r0, r2, r1, hr02, hr21,
        Ne.symm hr1, ?_, ?_, ?_⟩
      · rw [BSD_rootAct_mul_Q, hτ2c, hτfix]
      · rw [BSD_rootAct_mul_Q, hτ2a, hτa]
      · rw [BSD_rootAct_mul_Q, hτ2d, hcase]
  · set r2 := BSD_rootAct_Q τ r1 with hr2def
    have hr21 : r2 ≠ r1 := by
      intro h
      have hin : BSD_rootAct_Q τ r1
          = BSD_rootAct_Q τ r0 :=
        calc BSD_rootAct_Q τ r1 = r2 := hr2def.symm
          _ = r1 := h
          _ = BSD_rootAct_Q τ r0 := hτa.symm
      exact hr1 (hbij hin)
    have hr20 : r2 ≠ r0 :=
      fun h => hcase (hr2def.symm.trans h)
    have hr02 : r0 ≠ r2 := Ne.symm hr20
    have hr12 : r1 ≠ r2 := Ne.symm hr21
    have hτc : BSD_rootAct_Q τ r2 = r0 :=
      BSD_rootAct_pig_Q hbij hr12 hr02
        hr12 hr20 hr1 hτa hr2def.symm
        (BSD_mem_three_roots_Q (Ne.symm hr1) hr12 hr02)
        (BSD_mem_three_roots_Q hr12 hr20 hr1)
    exact ⟨τ, r0, r1, r2, Ne.symm hr1, hr12, hr02,
      hτa, hr2def.symm, hτc⟩

/-- If `ρ` fixes `T`, it fixes the root `4·x(T)`. -/
theorem BSD_rootAct_fix_of_galoisActionE2_fix_Q
    (ρ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ) (T : BSD_E2_Q)
    (hT : BSD_galoisActionE2_Q ρ T = T)
    (r : BSD_SchaeferRootSet_Q)
    (hr : r.1 = 4 * BSD_pointX_Q T.1) :
    BSD_rootAct_Q ρ r = r := by
  apply Subtype.ext
  rw [BSD_rootAct_val_Q, hr]
  have h1 : BSD_galoisAction_Q ρ T.1 = T.1 := by
    have h2 := congrArg Subtype.val hT
    rwa [BSD_galoisActionE2_Q_apply] at h2
  have h3 : ρ (BSD_pointX_Q T.1) = BSD_pointX_Q T.1 := by
    have h4 := BSD_pointX_galois_Q ρ T.1
    rw [h1] at h4
    exact h4.symm
  rw [map_mul, map_ofNat, h3]

/-- A root-action 3-cycle moves every nonzero `E[2]` point. -/
theorem BSD_galoisActionE2_cycle_fixed_Q
    {ρ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ}
    {a b c : BSD_SchaeferRootSet_Q}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ha : BSD_rootAct_Q ρ a = b)
    (hb : BSD_rootAct_Q ρ b = c)
    (hc : BSD_rootAct_Q ρ c = a)
    (T : BSD_E2_Q) (hT : BSD_galoisActionE2_Q ρ T = T) :
    T = 0 := by
  by_contra hT0
  have hroot : Polynomial.aeval (4 * BSD_pointX_Q T.1) BSD_SchaeferCubic_Q = 0 :=
    (BSD_pointX_mem_E2_iff_Q T).mp hT0
  set rT : BSD_SchaeferRootSet_Q := ⟨4 * BSD_pointX_Q T.1,
    (Polynomial.mem_rootSet_of_ne BSD_SchaeferCubic_monic_Q.ne_zero).mpr hroot⟩ with hrT
  have hfix := BSD_rootAct_fix_of_galoisActionE2_fix_Q
    ρ T hT rT (congrArg Subtype.val hrT)
  rcases BSD_mem_three_roots_Q hab hbc hac rT with h | h | h
  · exact hab (by rw [h] at hfix; exact hfix.symm.trans ha)
  · exact hbc (by rw [h] at hfix; exact hfix.symm.trans hb)
  · exact hac (by rw [h] at hfix; exact (hfix.symm.trans hc).symm)

/-- The bridge: equal root actions differ by `Fix`. -/
theorem BSD_mem_Fix_of_rootAct_eq_Q
    {σ τ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ}
    (h : BSD_rootAct_Q σ = BSD_rootAct_Q τ) :
    τ⁻¹ * σ ∈ BSD_FixSubgroup_Q := by
  have key : ∀ T : BSD_E2_Q,
      BSD_galoisAction_Q σ T.1 = BSD_galoisAction_Q τ T.1 := by
    intro T
    by_cases hT0 : T = 0
    · have hT1 : T.1 = 0 := by rw [hT0]; rfl
      rw [hT1, map_zero, map_zero]
    · have hroot : Polynomial.aeval (4 * BSD_pointX_Q T.1)
          BSD_SchaeferCubic_Q = 0 :=
        (BSD_pointX_mem_E2_iff_Q T).mp hT0
      have hpx : BSD_pointX_Q T.1 ≠ 0 := by
        intro h0
        rw [h0, mul_zero, BSD_SchaeferCubic_Q] at hroot
        simp [Polynomial.aeval_def] at hroot
      have hx : σ (BSD_pointX_Q T.1) = τ (BSD_pointX_Q T.1) := by
        have hrT := congrFun h ⟨4 * BSD_pointX_Q T.1,
          (Polynomial.mem_rootSet_of_ne
            BSD_SchaeferCubic_monic_Q.ne_zero).mpr hroot⟩
        have hv := congrArg Subtype.val hrT
        simp only [BSD_rootAct_val_Q] at hv
        have hv3 : (4 : BSD_KbarQ) * σ (BSD_pointX_Q T.1)
            = 4 * τ (BSD_pointX_Q T.1) := by
          simpa only [map_mul, map_ofNat] using hv
        exact mul_left_cancel₀ (by norm_num) hv3
      set U := BSD_galoisAction_Q σ T.1 with hU
      set V := BSD_galoisAction_Q τ T.1 with hV
      have hmemU : U ∈ BSD_E2_Q := BSD_galoisAction_mem_E2_Q σ T.2
      have hmemV : V ∈ BSD_E2_Q := BSD_galoisAction_mem_E2_Q τ T.2
      have hxU : BSD_pointX_Q U = σ (BSD_pointX_Q T.1) := BSD_pointX_galois_Q σ T.1
      have hxV : BSD_pointX_Q V = τ (BSD_pointX_Q T.1) := BSD_pointX_galois_Q τ T.1
      have hne : ∀ W : BSD_E143Points BSD_KbarQ, BSD_pointX_Q W ≠ 0 → W ≠ 0 :=
        fun W hW hW0 => hW (by rw [hW0]; exact BSD_pointX_zero_Q)
      have hinj : ∀ ρ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ,
          ρ (BSD_pointX_Q T.1) ≠ 0 := by
        intro ρ hρ
        apply hpx
        have hh := congrArg ρ.symm hρ
        rwa [AlgEquiv.symm_apply_apply, map_zero] at hh
      have hU0 : U ≠ 0 := hne U (by rw [hxU]; exact hinj σ)
      have hV0 : V ≠ 0 := hne V (by rw [hxV]; exact hinj τ)
      have htU : Polynomial.aeval (4 * BSD_pointX_Q U) BSD_SchaeferCubic_Q = 0 :=
        (BSD_pointX_mem_E2_iff_Q ⟨U, hmemU⟩).mp (fun hh =>
          hU0 (by simpa using congrArg Subtype.val hh))
      set P := BSD_pointOfRoot_Q (4 * BSD_pointX_Q U) htU with hP
      have hUx : P.1 = U :=
        BSD_pointOfRoot_val_eq_Q _ htU U hmemU hU0 rfl
      have hVx : P.1 = V :=
        BSD_pointOfRoot_val_eq_Q _ htU V hmemV hV0 (by
          rw [hxU, hxV, hx])
      rw [← hUx, hVx]
  show BSD_FixE2_Q (τ⁻¹ * σ)
  intro T
  apply Subtype.ext
  rw [BSD_galoisActionE2_Q_apply, ← BSD_galoisAction_Q_mul,
    key T, BSD_galoisAction_Q_mul, inv_mul_cancel,
    BSD_galoisAction_Q_one]

end Towers.BSD
