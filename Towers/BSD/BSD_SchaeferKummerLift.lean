import Towers.BSD.BSD_SchaeferHalving

namespace Towers.BSD

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-! # B-L2: the Kummer lift

A 2-torsion class of the model's `H¹(G_ℚ, E(ℚ̄))`
lifts to `H¹(G_ℚ, E[2])`: halve the coboundary
point (B-L1) and correct the representative; the
corrected cocycle is `E[2]`-valued. The output `y`
is an abstract `H¹` class: NO continuity of `y` is
asserted or implied — the continuity bridge from
this lift to B-L3's continuous input remains open
(B-I1(β)-shaped, restricted form), named here, not
absorbed, and never carried as a hypothesis.
Model-internal. B-I1 OPEN. (KLG)/(GEN₂) OPEN both
directions; bypassed. No finiteness claim. -/

/-- **B-L2**: `2 • x = 0` in the model's `H¹` lifts
    through the `E[2]` inclusion. -/
theorem BSD_exists_inclE2_of_two_nsmul_Q
    (x : BSD_H1_model_Q) (hx : 2 • x = 0) :
    ∃ y : BSD_H1_E2_Q, BSD_H1_inclE2_Q y = x := by
  classical
  obtain ⟨F, hF⟩ := QuotientAddGroup.mk'_surjective
    (AddMonoidHom.range BSD_coboundary_Q) x
  have h2F : 2 • F ∈ AddMonoidHom.range BSD_coboundary_Q := by
    have h0 : QuotientAddGroup.mk'
        (AddMonoidHom.range BSD_coboundary_Q) (2 • F) = 0 := by
      rw [map_nsmul, hF]
      exact hx
    exact (QuotientAddGroup.eq_zero_iff _).mp h0
  obtain ⟨B, hB⟩ := h2F
  obtain ⟨Q, hQ⟩ := BSD_exists_two_nsmul_Q B
  set G' : (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)
      → BSD_E143Points BSD_KbarQ :=
    fun σ => F.1 σ - (BSD_galoisAction_Q σ Q - Q) with hG'def
  have hG'2 : ∀ σ, 2 • (G' σ) = 0 := by
    intro σ
    have h1 : (2 • F).1 σ
        = BSD_galoisAction_Q σ B - B :=
      (congrFun (congrArg Subtype.val hB) σ).symm
    have h2 : 2 • (F.1 σ)
        = BSD_galoisAction_Q σ B - B := by
      rw [← h1]
      show 2 • (F.1 σ) = (2 • F).1 σ
      rw [two_nsmul, two_nsmul, AddSubgroup.coe_add,
        Pi.add_apply]
    have hσQ : BSD_galoisAction_Q σ Q
        + BSD_galoisAction_Q σ Q
        = BSD_galoisAction_Q σ B := by
      rw [← map_add, ← two_nsmul, hQ]
    have hF2 : F.1 σ + F.1 σ
        = BSD_galoisAction_Q σ B - B := by
      rw [← two_nsmul]
      exact h2
    have hQQ : Q + Q = B := by
      rw [← two_nsmul]
      exact hQ
    rw [hG'def]
    show 2 • (F.1 σ - (BSD_galoisAction_Q σ Q - Q)) = 0
    rw [two_nsmul]
    calc (F.1 σ - (BSD_galoisAction_Q σ Q - Q))
          + (F.1 σ - (BSD_galoisAction_Q σ Q - Q))
        = (F.1 σ + F.1 σ)
          - (BSD_galoisAction_Q σ Q
            + BSD_galoisAction_Q σ Q) + (Q + Q) := by abel
      _ = (BSD_galoisAction_Q σ B - B)
          - BSD_galoisAction_Q σ B + B := by
          rw [hF2, hσQ, hQQ]
      _ = 0 := by abel
  set g : BSD_cocycleSubgroupE2_Q :=
    ⟨fun σ => ⟨G' σ, BSD_mem_E2_Q.mpr (hG'2 σ)⟩, by
      intro σ τ
      apply Subtype.ext
      show G' (σ * τ)
        = G' σ + BSD_galoisAction_Q σ (G' τ)
      rw [hG'def]
      show F.1 (σ * τ) - (BSD_galoisAction_Q (σ * τ) Q - Q)
        = (F.1 σ - (BSD_galoisAction_Q σ Q - Q))
          + BSD_galoisAction_Q σ
            (F.1 τ - (BSD_galoisAction_Q τ Q - Q))
      rw [F.2 σ τ, ← BSD_galoisAction_Q_mul, map_sub, map_sub]
      abel⟩ with hgdef
  refine ⟨QuotientAddGroup.mk'
    (AddMonoidHom.range BSD_coboundaryE2_Q) g, ?_⟩
  rw [BSD_H1_inclE2_Q_mk']
  have hsub : QuotientAddGroup.mk'
      (AddMonoidHom.range BSD_coboundary_Q)
      (BSD_cocycleInclE2_Q g - F) = 0 := by
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    refine ⟨-Q, ?_⟩
    ext σ
    show BSD_galoisAction_Q σ (-Q) - (-Q)
      = (BSD_cocycleInclE2_Q g - F).1 σ
    rw [AddSubgroup.coe_sub, Pi.sub_apply]
    show BSD_galoisAction_Q σ (-Q) - (-Q)
      = G' σ - F.1 σ
    rw [hG'def]
    show BSD_galoisAction_Q σ (-Q) - (-Q)
      = (F.1 σ - (BSD_galoisAction_Q σ Q - Q)) - F.1 σ
    rw [map_neg]
    abel
  have hmk : QuotientAddGroup.mk'
      (AddMonoidHom.range BSD_coboundary_Q)
      (BSD_cocycleInclE2_Q g)
      = QuotientAddGroup.mk'
        (AddMonoidHom.range BSD_coboundary_Q) F := by
    have h := hsub
    rw [map_sub, sub_eq_zero] at h
    exact h
  exact hmk.trans hF

end Towers.BSD
