/-
# B-L4b — the A4 shell at LC-I (continuous antecedent)

Banked: `referee-audit-2026-12-19/landing-B-L4b/`.  Base head:
B-L3b (`65f2d01…`).  Scoped by `SCOPING-B-L-2026-12-21.md`
§B-L4 (B-L4b = A3a assembly + A4 shell) and
`SCOPING-B-ANTECEDENT-2026-12-20.md` §B-L4.

Content:
* `incl ∘ kummerClassGlobal = 0`: the global Kummer
  cocycle, read in `E(ℚ̄)` coefficients, is the coboundary
  of its own halving — so a global Kummer class has zero
  incl-image in the model's `H¹(G_ℚ, E(ℚ̄))`.
* The shell: under `BSD_SchaeferSUnitGen_Q`, a continuous
  class in the continuous Selmer group at `LC-I` has zero
  incl-image.  Proof: its comparison value lies in the
  algebra Selmer at `LC-I` (B3-4 form), which B-C1d cut to
  `{0, CoordHom(65)}`; the `65` value is `δ_alg(P46)`
  (B-C1d) hence `Φ(kummerClassCont P46)` (B3-3); in both
  cases the Φ-kernel arrow (B-L4a2b, at `LC-I`) puts the
  class, resp. the class minus the P46 Kummer class, in
  the continuous Kummer range; Kummer classes have zero
  incl-image.
* Corollary (the continuous antecedent): a model class
  with a continuous Selmer lift at `LC-I` is zero.

Honesty lines:
- Model-internal, continuous part, global classes.
  B-I1 OPEN: the shell consumes a CONTINUOUS Selmer lift
  as given.  That B-L2's abstract lift of a Sha class is
  continuous is (β) — not asserted, never a hypothesis.
  That the transported conditions LC-T of B-L3b coincide
  with LC-I is (γ) — not claimed; the shell is stated at
  LC-I, whose membership for the class is the input.
- (KLG)/(GEN₂) OPEN both directions; bypassed.
- S-unit generation rests on `BSD_SchaeferSUnitGen_Q`
  (h(L)=1 content, PARI bnfcertify data, NOT a Lean
  proof), carried as a hypothesis argument.
- No finiteness / `Sel² = 0` / `Ш[2] = 0` claim.
-/

import Towers.BSD.BSD_SchaeferF2Assembly
import Towers.BSD.BSD_SchaeferSelmerCont
import Towers.BSD.BSD_SchaeferPhiKernelDescent

namespace Towers.BSD

/-- The included global Kummer cocycle is the coboundary
    of its halving. -/
theorem BSD_cocycleInclE2_kummerCocycleGlobal_Q
    (P : BSD_kummerDomain_Q ⊤) :
    BSD_cocycleInclE2_Q (BSD_kummerCocycleGlobal_Q P)
      = BSD_coboundary_Q (BSD_kummerHalving_Q ⊤ P) := by
  ext σ
  rfl

open Classical in
/-- **`incl ∘ kummerClassGlobal = 0`**: a global Kummer
    class has zero incl-image in the model's H¹. -/
theorem BSD_inclE2_kummerClassGlobal_Q
    (P : BSD_kummerDomain_Q ⊤) :
    BSD_H1_inclE2_Q (BSD_kummerClassGlobal_Q P) = 0 := by
  show BSD_H1_inclE2_Q
      (QuotientAddGroup.mk' _ (BSD_kummerCocycleGlobal_Q P))
    = 0
  rw [BSD_H1_inclE2_Q_mk',
    BSD_cocycleInclE2_kummerCocycleGlobal_Q]
  exact (QuotientAddGroup.eq_zero_iff _).mpr
    ⟨BSD_kummerHalving_Q ⊤ P, rfl⟩

/-- **The A4 shell at LC-I**: under the S-unit generation
    hypothesis, a continuous Selmer class at `LC-I` has
    zero incl-image. -/
theorem BSD_inclE2_eq_zero_of_selmer2Cont_localCondAlg_Q
    (hS : BSD_SchaeferSUnitGen_Q) (c : BSD_H1_contQ)
    (hc : c ∈ BSD_Selmer2Cont_Q BSD_localCondAlg_Q) :
    BSD_H1_inclE2_Q c.1 = 0 := by
  have hΦ : BSD_comparison_Q c
      ∈ BSD_algSelmerOf_Q BSD_localCondAlg_Q :=
    (BSD_algSelmerOf_mem_Q _ _).mpr
      ((BSD_mem_selmer2Cont_iff_Q _ _).mp hc)
  have hLC : ∀ P : BSD_kummerDomain_Q ⊤,
      BSD_deltaAlg_Q P ∈ BSD_localCondAlg_Q := by
    intro P
    by_cases hP : P = 0
    · subst hP
      rw [BSD_deltaAlg_zero_Q]
      exact AddSubgroup.zero_mem _
    · exact BSD_deltaAlg_mem_localCondAlg_Q hS P hP
  have hkummer : ∀ P : BSD_kummerDomain_Q ⊤,
      BSD_kummerClassCont_Q P
        ∈ BSD_Selmer2Cont_Q BSD_localCondAlg_Q :=
    fun P => BSD_kummer_range_le_selmer2Cont_Q _ hLC P
  rcases BSD_algSelmerOf_localCondAlg_le_Q _ hΦ with h0 | h65
  · -- Φ c = 0: the Φ-kernel arrow puts c in the Kummer range
    obtain ⟨P, hP⟩ := BSD_PhiCont_ker_le_kummer_range_Q
      BSD_localCondAlg_Q c h0 hc
    have h1 : c.1 = BSD_kummerClassGlobal_Q P :=
      congrArg Subtype.val hP.symm
    rw [h1]
    exact BSD_inclE2_kummerClassGlobal_Q P
  · -- Φ c = CoordHom(65) = Φ (kummerClassCont P46)
    have h65' : BSD_comparison_Q (BSD_kummerClassCont_Q
          BSD_P46_Q)
        = BSD_SchaeferCoordHom_Q ![1, 0, 0, 0, 0, 0, 1] :=
      (BSD_comparison_kummerClassGlobal_Q _).trans
        BSD_deltaAlg_P46_Q
    have hsub : BSD_comparison_Q
        (c - BSD_kummerClassCont_Q BSD_P46_Q) = 0 := by
      rw [map_sub, h65, h65', sub_self]
    have hcsub : c - BSD_kummerClassCont_Q BSD_P46_Q
        ∈ BSD_Selmer2Cont_Q BSD_localCondAlg_Q :=
      sub_mem hc (hkummer BSD_P46_Q)
    obtain ⟨Q, hQ⟩ := BSD_PhiCont_ker_le_kummer_range_Q
      BSD_localCondAlg_Q _ hsub hcsub
    have h2 : c = BSD_kummerClassCont_Q Q
        + BSD_kummerClassCont_Q BSD_P46_Q := by
      rw [hQ]
      exact (sub_add_cancel _ _).symm
    have h1 : c.1 = BSD_kummerClassGlobal_Q Q
        + BSD_kummerClassGlobal_Q BSD_P46_Q := by
      rw [h2, AddSubgroup.coe_add]
      congr 1 <;> rfl
    rw [h1, map_add, BSD_inclE2_kummerClassGlobal_Q,
      BSD_inclE2_kummerClassGlobal_Q, add_zero]

/-- **The continuous antecedent**: under the S-unit
    generation hypothesis, a model class admitting a
    continuous Selmer lift at `LC-I` is zero.  The lift is
    an input here; producing it from a Sha class is the
    (β) bridge, B-I1's, not this brick's. -/
theorem BSD_sha_eq_zero_of_cont_selmer_lift_Q
    (hS : BSD_SchaeferSUnitGen_Q) (x : BSD_H1_model_Q)
    (y : BSD_H1_contQ) (hy : BSD_H1_inclE2_Q y.1 = x)
    (hyS : y ∈ BSD_Selmer2Cont_Q BSD_localCondAlg_Q) :
    x = 0 := by
  rw [← hy]
  exact BSD_inclE2_eq_zero_of_selmer2Cont_localCondAlg_Q
    hS y hyS

end Towers.BSD
