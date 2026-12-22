import Towers.BSD.BSD_SchaeferComparison

namespace Towers.BSD

open Polynomial TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-! # LC-T: the transported local conditions (working LC)

The working local-conditions subgroup, ruled by
David 2026-12-21: the comparison image of the
continuous classes satisfying the continuous local
condition at every place. The discharge below is
C1-3c2 compatibility + B3-3 consumption.

Identification LC-T = LC-I is OWED (B-I1(γ)), stated,
NOT claimed: LC-I (B-C1c) is not built, not fired.
Model-internal, continuous part, global classes.
B-I1 OPEN. (KLG)/(GEN₂) OPEN both directions;
bypassed. No finiteness / Sel² = 0 / Ш[2] = 0 claim. -/

/-- **LC-T, the transported local conditions**:
    the comparison image of the continuous classes
    satisfying the local condition at every place. -/
noncomputable def BSD_localCondT_Q :
    AddSubgroup (Additive BSD_SchaeferSqClasses_Q) :=
  AddSubgroup.map BSD_comparison_Q
    (⨅ 𝔮 : BSD_PlaceQ,
      BSD_localCondCont_Q (BSD_decompGroup_Q 𝔮.1))

/-- Membership in LC-T: a square class lies in LC-T
    iff it is the comparison value of a continuous
    class satisfying the continuous local condition
    at every place. -/
theorem BSD_mem_localCondT_Q
    (x : Additive BSD_SchaeferSqClasses_Q) :
    x ∈ BSD_localCondT_Q ↔
      ∃ c : BSD_H1_contQ,
        (∀ 𝔮 : BSD_PlaceQ, c ∈ BSD_localCondCont_Q
          (BSD_decompGroup_Q 𝔮.1))
        ∧ BSD_comparison_Q c = x := by
  simp only [BSD_localCondT_Q, AddSubgroup.mem_map,
    AddSubgroup.mem_iInf]

/-- **B3-4's hypothesis, discharged for LC-T**:
    every `δ_alg` value lies in LC-T (C1-3c2
    compatibility + B3-3 consumption). -/
theorem BSD_deltaAlg_mem_localCondT_Q
    (P : BSD_kummerDomain_Q ⊤) :
    BSD_deltaAlg_Q P ∈ BSD_localCondT_Q := by
  rw [← BSD_comparison_kummerClassGlobal_Q P]
  exact AddSubgroup.mem_map.mpr ⟨BSD_kummerClassCont_Q P,
    AddSubgroup.mem_iInf.mpr
      (fun 𝔮 => BSD_kummerClassCont_mem_localCondCont_Q
        _ P),
    rfl⟩

end Towers.BSD
