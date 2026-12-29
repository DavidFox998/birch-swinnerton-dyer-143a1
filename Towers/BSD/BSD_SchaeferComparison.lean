import Towers.BSD.BSD_SchaeferPhiContCompat
import Towers.BSD.BSD_SchaeferSelmer

namespace Towers.BSD

open Polynomial TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-! # B3-3: the comparison interface

Interface packaging, in audited form with continuity
threading (B(iii) programme, Route C1 autopilot).
Contents: `BSD_comparison_Q`, the comparison map of the
programme, defined to be `Φ_cont` (C1-3) and consumed
through this name from here on; its value form, its
ker(N) landing, and the C1-3c2 compatibility restated
through it; the algebra-Selmer membership forms for the
comparison and for `δ_alg`; and the H¹-side localCond
consumption form for B-L3: the continuous local
condition `BSD_localCondCont_Q D`, the comap of the
model's local condition under restriction, with the
global Kummer classes satisfying it.

Honesty lines. Model-internal, continuous part, global
classes. B-I1 OPEN, standard-form identification owed.
(KLG)/(GEN₂) OPEN both directions; bypassed. ker δ_Fix
contains [−11]; uniqueness inside ker(N) only, R2(i)
form exact. δ_Fix injectivity FALSE, never stated.
Φ_cont surjective onto ker(N): NOT claimed. Missing
arrows: 1, Φ-kernel inclusion at B-L4. No finiteness /
Sel² = 0 / Ш[2] = 0 claim. -/

/-- **The comparison map**: the programme's name for
    `Φ_cont`, the continuous assembly of C1-3, as a map
    from the continuous H¹ to the wrapped square
    classes. Defined to be `Φ_cont` on the nose. -/
noncomputable def BSD_comparison_Q :
    BSD_H1_contQ →+ Additive BSD_SchaeferSqClasses_Q :=
  BSD_PhiCont_Q

/-- The comparison is `Φ_cont`, by definition. -/
theorem BSD_comparison_eq_PhiCont_Q :
    BSD_comparison_Q = BSD_PhiCont_Q :=
  rfl

/-- The comparison, applied: the underlying square
    class is the assembly unit's class. -/
theorem BSD_comparison_apply_Q (c : BSD_H1_contQ) :
    Additive.toMul (BSD_comparison_Q c)
      = BSD_PhiContVal_Q c :=
  BSD_PhiCont_apply_Q c

/-- **ker(N) landing**: the comparison lands in
    ker(N). -/
theorem BSD_comparison_mem_kerN_Q (c : BSD_H1_contQ) :
    BSD_comparison_Q c ∈ BSD_SchaeferKerN_Q :=
  BSD_PhiCont_mem_kerN_Q c

/-- **The compatibility, through the comparison**
    (C1-3c2's headline, restated): the comparison of
    the continuous global Kummer class is `δ_alg`. -/
theorem BSD_comparison_kummerClassGlobal_Q
    (P : BSD_kummerDomain_Q ⊤) :
    BSD_comparison_Q (BSD_kummerClassCont_Q P)
      = BSD_deltaAlg_Q P :=
  BSD_PhiCont_kummerClassGlobal_Q P

/-- Algebra-Selmer membership for a comparison value:
    a value of the comparison lies in the algebra
    Selmer cut at `LC` as soon as it lies in `LC` (the
    ker(N) half is the landing above). -/
theorem BSD_comparison_mem_algSelmerOf_Q
    (LC : AddSubgroup (Additive BSD_SchaeferSqClasses_Q))
    (c : BSD_H1_contQ) (h : BSD_comparison_Q c ∈ LC) :
    BSD_comparison_Q c ∈ BSD_algSelmerOf_Q LC :=
  (BSD_algSelmerOf_mem_Q LC _).mpr
    ⟨BSD_comparison_mem_kerN_Q c, h⟩

/-- Algebra-Selmer membership for `δ_alg`: the descent
    value of a global point lies in the algebra Selmer
    cut at `LC` as soon as it lies in `LC` (the ker(N)
    half is `BSD_deltaAlg_normSq_Q`). -/
theorem BSD_deltaAlg_mem_algSelmerOf_Q
    (LC : AddSubgroup (Additive BSD_SchaeferSqClasses_Q))
    (P : BSD_kummerDomain_Q ⊤) (h : BSD_deltaAlg_Q P ∈ LC) :
    BSD_deltaAlg_Q P ∈ BSD_algSelmerOf_Q LC :=
  (BSD_algSelmerOf_mem_Q LC _).mpr
    ⟨(BSD_SchaeferMemKerN_Q _).mpr (BSD_deltaAlg_normSq_Q P),
      h⟩

/-- **The continuous local condition** at a subgroup
    `D`: the continuous classes whose restriction to
    `D` lies in the model's local condition at `D`.
    The H¹-side localCond consumption form, threaded
    through the continuous part, for B-L3. -/
noncomputable def BSD_localCondCont_Q
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)) :
    AddSubgroup BSD_H1_contQ :=
  (BSD_localCond_Q D).comap
    ((BSD_restrictionE2_Q D).comp BSD_H1_contQ.subtype)

/-- Membership in the continuous local condition is
    the local condition on the restricted class. -/
theorem BSD_mem_localCondCont_Q
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (c : BSD_H1_contQ) :
    c ∈ BSD_localCondCont_Q D ↔
      BSD_restrictionE2_Q D c.1 ∈ BSD_localCond_Q D :=
  Iff.rfl

/-- **Consumption**: every continuous global Kummer
    class satisfies the continuous local condition at
    every subgroup `D` — the continuous threading of
    `BSD_restrictionE2_Q_kummerClass_Q`. -/
theorem BSD_kummerClassCont_mem_localCondCont_Q
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (P : BSD_kummerDomain_Q ⊤) :
    BSD_kummerClassCont_Q P ∈ BSD_localCondCont_Q D :=
  BSD_restrictionE2_Q_kummerClass_Q D P

end Towers.BSD
