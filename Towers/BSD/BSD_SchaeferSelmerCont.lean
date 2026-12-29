import Towers.BSD.BSD_SchaeferComparison

namespace Towers.BSD

open Polynomial TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-! # B3-4: the continuous Selmer group

The continuous part of the 2-Selmer group, cut through
the comparison (B(iii) programme, Route C1 autopilot).
Contents: `BSD_Selmer2Cont_Q LC`, the comap of the
algebra Selmer cut `BSD_algSelmerOf_Q LC` along
`BSD_comparison_Q`; its membership characterization
(the localCond form: a continuous class is in the
continuous Selmer group iff its comparison value lies
in ker(N) and in the local-conditions subgroup `LC`);
monotonicity in `LC`; and the Kummer-range inclusion,
stated ONLY conditionally: if every `δ_alg` value lies
in `LC`, then every continuous global Kummer class
lies in `BSD_Selmer2Cont_Q LC`.

**Continuous-part limit, stated**: `BSD_Selmer2Cont_Q`
is the continuous part of the Selmer group — it sees
only classes with a continuous representative. The
abstract excess (classes of the model's full H¹ with
no continuous representative) is B-I1's to identify
away; the model-vs-genuine gap is stated here, never
absorbed. The subgroup `LC` itself is B-C1c's
construction, still open; nothing here builds it.

Honesty lines. Model-internal, continuous part, global
classes. B-I1 OPEN, standard-form identification owed.
(KLG)/(GEN₂) OPEN both directions; bypassed. ker δ_Fix
contains [−11]; uniqueness inside ker(N) only, R2(i)
form exact. δ_Fix injectivity FALSE, never stated.
Φ_cont surjective onto ker(N): NOT claimed. Missing
arrows: 1, Φ-kernel inclusion at B-L4. No finiteness /
Sel² = 0 / Ш[2] = 0 claim. -/

/-- **The continuous 2-Selmer group** at a
    local-conditions subgroup `LC`: the continuous
    classes whose comparison value lies in the algebra
    Selmer cut at `LC` — the comap of
    `BSD_algSelmerOf_Q LC` along the comparison. -/
noncomputable def BSD_Selmer2Cont_Q
    (LC : AddSubgroup (Additive BSD_SchaeferSqClasses_Q)) :
    AddSubgroup BSD_H1_contQ :=
  (BSD_algSelmerOf_Q LC).comap BSD_comparison_Q

/-- **Membership in the continuous Selmer group** (the
    localCond form): a continuous class lies in
    `BSD_Selmer2Cont_Q LC` iff its comparison value
    lies in ker(N) and in `LC`. -/
theorem BSD_mem_selmer2Cont_iff_Q
    (LC : AddSubgroup (Additive BSD_SchaeferSqClasses_Q))
    (c : BSD_H1_contQ) :
    c ∈ BSD_Selmer2Cont_Q LC ↔
      BSD_comparison_Q c ∈ BSD_SchaeferKerN_Q
        ∧ BSD_comparison_Q c ∈ LC :=
  BSD_algSelmerOf_mem_Q LC (BSD_comparison_Q c)

/-- The continuous Selmer group is monotone in the
    local-conditions subgroup. -/
theorem BSD_selmer2Cont_mono_Q
    {LC LC' : AddSubgroup (Additive BSD_SchaeferSqClasses_Q)}
    (h : LC ≤ LC') :
    BSD_Selmer2Cont_Q LC ≤ BSD_Selmer2Cont_Q LC' := by
  intro c hc
  rw [BSD_mem_selmer2Cont_iff_Q] at hc ⊢
  exact ⟨hc.1, h hc.2⟩

/-- **The Kummer-range inclusion, conditional form
    only**: if every `δ_alg` value lies in `LC`, then
    every continuous global Kummer class lies in the
    continuous Selmer group at `LC`. The hypothesis is
    stated, never discharged here — discharging it is
    the local-conditions work (B-C1c / B-L3), not this
    brick. -/
theorem BSD_kummer_range_le_selmer2Cont_Q
    (LC : AddSubgroup (Additive BSD_SchaeferSqClasses_Q))
    (hLC : ∀ P : BSD_kummerDomain_Q ⊤, BSD_deltaAlg_Q P ∈ LC)
    (P : BSD_kummerDomain_Q ⊤) :
    BSD_kummerClassCont_Q P ∈ BSD_Selmer2Cont_Q LC := by
  rw [BSD_mem_selmer2Cont_iff_Q,
    BSD_comparison_kummerClassGlobal_Q]
  exact ⟨(BSD_SchaeferMemKerN_Q _).mpr
    (BSD_deltaAlg_normSq_Q P), hLC P⟩

end Towers.BSD
