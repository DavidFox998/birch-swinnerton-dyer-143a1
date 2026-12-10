import TrackAK9
import TrackAK11
import PipeWeakMW
import PipeRankTransport
import Towers.BSD.BSD_Stage0_Grounded

/-!
# Pipe part — rank transport, tree corollary (143a1 over K = ℚ(√−43))

Scratch module on Box 1, elaborated against the current-head tree
content (post Phase-0 amendment head), pin v4.36.0. NOT imported by
Towers.lean, NOT pushed.

The bolt-in corollary for the `ASM_STEP_RankFromSelmer` transport
step: Track A's corank-one input (`corankOneInput143a1`:
`E143KPoints ⧸ D3 ≃+ ZMod 3`) yields `rank_EK ≤ 1`, where
`rank_EK = Module.rank ℚ (ℚ ⊗[ℤ] E143KPoints)` is the tree's rank
(Grounded, line 152). The chain consumes exactly:
- `weakMW3_of_corankOne` (PipeWeakMW): the input gives weak MW at 3;
- `fg_of_weakMW3` (PipeWeakMW): weak MW at 3 gives `AddGroup.FG
  E143KPoints` — the load-bearing finite-generation hypothesis;
- `RankTransport.rank_le_one_of_quotient_equiv_zmod_three`
  (PipeRankTransport): FG + quotient equivalence gives rank ≤ 1.
-/

namespace Towers.BSD

/-- **Rank transport, bolted in (PREFIT, conditional on exactly
Track A's corank-one input).** If `E(K)/3E(K) ≃+ ZMod 3`, then
`rank_EK ≤ 1`. -/
theorem rank_EK_le_one_of_corankOne (h : corankOneInput143a1) :
    rank_EK ≤ 1 := by
  have hFG : AddGroup.FG E143KPoints :=
    fg_of_weakMW3 (weakMW3_of_corankOne h)
  obtain ⟨e⟩ := h
  rw [D3_eq_range_nsmul] at e
  letI : Module (ZMod 3)
      (E143KPoints ⧸ (nsmulAddMonoidHom (α := E143KPoints) 3).range) :=
    QuotientAddGroup.zmodModule (by
      intro x
      exact ⟨x, by simp [nsmulAddMonoidHom_apply]⟩)
  exact RankTransport.rank_le_one_of_quotient_equiv_zmod_three hFG e

end Towers.BSD
