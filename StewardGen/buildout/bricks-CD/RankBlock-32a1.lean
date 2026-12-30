/-!
# Rank block — Steward Local 32a1 (Brick C)

The rank of 32a1 over ℚ, carried at its measured type. **Typing: CITED** to D5.html:6094 (the curve's D5 record, Rank row).
`sourceWords` quotes the source's own words; they are the source's claim, not this record's typing.
The source is the calculator's record; no Lean object at the house pin is cited under this value.
No rank is typed PROVED in this tree, and none is typed conditional on the B-L5 assembly
(COMMAND-STEWARD-BUILDOUT-AMENDMENT-2-2026-12-29.md). **No theorem below states a rank value**: a
conclusion definitionally equal to a constant is not a proof (house rule G28). The theorems are
custody facts about the record only. The emitter read the value and the citation from the source at
emission; nothing here was typed in by hand.

No finiteness claim on BSD, anywhere.
-/

/-- Value types, as the steward record uses them. -/
inductive ValType where
  | proved
  | computed
  | measured
  | cited
  deriving DecidableEq, Repr

/-- A cited rank: the value, its type, its citation, and the source's own words. -/
structure RankRec where
  value : Nat
  typing : ValType
  source : String
  sourceWords : String
  deriving DecidableEq, Repr

/-- The rank of 32a1, as cited. -/
def rankRecord : RankRec := ⟨0, ValType.cited,
  "D5.html:6094 (the curve's D5 record, Rank row)",
  "0 in the demo record (ellrank) — descent layers checked, no certificate claimed"⟩

/-- What stands under the cited value at the house pin, each at its own type (empty when the source
is the calculator's record alone). -/
def rankSupport : List (ValType × String) := []

/-- What is not a proof of rank, and is never typed so. -/
def rankNotProof : List String := []

/-- The rank is typed CITED. -/
theorem rank_typing_cited : rankRecord.typing = ValType.cited := by
  decide +kernel

/-- The rank carries its citation and the source's words. -/
theorem rank_sourced : (rankRecord.source != "" && rankRecord.sourceWords != "") = true := by
  decide +kernel

/-- Every support line under the rank is sourced. -/
theorem rank_support_sourced : rankSupport.all (fun s => s.2 != "") = true := by
  decide +kernel
