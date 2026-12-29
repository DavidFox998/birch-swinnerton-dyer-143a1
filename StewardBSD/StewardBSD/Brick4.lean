import StewardBSD.Brick3

/-! # Steward Count BSD — Brick 4 (capstone): B-L5 read over the ledger

The house B-L5 assembly (`BSD_BL5_assembly_Q`, BSD_SchaeferBL5Assembly.lean:95, pin 138c826d)
is CITED here, not recounted: Steward's tree is Lean core only and cannot state the house's
continuous-cohomology types. Its five hypotheses are carried as named INPUTS — verbatim in
HYPOTHESES-VERBATIM.txt (lines 96–111 of that file, byte-compared by gate.sh) — and are
never proved, counted or discharged here.

What Brick 4 PROVES is the finite face those inputs touch, recounted over the ledger:
the coordinate reading of (FINAL-11b) and (hα)-mem on the 128 square-class vectors, and
their agreement with the cert kernel. No finiteness claim; Sha finiteness stays at its socket. -/

namespace StewardBSD


/-- The five B-L5 inputs, by name. Named only: no value, no truth, no count is attached. -/
inductive BL5Input
  | SUnitGen | hγ | A10AtCut | hαmem | FINAL11b
  deriving DecidableEq, Repr

/-- Each input's binder in the house signature of `BSD_BL5_assembly_Q`, and where its
    statement lives at the pin. -/
def BL5Input.house : BL5Input → String × String
  | .SUnitGen => ("hS : BSD_SchaeferSUnitGen_Q", "Towers/BSD/BSD_SchaeferSUnitGen.lean:4161")
  | .hγ       => ("hγ", "Towers/BSD/BSD_SchaeferBL5Assembly.lean:97–102 (inline binder)")
  | .A10AtCut => ("hA10 : BSD_A10AtCut_Q", "Towers/BSD/BSD_SchaeferA10AtCut.lean:74")
  | .hαmem    => ("hαmem", "Towers/BSD/BSD_SchaeferBL5Assembly.lean:104–110 (inline binder)")
  | .FINAL11b => ("hFIN : BSD_Final11b_Q", "Towers/BSD/BSD_SchaeferFinal11b.lean:51")

-- B4-R1. (FINAL-11b) asks Λ*_pin = 0 on the comparison classes. Over the ledger's 128
-- square-class vectors, Λ*_pin = 0 holds exactly when coordinate 1 (ε) is 0.
-- PROVED for the condition's reading; the input itself is NOT proved.
kernel_decide B4R1_final11b_reading :
    (List.range 128).all (fun e => (lamStar e == 0) == (bit e 1 == 0)) = true

-- B4-R2. The cert kernel {0, 65} (B3-A2) meets both coordinate conditions the inputs
-- name: e 1 = 0 (the FINAL-11b reading) and e 3 = 0 (the (hα)-mem conclusion form).
-- A consistency check of the finite face, not a proof of either input.
theorem B4R2_kernel_meets_conditions :
    [0, 65].all (fun e => bit e 1 == 0 && bit e 3 == 0) = true ∧
    (List.range 128).filter (fun e => rows.all (fun r => dot r e == 0)) = [0, 65] := by
  decide

-- B4-R3. Masks 3 and 66 carry e 1 = 1, so Λ* = 1 there: the reading excludes them.
theorem B4R3_masks_excluded :
    bit 3 1 = 1 ∧ bit 66 1 = 1 ∧ bit 65 1 = 0 := by decide

-- B4-N1. Non-vacuity: the e 3 condition is not implied by the e 1 condition on the
-- 128 vectors (some vector has e 1 = 0 and e 3 = 1), so the two inputs read differently.
theorem B4N1_conditions_independent :
    (List.range 128).any (fun e => bit e 1 == 0 && bit e 3 == 1) = true := by decide

end StewardBSD
