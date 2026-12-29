import Lean
open Lean Elab Command Meta

/-! `kernel_decide n : p` adds `theorem n : p := of_decide_eq_true (Eq.refl true)` — exactly the term `decide`
produces — and has the kernel type-check it, without the elaborator evaluating the decision first (which runs out
of memory on the S-box). It adds no axiom and skips no check: the kernel evaluates the decision in full. Taken from
the house's TokenMapRules package. -/

syntax (name := kernelDecide) "kernel_decide " ident " : " term : command

@[command_elab kernelDecide] def elabKernelDecide : CommandElab := fun stx => do
  let declName := (← getCurrNamespace) ++ stx[1].getId
  liftTermElabM do
    let type ← Term.elabType stx[3]
    Term.synthesizeSyntheticMVarsNoPostponing
    let type ← instantiateMVars type
    let inst ← synthInstance (mkApp (mkConst ``Decidable) type)
    let pf := mkApp3 (mkConst ``of_decide_eq_true) type inst
      (mkApp2 (mkConst ``Eq.refl [levelOne]) (mkConst ``Bool) (mkConst ``Bool.true))
    addDecl (Declaration.thmDecl { name := declName, levelParams := [], type := type, value := pf })
