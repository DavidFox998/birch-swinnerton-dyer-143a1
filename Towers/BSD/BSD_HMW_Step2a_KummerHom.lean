import Towers.BSD.BSD_HMW_Step2a_Model

/-!
# BSD_HMW_Step2a_KummerHom — K3 sprint, Item 1: the bundled global Kummer hom

Sprint: K3 (David's word 2026-12-29). The Step2a model carries the
global Kummer class assignment `BSD_kummerClassGlobal` as a plain
function with proved `_zero`/`_add` laws; the bundled `AddMonoidHom`
term was not constructed in stage 1 (three direct constructions into
the H¹ quotient types timed out at the pin). This module bundles it
via `AddMonoidHom.mk'`, which consumes exactly the proved add law.
-/

namespace Towers.BSD

open Classical in
/-- **The bundled global Kummer hom**: the global Kummer class
    assignment of the Step2a model, bundled as an `AddMonoidHom`
    from the global Kummer domain to `H¹(G_K, E[2])`. Its
    underlying function is `BSD_kummerClassGlobal`. -/
noncomputable def BSD_kummerHomGlobal : BSD_kummerDomain ⊤ →+ BSD_H1_E2 :=
  AddMonoidHom.mk' BSD_kummerClassGlobal BSD_kummerClassGlobal_add

open Classical in
/-- The bundled global Kummer hom applies as the Kummer class
    assignment. -/
theorem BSD_kummerHomGlobal_apply (P : BSD_kummerDomain ⊤) :
    BSD_kummerHomGlobal P = BSD_kummerClassGlobal P :=
  rfl

end Towers.BSD
