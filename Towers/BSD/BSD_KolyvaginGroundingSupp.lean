import Towers.BSD.BSD_KolyvaginGrounding

/-!
# BSD_KolyvaginGroundingSupp — supplement to the grounded K12 model:
the A-PORT-excluded lemma `BSD_galoisAction_one`, verbatim

The formalize-tree port of `BSD_KolyvaginGrounding` (A-PORT-1…8)
excluded, per SCOPING-A-PORT-2026-12-19, the single lemma
`BSD_galoisAction_one` (§5 of the build-head module). The Step2a
model (`BSD_HMW_Step2a_Model`, Route 1 S2) needs it: its proof of
`BSD_galoisActionE2_one` is `exact BSD_galoisAction_one P.1`.
This module supplies exactly that lemma, ported VERBATIM from
build-head `Towers/BSD/BSD_KolyvaginGrounding.lean` (build-head
4a16bcb36c2d6edd6ec5d5b1e1948ac0f55edaaf, pin v4.12.0, line 384):
same name, same statement, same proof, same docstring. No other
declaration is added; the in-tree grounding is not edited.

The def it rests on, `BSD_galoisAction`, exists in the in-tree
grounding (§5) with the same statement form; only its body there
reads `Point.map σ.toAlgHom` where build-head read
`Point.map BSD_E143 σ.toAlgHom` (the curve argument is implicit
at this pin) — the lemma's statement and proof are unaffected.

PORT NOTE (Route 1 supp, 2026-12-29): mechanical port from
build-head (v4.12.0) to the formalize tree (v4.36.0), statement
and proof verbatim. Repairs: none. No `axiom`, no `opaque`,
no `sorry`, no `native_decide` in this file.

BSD: OPEN (Clay). Classical trio. No Clay claim.
-/

namespace Towers.BSD

/-- The Galois action of the identity is the identity. -/
theorem BSD_galoisAction_one (P : BSD_E143Points BSD_Kbar43) :
    BSD_galoisAction 1 P = P := by
  cases P <;> rfl

end Towers.BSD
