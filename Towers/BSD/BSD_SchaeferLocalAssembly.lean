/-
# B-L3b — assembly (c): local triviality lands in the
  algebra Selmer at LC-T

Banked: `referee-audit-2026-12-19/landing-B-L3b/`.  Base head:
B-L3a (`11d092e…`).  Scoped by `SCOPING-B-L-2026-12-21.md`
§B-L3 (assembly (c), against LC-T, via the map
characterization of `BSD_localCondT_Q`).

Content: a continuous class lifting a locally trivial
model class satisfies the continuous local condition at
every decomposition group (B-L3a), hence its comparison
value lies in `LC-T` by the transport definition, hence
in the algebra Selmer cut at `LC-T` by the ker(N)
landing of the comparison.

Honesty lines:
- Model-internal, continuous part, global classes.
  B-I1 OPEN including (γ): `LC-T = LC-I` is NOT claimed;
  this assembly is at LC-T, and the {0, 65} cut of
  B-C1d is at LC-I.  The identification between them is
  owed at B-I1(γ), after B-L3 — not used here.
- The B-L2 → B-L3 continuity bridge (β) is NOT asserted:
  the input is a continuous lift as given.
- (KLG)/(GEN₂) OPEN both directions; bypassed.
- No finiteness / `Sel² = 0` / `Ш[2] = 0` claim.
-/

import Towers.BSD.BSD_SchaeferLocalLift
import Towers.BSD.BSD_SchaeferLocalCondT
import Towers.BSD.BSD_SchaeferComparison

namespace Towers.BSD

/-- **B-L3b (assembly (c) at LC-T)**: the comparison value
    of a continuous lift of a locally trivial model class
    lies in the algebra Selmer cut at `LC-T`. -/
theorem BSD_comparison_mem_algSelmerOf_localCondT_Q
    (x : BSD_H1_model_Q)
    (hx : ∀ 𝔮 : BSD_PlaceQ,
      BSD_restriction_Q (BSD_decompGroup_Q 𝔮.1) x = 0)
    (y : BSD_H1_contQ) (hy : BSD_H1_inclE2_Q y.1 = x) :
    BSD_comparison_Q y ∈ BSD_algSelmerOf_Q BSD_localCondT_Q :=
  BSD_comparison_mem_algSelmerOf_Q BSD_localCondT_Q y
    ((BSD_mem_localCondT_Q _).mpr
      ⟨y, fun 𝔮 => BSD_mem_localCondCont_of_inclE2_Q x hx y
        hy 𝔮, rfl⟩)

end Towers.BSD
