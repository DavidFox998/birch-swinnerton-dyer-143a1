import Towers.BSD.Pipe_K43
import Towers.BSD.TrackA_Stage2B_K9

/-!
# Pipe rehearsal — K9 bolt-in (K43 part → Track A discharge)

Scratch rehearsal module in tree-phase0-prep: NOT imported by
Towers.lean, NOT pushed. Purpose: prove that the prefit K43 pipe
part bolts into Track A's Stage 2B K9 module and closes the K9
socket end-to-end in scratch, so the eventual landing is a
formality.

The wiring is exactly two imports and one application:

    trackA_K9_discharge K43_heegnerDatum

Scope, stated plainly: this closes the socket
`K9_EulerSystem_143a1` AS FORMALIZED — the Stage 0
data-and-properties statement of BSD_Stage0_Sockets.lean, whose
own reliance note declares that form (the genuine H¹(K, E[3]) /
ring-class-field objects are absent from Mathlib at the pin and
are Stage 5 content). The datum conjunct is now genuine
in-tree arithmetic (Pipe_K43: discr K43 = -43 and
classNumber K43 = 1, proved). The classes conjunct was proved
by Track A at the abstraction level its statement carries.
Nothing here strengthens the socket's statement, and nothing
here touches the genuine-objects gap.
-/

namespace Towers.BSD

/-- **K9 bolt-in (rehearsal).** The K9 socket, discharged
    end-to-end: Track A's discharge theorem fed with the pipe's
    Heegner datum for K43. Consumes the tree's single socket
    definition; defines no copy of it. -/
theorem pipe_K9_boltin : K9_EulerSystem_143a1 :=
  trackA_K9_discharge K43_heegnerDatum

/-- The datum half of the bolt, named separately so the landing
    gate can check the chain link by link: after the bolt, the
    socket's first conjunct is the proved datum itself. -/
theorem pipe_K9_boltin_datum : HeegnerDatum_143a1 :=
  pipe_K9_boltin.1

end Towers.BSD
