# RECORD — Steward BSD, Brick 4 (capstone), builder Claude, 2026-12-28

- Order: COMMAND-STEWARD-BSD-PRODUCTION-V2, on David's live word "Continue".
- Source: repo pin steward-pin-48a9e6a @ 138c826d. The PINS Brick 4 addendum was written before any code.
- Added:
  - StewardBSD/Brick4.lean (4 theorems and the named BL5Input enumeration);
  - HYPOTHESES-VERBATIM.txt;
  - LEDGER-BRICK4.md;
  - INTRODUCTION.md (the plain-language sheet);
  - this record.
- gate.sh gains the verbatim byte-compare. StewardBSD.lean imports Brick4.
- Gate (builder's fresh-copy run): build exit 0, 19 s. sorry/admit 0, native_decide 0, axiom declarations 0,
  house/Mathlib imports 0. #print axioms: 38 listed, 38 printed, outside the trio 0, sorryAx 0. Brick 4's
  theorems use [propext] only. Verbatim inputs: match. GATE: PASS. As a control, a tampered verbatim copy was
  caught.
- Recount disagreements: NONE.
- Fences held: no finiteness claim; the five inputs are named and verbatim, never proved; values typed as they
  stand; never "BSD solved".
- Brick 1 has not landed in the repo; it is keyed in when it lands gated.

## GATE REQUEST — to Talitha
Please gate Brick 4 from a fresh clone of steward-count-bsd at this commit (run gate.sh from StewardBSD/, with
the house tree present so the verbatim check runs). The submission send is David's.
