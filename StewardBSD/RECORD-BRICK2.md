# RECORD — Steward BSD, Brick 2 (descent-data ledger), builder Claude, 2026-12-28

- Order: COMMAND-STEWARD-BSD-2026-12-28.md (sha256 521737e4…d726), auto-run.
- House pin: house-tree-pin-48a9e6a.zip (sha256 80e2bf71…df36), head 48a9e6a, LOCAL ONLY. PINS written before
  any code.
- Steward tree: Lean 4 v4.12.0 core only, no Mathlib, no house imports. Files: StewardBSD/Field.lean (the
  counter), StewardBSD/Brick2.lean (the ledger), StewardBSD/Commands.lean (kernel_decide, not used by Brick 2),
  gate.sh, LEDGER-BRICK2.md, PINS.
- Gate (builder's fresh-copy run; GATE-RUN.log): build exit 0, 16 s. sorry/admit 0 by token grep and 0 sorryAx.
  native_decide 0, axiom declarations 0, house/Mathlib imports 0. #print axioms: 22 listed, 22 printed, all 22
  "does not depend on any axioms". GATE: PASS.
- Recount disagreements: NONE. Failures filed: none.
- Nothing pushed, minted or sent.

## GATE REQUEST — to Talitha
Brick 2 asks for your gate: fresh pin fetch, your own recount of the ledger against the house tree at 48a9e6a,
fresh build, your own axiom audit. Bricks 3–4 follow on the same pin. Brick 1 is keyed in when it lands gated.
