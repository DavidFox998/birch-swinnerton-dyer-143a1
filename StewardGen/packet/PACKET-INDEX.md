# Packet index: steward-bsd-packet-2026-12-29

*Prepared by Claude (builder seat) under COMMAND-STEWARD-BUILDOUT-2026-12-29 (+ Amendments 1, 2). The packet stands
ready for David's FIRE MINT and is not minted. Gate states are as of preparation. Anything Talitha has not yet
verdicted is listed **IN FLIGHT**, never as passed.*

**Source.** Repo `DavidFox998/birch-swinnerton-dyer-143a1`, branch `steward-count-bsd`. The final head is in
`MANIFEST.txt`, which also carries the sha256 of every file in this packet.

## Documents

| file | what it is | state |
|---|---|---|
| INTRODUCTION.md | the packet's introduction, in David's framing: proof, instrument, steward count | draft for David's words |
| CLAIM-SHEET-2026-12-29.md | every claim at its measured type; the three-mint set; sockets; fence | draft for Talitha's check |
| STUDY-DRAFT-2026-12-29-REVISED.md | the 2026-12-29 study, revised (§8–§10 replaced; §12–§13 added) | draft for Talitha's check |
| PACKET-INDEX.md | this file | — |

## Machinery and records (in `steward-machinery-<head>.zip`, a `git archive` of `StewardGen/` and `StewardBSD/` at the final head)

| item | path in the archive | gate state |
|---|---|---|
| counter, emitters, gate-runner, token map | StewardGen/ledger_compute.py, emit_tree.py, emit_local.py, gate_runner.py, token_map.py, recount_token.py | machinery; each brick's gate covers the version it ran |
| Bricks 2, 3, 4 (143a1) | StewardBSD/ | **GATE PASS** (2026-12-28) |
| Brick A fleet reports, seven curves | StewardGen/gate-reports/ | **GATE PASS, all seven** |
| Token map and recount record | StewardGen/token-map.json, StewardGen/tokenmap/ | **GATE PASS**, 8,559/8,559 |
| Brick B, builder records | StewardGen/brickB/ | **GATE PASS, all seven** (fleet). The fleet reports are **not staged in the repo** at this head; Talitha stages them |
| Brick B Q amendment, builder records | StewardGen/brickB-q/ | **GATE PASS** (bench; fleet with Brick B) |
| Build-out Phase 0 (re-point to D5 690192dd) | StewardGen/buildout/ (GATE-REPORT-P0-*, REPOINT-DIFF-*) | bench gate passed; **fleet re-runs IN FLIGHT** |
| Build-out Phase 1 stop, filed and upheld | StewardGen/buildout/FAILURE-PHASE1-RANK-143a1.md | upheld (Amendment 2) |
| Brick C (RankBlock) and Brick D (Capstone) | StewardGen/buildout/bricks-CD/ | builder validation complete; **bench gate and fleet IN FLIGHT** |
| Build-out RECORD and PINS | StewardGen/buildout/RECORD-BUILDOUT.md, PINS-BUILDOUT | — |

**The trees themselves.** The steward trees are emitted deterministically from the machinery and the pinned
ledgers, and the gate re-emits them. The packet therefore carries the emitters and each tree's EMISSION record, not
1,300-file trees. To regenerate a tree:

`python3 StewardGen/emit_local.py <curve> --layers CD --out <dir>`

## Citations

| part | DOI | note |
|---|---|---|
| Proof (B-L5 assembly) | 10.5281/zenodo.25775344 | tag `bsd-bl5-assembly-2026-12-28` → 48a9e6a |
| Instrument (Ophanim BSD Comptometer V3) | 10.5281/zenodo.25775833 | page of record `index.html`, sha256 `690192dda73fee3cd15258788aac088387cc94f0d5336b3a03a9f33fbcaaa6f5`; supersedes 10.5281/zenodo.25775481 |
| Steward count | (this packet) | on David's FIRE MINT |

No finiteness claim on BSD, anywhere.
