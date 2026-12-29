# RECORD — Steward token map, builder Claude, 2026-12-29

**Order.** COMMAND-STEWARD-TOKENMAP-2026-12-29.md (Drive id 1C8IdF7Hosy-PaBhBNUvxBdkk_gIKhoC-), sha256
`a63a9aff9a809808d5ed939a018bf512d0432575a90b4899fdcb210c7d985a05`. It matches the order's published `a63a9aff…`.

**Source.**
- Branch `steward-count-bsd` at head `36e8cc6f35b45c4cd41c2828fe11e84ecb2fcb98`, as the order states. MANIFEST is
  24/24 OK.
- The seven GATE-REPORTs are all present. Each is SCOPE: FULL TREE with findings 0, identity match, and the ledger
  equal on all four sides n/n.
- PINS-TOKENMAP was written **before** any token-map code (sha256 `c09b3110…6a04`).

**Delivered (StewardGen/).**
- `token_map.py` (sha256 `59468196b9b7decfa8ee299b14e25b73f66713f5dabc8167a9be0079b34f24d3`). It builds the map from repo sources only (ledgers + gate
  reports) and HOLDs on any total or report mismatch.
- `recount_token.py` (sha256 `df0a9510d8c768212590a2b64caa8a6d0036fc830b32ec7f13ba6cb979efa5af`). This is the
  stranger recount: no Lean, no network, no trust in the map.
- `token-map.json` (sha256 `6dff65576451b1ec2f17dc66cb38e552d6e7267a0cbbc3c942ed76b621073357`).

## The map

| curve | tokens | gated tree pin |
|---|---|---|
| 143a1 | 1,223 | `ad4185bcceb584503e8ba6e0b37289d2b8798bbf58df01de4dedf1c7f36784df` |
| 11a1 | 1,223 | `3af155acdf7f710b408ec3ba015ccb2c75726d43ff0b95de63331aafd8bad364` |
| 37a1 | 1,222 | `f8df1cd0d6d46a6f84992c2ea0c938569a151f139646c4dae44adb038543dd3e` |
| 389a1 | 1,222 | `ceda9e7104da6572c8f4ec42685778f6ee622e38f322dec0c9334fd046b00803` |
| 27a1 | 1,223 | `0513565a8316593bd5af5751dd02b3ce0804a5b4d47c54814d9e4070b364b2ad` |
| 32a1 | 1,223 | `1b02277b453eead11914ee1de901e846fead73b878043691d235a43fc7caa33d` |
| 36a1 | 1,223 | `44aa5f428a1682c02b6dfcca128cd80183a6f9d407f4e7ff26e9578ec1fb9d26` |
| **total** | **8,559** | map hash **`4454613918847101b3452395681619af964a8ea290ec575aaa867fbbd66ffa97`** |

Each token is `{curve, prime, value, type, tree_pin, module, module_sha256}`.
- `value` is the banked affine count #E(F_p).
- `module_sha256` is the gated report's SHA256SUMS entry for `StewardHasse<curve>/Prime<p>.lean`.
- `type` is **PROVED**, as the order directs. The source is named in the map header: Talitha's fleet gate, recorded
  in commit `36e8cc6f` ("Brick A, gated PASS 2026-12-29") and in the order. Each GATE-REPORT is the evidence pack
  and, by design, ends `GATE: PENDING TALITHA`.

The header also carries the per-curve counts, pins and report/ledger hashes, the grand total, the instrument shas
(ledger_compute `a1176a28…`, emit_tree `91eeab62…`, gate_runner `052e80ec…`, token_map), and the map's own hash with
its exact rule.

## Validation

**1. Totals.** 8,559 tokens: 1,223 × 5 and 1,222 × 2, as ordered. Map hash `44546139…ffa97`.

**2. Fresh trees and a full recount.**
- 11a1 and 143a1 were emitted fresh with emitter v2. Both emissions hash **exactly to the gated tree pins**
  (`3af155ac…`, `ad4185bc…`).
- `recount_token.py` was run over all their tokens: **11a1 1,223/1,223 agree; 143a1 1,223/1,223 agree**, and the map
  hash agrees (RECOUNT-clean-*.txt).
- Each token passes three checks. Its tree's EMISSION.txt pin equals the token's pin, and the tree's files re-hash to
  that pin. Its module's sha256 equals the token's. Its module states exactly one
  `prime<p>_recount : decide (recount p = c) = true` with exactly one `decide +kernel`, for the token's prime and
  value.

**3. Planted controls, each caught and named** (CONTROL-*.txt). In controls 1–3 the map was re-hashed after
tampering, so that only the token checks stand.

| control | caught as |
|---|---|
| wrong value (11a1 p=101, 99 → 100) | `DISAGREE 11a1 p=101: value: module states 99, token 100` |
| wrong module hash (143a1 p=9973) | `DISAGREE 143a1 p=9973: module: sha256 cdc1c747… ≠ token 00000000…` |
| token pointing at another curve's tree (11a1 p=17 given 37a1's pin) | `DISAGREE 11a1 p=17: pin: tree EMISSION.txt 3af155ac… ≠ token f8df1cd0…` |
| one byte flipped in a module (143a1 Prime4999.lean, the value digit) | `TREE FAIL 143a1 …: its files do not hash to its own EMISSION.txt pin` and `DISAGREE 143a1 p=4999: … module: sha256 5d762d20… ≠ token d362020a…; value: module states 4111, token 5111` |
| extra: the map edited without re-hashing | `map hash … DISAGREES`, plus the token named |

All five exit 1. The clean runs exit 0.

**4. Determinism.** Built three times from the same repo state: `token-map.json` is byte-identical each time.

## Not claimed here

- **The fleet-side recount is Talitha's gate step, not mine.** That is `recount_token.py --all` over all seven
  curves' trees on the tokenmap box, against the boxes' own built trees. Here, only 11a1 and 143a1 were recounted,
  against fresh emissions that hash to the gated pins.
- The map indexes point counts only. **No finiteness claim**, and BSD is not claimed.
- Nothing is minted or sent. Main is not touched.
