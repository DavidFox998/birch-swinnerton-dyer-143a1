# RECORD — Steward BSD build-out, builder Claude, 2026-12-29. The run stopped at Phase 1.

**Order.** COMMAND-STEWARD-BUILDOUT-2026-12-29.md (Drive id 1wP6-Ec-iFM_lkZHoDsxDUO46_XjkCc8E), sha256
`050a85fdef63271816c5f68bd381a24793e9a32e90c9b0a3c52c416be7e9a664`. This matches the order's `050a85fd…`.

**Hash amendment.** Phase 0's D5 hash was amended by David's word at 18:37:
- **Before:** `4f73eda3…`, Zenodo record 25775481.
- **After:** `690192dd…`, Zenodo record 25775833, the corrective bannerfix re-mint.

**PINS.** PINS-BUILDOUT was written **before** any build-out code (sha256 `0767fc7c…cb4a`). Addendum 1, for the v4
page, was appended before any v4 commit or re-emission. The file with the addendum is sha256 `6b34cecb…4891`.

| phase | outcome |
|---|---|
| 0 — re-point at the D5 page of record | **COMPLETE**; every check passed |
| 1 — Brick C, the rank layer | **STOPPED**: failure filed (143a1's rank cannot be typed PROVED as ordered; see FAILURE-PHASE1-RANK-143a1.md) |
| 2 — Brick D, capstones | **NOT RUN** (it assembles rank as Brick C types it) |
| 3 — mint packet | **NOT RUN** |

## Phase 0

**Source bytes.** The page was fetched from Zenodo record 25775833:
- `ophanim-v3-tree-bannerfix.zip`, md5 `4db17d8b443cdee7b7ac8b10be41d5ed`, matching Zenodo.
- Its `index.html` has sha256 **`690192dda73fee3cd15258788aac088387cc94f0d5336b3a03a9f33fbcaaa6f5`**, 1,111,107 B,
  hash-checked before any use.
- It contains no "STAGED BUILD" text.
- Against v3 it differs in exactly two lines: the canonical link was added at line 7, and the banner span was removed.

**Pin branch `steward-pin-48a9e6a` (pushed).**

| commit | content | tree diff |
|---|---|---|
| `324c6a06` | v3 (`4f73eda3`) as D5.html, committed and pushed before the banner was reported | D5.html only |
| **`7654d984`** | v4 (`690192dd`) as D5.html (blob `a7a66a80`) | D5.html only |

- Across 138c826 → 324c6a06 → 7654d984, the other 941 blobs hash to the same listing, `363d961c…`. Every Lean file
  and the descent blob are byte-identical.
- Nothing was rewritten.
- The tag `bsd-bl5-assembly-2026-12-28` → 48a9e6a is untouched.

**steward-count-bsd.** The pin branch is merged in, which changes D5.html only, so the emitter reads the file of
record. The earlier local merge of v3 was discarded before any push.

**Machinery** (`emit_local.py`, sha256 `76fef9fc…638b`; +21/−5 lines). Two changes, both to machinery. No record
was patched.
- **F0-2:** v3 and v4 carry the VALS block **twice**: the calculator's record at 6021–6107, and a copy headed
  "verbatim from D5.html (VALS)" at 7233–7319.
  - Copies are now accepted only if every copy's record block is byte-identical, and the first copy is cited.
  - **Control:** a value planted in the second copy (27a1's Q set to 82) → `HOLD: 27a1: D5.html carries 2 copies of
    the record (lines [6079, 7291]) that differ`, exit 2.
- **F0-3:** 143a1's conductor citation was hard-coded at D5.html:5974. It now comes from the parsed record line
  (6022), and the "143 = 11·13" content check is kept.

**Re-emission of all seven local trees** (REPOINT-DIFF-*.txt):
- Every curve's records parse.
- ∏p^f = N and ∏p^e = Q, the emitter's standing checks.
- The D5 bad primes agree with the ledger.

| curve | changed files | change | new tree hash |
|---|---|---|---|
| 143a1 | QBlock, LOCAL-DATA, Ledger.lean (conductor cite) | D5 line numbers only, **+48** each | `ee7e783d…` |
| 11a1 | QBlock, LOCAL-DATA | +48 only | `2d00d6b7…` |
| 37a1 | the same | +48 only | `cebdf263…` |
| 389a1 | the same | +48 only | `bfade59f…` |
| 27a1 | the same | +48 only | `147f0e59…` |
| 32a1 | the same | +48 only | `359dbab4…` |
| 36a1 | the same | +48 only | `eeb46180…` |

- The shift was checked mechanically: every changed line is identical once its `D5.html:<n>` numbers are masked,
  and every shift is exactly 48.
- **0** APrime, Bundle, Verify or Recount files differ, and README.md is unchanged. EMISSION differs only in the
  emitter hash, the Q line, the bad-primes line (143a1) and the hashes of the changed files.
- Examples of the new citations: 143a1's record moves from 5974 to **6022**, and 27a1's from 6031 to **6079**. Both
  agree with Talitha's.

**Determinism.** The 11a1 tree was emitted twice, from different working directories, and the two are identical:
tree `2d00d6b7…140d`.

**QBlocks built, and the runner run on all seven** (`--modules StewardLocal<L>.QBlock`; **SCOPE: PARTIAL**, the
QBlock only plus the runner's ledger and identity stages):
- **Findings 0** on every curve.
- Q theorems in the audit: **5/5** (semistable curves) and **4/4** (additive curves), printed and trio-only or less.
- Builds took 0.26–0.31 s in Lean, with peak memory ≤ 832 MB.

The full local trees, the 1,223 APrime modules each, re-run on Talitha's fleet under the runner. **Her gate closes
Phase 0.**

## Phase 1: stopped

The pin tree holds **no theorem stating rank E(ℚ) = 1 as a proved value**:
- `BSD_AlgRankOne_CLOSED` proves `BSD_Rank 143 = 1` on a definition hard-coded to 1, and its own file says "NOT a
  proved value".
- The B-L5 headline is conditional on five inputs and concludes no rank statement.
- The certificate's kernel theorem disclaims any Sel²/Ш[2] claim.

The house balance sheet types rank 1 PROVED with the descent framework **cited**. Typing it PROVED against a Lean
theorem "from the pin tree" would therefore be an upgrade, so the failure is filed and the phase stops, as the order
directs.

FAILURE-PHASE1-RANK-143a1.md lists the candidates, the three typings the record supports (for Talitha's ruling) and
the six other curves' D5 rank rows, which are not blocked. **No RankBlock was built.**

## Claims, at their type

- **D5.html of record on both branches:** `690192dd…` (zenodo.25775833:index.html).
- **Steward local trees:** re-pointed to it, with the line numbers re-cited and nothing else changed.
- **Q:** still COMPUTED in Lean from cited inputs; the additive exponents are still CITED (socket open).
- **Rank:** no new typing made.

No finiteness claim. Nothing minted or sent. Main is not touched.

GATE: PENDING TALITHA
