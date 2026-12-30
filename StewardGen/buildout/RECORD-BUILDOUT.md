# RECORD — Steward BSD build-out, builder Claude, 2026-12-29. Phases 0–3 complete (Phase 1 stopped once, then resumed under Amendment 2).

**Order.** COMMAND-STEWARD-BUILDOUT-2026-12-29.md (Drive id 1wP6-Ec-iFM_lkZHoDsxDUO46_XjkCc8E), sha256
`050a85fdef63271816c5f68bd381a24793e9a32e90c9b0a3c52c416be7e9a664`. This matches the order's `050a85fd…`.

**Hash amendment.** Phase 0's D5 hash was amended by David's word at 18:37:
- **Before:** `4f73eda3…`, Zenodo record 25775481.
- **After:** `690192dd…`, Zenodo record 25775833, the corrective bannerfix re-mint.

**PINS.** PINS-BUILDOUT was written **before** any build-out code (sha256 `0767fc7c…cb4a`). Addendum 1, for the v4
page, was appended before any v4 commit or re-emission. The file with the addendum is sha256 `6b34cecb…4891`.

**Amendments.**
- **Amendment 1** (sha256 `301f1acb…605b`): sets Phase 0's hash to `690192dd`, as already done.
- **Amendment 2** (sha256 `b559b7ec…b9d6`): upholds the Phase 1 stop and corrects the typing: every rank CITED.
- Neither amendment came with a published hash; these are the hashes as fetched from Drive.
- PINS addendum 2 was written **before** any Phase 1–3 code. PINS-BUILDOUT is now sha256 `4ee98c96…f069`.

| phase | outcome |
|---|---|
| 0: re-point at the D5 page of record | **COMPLETE** (first return, commit `20a973dd`); Talitha's bench passed it; fleet re-runs IN FLIGHT |
| 1: Brick C, the rank layer | stopped once (failure filed, upheld); **COMPLETE** under Amendment 2 |
| 2: Brick D, capstones | **COMPLETE** |
| 3: mint packet | **PREPARED**, not minted (Drive `returns/steward-bsd-packet-2026-12-29/`) |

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

## Phase 1: stopped, then resumed

**The first pass stopped.** FAILURE-PHASE1-RANK-143a1.md: no pin-tree theorem states rank E(ℚ) = 1 as a proved
value. Both gates upheld the stop. Amendment 2 then typed every rank CITED: 143a1 to the house balance sheet, the
other six to their D5 Rank rows. It also forbade any conditional rank typing and any PROVED placeholder (G28).

**Machinery.** `emit_local.py` (sha256 `a1690ebd…1b89`) gains opt-in layers.
- `--layers C` emits RankBlock; `--layers CD` emits RankBlock and Capstone.
- The default emission is unchanged. A plain 11a1 tree reproduces Phase 0's tree hash `2d00d6b7…`, and Talitha's
  143a1 reproduction (`ee7e783d…`) stands.

**RankBlock.lean** (Brick C) holds `rankRecord`, which records the value, `ValType.cited`, the source and the
source's own words. The emitter reads all of it at emission:
- **143a1:** `README.md:12` read from the pin object `48a9e6a` (not the work tree), and cross-checked against
  D5.html:6027. The pin lines that are cited must still carry their text:
  - `BSD_localRows_kernel_Q` at F2Assembly:56;
  - `BSD_BL5_assembly_Q` at BL5Assembly:95;
  - the `BSD_Rank` placeholder at B01:47.
- **Other six:** each curve's own D5 Rank row (690192dd: 37a1 :6043, 389a1 :6057, 11a1 :6071, 27a1 :6084, 32a1
  :6094, 36a1 :6103).

`rankSupport` (143a1 only) lists each item at its own type:
- the F₂ kernel PROVED at the pin, recounted by Steward as B3-A2;
- the descent framework CITED;
- the B-L5 assembly CITED, as a conditional assembly that does not enter the rank line.

`rankNotProof` names the placeholder.

**No theorem states a rank value.** The three theorems are custody facts: the typing is CITED, the record is
sourced, and the support is sourced.

| curve | rank | typed | source |
|---|---|---|---|
| 143a1 | 1 | CITED | README.md:12 at 48a9e6a (balance sheet); D5.html:6027 agrees |
| 11a1 | 0 | CITED | D5.html:6071 |
| 37a1 | 1 | CITED | D5.html:6043 |
| 389a1 | 2 | CITED | D5.html:6057 |
| 27a1 / 32a1 / 36a1 | 0 | CITED | D5.html:6084 / 6094 / 6103 ("in the demo record (ellrank) … no certificate claimed") |

## Phase 2: Brick D

**Capstone.lean** imports Verify, QBlock and RankBlock.

`stewardRecord` holds one line per item, each at its measured type:
- **counts:** PROVED. Cited to the Brick A tree pin and the gate report by sha256, with Brick A GATE PASS per the
  order header.
- **a_p:** PROVED. Brick B GATE PASS per the header; the Brick B fleet reports are not staged in the repo at this
  head, and the line says so.
- **Q:** COMPUTED, with its semistable or additive qualifier.
- **rank:** CITED.
- **token map:** CITED, with map hash `44546139…` and the 8,559/8,559 recount.
- **B-L5 assembly (143a1 only):** CITED, conditional on five named inputs. This is exactly how Brick 4 carries it.

**Sockets and fence, verbatim.**
- Sockets on every curve: the additive Sym² socket and the analytic-side socket.
- 143a1 adds two: "Sha finiteness stays at its socket (K12), unclaimed. |Ш(E/ℚ)| < ∞ remains CONDITIONAL ON
  CITED GZ + KOLYVAGIN", and the five B-L5 inputs, carried as INPUTS (G28).
- `fence` holds "No finiteness claim on BSD, anywhere."

**Theorems.** These are the assembly identities only.
- `capstone_assembly` is a term built from the landed `ledger_count_all`, `ledger_ap_all`, `q_computed_eq` and
  `rank_typing_cited`. It is not a tactic.
- `capstone_sourced` and `capstone_rank_not_proved` complete the set.

**Runner** (`gate_runner.py`, sha256 `3588a043…c8a8`) learns both stages. It re-reads every cited source through
`emit_local.rank_inputs` / `q_inputs` and compares value, source, typing and support. It flags:
- any rank typed other than CITED;
- any theorem stating `rankRecord.value` (G28);
- unexpected theorems;
- capstone lines off their measured type, a non-verbatim fence or socket, a Brick A report not cited by its sha256,
  and an assembly that does not state the banked Q or that runs a tactic.

### Validation (this bench: 8 GB, 2 cores, Lean 4.36.0)

**1. All seven trees** emitted with `--layers CD`. The runner was run at partial scope (QBlock and RankBlock built;
the Capstone's static stage runs regardless). **Findings 0 on all seven.**
- Rank theorems: 3/3, trio-only or less.
- Every rank re-read from its source and found in agreement.
- 143a1's three support lines agree with the pin tree.

| curve | CD tree hash |
|---|---|
| 143a1 | `e6c62265…` |
| 11a1 | `a86ab798…` |
| 37a1 | `39474bbd…` |
| 389a1 | `505bc825…` |
| 27a1 | `7b1d83a8…` |
| 32a1 | `954d2b5a…` |
| 36a1 | `d3558307…` |

**2. 11a1, full tree, here.**
- A fresh `lake build` ran all 2,618 jobs, exit 0, in 53 min 22 s. Capstone built in 0.39 s, Verify in 5.3 s.
- **Runner at SCOPE: FULL TREE: findings 0.**
  - identity match, 1,315 files; re-emission identical;
  - 1,317 theorems printed: 1,231 axiom-free, 86 trio-only, 0 outside the trio, 0 sorryAx, 0 unprinted;
  - Q theorems 5/5 and Rank/Capstone theorems 6/6, trio-only or less (`capstone_assembly`: propext, Quot.sound);
  - ledger 1,223/1,223 on every side.
- The other six full trees are for the fleet.

**3. Determinism.** The 11a1 `--layers CD` tree emitted twice is identical: tree `a86ab798…124cd0f`.

**4. Controls on 143a1** (c1–c7) **and the built 11a1 tree** (c8), each caught and named:

| control | caught as |
|---|---|
| c1: rank typed PROVED | build fails in `rank_typing_cited`; "the rank is typed PROVED; every rank is typed CITED" |
| c2: rank value 1 → 2 | the build **passes**; "rank 2; the cited source gives 1 (README.md:12 at 48a9e6a …)" |
| c3: planted `theorem rank_is_one : rankRecord.value = 1` | "states a rank value (G28: a constant is not a proof)"; "unexpected theorem" |
| c4: capstone rank line typed PROVED | "Capstone: rank typed PROVED; its measured type is CITED" |
| c5: fence edited | "Capstone: the fence is not verbatim" |
| c6: rank source swapped to a D5 line | "source … is not the citation re-read from the repo" |
| c7: extra capstone theorem | "theorem capstone_rank_one is not one of the assembly identities" |
| c8: `capstone_assembly` states Q = 122 | build exit 1; "capstone_assembly does not state the banked Q" |

**5. No regression.** The Phase 0 27a1 report under the new runner is identical apart from the runner and emitter
hash lines.

## Phase 3: the packet (prepared, NOT minted)

The packet is in Drive `returns/steward-bsd-packet-2026-12-29/`. PACKET-INDEX.md lists every item with its gate
state, and anything not yet verdicted is listed as **IN FLIGHT**. The packet also carries:
- **the machinery** at the final head: `StewardGen/`, complete;
- **the bricks:** Bricks 2/3/4 (`StewardBSD/`), the Brick A fleet reports, the token map and recount record, and the
  Brick B / Q-amendment builder records;
- **CLAIM-SHEET-2026-12-29.md**, written fresh: the 12-28 sheet was not reachable from this seat;
- **STUDY-DRAFT-2026-12-29-REVISED.md**, for Talitha's check. It revises §8–§10 and adds §12–§13 over the CORRECTED
  study (sha256 `bef5b369…`);
- **INTRODUCTION.md**, David's framing in his words as relayed: "the proof, the instrument, and the count."

**Flagged in the claim sheet and the study draft, not decided here.** The CORRECTED study keeps "Ш[2] = 0 for 143a1
remains PROVED in-house". The pin tree has no theorem stating it: the B-L5 and F₂-assembly headers both disclaim
any Ш[2] = 0 claim. By Amendment 2's rule it would be CITED, like rank. The packet does not type it PROVED. This
goes to Talitha's ruling.

## Claims, at their type

- **D5.html of record on both branches:** `690192dd…` (zenodo.25775833:index.html).
- **Steward local trees:** re-pointed to it, with the line numbers re-cited and nothing else changed.
- **Q:** still COMPUTED in Lean from cited inputs; the additive exponents are still CITED (socket open).
- **Rank:** CITED on all seven curves; never PROVED; no conditional typing.
- **Capstones:** assembly only.

The full `--layers CD` trees re-run on Talitha's fleet under the runner. **Her gate closes Bricks C and D**, as it closes Phase 0.

No finiteness claim. Nothing minted or sent. Main is not touched.

GATE: PENDING TALITHA
