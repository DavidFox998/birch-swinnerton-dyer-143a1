# RECORD — Steward fleet gate-runner, builder Claude, 2026-12-28

**Order.** COMMAND-STEWARD-GATE-RUNNER-2026-12-28.md (Drive id 1wjtOwVaLeoHdK6cq1TKsJZbvFF_j_QGm).
- sha256 `db9b9cbba1f06b2513fe800d3e7a98d510d9cc0ee34bf1f7b85f4498dd2dcbc3`, matching the published `db9b9cbb…`.

**Source.** Branch `steward-count-bsd` at head `e30e9697da3de00464f06ba85c6fe43e939948f3`, as the order names it. The
input hashes are in PINS-GATE-RUNNER.

**PINS was written late.** It came after `gate_runner.py` was written, not before. The pins were checked before any
code; the file records them after the fact. This breaks the builder's own PINS-first rule. It is filed here, not hidden.

**Delivered.** `StewardGen/gate_runner.py` (sha256 `29d87392549c22e12c6e4e4bfd103ecf9d22dd235d09ddb910aad4198a0c184b`).

    python3 gate_runner.py <label> <tree-dir> [--jobs N] [--modules M1,M2,...] --out <report-dir>

**Exit codes:** 0 = completed with no findings; 1 = completed with findings; 2 = HOLD at identity. Every report ends
with the single verdict line `GATE: PENDING TALITHA`, and no report contains any other verdict.

## Steps as built, against the order

1. **Identity.** The runner recomputes the tree hash exactly as `emit_tree.py` does (sha256 of the sorted
   `sha256  path` list, excluding EMISSION.txt and `.lake/`). It compares the result with EMISSION.txt, and checks that
   EMISSION.txt's own file list hashes to its own recorded hash. On any difference it HOLDs: exit 2, with every
   changed, extra or missing file named.
   - **Added beyond the order:** the runner also re-emits the tree from the pinned ledger with `emit_tree.py` into a
     scratch folder and compares file by file. A difference is a finding, not a HOLD. This catches a plant whose
     author also rewrote EMISSION.txt, which the order's check alone cannot see. Talitha may strike it.
2. **Build, with jobs capped by memory.** Default N = floor(MemAvailable GB / 8), clamped to 1..8, as ordered.
   - **Deviation:** Lake 5.0 (Lean 4.36) has no `-j` flag (`lake build --help` lists none). The cap is applied through
     `LEAN_NUM_THREADS=N`, measured here to bound concurrent Lean processes: three chunks built at most 1 at a time
     with `=1`, and 2 at a time unset on a 2-core box. This also limits each process's internal threads.
   - A nonzero exit is a FINDING with the first error kept verbatim. The first error is the earliest by file and
     numeric line, so it does not depend on the order jobs finish in.
   - Every error location is mapped to its enclosing theorem. Targets that logged failures, and an out-of-memory kill
     (exit 137), are named.
   - Wall time and peak memory go to RUN-LOG, not to the report, so the report stays deterministic. The peak is the
     largest RSS of any process in the build (lake or a Lean worker).
3. **Census, two ways.** (a) sorry/admit, native_decide and `axiom` tokens, counted in code with nested comments,
   docstrings and string literals blanked; each hit is named by file and line. (b) The number of theorems whose axioms
   include sorryAx. A disagreement between the two is its own finding.
4. **Axiom audit, every theorem.**
   - Theorems are found by scanning source (`theorem`/`lemma`, namespace-aware).
   - The audit file is written to the report folder, never into the tree. It imports the root module, or the listed
     modules under `--modules`, and runs `lake env lean`.
   - Each theorem is classified: axiom-free / trio-only / outside-trio / sorryAx / not printed. Every theorem outside
     the clean classes is named with its axioms.
5. **Ledger verification.**
   - Every banked entry is recomputed with `StewardGen/ledger_compute.py`. 143a1's ledger file has no header, so its
     a-invariants come from emit_tree.py's order table.
   - Four sides are compared per prime: banked, recomputed, chunk list, chunk-theorem statement. Also checked: a
     duplicate in the list, a theorem whose name and prime disagree, the CrossCheck list against the bank, and the
     `ledger_length` literal.
   - Ledger.lean holds no entries (they live in the chunk lists); the report says so.
6. **Pack.**
   - `GATE-REPORT-<label>.md` is deterministic. It records identity, build, census both ways, axiom classes, ledger,
     the tree's SHA256SUMS, and findings.
   - `RUN-LOG-<label>.txt` holds timings and raw output, and is not deterministic.
   - `gate-<label>-<UTC>.zip` holds the tree (without `.lake/`), the report and the run log, with an internal
     SHA256SUMS and fixed member dates. The timestamp is in the name only.
   - Zips over 6,000,000 B are split into parts with a JOIN note. That path is written but not exercised: the zips
     here are about 94 KB.

**`--modules` (scope, added).** This builds and audits only the named modules and their dependencies. The report's
first lines say `SCOPE: PARTIAL`. Identity, census and ledger always cover the whole tree. It exists for triage, and
because a full tree does not build on this 8 GB machine.

## Validation (gate-validation/, final runner, every build fresh)

**Fit to this machine.** The full-tree build does not fit here (see SMOKE-37a1). Validation ran with `--modules` on
the modules that do fit:
- 37a1 Recount, Ledger and Chunk01–05; Chunk10 peaks at 4.1 GB and Chunk20 is killed at 6 GB.
- Census, identity and ledger covered the whole tree in every run.

| case | runner exit | what the report shows |
|---|---|---|
| 37a1 clean (Chunk01–05) | 0 | identity match (89 files); re-emission identical; build exit 0; census 0/0 both ways; 85 theorems audited, 80 axiom-free and 5 trio-only, 0 outside, 0 sorryAx; **ledger 1,222/1,222** on all four sides; 39 CrossCheck entries agree |
| 37a1 clean, second fresh build | 0 | **report byte-identical** to the first (sha256 `c23826dd…dfdba`) |
| 143a1 (Chunk01) | 0 | identity match; re-emission identical; **ledger 1,223/1,223**; census 0/0 |
| C1 sorry in a chunk (EMISSION.txt rewritten to match) | 1 | census (a) names `Chunk01.lean:27`; audit (b) names `chunk01_p17` and, through it, `chunk01_recount` as sorryAx; re-emission names the file |
| C1b sorry hidden from the count (`exact sorryAx _ false`) | 1 | (a) counts 0; (b) names the same two theorems; **"the two ways disagree"** is reported as a finding. The audit catches what the wording evades. |
| C2 count changed in a chunk theorem (19 → 20) | 1 | build fails; first error `Chunk01.lean:32:2` names the kernel decide **in theorem chunk01_p19**; the ledger names **prime 19: banked 19, recomputed 19, chunk list 19, chunk theorem 20** |
| C3 native_decide planted | 1 | census names `Chunk01.lean:37`; audit names `chunk01_p23` outside the trio, depending on `chunk01_p23._native.native_decide.ax_1_1` |
| C4 naive plant (count change, EMISSION.txt not rewritten) | 2 | HOLD at identity: `DIFFERS (changed): StewardHasse37a1/Chunk01.lean`; steps 2–5 not run |

All three ordered controls, plus the two extra ones, are caught and named. Their patches are in `CONTROL-*.patch`.
`forge-emission.py` is the helper that rewrites EMISSION.txt to match a planted tree (the worst case). Every report's
only verdict line is `GATE: PENDING TALITHA`.

## Open, at their type

- **Not exercised here:**
  - the full-tree default path (`lake build` of the default target, an audit importing the root module, so including
    Curve and its Mathlib bridge);
  - the order's "37a1 after a full build" validation.

  Both need a box with more memory. The 37a1 build compiling on Talitha's box is the run that closes them: run
  `python3 StewardGen/gate_runner.py 37a1 StewardHasse37a1 --out <dir>` there.
- **The memory rule needs data.** The order's default (one job per 8 GB) rests on "peaks near 6 GB". That 6 GB was
  this machine's kill ceiling, not a measured peak. Peaks measured here:
  - Chunk01 0.8 GB;
  - Chunk05 (p ≈ 400) 2.0 GB;
  - Chunk10 (p ≈ 950) 4.1 GB;
  - Chunk20 (p ≈ 2,100) and above were killed at 6 GB.

  Peak memory grows with p, so the top chunks (p ≈ 9,900) may need well over 8 GB, and 8 GB per job may be too small.
  The RUN-LOG of the full 37a1 run on Talitha's box will give the real peak. The divisor should then be set from that
  figure (`--jobs` overrides the default meanwhile).
- **Report vs zip.** Reports contain no PASS or FAIL verdict. The zipped tree contains its own `gate.sh`, whose text
  has the strings "GATE: PASS/FAIL"; that is tree content, not a runner verdict.
- **Fences.** Values are COMPUTED and nothing is typed PROVED. No finiteness claim. B-L5 is not touched. Main is not
  touched. Nothing is minted or sent.
