# RECORD — Steward tree emitter, builder Claude, 2026-12-28

**Order.** COMMAND-STEWARD-EMITTER-2026-12-28.md (Drive id 1FLBEGUaPg23EyJ7MAK-Ph2xOru9b6YEL)
- sha256 `3eec93b1b641b1de4b6f6f1388f10718374b1d3f09761d890c34dc0ea9d1f826`, matching the order's published `3eec93b1…`.

**Source.**
- Repo DavidFox998/birch-swinnerton-dyer-143a1, branch `steward-count-bsd`, head
  `13f268e041e522d4632d4fc84f89ff187d947a7b`.
- `StewardGen/MANIFEST.sha256` passes 24/24 from the repo root, and it covers every tracked StewardGen file.
- PINS-EMITTER was written before any emitter code (sha256 `7a03102185900e77702d0e87f619d69d482f066c4c9b7de8663ea43792fe7691`).
- Nothing was taken from chat, Drive, or memory.

**Delivered.** `StewardGen/emit_tree.py` (sha256 `b0f7ed72c1104d3944d0bee88d8d4350cb1c5152b260b774623c368648348523`).
- Run it as `python3 emit_tree.py <label> [--out DIR]`. Each run writes 90 files.
- No network, no clock, and no absolute path in the output.
- It refuses, writes nothing, and exits 2 when any of these fails:
  - the manifest recheck;
  - the ledger header's label or a-invariants disagree with the order's table;
  - an entry recomputed with the instrument's own `count_p` disagrees (all entries are recomputed for every curve);
  - the primes are not exactly 17..9973 minus the in-range exclusions;
  - an exclusion is not a bad prime;
  - for 143a1, the Genesis custody file disagrees with the banked ledger;
  - the output directory already exists;
  - a1 ≠ 0. All seven curves have a1 = 0; the Nat transform for a1 ≠ 0 is not built, so the emitter refuses rather
    than guessing.
- All seven curves emit. Each passes its full instrument recomputation: 143a1, 11a1, 27a1, 32a1, 36a1 at 1,223/1,223;
  37a1 and 389a1 at 1,222/1,222.

**Recount generalization.**
- `fMod` = (positive terms + K·p − (negative terms)) % p, following the reference's pattern.
- K is the least integer with K·p ≥ the largest possible negative part at every prime the tree evaluates. For 143a1
  that gives the reference's own `2 * p`.
- K by curve: 143a1 2, 11a1 12, 37a1 1, 389a1 2, 27a1 1. 32a1 and 36a1 have no negative terms and need no K.
- The recount argument is (a3² + 4·fMod) % p, with a3² dropped when it is 0 (32a1, 36a1).
- `brute` counts (y·y + a3·y) % p, or (y·y) % p when a3 = 0.
- The Recount header states each curve and its transform: z = 2y + a3, or z = 2y when a3 = 0.

## 1. Reproduction (143a1): REPRODUCTION-DIFF-143a1.txt

**Byte-identical:**
- Chunk01–Chunk77, all 1,223 entries with their Genesis custody strings. Chunk01 matches the committed reference.
  Chunk02–77 match the reference's own `work/gen_chunks.py` output (76/76), run with only ROOT redirected; that script
  also reproduces the committed Chunk01, CrossCheck, Verify and root files, so it stands in for the chunks that are not
  committed.
- CrossCheck.lean, Verify.lean, the root module, lakefile.lean, lean-toolchain.

**Differences, line by line:**

| file | line(s) | what differs | why |
|---|---|---|---|
| lake-manifest.json | 114 | root `"name"`: `birch_swinnerton_dyer_143a1` → `steward_hasse_143a1` | The reference manifest carries the house repo's root name, which does not match its own lakefile `package steward_hasse_143a1`. The emitter writes each package's own name. Lake 4.36 accepted it: the smoke build resolved and checked out every pinned dependency rev. |
| Ledger.lean | +21–27 | a new "Steward emission" paragraph | The provenance lines the order asks for: the ledger file and the instrument by sha256, the recomputation result, and the Genesis custody file by sha256. |
| Ledger.lean | 51 → 58 | `Chunk01–Chunk39` → `Chunk01–Chunk77` | Stale in the reference: Brick 1 has 77 chunks (1,223 / 16, rounded up), as its own Verify.lean imports. 39 is not derivable from anything. |
| Ledger.lean | 54 → 61 | "Verify.lean also proves the fast recount equal to … brute" → "CrossCheck.lean proves …" | `recount_eq_brute_small` and `brute_499` are in CrossCheck.lean. |
| Recount.lean | 18 | "(see Verify.lean)" → "(see CrossCheck.lean)" | Same fact. |
| Recount.lean | 20 | "(Ledger.lean / Bands)" → "(Verify.lean)" | Bands were the superseded `gen_bands.py` architecture (OOM-killed, per the `gen_chunks.py` header). The main theorem `ledger_recount` is in Verify.lean. |
| Curve.lean | 12 | "proved equal … in Verify.lean" → "in CrossCheck.lean" | Same fact as Recount.lean line 18. |
| README.md | 7 | `Chunk39` → `Chunk77` | As in Ledger.lean. |
| README.md | 16–19 | "assembles the band theorems … and cross-checks" → "assembles the chunk theorems …; `CrossCheck.lean` cross-checks" | Stale "band", and the cross-checks are in CrossCheck.lean. |
| README.md | +30–32 | a two-line emission note | It points to gate.sh and EMISSION.txt. |
| (new) | — | AxiomCheck.lean, gate.sh, EMISSION.txt | Required by the order, and absent from the reference. |

Every difference is prose, the manifest name, or an addition. No entry, theorem, definition, or proof line differs.
The stale-text corrections (39 → 77, band → chunk, Verify → CrossCheck) are a choice I made instead of emitting
statements I know to be false into six new trees. **They are Talitha's to accept or rule.** If she wants Brick 1's
prose byte for byte, it is a two-line template change.

## 2. Smoke build (37a1): SMOKE-37a1.md

This ran on the builder machine (8 GB, no swap, 2 cores) with Lean 4.36.0, using the emitted lakefile and manifest.
- Recount: exit 0.
- Ledger: exit 0.
- Chunk01: exit 0 (3.1 s in the lake run; peak 801 MB standalone).
- **CrossCheck: killed for memory (exit 137) as one file.** Split, both halves pass:
  - the 39 small-prime checks plus their assembly theorem: exit 0, 53 s, peak 1,051 MB;
  - the spot check at 499: exit 0, 26 s, peak 3,752 MB.
- **Brick 1's own CrossCheck (byte-identical to the committed reference) is killed the same way here** (exit 137 at
  5,989 MB, 416 s). So is Brick 1's Chunk77 (5,993 MB) and Chunk40 (primes 4663..4799, 5,993 MB). 37a1's Chunk77
  likewise (5,994 MB).
- **Conclusion:** this is the reference architecture meeting this machine's memory ceiling, not an emitter defect. I
  did not change the architecture, which would break the reproduction and is not mine to change.
- **Fleet sizing (the order's item 2 is not met in full on this machine):**
  - A chunk or CrossCheck needs more than ~6 GB per Lean process.
  - Lake builds in parallel, one process per core. Each rental box needs (lake jobs) × (> 6 GB): cap the jobs (for
    example `lake build -j N`) or rent memory to match.
  - Talitha's gate box should run the full 37a1 CrossCheck once on a larger machine to close item 2.

## 3. Determinism (11a1): DETERMINISM-11a1.txt
- Two runs, from different working directories, into two directories.
- 90/90 files byte-identical; `diff -r` empty.
- Tree hash `006b9a9569d12ab5eea82423147de47c9307f947e0a0ede8eb4398b2ce6586fa` both times.

## The gate script
- `sh -n` parses it.
- Its census and ledger stage, run on the emitted 37a1 tree in a branch-shaped checkout:
  - clean tree: 0/0/0, both sha256 match, 1,222/1,222 entries equal, exit 0;
  - one count changed in Chunk40: `equal: False`, exit 1;
  - a `native_decide` planted in Recount: counted (1), exit 1.
- Sorry and `native_decide` are counted in code with comments stripped, because the custody header names both words in
  prose.
- The build and AxiomCheck stages were not run end to end here; that needs the full build, which does not fit in
  8 GB. They are the fleet's first run.

## Fences
- Values: COMPUTED. Nothing is claimed PROVED; the kernel decides run on the fleet, and the gate is Talitha's.
- No finiteness claim. The B-L5 hypotheses are not touched.
- Only `emit_tree.py` and the emission reports are committed; no emitted tree. Main is not touched. Nothing is minted
  or sent.
