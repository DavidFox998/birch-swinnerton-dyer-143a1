# RECORD — Steward tree emitter v2 (per-prime layout), builder Claude, 2026-12-29

**Order.** COMMAND-STEWARD-EMITTER-V2-2026-12-29.md (Drive id 1qjTxPe4p4cZFDwt8OtQbXkS1v-62UbYF)
- sha256 `6477932fc204beceb2d67892c4a503538d2201305e318fecae3234114d32c74d`, matching the published `6477932f…`.

**Source.**
- Branch `steward-count-bsd`, head `9dbeb5225e875de8f26e89a57674d26595c58054`, as the order names it.
- MANIFEST 24/24 OK.
- PINS-EMITTER-V2 was written **before** any v2 code (sha256 `8c285d06…3689`).
- Observation: the reference-v2 `Ledger.lean` and `Verify.lean` are byte-identical to the v1 reference (chunk-shaped).
  "Mirror the pair's shape" was therefore read as the v1 structure with chunk renamed to bundle, which is what the
  order's item 3 describes.

**Delivered.**
- `StewardGen/emit_tree.py` v2 (sha256 `91eeab62dac33a3173eb23843c2f6898e9cf81014e5368e3512356c985bf6f04`).
  - Default `--layout v2`.
  - `--layout v1` reproduces the v1 trees byte for byte (143a1, 37a1, 11a1: every file identical, same tree hashes),
    so v1 trees can still be re-emitted and re-checked.
- `StewardGen/gate_runner.py` (sha256 `052e80ec465a78a9b2f193a44be47f2825fac1c240839cd526a9f267d7c483c6`).

## The v2 tree

Same manifest recheck, full ledger recomputation, HOLD rules, custody strings, exclusions and determinism as v1.

| part | shape |
|---|---|
| `Prime<p>.lean`, one per entry | The exemplar exactly: import Recount; the two `set_option … in` lines; the docstring carrying the measured-necessity note; `theorem prime<p>_recount : decide (recount <p> = <N>) = true := by decide +kernel`. One prime's decide per file. |
| `BundleNN.lean`, ≤ 16 consecutive entries (77 bundles) | The entry list, plus `bundleNN_recount : bundleNN.all (fun e => decide (recount e.p = e.count)) = true`, closed from the prime theorems. No decide runs. **The proof shape differs from the order; see the deviation below.** |
| `Ledger.lean`, `Verify.lean` | The v1 structure. The ledger is the bundles concatenated; `ledger_recount` assembles by `simp only [ledger, List.all_append, bundle01_recount, …, Bool.and_true]`; `ledger_length`; `ledger_recount_all` in ∀ form. The custody header's recount paragraph and the README now describe the prime/bundle layout. |
| `CrossCheck.lean`, `Recount.lean`, `Curve.lean`, `AxiomCheck.lean` | Byte-identical to v1. |
| root module | Imports every module. |
| `gate.sh` | As v1, reading bundle lists. It also checks that each Prime file states one prime with one decide, and that the statements equal the bank. |
| `EMISSION.txt` | Declares `layout: v2`. |

## Deviation: the bundle proof shape (measured, for Talitha to accept or rule)

**Ordered shape.** `rw [List.all_eq_true]`, a membership case split (`rcases … rfl`), then each case closed from the
prime theorem. (The order's `of_decide_eq_true prime<p>_recount` gives `recount p = N`, but the goal at that point is
`decide (…) = true`, so `exact prime<p>_recount` is the type-correct form of that step.)

**What it did on 37a1's top bundle** (SMOKE-37a1-specshape-bundle.log):
- The six top-prime modules each built alone in 18–22 s, peaking at about 2.1 GB.
- Then **Bundle77, which only assembles, was killed for memory: exit 1 after 164 s at about 6 GB.**
- Bundle01 (small primes) assembled in 6 s.

**Cause, isolated** (bundle-shape-experiments/, each one prime at p = 9973, no options):
- e1: the prime theorem used at its own type, `decide (recount 9973 = 9819) = true`, passes in 2 s.
- e2: the same theorem against a goal that carries structure projections, `recount (Entry.p ⟨9973, …⟩) = Entry.count ⟨…⟩`,
  which is how the goal looks after `rcases … rfl`, fails with **maximum recursion depth reached**. Lean's
  definitional-equality check unfolds `recount` instead of reducing the projections first.
- e3: the ordered one-entry bundle fails the same way.
- e4 (`dsimp only` first) and e6 (`show decide (recount 9973 = 9819) = true` first) fail the same way.
- In the emitted bundle, the raised recursion depth (`set_option maxRecDepth 1048576`) let that unfolding run the full
  computation for every top prime in one process. Hence the out-of-memory kill: the exact cost the per-prime layout
  exists to avoid.

**The working shape (e5, emitted):**

    theorem bundleNN_recount : bundleNN.all (fun e => decide (recount e.p = e.count)) = true := by
      simp only [bundleNN, List.all_cons, List.all_nil, prime<p1>_recount, …, prime<pk>_recount, Bool.and_true]

- It is the same rewrite style the order specifies for Verify.
- Each entry is still closed from that prime's own theorem. No decide runs; the audit shows `[propext]` only.
- **No `set_option` lines in bundles.** If any future proof falls back to evaluation, it fails in seconds with a
  recursion error instead of running until the process is killed.

**Measured on the emitted v2 37a1 tree** (SMOKE-37a1-final.log; this machine: 8 GB, 2 cores, `LEAN_NUM_THREADS=1`):
- 38 prime modules, all exit 0, the slowest 23 s and the largest peak 2,102 MB:
  - Prime9973 (largest prime): 21 s, 2,086 MB;
  - 5 more top primes (9929–9967): 20–23 s each;
  - 16 top-range primes (Bundle76's: 9791 .. 9923);
  - 16 small primes (17..83): about 2–9 s, 0.8 GB.
- **Bundle77** (top bundle, 6 entries 9929..9973): exit 0, 284 ms in Lean, peak 818 MB.
- **Bundle76** (16 top-range entries): exit 0, 289 ms, peak 820 MB.
- **Bundle01** (16 entries, 17..83): exit 0, 361 ms, peak 820 MB.
- Peak memory per prime here is about 2.1 GB, not the exemplar header's ~0.82 GB. The figures above are what this
  machine measured; the header's measurement is carried as written (byte-identical reproduction requires it).

## Validation (the order's items)

1. **Reproduction (143a1):**
   - emitted `Prime17.lean` and `Prime9973.lean` are **byte-identical** to the reference-v2 exemplars;
   - all **1,223/1,223** prime modules state the banked value, each in its own file, each with exactly one decide;
   - the bundles contain no decide.
2. **Top-prime smoke (37a1):** the largest prime's module, Bundle01 and Bundle77 (plus Bundle76) built, with times and
   peaks above.
   - Under the ordered bundle shape, Bundle77 does **not** fit: killed at about 6 GB.
   - Under the emitted shape it does.
3. **Determinism (11a1, v2):** two emissions from different folders give identical trees. 1,313 files, diff empty,
   tree hash `3af155acdf7f710b408ec3ba015ccb2c75726d43ff0b95de63331aafd8bad364` both times.
4. **Runner on a v2 37a1 subset** (`--modules Prime9973,Bundle77`, from a fresh tree; GATE-REPORT-v2-37a1-top.md):
   - SCOPE: PARTIAL; layout v2 detected; identity match; re-emission identical;
   - build exit 0 (103 s, peak 2,102 MB);
   - census 0/0 both ways;
   - axiom audit: `prime9973_recount` axiom-free, `bundle77_recount` `[propext]`;
   - **ledger 1,222/1,222 on all four sides** (banked, recomputed, bundle list, prime theorem);
   - structure checks clean.

   **Runner v1 non-regression:** the ref143 v1 report, rerun, differs from last night's only in the runner-hash and
   emitter-hash lines.

   **v2 structural control** (CONTROL-v2-structural.patch; EMISSION.txt rewritten to match). All plants are named:
   - Prime9973 holding 2 theorems and 2 decides;
   - a planted `recount 9967 = 9968` (banked 9965);
   - Bundle77 running a decide;
   - Bundle77 using the wrong prime's theorem (9941 in place of 9949).

   One fix came out of this control. The first runner draft let a wrong value inside an extra, oddly named theorem
   pass the value check; now every `recount p = c` statement in a Prime or Bundle file is checked against the bank.

**Not claimed:** the full-tree build. It runs on Talitha's fleet boxes under the runner, and her gate closes it.
Nothing here claims it.

## The claims at their type

- **COMPUTED:** every ledger value, recomputed before emission and again by the runner.
- **Kernel-checked here** (the build is the verdict, on this machine): the 38 prime modules and three bundles listed
  above, for 37a1.
- **Nothing is typed PROVED** at curve level. Gate status is Talitha's.

**Open socket:** the bundle-shape deviation awaits Talitha's ruling. If she rules for the ordered shape, it needs
another way around the unfolding before any top bundle can build.

**Exclusion, stated once:** no finiteness claim, and BSD is not claimed.

**Fences:** B-L5 is not in this lane. Main is not touched. Nothing is minted or sent.
