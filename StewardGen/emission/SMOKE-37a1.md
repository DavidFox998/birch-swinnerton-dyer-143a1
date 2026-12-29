# Smoke build — 37a1 (builder machine: 8 GB RAM, no swap, 2 cores; Lean 4.36.0 via elan)

Tree: emitted by emit_tree.py (sha256 b0f7ed72…8523); tree hash b293da24113b0f7233ace891ec453297a43683191439a3f16fe84b85cab84a00.

## lake build StewardHasse37a1.Recount StewardHasse37a1.Chunk01 StewardHasse37a1.CrossCheck
Lake resolved the emitted lake-manifest.json and checked out every pinned dependency rev (mathlib fc4f59e5…, Cli 50810f72…, …).
    ✔ [2/9] Built StewardHasse37a1.Recount (216ms)
    ✔ [4/9] Built StewardHasse37a1.Ledger (235ms)
    ✔ [6/9] Built StewardHasse37a1.Chunk01 (3.1s)
    ✖ [8/9] Building StewardHasse37a1.CrossCheck (330s)
    error: Lean exited with code 137      (killed: out of memory)

## Isolation, one Lean process each (`lake env lean <file>`, peak RSS of the process)
| file | exit | time | peak RSS |
|---|---|---|---|
| 37a1 Recount.lean | 0 | 1 s | 811 MB |
| 37a1 Chunk01.lean | 0 | 6 s | 801 MB |
| 37a1 CrossCheck, first part: 39 xcheck theorems + recount_eq_brute_small | 0 | 53 s | 1,051 MB |
| 37a1 CrossCheck, second part: brute_499 | 0 | 26 s | 3,752 MB |
| 37a1 Chunk77.lean (largest primes) | 137 | 147 s | 5,994 MB |
| **reference 143a1 CrossCheck.lean (= committed Brick 1, byte-identical)** | **137** | 416 s | 5,989 MB |
| reference 143a1 Chunk77.lean (= reference gen_chunks.py output) | 137 | 194 s | 5,993 MB |
| reference 143a1 Chunk40.lean (primes 4663..4799) | 137 | 174 s | 5,993 MB |

The ceiling is the same for 37a1 and for Brick 1's own files: about 6 GB per Lean process is not enough for a full
CrossCheck or a mid-to-high chunk at this pin. The emitter changes none of this; it reproduces Brick 1's architecture.
To close the order's item 2, a box with more memory runs the full 37a1 CrossCheck.
