## Status — 2026-11-28 (read first)

- **Toolchain:** Lean 4.12.0 / Mathlib v4.12.0 throughout. No 4.35 migration has started; there is no 4.35 toolchain on the build machine.
- **main:** `origin/main` = `14f39936c0c21bbc89492a074a798c1e2fa87d2a` — the 2026-11-26 consolidation (quarantine + registries) is merged and pushed. Nothing since has merged to main.
- **Strengthened tree:** branch `formalize-e1-bounds` — the class-number strengthening (h(ℚ(√−143)) = 10 unconditional, classical-trio axioms only) plus the full defect-fix program. Reviewer sweeps COMPLETE: sweep 1 — 301 modules, 239 PASS / 62 FAIL, every defect dispositioned (Batches 1–6 + the E143a1 integration); sweep 2 on the strengthened tree — 274 modules, 273 PASS, 1 harness artifact, 0 real failures. Both aggregate roots build green through the lakefile's own targets: `lake build Towers hasseprimset` exit 0 (root `Towers.lean` 108 imports, root `hasseprimset.lean` 126 imports, 2,876 jobs, verified 2026-11-28). Quarantine holds 47 Lean files, each with its reason logged in `quarantine/README.md`.
- **Balance-sheet labels stand:** rank E(ℚ) = 1 is CONDITIONAL ON CITED GZ + KOLYVAGIN; the full-lattice regulator (row 11b) and Sha (row 12) are UNMEASURED. BSD itself remains OPEN; Gate 2 stands as an OPEN definition, and the OPEN surfaces are named in the registries.
- **Citations:** census DOI `10.5281/zenodo.24616194` (version `bsd-census-2026-11-27`; cites the census tree only). E1 certificate DOI `10.5281/zenodo.24634723`. Table machinery DOI `10.5281/zenodo.24613469`. Strengthened-tree DOI: pending — gated behind the all-branch merge and the README honesty audit.
- **Table machinery:** the a_p table generator is in `table-machinery/` on branch `table-machinery-v1` (tag `table-machinery-v1.0.0`, commit `e016a657`), NOT merged to main.
- **p4-p5 follow-up** (missing-primes drift): DEFERRED — parked outside this repo in the consolidation workspace (`docs/followups/missing-primes-p4-p5-drift.md`); it resumes only after the MathDB submission is recorded. (Submission packet assembled 2026-11-28; not yet filed.)
- The older text below predates the consolidation. Where it conflicts with `OPEN-REGISTRY.md`, `PLACEHOLDER-REGISTRY.md`, or this block, the registries and this block govern.

---

This is the full parent private repo birch-swinnerton-dyer-143 at time of 143a1 proof.
230 files, 160 Genesis files, verify_weil_cluster.sh heartbeat 400k.

This is provided for complete audit trail only - it is NOT needed for lake build.
The condensed, verified proof is in ../hasseprimset/ (127 files, 33 duplicates removed)
plus 3 Lean bricks that close Hasse infinite for all p.

Parent repo required 160 files + heartbeat - OOM. This repo fixes that.
