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

# Towers/ — The Tower of Gates

This folder is the tower that holds the BSD 143a1 proof. Each floor closes one piece of math not in Mathlib.

**Curve:** E: y² + y = x³ − x² − x − 2 — Cremona 143a1, LMFDB 143.a1, N=143=11*13.

**Why Towers?** BSD needs math that Mathlib v4.12.0 doesn't have: Frobenius isogeny degree, Hecke operators on S₂(Γ₀(N)), Mellin transform, Gross-Zagier height. Those proofs were fragmented across David's phone. Towers/ makes them findable.

**3 Gates — M1-M3 — one folder per gate:**

**M1 — Hasse Infinite (Weil):** a_p² ≤4p ∀p∤143
- Not in Mathlib: `Frobenius` endomorphism, `Isogeny.degree`, Rosati positivity
- Closed in: `Towers/BSD/MathlibGaps/BSD_FrobeniusDiscriminant_CLOSED.lean` (disc ≠ 0 at every prime) with `Towers/BSD/BSD_Frobenius_Certificate_Clean.lean`. (An earlier isogeny-degree file, `BSD_Frobenius_Isogeny_Degree_Hasse_143a1_CLOSED.lean`, sits in `quarantine/` since 2026-11-28 — not the live closure.)
- Formula: `|ker(a - b·Frob)| = a² + p b² - a_p a b ≥0 → r² - a_p r + p ≥0 → disc ≤0 → a_p²≤4p` at r=a_p/2
- This is Gate 1: `BSD_WeilHasse_Frobenius_143a1_proved`

**M2 — Modularity (Hecke + Q-expansion):** Σ a_n/n^s = modular form in S₂(143)
- Not in Mathlib: S₂ dimension via Riemann-Roch, T_p genuine, Mellin continuation
- Closed in: `Towers/BSD/B02_Modularity_Closed.lean` (proof) + `lean/01_genus_X0_143`, `02_hecke_operators`. The standalone definition file `C02_Modularity_X0_143_Standalone_OPEN.lean` sits in `quarantine/` since 2026-11-28; the `03_qexpansion` brick named in older drafts does not exist in `lean/`.
- `C02` is OPEN surface (no RH import), `B02` is CLOSED proof via explicit a(n) factorization

**M3 — Rank (Tamagawa + Gross-Zagier + Kolyvagin):** rank = analytic rank =1, |Ш|=1
- Not in Mathlib: `VanishingOrder L(E,s) at 1`, height pairing, Euler system
- Closed in: `Towers/BSD/` via LMFDB anchors + `lean/BSD_RankLFunction_CLOSED`, `BSD_Regulator_RealPeriod_Closed` (genesis-737's duplicate of the Regulator module is quarantined)
- Genuine gaps remain documented OPEN: `BSD_GrossZagier_OPEN`, `BSD_VanishingOrder_Genuine_OPEN`

**Plan — Going forward from Bost-Connes gates:**

The Bost-Connes system gave us the idea of a tower of algebras. Going forward we keep all math-not-in-Mathlib in one place:

`Towers/BSD/MathlibGaps/` (new)

- `FrobeniusDegree.lean` — deg(a-bφ) from phone drafts
- `HeckeMellin.lean` — Hecke + Mellin, from `lean/02,03`
- `GammaStirling.lean` — your Batch63/64 `WW_GammaSeq_Deriv_L8` (already 0 sorry)
- `GrossZagierKolyvagin.lean` — honest OPEN docs

All files: `set_option sorry false`, axioms: `propext, Classical.choice, Quot.sound` only, 0 sorry. GitHub bottom line = 0 sorry, clean, readable.
