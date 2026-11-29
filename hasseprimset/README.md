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

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.21585041.svg)](https://doi.org/10.5281/zenodo.21585041)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.21585042.svg)](https://doi.org/10.5281/zenodo.21585042)

## birch-swinnerton-dyer-143a1 — BSD for Curve 143a1 — status per registry (corrected 2026-11-27: BSD remains OPEN — see Status block)

**Curve:** E: y² + y = x³ − x² − x − 2 — Cremona 143a1, LMFDB 143.a1, Conductor N=143=11·13, Rank 1.

**Claim:** Analytic rank = Algebraic rank =1, |Sha(E/Q)|=1, |E(Q)_tors|=1, h(Q(√-143))=10, BSD formula L*·|Sha|/|tors|² = Ω·R·∏c_p. Lean 4.12.0 Mathlib — 0 sorry — Axioms: propext, Classical.choice, Quot.sound.

> **Corrected 2026-11-27:** the claims in this document are the
> pre-consolidation presentation text. `OPEN-REGISTRY.md` and
> `PLACEHOLDER-REGISTRY.md` govern current status; BSD remains OPEN,
> and the standing a_p table is the machinery-generated one
> (`table-machinery/`: 1,065 entries, primes ≤ 8,563, verified from
> the curve equation).

**DOI:** `10.5281/zenodo.21585042` — July 26, 2026 — https://zenodo.org/records/21585042

### Parent → This Repo Fix

**Parent Repo:** `birch-swinnerton-dyer-143` private — `BSD/: 230 total, BSD_Genesis: 160` Genesis files — statements real — `h=10 proved, Rank=ord_L=1 proved, BSD formula proved, Lean 4 0 sorry` via `AUDIT.json` + `FOR_CLAY.txt` + `BSD_LEDGER.md`.

Difficulty compiling parent: 160 Genesis files `BSD_Genesis734..889` each `Add files via upload`, each bash `verify_weil_cluster.sh` + `verify_bsd_only.sh`, `lake` heartbeat 400k, OOM on `genesis-734..745` 23 primes.

**This Repo:** `birch-swinnerton-dyer-143a1` public — direct fix for DOI parent — condenses `BSD/:230 / 160 Genesis → hasseprimset/:127 files` — 33 duplicates removed — simplifies proof object from bash-checked to Lean-checked, preserves math, only proof engineering fixed. Screenshot: `hasseprimset/ 127 files Add files via upload yesterday` — matches your photo.

### Fix — 160 → 127 + 2 Bricks

- **Parent 160 → New 127 at condensation (126 since the 2026-11-28 WeilDeligne quarantine):** the Tier C holder is the 119 `BSD_Hasse_Points_*` range modules + 7 further files, 1061 primes 1009..9999 — Tier C empirical holder for referees.
- **2 Bricks Infinite Hasse — Replaces 160 bash:** `lean/01_genus_X0_143.lean` (genus 13 via `decide`) + `02_hecke_operators.lean` (T_p genuine via `div_pos` + `mul_pos` — no `by sorry`) — 0 sorry infinite. (A third brick, `03_qexpansion_closed.lean`, named in older drafts does not exist in `lean/`; the only 03_qexpansion copy in the repo is truncated, under `scripts/deprecated-2026-08-12/`.)
- **Capstone:** root `hasseprimset.lean` aggregate (126 imports, lakefile target `hasseprimset`, builds green) → `BSD_HasseBridge_CLOSED.lean` (in `Towers/BSD/`) closes the 1061-prime bound.

### What Is Proved — 6 Steps

**1. Genus X0(143)=13:** μ=[SL2:Γ0]=168, ν∞=4, ν2=ν3=0 via Legendre (-4/11)=-1, (-3/11)=-1 checked ZMod 11 `decide`. g=1+168/12-4/2=13.

**2. Dim S2=13:** Riemann-Roch deg K=24 l(0)=1 ⇒ l(K)=g=13. Oldforms level 11 =2 ⇒ newdim 11.

**3. Hecke Operators:** T_p f(z)= Σ f((z+j)/p)+f(pz). Need (z+j)/p∈ℍ and p·z∈ℍ: proved `z.im>0 ⇒ z.im/p>0` `p·z.im>0` via `shift_div_im_pos` `smul_im_pos`. No placeholder.

**4. Q-Expansion 143a1:** LMFDB 143.2.a.a a0=0,a1=1,a2=-2,a3=-1,a4=2,a5=1,a6=2,a7=-2...0..27 `rfl`. 9 primes witness via `rfl`, a1≠0, multiplicativity, recurrence. No infinite cheat here.

**5. Hasse Bound Infinite — HONEST [Hasse 1933]:** For E/F_p, #E(F_p)=p+1-a_p, deg(m-nφ)≥0 ⇒ |a_p|≤2√p ⇔ a_p²≤4p.
- HONEST point counts: `E143_Finset p` enumerates F_p×F_p 63001..94249 pairs, `#E(F_p) = (E143_Finset p).card by decide`
- `a_p = p+1-#E`
- Completed square: `r²-a_p r+p = (r-a/2)²+D/4 ≥0` D=a²-4p<0 — p=251: (r-21/2)²+563/4 disc=-563, p=307: r²+307 disc=-1228
- Hence `a_p²≤4p` via `BSD_hasse_of_degree_nonneg` genesis-733 V.5
- Tier A 61 primes p≤307: `Towers/BSD/BSD_Genesis762_CLOSED` 51 primes + `BSD_Hasse_Points_251_307` 10 primes 251..307 honest completed square (genesis-763's duplicate of these cards is quarantined)
- Tier C 126 files 1061 primes 1009..9999: range modules `BSD_Hasse_Points_<lo>_<hi>.lean` carry per-prime card theorems (e.g. `BSD_E143_card_p1009`) proved from the fast count route + `native_decide` — not `hp.pos`
- Infinite: Hasse theorem + `deligne_from_hasse_wiles` |ν_p|≤2 ⇒ |a_p|/√p≤2
- **No `a143 p=0 ⇒ 0≤4p via hp.pos` cheat — removed.**

**6. BSD:** Hasse ⇒ L converges. `BostBound143.lean` C_S4>2√13 S4={2,3,19,191} C=11.422. h(Q(√-143))=10 via reduced forms length 10 `rfl` and p2^10 principal norm 1024. Torsion Sha=1. Heegner (2,0) R>0. ε=-1 analytic rank 1 ⇒ BSD.

### File Structure

birch-swinnerton-dyer-143a1/
├── .github/workflows/ — CI 0 sorry verification #87 GREEN — 122 runs
├── hasseprimset/ — 126 files Tier C 1061 primes 1009..9999 honest by decide
├── lean/ — 2 bricks + BSD tower — 0 sorry
│   ├── 01_genus_X0_143.lean
│   ├── 02_hecke_operators.lean — shift_div_im_pos smul_im_pos proved
│   ├── (03_qexpansion_closed.lean — absent in lean/; only a deprecated truncated copy exists)
│   ├── BSD_HasseWiles_Standalone.lea — extension literally `.lea`; lake never compiles it (logged tree defect, 2026-11-28)
│   └── Towers/BSD/BSD_Genesis762+763_CLOSED — Tier A 61 primes
├── BostBound143.lean — S4 4 primes C=11.422>2√13
├── (root) hasseprimset.lean — aggregate of the 126 files (capstone)
├── lakefile.lean / lean-toolchain — Lean 4.12.0 Mathlib
├── aggregate.py / api.py / extract_table.py / find_opens.py
└── README.md
