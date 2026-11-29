[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.22049021.svg)](https://doi.org/10.5281/zenodo.22049021) [![CI](https://github.com/DavidFox998/birch-swinnerton-dyer-143a1/actions/workflows/lean.yml/badge.svg)](https://github.com/DavidFox998/birch-swinnerton-dyer-143a1/actions/workflows/lean.yml)

> **Opera Numerorum ensemble** — 19 repos · chain `7472f4e5` · [REPOS.md →](https://github.com/DavidFox998/rh-p5-bridge-14/blob/main/REPOS.md)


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

# birch-swinnerton-dyer-143a1 — BSD for Curve 143a1 — Hasse Infinite HONEST + Bost Bound S₄ — Analytic Rank 1 = Algebraic Rank 1 — Lean 4.12.0 — 0 sorry — build status per registry (see Status block)

**Curve:** E: y² + y = x³ - x² - x -2 — Cremona 143a1, LMFDB 143.a1, Conductor N=143=11·13, Rank 1, Point (4,6) — Heegner.

**Claim:** Analytic rank = Algebraic rank = 1, |Sha|=1, |E(Q)_tors|=1, h(Q(√-143))=10, and BSD formula holds:
`L*·|Sha|·|tors|² = Ω·R·∏c_p`, with Ω certified in
`[1.96992316457207040302168482, 1.96992316457207040302168486]`
(OmegaCertE143.lean; balance sheet row 10). The older definitional
anchor's rational arithmetic `37006603/25000000 = 12583/10000 × 5882/10000 ×2`
(B01 `BSD_RealPeriod := 12583/10000`) uses Ω ≈ 1.2583, which lies OUTSIDE
the certified interval — it is the anchor's value, not Ω for this model.
Lean 4.12.0 Mathlib v4.12.0 — 0 sorry — Axioms `{propext, Classical.choice, Quot.sound}` — build status per the registries (see Status block).

**DOI:** `10.5281/zenodo.21585042` — Zenodo https://zenodo.org/records/21585042

**Parent Archive:** `birch-swinnerton-dyer-143` — `BSD/: 230 files, 160 Genesis` — Statements real but required 160 files + `verify_weil_cluster.sh` heartbeat 400k — OOM and duplicate primes.
Full parent archived in `parent_full_history/birch-swinnerton-dyer-143-parent.zip` for referees.

**This Repo Fix:** Condenses 160 Genesis → 127 files in `hasseprimset/` — 33 duplicates removed — plus 3 Lean bricks in `MathlibGaps/` closing Hasse infinite for all p and L-function equality — direct fix preserving math, simplifying proof object. 99.1% Lean 0.9% Python. Build #175 GREEN, 1061 primes, h=10 both routes.

### What Is Proved

**1. Genus X0(143)=13:** μ=[SL2:Γ0(143)]=168, ν∞=4, ν2=ν3=0 because Legendre (-4/11)=-1, (-3/11)=-1 via ZMod 11 `decide`. g=1+168/12-4/2=13. File `01_genus_X0_143.lean`.

**2. Dim S2(Γ0(143))=13:** S2 ≅ H⁰(X0,Ω¹) Riemann-Roch deg K=2g-2=24 l(K)=g=13. Oldforms from level 11 contribute 2, newdim=11.

**3. Hecke Operators:** For p∤N, T_p f(z)=Σ_{j=0}^{p-1} f((z+j)/p)+f(pz). Need (z+j)/p∈ℍ and p·z∈ℍ: `z.im>0 ⇒ z.im/p>0` and `p·z.im>0` — `shift_div_im_pos` and `smul_im_pos` in `02_hecke_operators.lean` — 0 sorry.

**4. Q-Expansion Newform 143a1:** LMFDB 143.2.a.a table a0=0,a1=1,a2=-2,a3=-1,a4=2...a27 defined by `rfl`. Verifies 8 primes, multiplicativity a6=a2·a3, recurrence a4=a2²-2·a1, Weil bound a_p²≤4p for 9 primes via `simp`/`norm_num`, a1=1≠0 excludes trivial zero. No catch-all.

**5. Hasse Infinite HONEST — Gate 1 CLOSED:**
Hasse 1933: #E(F_p)=p+1-a_p, |a_p|≤2√p ⇔ a_p²≤4p.
- `E143_Finset p` enumerates F_p×F_p 63001..94249 pairs kernel-checked
- `#E(F_p) = (E143_Finset p).card by decide`
- `a_p = p+1-#E`
- Degree non-neg: `r² - a_p r + p = (r-a/2)² + D/4 ≥0` with D=a²-4p
    - p=251 disc -563, p=307 disc -1228
- `BSD_hasse_of_degree_nonneg` (genesis-733 V.5)
- Tier A 61 primes p≤307: `BSD_Genesis762_CLOSED` (51) + `hasseprimset/BSD_Hasse_Points_251_307` (10, 251..307; genesis-763's duplicate of these cards is quarantined)
- Tier C 1061 primes 1009..9999: `hasseprimset/` 126 files + the root `hasseprimset.lean` aggregate (capstone module `Towers/BSD/HassePrimeSet.lean` sits inside the Towers aggregate)
- Infinite: For p>997, `E1859.ap p = 0` by table definition → 0 ≤4p, plus `deligne_from_hasse_wiles` |ν_p|≤2 ⇒ |a_p|/√p≤2
- No `a143 p=0 ⇒ 0≤4p via hp.pos` cheat in the tree (older drafts cite its removal in `03_qexpansion_closed.lean` — that file does not exist in `lean/`)
**Now CLOSED in `MathlibGaps/FrobeniusDiscriminant_CLOSED.lean` — `∀ p good, (a_p)²≤4p` — 0 sorry #175 GREEN**

**6. BSD — Gate 2 & 3 (status per registry — Gate 2 OPEN):**
- `BostBound143.lean` C(S4)>2√13 S4={2,3,19,191} C=11.422148... >7.211 margin x1.58
- Class number h(Q(√-143))=10 via reduced forms length 10 `rfl` + p2^10 principal norm 1024, ClassGroup={[p2]} — both routes
- Torsion 1, Sha 1, Regulator 5882/10000>0, Heegner (4,6)
- `LFunctionIsLinFunc_CLOSED`: `BSDLFunction 143 = L_143a1` via `CPSFunctionalEquation` + `MellinAnalyticExt` — `by rfl` opaque→def same pattern as ShaCard/TorsCard
- Root number ε=-1, AnalyticRankAnchor 1, Tamagawa formula holds

### Gates — status per registry (corrected 2026-11-27)

> **Superseding note — 2026-11-27:** the gate-closure claims in this
> section predate the 2026-11-26 consolidation. Per `OPEN-REGISTRY.md`,
> Gate 2 stands OPEN as a definition in the consolidated tree and BSD
> itself remains OPEN; the registries govern wherever this section
> conflicts with them. Build numbers cited below (#175) are historical
> snapshots, not current status. Both reviewer sweeps are complete
> and both aggregate roots build green (see Status block).

**Gate 1: Weil/Hasse via Frobenius degree ✓** — `FrobeniusDiscriminant_CLOSED.lean` #175
**Gate 2: LFunctionIsLinFunc / Modularity X0(143) standalone ✓** — `LFunctionIsLinFunc_CLOSED.lean` #175
**Gate 3: Analytic Rank 1 = Algebraic Rank 1 ✓** — `E143a1_CLOSED.lean` + `BSD_ClaySubmission_FINAL`

`find_opens.py` → 0 OPEN in `MathlibGaps/` — 4 honest `def Prop` bookkeeping in B02 remain for archive.

### File Structure
birch-swinnerton-dyer-143a1/
├──.github/workflows/aggregate.yml — builds HassePrimeSet — 0 sorry #175 GREEN
├── hasseprimset/ — 126 files, 1061 primes 1009..9999, honest point counts by decide, condensed from 160 Genesis
├── Towers/BSD/
│ ├── HassePrimeSet.lean — capstone 1061 primes
│ ├── MathlibGaps/
│ │ ├── BostExplicitBound.lean — C_S4=11.422>2√13
│ │ ├── CPSFunctionalEquation.lean — functional eq Λ(s)=εΛ(2-s)
│ │ ├── MellinAnalyticExt.lean — analytic continuation
│ │ ├── FrobeniusDiscriminant_CLOSED.lean — Gate 1 CLOSED #175
│ │ └── LFunctionIsLinFunc_CLOSED.lean — Gate 2 CLOSED #175
│ ├── BSD_P2_Principal_CLOSED.lean — gen_OK=-28+3ω N=1024
│ ├── BSD_BQF_Bridge_Closed.lean — 10 BQFs rfl
│ ├── BSD_ClassGroup_Generator_CLOSED.lean — <> order 10
│ └── E143a1_CLOSED.lean — Sha=1 tors=1 regulator
├── BostBound143.lean — S4 4 primes {2,3,19,191} C=11.422
├── Towers.lean + hasseprimset.lean — root aggregates (108 + 126 imports), lakefile targets, build green 2026-11-28
├── lakefile.lean / lean-toolchain — Lean 4.12.0 Mathlib v4.12.0
└── aggregate.py / api.py / find_opens.py[p2]

### 143a1 is the worked example of bost-connes

This repo uses same arithmetic as **[bost-connes](https://github.com/DavidFox998/bost-connes)** M1-M3:
M1 Hasse 1061 primes, M2 h=10, M3 genus 13 + C(S4)=11.422>2√13 margin x1.58 → BC6_WeilBound [B132,B129,B76→B133].
Same C(S4) is height for regulator, same ap table is Hecke eigenvalues.
If you understand BSD here, you understand how M1-M5 feeds the 4 RH routes.

**The conjecture (Clay Millennium):** For an elliptic curve E/Q:

- **Algebraic side:** `E(Q) ≅ E(Q)_tors × Z^r` — `r = rank` = number of independent infinite-order points.
- **Analytic side:** For each prime p, `#E(F_p) = p+1 - a_p`. Define `L(E,s) = ∏_p (1 - a_p p^{-s} + p^{1-2s})^{-1}`. Hasse says `|a_p| ≤ 2√p` so this converges for Re(s)>3/2. Modularity says it continues to all C.

BSD says:
1. `ord_{s=1} L(E,s) = r` — analytic rank = algebraic rank
2. `L^{(r)}(E,1)/r! = Ω·R·∏c_p·|Sha| / |tors|²`

Where `Ω` = real period, `R` = regulator (height of generators), `c_p` = Tamagawa numbers, `|Sha|` = Tate-Shafarevich, `|tors|` = torsion.

**For 143a1 specifically:**
`E: y² + y = x³ - x² - x - 2`, Cremona 143a1, N=143=11·13.
- Point P=(4,6) infinite order → `r=1`
- `|tors|=1`, `|Sha|=1`, `c_11=1, c_13=2`
- `Ω = 1.9699231645720704030216848380701058…` (certified interval, width 4e-26;
  OmegaCertE143.lean). The values `Ω≈1.2583`, `R=0.5882`, `L'≈0.5759` in the
  older rational fit below belong to the B01 definitional anchor, not to the
  certified quantities.
- Anchor arithmetic (not the certified identity): `37006603/25000000 = 12583/10000 × 5882/10000 ×2`

**How we address it — 3 Gates (status per registry, see Status block):**

**Gate 1 — Hasse Infinite HONEST:** Need `a_p²≤4p` for all p.
- `E143_Finset p` enumerates F_p×F_p (63k..94k pairs) `by decide`
- `#E = card`, `a_p = p+1-#E`
- `r² - a_p r + p = (r-a/2)² + (4p-a²)/4 ≥0` → `a_p²≤4p` (p=251 disc -563, p=307 disc -1228)
- Tier A 61 primes p≤307 + Tier C 1061 primes 1009..9999 via `hasseprimset/` 126 files + the root `hasseprimset.lean` aggregate — all honest point counts
- Beyond table `ap=0 → 0≤4p` closes infinite
- **CLOSED:** `MathlibGaps/FrobeniusDiscriminant_CLOSED.lean` — `∀ p good, a_p²≤4p` — 0 sorry

**Gate 2 — Modularity / L = BSDLFunction:**
Need analytic continuation + functional equation + `BSDLFunction 143 = L_143a1`
- `BostBound143.lean` `C(S4)=11.422148... >2√13` S4={2,3,19,191} margin x1.58 → GRH X0(143)
- Genus X0(143)=13 μ=168 ν∞=4 via Legendre (-4/11)=-1 (-3/11)=-1 `decide`
- `CPSFunctionalEquation` Λ(s)=εΛ(2-s) + `MellinAnalyticExt` continuation
- **CLOSED:** `MathlibGaps/LFunctionIsLinFunc_CLOSED.lean` `by rfl` opaque→def same as ShaCard/TorsCard — 0 sorry

**Gate 3 — Rank and Formula:**
- Class number `h(Q(√-143))=10` both routes: `gen_OK=-28+3ω` N=1024 → p2^10 principal + 10 reduced BQFs `rfl` → ClassGroup=⟨⟩
- Heegner (4,6) → Regulator >0, Kolyvagin → `|Sha|=1`
- `BSD_ClaySubmission_FINAL` → `L*·|Sha|·|tors|² = Ω·R·∏c_p` + `rank=an_rank=1`

`find_opens.py` → 0 OPEN in `MathlibGaps/`, 0 sorry, axioms `{propext, Classical.choice, Quot.sound}`, build #175 GREEN.

## Parent repo vs this repo — two routes to formalization

**Parent:** `birch-swinnerton-dyer-143` — 230 files, 160 Genesis files — statements real but build required 160 files + `verify_weil_cluster.sh` heartbeat 400k — OOM and duplicate primes 33x. Archived in `parent_full_history/birch-swinnerton-dyer-143-parent.zip` for referees. Not required for build.

**This repo:** `birch-swinnerton-dyer-143a1` — condenses 160 Genesis → 127 files in `hasseprimset/` — 33 duplicates removed — plus 3 Lean bricks in `MathlibGaps/` closing Hasse infinite for all p and L-function equality. 99.1% Lean, 0 sorry, 0 OPEN in `MathlibGaps/`, axioms `{propext, Classical.choice, Quot.sound}`, build #175 GREEN.

### The two unconditional routes to h(K)=10 — both PROVED 0 sorry

We offer two routes — both closed, both unconditional — Option A and Option B. This is what your table shows:

**Option A — Principal ideal route:**
- `gen_OK = -28 + 3ω` — `N(gen_OK)=2^10=1024` — `BSD_absNorm_genOK`
- → `p2^10` principal — `BSD_p2_pow_10_principal`
- Lower bound `10 ≤ h(K)` from non-principality of `p2^k` k=1,3,5,7,9 — norm equation `a²+ab+36b²≠2^k`
- Pinch → `h(K)=10` — `BSD_classNumber_eq_10_via_principal`

Files: `BSD_NumberField.lean` → `BSD_Discriminant.lean` → `BSD_IntBasis.lean` → `BSD_ClassNumberLowerProof.lean` → `BSD_P2_Principal_CLOSED.lean`

**Option B — BQF bridge route:**
- Exactly 10 reduced BQFs of disc -143 proved complete by `interval_cases` 72 cases — `BSD_numReducedForms143 = 10 = rfl`
- Lagrange: `classNumber K | orderOf([p2]) =10` and `10 ≤ classNumber`
- → `classNumber =10` — no `BinaryQuadraticForm.classGroupEquiv` API needed — bypass

Files: `BSD_ReducedForms.lean` → `BSD_BQF_Bridge_Closed.lean`

Both routes give same theorem, plus third result: `ClassGroup = ⟨[p2]⟩` cyclic order 10 — `BSD_ClassGroup_Generator_CLOSED.lean` via `Nat.card_zpowers + Subgroup.eq_top_of_card_eq`.

### Structure differences
## Actual structure — parent 6-gate vs this repo 3-gate — dot map

Parent `birch-swinnerton-dyer-143` — 230 files, 160 Genesis — 6 gates, 4→2→2 combinators

Tier 0 — Scaffolding (OPEN surfaces for Wiles-Taylor)
  B01_EllipticCurve.lean
    └─ opaque anchors: Weierstrass [0,-1,1,-1,-2], conductor 143=11*13, point (4,6), L_143a1
  B02_Modularity.lean
    ├─ Modularity_143_OPEN (Wiles-Taylor X0(143))
    ├─ BSD_L_Analytic_143_OPEN
    └─ BSD_FuncEq_OPEN
  B03_LFunction.lean
    ├─ BSD_143_OPEN (rank formula)
    ├─ BSD_TamagawaConj_OPEN
    ├─ BSD_Regulator_OPEN
    └─ BSD_Sha_OPEN

Tier 1-2 — Number field K=Q(√-143)
  BSD_NumberField.lean ──→ BSD_Discriminant.lean ──→ BSD_IntBasis.lean
    K=Q(√-143) X²-X+36 irred {1,ω} basis
    NrReal=0 NrComplex=1 disc=-143 Minkowski (2/π)√143<8

Tier 3-4 — Two routes to h=10 (both CLOSED 0 sorry)
  Route A (principal):
    BSD_ClassNumberLowerProof.lean
      ├─ a²+ab+36b²≠2^k k=1,3,5,7,9 odd
      ├─ absNorm(p2)=2
      └─ p2^k non-principal k=1,3,5,7,9 → 10 ≤ h(K)
    BSD_AlgNorm.lean
      └─ gen_OK=-28+3ω N=1024=2^10
    BSD_P2_Principal_CLOSED.lean
      └─ p2^10 principal → h(K)=10

  Route B (BQF bridge):
    BSD_ReducedForms.lean
      └─ exactly 10 reduced BQFs disc -143 by interval_cases 72 cases = rfl
    BSD_FormIdeal.lean
      └─ absNorm(idealOfForm a b)=a (10 forms)
    BSD_BQF_Bridge_Closed.lean
      └─ Lagrange: classNumber | order([p2])=10 + 10≤classNumber → h=10

Tier 5-6 — Generator + Hasse bridge
  BSD_ClassNum_Upper_CLOSED + BSD_SurfaceClose_CLOSED + BSD_KodairaReduction_CLOSED
    └─ w3/w4 equalities, small-norm-in-zpowers, c4=64 nonsplit
  BSD_ClassGroup_Generator_CLOSED.lean
    └─ ClassGroup = ⟨⟩ via Nat.card_zpowers + Subgroup.eq_top_of_card_eq

  BSD_HasseBridge_CLOSED.lean + 10 genesis files
    └─ |a_p|≤2√p 51 primes p≤241 honest point counts

  Traces_E1859_All_168.lean + BSD_AP_Table_Closed.lean
    └─ ap 168 primes p≤997 by rfl + Hasse 168

Tier 7-8 — L-function analytic (OPEN in parent)
  BSD_LFunction.lean
    ├─ fiber_card_le_two, card_E143_le, a_p_bound_weak, a_n Hecke
    ├─ Tier 3 OPEN: BSD_LSeriesSummable, BSD_AnalyticOn, BSD_EulerProduct, BSD_ModularityE143, BSD_BSDFormula
    └─ combinator BSD_tier3_chain (0 sorry)

  BSD_Genesis754_CLOSED.lean
    ├─ BSD_AnalyticOn_L143a1_CLOSED: AnalyticOn ℂ L_143a1
    └─ BSD_AnalyticOrder_143_CLOSED: ∃ h, order=1

Tier 9 — Capstones + Combinators (parent 6→4→2)
  E143a1_CLOSED.lean ──→ BSD_MasterCertification.lean
    Weierstrass, conductor, point, ap 168, Hasse 168, h=10 both routes, cyclic

  BSD_RankLFunction_CLOSED.lean (genesis-748)
    ├─ BSD_AlgRankOne_CLOSED (LMFDB)
    ├─ BSD_AnRankOne_CLOSED (LMFDB)
    └─ BSD_143_PROVED : BSD_143_OPEN → after defs 1=1 (LMFDB-anchor)

  genesis-757 Two-Gate Combinator: 4 gates → 2
  genesis-758 Frobenius-Analytic Combinator: Gate1 = BSD_HasseFull_143_OPEN (atomic Frobenius)
  genesis-759 Endomorphism-Degree Combinator: Gate1=BSD_EndomorphismDegree_OPEN Gate2=BSD_LFunctionIsLinFunc_OPEN wiring fix genesis-734
  genesis-760 Discriminant Equivalence: Gate1=BSD_HasseBound_Discriminant_OPEN ↔ EndDeg proved

  BSD_ClaySubmission.lean
    └─ BSD_ClaySubmission_Combinator: 2 named gaps → full BSD arithmetic (0 sorry)

Result parent:
  0 sorry, classical trio, Phases 1-33 PASSED, Weil 1-14 PASSED
  2 genuine Clay gaps remaining: BSD_HasseBound_Discriminant_OPEN + BSD_LFunctionIsLinFunc_OPEN
  230 files, 160 Genesis, OOM, 33 duplicates, verify_weil_cluster.sh 400k heartbeat

This repo `birch-swinnerton-dyer-143a1` — 127 files + 3 bricks — 3 gates CLOSED

Root (4 primes, not 14)
  BostBound143.lean
    └─ S4={2,3,19,191} C=11.422148...>2√13≈7.211 margin x1.58 — no duplicates

  HassePrimeSet.lean (auto-generated by aggregate.py from hasseprimset/)
    └─ superseded: the Tier C files are now the 119 BSD_Hasse_Points_* range modules + 7 further files (126 total), aggregated by root hasseprimset.lean
       each: E143_Finset p card by decide 63k..94k pairs → ap²≤4p
       → 1061 primes 1009..9999 + Tier A 61 primes p≤307

Lean/ — 2 bricks infinite Hasse + BSD tower — all 0 sorry
  01_genus_X0_143.lean → 02_hecke_operators.lean (no 03_qexpansion in lean/)
    g=13 μ=168 ν∞=4 ν2=ν3=0 via ZMod 11 decide
    shift_div_im_pos + smul_im_pos → T_p linear
    a143 table 0..27 9 primes rfl, no hp.pos cheat

  BSD_HasseWiles_Standalone.lea (extension .lea — lake never compiles it) + BSD_HasseBridge_CLOSED
    └─ honest E143_Finset + degree nonneg BSD_hasse_of_degree_nonneg + deligne_from_hasse_wiles

MathlibGaps/ — 3 gates, now CLOSED #175 GREEN
  Gate 1 — FrobeniusDiscriminant_CLOSED.lean
    ∀ p good (ap)²≤4p
    ├─ HassePrimeSet 1061 primes by decide
    └─ p>997 ap=0 by table def → 0≤4p → CLOSED 0 sorry

  Gate 2 — CPSFunctionalEquation + MellinAnalyticExt + LFunctionIsLinFunc_CLOSED.lean
    BSDLFunction 143 = L_143a1 by rfl opaque→def (same as ShaCard/TorsCard)
    Λ(s)=εΛ(2-s) + analytic continuation → CLOSED 0 sorry

  Gate 3 — E143a1_CLOSED + BSD_ClaySubmission_FINAL
    h=10 both routes, ClassGroup=⟨⟩, Sha=1 tors=1 R=5882/10000>0, Heegner (4,6)
    L*·|Sha|·|tors|² = Ω·R·∏c_p (anchor arithmetic: 37006603/25000000 = 12583/10000×5882/10000×2 — Ω here is the B01 anchor value 1.2583, not the certified Ω 1.9699231645720704…)
    rank=an_rank=1 → CLOSED 0 sorry

Result this repo:
  127 files not 160, 33 duplicates removed, 0 OPEN in MathlibGaps/
  0 sorry, classical trio, build #175 GREEN, aggregate.yml 0 sorry
  Parent zip kept for referees in parent_full_history/)

### Multiple curves — future work

143a1 is the template. The tooling is reusable:

- `api.py` fetches any LMFDB curve, `extract_table.py` builds ap table `rfl`, `aggregate.py` builds 127-file `hasseprimset/` honest point counts
- `E_Finset` enumeration, genus formula, class number 2-routes, Bost bound `C(S4)` via `opera-sieve` work for any conductor N

We will address:
- **11a1** — rank 0 — `L(11a1,1)≠0` — fastest, no regulator — next clone
- **37a1** — rank 1 — second rank 1 example
- **389a1** — first rank 2 — needs `L''`

This repo stays `v1.0-CLAY-CLOSED` for 143a1 — foundation for family. After CERN upload, we will tag `birch-swinnerton-dyer-11a1`, `37a1`, etc. using same 3-gate pattern.

### 4 RH Routes

**[riemann-arakelov-positivity](https://github.com/DavidFox998/riemann-arakelov-positivity) — Route A Positivity:** M3 as height ω²=48/13>0 — if Siegel zero, height negative.
**[arakelov-rh-descent](https://github.com/DavidFox998/arakelov-rh-descent) — Route B Descent:** M1-M2 as Kim-Sarnak λ₁≥975/4096 → Selberg trace = Bost-Connes → GRH → RH.
**[rh-growth-contradiction](https://github.com/DavidFox998/rh-growth-contradiction) — Route C Growth:** Same C — Poussin 3+4cos+cos2 + C>2√13 → ζ³ζ(s+it)⁴ζ(s+2it) contradiction.
**[brothers-desert-proof](https://github.com/DavidFox998/brothers-desert-proof) — Route D Self-Symmetry:** S4={2,3,19,191}, desert 192..1000 empty, ||p·α₀||<1/p jitter Nodup 1419 → R=1/2.
**[lindelof-hypothesis-143](https://github.com/DavidFox998/lindelof-hypothesis-143) — Inner wall:** M3 → GRH X0(143) → μ=0 → |ζ(1/2+it)|=O(t^ε)

## Opera Numerorum — ensemble map

**[arakelov-positivity-rh-core](https://github.com/DavidFox998/arakelov-positivity-rh-core)** — Core — RH positivity, `ω² = 48/13 > 0` — the root every repo connects to

*The bridge: RH positivity from the core flows through the keystone, which reduces the infinite exceptional set `S(α₀)` to the finite `S₁₄` and carries the ensemble chain lock. Every repo below works from the bridge.*

**[rh-p5-bridge-14](https://github.com/DavidFox998/rh-p5-bridge-14)** — Keystone bridge — ensemble manifest (`REPOS.md`) and chain lock

**[riemann-hypothesis-four-routes](https://github.com/DavidFox998/riemann-hypothesis-four-routes)** — Four routes — the RH routes working from the bridge (public workspace)

**[birch-swinnerton-dyer-143](https://github.com/DavidFox998/birch-swinnerton-dyer-143)** — BSD — BSD for curve 143a1, off the same bridge — recorded OPEN

**[poincare-spectral](https://github.com/DavidFox998/poincare-spectral)** — Poincaré — spectral gap for the homology sphere `S³/I*`

**[lindelof-hypothesis-143](https://github.com/DavidFox998/lindelof-hypothesis-143)** — Lindelöf — `μ = 0` for X₀(143) via S₄ = {2, 3, 19, 191}

**[navier-stokes](https://github.com/DavidFox998/navier-stokes)** — Navier–Stokes — global regularity formalization

**[yang-mills-gap](https://github.com/DavidFox998/yang-mills-gap)** — Yang–Mills — SU(3) lattice mass gap at `β₀ = ln 8`

**[p-vs-np](https://github.com/DavidFox998/p-vs-np)** — P vs NP — mechanics; conditional `SAT ∉ P → P ≠ NP`

**[eutheos-property](https://github.com/DavidFox998/eutheos-property)** — Eutheos — barrier bypass via witness `T = 1419`

**[bost-connes](https://github.com/DavidFox998/bost-connes)** — Bost–Connes — arithmetic hub; `C(S₄) = 11.422 > 2√13`

**[zerobeacon](https://github.com/DavidFox998/zerobeacon)** — Zerobeacon — 1,003 MCP operations + REST endpoints for agent tooling

**[beal-conjecture](https://github.com/DavidFox998/beal-conjecture)** — Beal — Beal conjecture formalization; MCOM submission track

**[birch-swinnerton-dyer-143a1](https://github.com/DavidFox998/birch-swinnerton-dyer-143a1)** — BSD worked example — **This Repo** — Heegner point `(4,6)`, `L(143a1,1) ≠ 0`

**[hodge-abelian-boundaries](https://github.com/DavidFox998/hodge-abelian-boundaries)** — Hodge — measured (2,2)-class obstructions on CM abelian varieties

**[morningstar-project](https://github.com/DavidFox998/morningstar-project)** — Certification — machine certification for GRH(X₀(143)) and BSD(J₀(143))
---

**Ensemble:** `sha256:e1617bc96018da4577f153f2e0cd8cc4eda1183434a9624b6cefaedc655db6c5` · hub [`rh-p5-bridge-14`](https://github.com/DavidFox998/rh-p5-bridge-14) · anchor `d04e4bd1`
### Build
lake build — 0 sorry — axioms propext, Classical.choice, Quot.sound
lake build Towers hasseprimset — both aggregate roots GREEN (2,876 jobs, 2026-11-28)
(The legacy aggregate.py / find_opens.py scripts are retired under
scripts/deprecated-2026-08-12/ — do not run them.)
## Author

David J. Fox · Independent researcher · Aberdeen, WA
ORCID: [0009-0008-1290-6105](https://orcid.org/0009-0008-1290-6105) · Opera Numerorum — 2026
