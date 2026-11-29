## Status — 2026-11-28 (read first)

- **Toolchain:** Lean 4.12.0 / Mathlib v4.12.0 throughout. No 4.35 migration has started; there is no 4.35 toolchain on the build machine.
- **main:** `origin/main` = `14f39936c0c21bbc89492a074a798c1e2fa87d2a` — the 2026-11-26 consolidation (quarantine + registries) is merged and pushed. Nothing since has merged to main.
- **Strengthened tree:** branch `formalize-e1-bounds` — the class-number strengthening (h(ℚ(√−143)) = 10 unconditional, classical-trio axioms only) plus the full defect-fix program. Reviewer sweeps COMPLETE: sweep 1 — 301 modules, 239 PASS / 62 FAIL, every defect dispositioned (Batches 1–6 + the E143a1 integration); sweep 2 on the strengthened tree — 274 modules, 273 PASS, 1 harness artifact, 0 real failures. Both aggregate roots build green through the lakefile's own targets: `lake build Towers hasseprimset` exit 0 (root `Towers.lean` 108 imports, root `hasseprimset.lean` 126 imports, 2,876 jobs, verified 2026-11-28). Quarantine holds 47 Lean files, each with its reason logged in `quarantine/README.md`.
- **Balance-sheet labels stand:** rank E(ℚ) = 1 is CONDITIONAL ON CITED GZ + KOLYVAGIN; the full-lattice regulator (row 11b) and Sha (row 12) are UNMEASURED. BSD itself remains OPEN; Gate 2 stands as an OPEN definition, and the OPEN surfaces are named in the registries.
- **Citations:** census DOI `10.5281/zenodo.24616194` (version `bsd-census-2026-11-27`; cites the census tree only). E1 certificate DOI `10.5281/zenodo.24634723`. Table machinery DOI `10.5281/zenodo.24613469`. Strengthened-tree DOI: pending — gated behind the all-branch merge and the README honesty audit.
- **Table machinery:** the a_p table generator is in `table-machinery/` on branch `table-machinery-v1` (tag `table-machinery-v1.0.0`, commit `e016a657`), NOT merged to main.
- **p4-p5 follow-up** (missing-primes drift): DEFERRED — parked outside this repo in the consolidation workspace (`docs/followups/missing-primes-p4-p5-drift.md`); it resumes only after the MathDB submission is recorded. (Submission packet assembled 2026-11-28; not yet filed.)

---

# quarantine/

Files removed from the build scope by the 2026-11-26 consolidation,
kept for the record. Nothing here is imported by the build, and CI
guards against these files being imported or their contents returning
to the tree.

- `BSD_Frobenius_Certificate.lean` (from Towers/BSD/) — quarantined
  as superseded duplicate (E143a1 integration, David's sign-off
  2026-11-28): it and `BSD_Frobenius_Certificate_Clean` both define
  `BSD_FrobeniusDegreeNonneg_OPEN`, a def-level collision that
  breaks any environment importing both the class-number cluster
  and the Hasse cluster (the E143a1 capstone needs both). Its only
  two importers (BSD_HasseBridge_CLOSED, BSD_KolyvaginPath) were
  repointed to the Clean cert and rebuild exit=0; its 7 unique
  names are used by neither importer. Do not re-import it.
- `BSD_EndDeg_Combinator_Closed.lean` (from lean/) — quarantined as
  blocked (reviewer-sweep Batch 6, David's sign-off 2026-11-28): it
  uses `BSD_FrobeniusAnalytic_Combinator`, the sole theorem of the
  quarantined `BSD_BSD_FrobeniusAnalytic_Combinator.lean` in this
  folder, and importing quarantined content back is barred.
- `BSD_EndDeg_DiscBound_Closed.lean` (from lean/) — quarantined as
  blocked (Batch 6, 2026-11-28): imports the Combinator above and
  uses its `BSD_Genesis759_Combinator`; blocked by the same chain.
- `BSD_ClaySubmission.lean` (from lean/) — quarantined as blocked
  (Batch 6, 2026-11-28): imports DiscBound above and uses 6 of its
  names; blocked by the same chain.
- `BSD_Master_Equations.lean` (from lean/) — quarantined as orphaned
  (Batch 6, 2026-11-28): its only unknown identifier in 360 lines is
  `BSD_ClayComplete`, a theorem living only in birch-143's
  `BSD_Genesis895_CLOSED`, never ported into this tree. Porting
  Genesis895 is its own project; do not invent the theorem locally.
- `BSD_Assessed_Batch3.lean` — quarantined as blocked
  (reviewer-sweep Batch 5, David's sign-off 2026-11-28): after the
  same import restoration that fixed Assessed Batches 1–2, its only
  remaining errors are the 3 stub props `BSD_LeadingCoeff_OPEN`,
  `BSD_Tamagawa_OPEN`, `BSD_TierC_Complete`, defined only in
  birch-143's unported Genesis777/782. Same family as
  `BSD_SHA_Tamagawa_Closed` / `BSD_TierC_Certificate` below. It has
  no lakefile lib — do not add one while it is quarantined.
- `BSD_VanishingOrder_Kolyvagin_Closed.lean` — quarantined as
  duplicate (reviewer-sweep Batch 4, David's sign-off 2026-11-28):
  verbatim extract of `BSD_Genesis751_CLOSED`, in the tree and
  passing; it declares exactly the same 5 names. Do not apply.
- `BSD_SHA_Tamagawa_Closed.lean` — quarantined as orphaned stub
  certificate (Batch 4, David's sign-off 2026-11-28): its 12
  theorems are `X_CLOSED : X_OPEN := trivial` closers whose target
  OPEN props are defined only in birch-143's `BSD_Genesis777_CLOSED`,
  never ported into this tree; no in-tree module imports it. Not
  fixable by restoration — porting Genesis777 is its own project.
- `BSD_TierC_Certificate.lean` — quarantined as orphaned stub
  certificate (Batch 4, David's sign-off 2026-11-28): its single
  theorem closes `BSD_TierC_Complete`, defined only in birch-143's
  `BSD_Genesis782_CLOSED`, never ported into this tree; nothing
  references it. Same disposition as `BSD_SHA_Tamagawa_Closed`.
- `BSD_Kolyvagin_Capstone_Closed.lean` — quarantined as duplicate
  (reviewer-sweep Batch 3, David's sign-off 2026-11-28): verbatim
  extract of `BSD_Genesis749_CLOSED`, which is in the tree and
  passing; importing both errors "environment already contains
  'Towers.BSD.BSD_KolyvaginPath_gap_count_v2._cstage1'". Do not apply.
- `BSD_SubGateChain.lean` — quarantined as blocked (Batch 3, David's
  sign-off 2026-11-28): it needs `BSD_ClayCompliance_6gate`, defined
  only in the quarantined `BSD_Clay_6gate_CLOSED.lean` in this folder,
  and importing quarantined content back into the tree is barred.
  Quarantined alongside its dependency.
- STANDING WARNING (Batch 3 apply, 2026-11-28; behavior verified by
  direct test): `BSD_OrderOf_CLOSED` and
  `BSD_TorsionBound_P2P5_Closed` both declare
  `BSD_orderOf_p2_CLOSED` — same statement, different proofs.
  Verified on this toolchain: a single environment importing both
  builds fine (exit=0) and the name silently resolves to the
  FIRST-imported module's proof. Same statement either way, so no
  soundness issue — but proof provenance is import-order-dependent.
  Prefer importing only one of the two.
- `BSD_Rank_Closed.lean` — quarantined as duplicate, collision proved,
  Genesis752 already passing. Verbatim extract of
  `BSD_Genesis752_CLOSED` (reviewer-sweep Batch 2, David's sign-off
  2026-11-28): with its namespace restored it declares the same names
  (`Towers.BSD.BSD_LFunctionZero_CLOSED`, …,
  `BSD_Genesis752_gap_count`), and an environment importing both errors
  on the collision. Zero new theorems; do not re-apply.
- `BSD_Frobenius_Certificate_SORRY.lean` — held the tree's one genuine
  `sorry` (the ∀p Hasse bound). Quarantined, not discharged; the Hasse
  bound in the current tree stands on the table audit and the
  Frobenius-certificate bridge, not on this file.
- `hassewiles.lean`, `B02_stub_fragment.lean` — carried a_p tables that
  disagree with the curve equation. Wrong tables; never import. (The
  verified table is generated from the equation by `table-machinery/`.)
- `BSD_L143a1_BSDLFunction_ID_PROVED.lean` — the Gate-2 "impostor":
  its proof term was an `rfl` self-identity against a stub. Gate 2 is
  defined exactly once in the tree, as OPEN, in
  `Towers/BSD/BSD_AnalyticCapstone.lean`.
- `C02_Modularity_X0_143_Standalone_OPEN.lean` — OPEN surface removed
  from build scope in the consolidation.

## Added 2026-11-27 — reviewer fix pass (headless extracts that never compiled in this tree)

Fourteen files from `Towers/BSD/`, each a "ported closed theorems"
extract that fails within its first lines and is imported by no build
module. First error in this tree given for each; full record in the
consolidation workspace (`FIX-LOG.md`, `REVIEWER-FIX-QUEUE.md`).

- `BSD_BSD_AnalyticOn_L143a1.lean` — 3:39 function expected at.
- `BSD_BSD_FourGateCombinator.lean` — 9:5 failed to synthesize.
- `BSD_BSD_FrobeniusAnalytic_Combinator.lean` — 12:5 failed to
  synthesize. (Its only importer is the standalone script
  `lean/BSD_EndDeg_Combinator_Closed.lean`, broken by this dependency
  either way.)
- `BSD_BSD_FuncEq.lean` — 4:2 invalid constructor ⟨...⟩.
- `BSD_BSD_GrossZagier_LMFDB.lean` — 4:11 unknown identifier
  `BSD_AnalyticRankOne_CLOSED`, which is defined nowhere in either repo.
- `BSD_BSD_GrossZagier_v2.lean` — 27:5 unknown tactic.
- `BSD_BSD_L143a1_zero_at_one.lean` — 5:3 unknown tactic.
- `BSD_BSD_Ramanujan_from_Discriminant.lean` — 9:53 unknown tactic.
- `BSD_BSD_TwoGateCombinator.lean` — 10:5 failed to synthesize.
- `BSD_BSD_VanishingOrder_143_Genuine.lean` — 4:43 type mismatch.
- `BSD_ArakelovHeight_Closed.lean` — 5:56 unknown tactic; no 143
  counterpart.
- `BSD_EulerProduct_Closed.lean` — 6:25 unknown tactic; no 143
  counterpart. (The proved Euler product lives in
  `Towers/BSD/MathlibGaps/LFunction143a1.lean`.)
- `BSD_GrossZagier_Closed.lean` — 5:3 unknown tactic; no 143 counterpart.
- `BSD_Frobenius_Isogeny_Degree_Hasse_143a1_CLOSED.lean` — imports a
  module that does not exist. This one is NOT a dead extract: it is the
  curve-side front end of the batch-155 route (deg(a − b·Frob) ≥ 0 ⇒
  Hasse), waiting on the unbuilt End(E) layer — the open props
  `FrobNormDeg_143_OPEN` and `HasseBound_143a1_OPEN`. Quarantined until
  that layer exists; do not read its presence here as a verdict on the
  route.

## Added 2026-11-27 — the Clay pair (David's decision)

- `BSD_Clay_Certificate.lean`, `BSD_Clay_6gate_CLOSED.lean` — moved
  verbatim. Per-file note: "Depends on TheoremaAureum Arakelov
  machinery in RH repos (Towers.RH.Chain...), not present in this
  tree. 6gate downstream of Clay_Certificate. Submission does not
  need Clay-compliance combinator. BSD remains OPEN per registries.
  Deferred dependency, not a dead end." Nothing else in the tree
  imports either file (verified by grep before the move).

What this folder does NOT claim: that anything here is proved,
buildable, or safe to import. It is a record of what was removed and
why.
- BSD_Genesis763_CLOSED.lean (from Towers/BSD/) — DUPLICATE of the
  251-307 Hasse points range files: 51 of its 53 declared BSD_*
  theorem names are also declared in
  hasseprimset/BSD_Hasse_Points_251_307 (9 also in
  Towers/BSD/BSD_Hasse_Points_251_263); the duplication collided at
  aggregate import (BSD_E143_card_p257 artifact, BSD_Hasse_OPEN_p257).
  Quarantined 2026-11-28 on David's ruling (aggregate collision
  round 2). Sole live dependent was BSD_Genesis764_CLOSED via
  BSD_Genesis763_Combinator (a one-line projection of
  BSD_Genesis762_Combinator); 764 was repointed to the Genesis762
  projection directly (scratch-verified exit=0, trio-only) before
  this move. The file's other unique name,
  BSD_E143_card_p307_genesis763 (Round 1 rename), had no dependent.
- BSD_Genesis764_CLOSED.lean through BSD_Genesis774_CLOSED.lean
  (11 files, from Towers/BSD/) — ZONE B range-duplicate rungs,
  quarantined as a block 2026-11-28 on David's pattern ruling
  (census: GENESIS-LADDER-MAP-2026-11-28.md). Each rung declares 53
  BSD_* names (774: 28) of which 52 duplicate exactly one
  hasseprimset range file (764->311_367, 765->373_431, 766->433_487,
  767->491_563, 768->569_617, 769->619_677, 770->683_751,
  771->757_823, 772->827_883, 773->887_967, 774->971_997); each
  rung's only unique name was its Combinator, a pure application of
  the previous rung's, taken only by the next rung. The chain's
  terminal consumer, BSD_Genesis775_CLOSED, was repointed to the
  composed Genesis762 projection (scratch-verified exit=0,
  trio-only) before the move; no live module imports any rung.
- BSD_Genesis737_CLOSED.lean (from Towers/BSD/) — DUPLICATE of
  Towers/BSD/BSD_Regulator_RealPeriod_Closed: all 5 of its theorems
  (BSD_RegulatorVal_pos_143, BSD_RealPeriod_pos_143,
  BSD_Regulator_CLOSED, BSD_Sha_OPEN_143_proved,
  BSD_TamagawaConj_CLOSED) are name-identical to the Regulator
  module's, in the same namespace Towers.BSD — a Certificate-species
  aggregate collision in waiting. Quarantined 2026-11-28 on David's
  pattern ruling. Sole importer BSD_Genesis757_CLOSED (which uses
  BSD_TamagawaConj_CLOSED + BSD_Regulator_CLOSED) was repointed to
  the Regulator module first — scratch-verified exit=0; the
  Regulator versions are the integration-verified trio-only ones.
- BSD_WeilDeligne_Closed.lean (from hasseprimset/) — DUPLICATE of
  Towers/BSD/BSD_Genesis775_CLOSED, quarantined 2026-11-28 on
  David's ruling. Measured: WeilDeligne declares 21 names, ALL 21
  also declared in Genesis775 with ZERO signature mismatches and
  ZERO WeilDeligne-only names — a strict subset duplicate (775's
  22nd name is its capstone combinator). The single-def fix
  (drop E143_Weierstrass, import 775) was scratch-tested first and
  failed with 20 "already declared" errors, which is what exposed
  the full duplication. Sole module dependent
  BSD_antisupersingular was repointed to import Genesis775 first
  (scratch-verified exit=0).
