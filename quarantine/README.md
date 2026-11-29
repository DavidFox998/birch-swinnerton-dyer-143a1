## Status — 2026-11-27 (read first)

- **Toolchain:** Lean 4.12.0 / Mathlib v4.12.0 throughout. No 4.35 migration has started; there is no 4.35 toolchain on the build machine.
- **main:** `origin/main` = `14f39936c0c21bbc89492a074a798c1e2fa87d2a` — the 2026-11-26 consolidation (quarantine + registries) is merged and pushed.
- **Strengthened tree:** the class-number strengthening (h(ℚ(√−143)) = 10 unconditional, classical-trio axioms only, verified locally 2026-11-26) is UNCOMMITTED working-tree state — it has no SHA yet. A reviewer sweep of all 260 build-scope modules is in flight (68 logged at first check: 34 PASS / 34 FAIL); the census of the remainder runs on a rented machine while the known defects are fixed first (David's reorder, 2026-11-27), then the tree is pushed on a branch for review. None of it is merged or submitted.
- **Table machinery:** the a_p table generator is in `table-machinery/` on branch `table-machinery-v1` (commit `80696772a1446719acb1cedf79f376eafbc7f402`), NOT merged to main.
- **p4-p5 follow-up** (missing-primes drift): DEFERRED — parked outside this repo in the consolidation workspace (`docs/followups/missing-primes-p4-p5-drift.md`); it resumes only after the MathDB submission is recorded.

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
