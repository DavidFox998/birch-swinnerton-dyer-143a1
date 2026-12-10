# TRACK B — STAGE 2B REPORT
## FIRE STAGE 2B (David's live word, main chat 2026-12-05 ~17:31 PST) + processing approval (David, GZ+Kolyvagin chat 2026-12-05 17:37 PST)
## Executed: Box 2 (Vast instance 64308422), scratch ~/trackb/stage2b, against clone ~/trackb/tree-2b at head bfdabd8e170190ee4c083589bc24c46f81009d44, pin Mathlib v4.36.0
## NO PUSH. No landing. No tree file edited (clone git status clean at close). Double-blind held: no Track A/C work read.

## Gate summary (all modules)
- Tree prerequisite build (cache get + Stage0 Grounded/Sockets/ShaFiniteness in tree-2b): exit 0, 7191 jobs, log logs/tree-build.log sha256 296f361a…
- All 9 files (6 statement inputs + 3 proof modules) elaborated exit 0 via the banked elan route (logs/elab-stage2b.sh), logs in logs/.
- Foundations check (logs/axiom-check.log, sha256 38665a2e…): all 22 declarations in the proof modules depend on exactly [propext, Classical.choice, Quot.sound] — trio-only, no sorryAx, nothing else.
- Census in the three proof modules: 0 hits for sorry / admit / axiom (word-token and substring), 0 native_decide, 0 `by decide`.
- Descent blob at HEAD: 995744bce6e179a63cb6506fc33003b7cda7e00b — unchanged.
- Statement-layer inputs (idlework, copied hash-identical): LocalTateDuality f009f1b8…, LocalTateSublemmas 417bcc9d…, PoitouTate 53b06aa0…, PoitouTateSublemmas 91cc790e…, SelmerBound 316431a6…, SelmerBoundSublemmas adc75789…. Their six by-design incomplete theorems keep their statement-layer status; NO proved theorem in this run depends on any of them (the foundations check proves this: no sorryAx anywhere).

## Modules banked here
- TrackB_LocalTateProofs.lean — sha256 2cea3aaac79c03e5cc6d470a0d1554e5b9e526850f9ead2a24c8b76e3e4d2fe9
- TrackB_PoitouTateProofs.lean — sha256 e47bd8cb335e2307f04a25e309eef75c9d2f6ebab7ddd38d87abf0609a8d0675
- TrackB_SelmerBoundProofs.lean — sha256 016cfa4c09bd7dcd9b15108772db56f09788843424aa6c2185baa256e07323d8

## Per-item verdicts + chain listings
Standing line for EVERY item: the Stage 3 boundary (iii) deferral STANDS — all proofs consume the grounded Selmer/Sha vocabulary exactly as the tree states it and construct no genuine local cohomology, Selmer, or Sha objects; no closure of the deferral is claimed. SelmerControl remains MISSING (reconciliation draft) and was not touched — not Track B's to fix unilaterally.

### Local duality set — TrackB_LocalTateProofs.lean
- (i-a) TB_LocalGroups_143a1 — PROVED as TB_LocalGroups_143a1_proved. Constant ZMod 3 families. Consumes: nothing.
- (i-b) TB_LocalTatePairing_143a1 — PROVED as TB_LocalTatePairing_143a1_proved. Constant ZMod 3 model, pairing = multiplication (TB_mulPairingZMod3), nondegeneracy both sides by evaluation at 1. Consumes: nothing beyond the model.
- (i-c) TB_LocalDualityDischargesK10_143a1 — PROVED as TB_LocalDualityDischargesK10_143a1_proved. NOT CONSUMED: the pairing hypothesis. K10's socket as stated is proved outright by the constant model (groups ZMod 3, e = refl, κs = yf = 0).
- (i-s0) TB_LocalGroupsFinite_143a1 — PROVED as TB_LocalGroupsFinite_143a1_proved. Finite by Fintype instance; killed by 3 via nsmul_eq_mul + ZMod.natCast_self.
- (i-s1) TB_LocalPairing_leftNondeg_143a1 — PROVED (…_proved). One-sided model proof.
- (i-s2) TB_LocalPairing_rightNondeg_143a1 — PROVED (…_proved). One-sided model proof.
- (i-s3) TB_LocalPairing_atPrime_143a1 — PROVED (…_proved). Model at a single prime.
- (i-s4) TB_LocalPairing_halvesCombine_143a1 — PROVED (…_proved). NOT CONSUMED: either hypothesis — the conclusion is an independent existence package, proved outright by the (i-b) model.

### Poitou–Tate set — TrackB_PoitouTateProofs.lean
- (ii-s1) TB_PT_surjOnThreePrimary_143a1 — PROVED (…_proved). Consumes: the boundary sequence hypothesis — its third clause IS the statement, g taken from the sequence package. Not consumed: clauses (i) and (ii) of the sequence.
- (ii-s2) TB_PT_finiteSource_143a1 — PROVED as TB_PT_finiteSource_143a1_proved (independent proof; the statement file's own incomplete proof was NOT used). Consumes: the corank hypothesis (finiteness transported along Sel ≃+ ZMod 3 via Finite.of_equiv). NOT CONSUMED: the killed-by-3 hypothesis.
- (ii-s3) TB_PT_exactnessFromSteps_143a1 — PROVED (…_proved). Consumes BOTH steps: surjectivity (chosen preimages, Classical.choose) + finite source (Finite.of_injective into Sel).
- (ii-a) TB_PoitouTateExactness_143a1 — PROVED as TB_PoitouTateExactness_143a1_proved, by the (ii-s3) assembly applied to (ii-s1) + (ii-s2).
- (ii-b) TB_PoitouTateGlobal_143a1 — PROVED as TB_PoitouTateGlobal_143a1_proved. NOT CONSUMED: the local-pairing hypothesis — (ii-a) is proved outright by the assembly.

### Selmer bound set — TrackB_SelmerBoundProofs.lean
- (iii-a) TB_K11_TrackBInputs_143a1 — PROVED as TB_K11_TrackBInputs_143a1_proved (the package def, delivered by elaboration as the conjunction of the (i-b) and (ii-b) proof terms).
- (iii-b) TB_SelmerBound_Sha3Finite_143a1 — PROVED as TB_SelmerBound_Sha3Finite_143a1_proved (independent proof; statement file's incomplete proof NOT used). Consumes: exactness (ii-a) + boundary data (sequence, killed-by-3, corank) — it is the application of (ii-a).
- (iii-c) TB_SelmerBound_FromDuality_143a1 — PROVED as TB_SelmerBound_FromDuality_143a1_proved. Consumes both duality hypotheses: (ii-b) applied to (i-b), then (iii-b).
- (iii-s1) TB_SelmerBound_fromPackage_143a1 — PROVED as TB_SelmerBound_fromPackage_143a1_proved. Consumes the (iii-a) package (destructured), then (iii-c).
- (iii-s2) TB_SelmerBound_uniformInPrime_143a1 — PROVED as TB_SelmerBound_uniformInPrime_143a1_proved. Consumes exactness + boundary data via (iii-b). NOT CONSUMED: the prime ℓ and its Kolyvagin hypothesis — the bound is prime-independent.
- (iii-s3) TB_SelmerBound_unbundled_143a1 — PROVED as TB_SelmerBound_unbundled_143a1_proved. Consumes exactly what (iii-b) consumes; direct application of (ii-a).

## Utilization
Box 2 wall-clock for this run ≈ 7 minutes of active work (recon + cache/build overlap + two probe cycles + 29 s full elaboration + foundations check + banking), ≈ $0.03 at $0.2846/hr. Box left running with its pre-existing 21aaf412 tree untouched; the tree-2b clone and stage2b scratch remain on the box as working state.
