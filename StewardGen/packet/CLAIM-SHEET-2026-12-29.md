# Claim sheet: Steward Count BSD, 2026-12-29 (build-out packet)

*Prepared by Claude (builder seat) for Talitha's check. Draft. Not minted, not sent.*

**Sources.** The previous sheet (CLAIM-SHEET-2026-12-28) was not reachable from this seat: it is in neither the Drive
program folder nor the repo. This sheet is therefore written fresh. It draws only on sources read in this build:
- the study STUDY-steward-bsd-build-2026-12-29-CORRECTED.pdf (sha256 `bef5b369…c7b3`), §9 and its Correction;
- the build-out command and its Amendments 1 and 2;
- the RECORDs and gate reports in the repo at branch `steward-count-bsd`.

Every line carries its type, and no type is upgraded.

## The three-mint set

| part | what it is | record |
|---|---|---|
| Proof | B-L5 assembly for 143a1, a conditional five-input assembly in Lean 4 (Schaefer 2-descent end state) | DOI **10.5281/zenodo.25775344** (tag `bsd-bl5-assembly-2026-12-28` → 48a9e6a) |
| Instrument | Ophanim BSD Comptometer V3, the live calculator | DOI **10.5281/zenodo.25775833** (bannerfix; supersedes 10.5281/zenodo.25775481); page of record `zenodo.25775833:index.html`, sha256 **`690192dda73fee3cd15258788aac088387cc94f0d5336b3a03a9f33fbcaaa6f5`**, live at ophanim.zerobeacon.ai |
| Steward count | this packet | not minted; stands for David's FIRE MINT |

## Claims, at measured type

| # | claim | type | where it stands |
|---|---|---|---|
| 1 | Hasse ledgers: #E(F_p) (affine) for the seven curves at every good prime 17 ≤ p ≤ 9973, 8,559 entries, each decided by the Lean kernel in its own module | **PROVED** per entry | Brick A, GATE PASS all seven (fleet) |
| 2 | Traces a_p = p − #affine at the same 8,559 entries, re-proved by an independent kernel recount per prime; the counts re-derived from them (`ledger_count_all`) | **PROVED** per entry | Brick B, GATE PASS all seven (fleet) |
| 3 | Symmetric-square conductor Q, computed in Lean as ∏ p^e over each curve's cited bad-prime records (`qComputed`, `q_computed_eq`) | **COMPUTED** in Lean from cited local inputs | Brick B Q amendment, GATE PASS (fleet) |
| 3a | 143a1, 11a1, 37a1, 389a1: Q derived from the banked N by the cited Steinberg rule, so Q = N² is an independent check | COMPUTED | 143a1: Q = 20,449 = 143² |
| 3b | 27a1, 32a1, 36a1: the additive Sym² exponents are CITED and are the ones the banked Q factors into. Here `q_computed_eq` checks that the cited inputs agree with each other and with N; it is not an independent derivation | COMPUTED (consistency); exponents **CITED** | open socket, below |
| 4 | Ranks: 143a1 rank 1; 11a1 rank 0; 37a1 rank 1; 389a1 rank 2; 27a1, 32a1, 36a1 rank 0 "in the demo record (ellrank) … no certificate claimed" | **CITED** | 143a1: house balance sheet (README.md:12 at 48a9e6a). Others: their D5 Rank rows (690192dd lines 6043, 6057, 6071, 6084, 6094, 6103). Brick C (RankBlock), pending gate. |
| 5 | Under 143a1's cited rank: the certificate's F₂ kernel is exactly {0, 65} (`BSD_localRows_kernel_Q`, BSD_SchaeferF2Assembly.lean:56 at 48a9e6a) | **PROVED** at the pin; recounted by Steward (B3-A2) | the descent framework that carries rank from it is CITED |
| 6 | B-L5 for 143a1: `BSD_BL5_assembly_Q`, conditional on five named inputs {SUnitGen, (hγ), (A10)-at-cut, (hα)-mem, (FINAL-11b)}, which are carried verbatim as inputs and never proved | **CITED** (as Brick 4 carries it; a Lean-checked conditional theorem at the pin) | concludes nothing about rank |
| 7 | Token map: 8,559 tokens, map hash `4454613918847101b3452395681619af964a8ea290ec575aaa867fbbd66ffa97`; a stranger's recount from the map alone agrees 8,559/8,559 | PROVED tokens; recount GATE PASS | token map gate |
| 8 | Capstones: one per curve, assembling claims 1–7 at these types; the only theorem is the assembly identity of landed results | assembly only | Brick D, pending gate |
| 9 | The instrument chain (counter, emitter, gate-runner, gate) reproduces these quantities for this curve set from the same pins, repeatably | — | §2 of the study |

**Never typed PROVED.**
- `BSD_Rank 143 = 1` (`BSD_AlgRankOne_CLOSED`, `BSD_ClayRank_Proved`) is stated over a placeholder definition,
  `if N = 143 then 1 else 0`. Under house rule G28 it is not a proof.
- No rank is typed PROVED, in any packet, at any grain.

**For Talitha's ruling, flagged, not changed here.** The corrected study keeps "Ш[2] = 0 for 143a1 remains PROVED
in-house". The pin tree has no Lean theorem stating Ш[2] = 0: the B-L5 and F₂-assembly headers both say "No
finiteness / Sel² = 0 / Ш[2] = 0 claim". The house balance sheet carries Ш[2] = 0 by the same certificate argument
as rank 1, with the descent framework cited. By Amendment 2's rule, this sheet does not type Ш[2] = 0 PROVED. It
lists it only as the balance sheet's claim, CITED.

## Named sockets

- **Additive exponents.** "Deriving the additive exponents from first principles (Tate/Kodaira type → Sym² exponent)
  inside Lean is a named open socket."
- **Analytic side.** Full BSD for each curve is a named open socket.
- **143a1.** Sha finiteness stays at its socket (K12), unclaimed. |Ш(E/ℚ)| < ∞ remains CONDITIONAL ON CITED GZ +
  KOLYVAGIN.
- **389a1.** The analytic equality at rank 2 is the world's open socket, not this program's.

## Fence

**No finiteness claim on BSD, anywhere.** BSD is not solved here, and the universal conjecture is not claimed.
