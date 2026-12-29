# Steward Count BSD — Brick 4 (capstone): B-L5 read over the ledger (E = 143a1)

**Custody.** Repo pin `steward-pin-48a9e6a` @ `138c826d`. The PINS Brick 4 addendum, written before any code,
hashes the four cited files. HYPOTHESES-VERBATIM.txt is lines 96–111 of
`Towers/BSD/BSD_SchaeferBL5Assembly.lean`, byte for byte. gate.sh re-extracts those lines from the tree
and compares them with `cmp`. A tampered copy was caught in the builder's control run.

## The five B-L5 hypotheses: carried as named INPUTS, verbatim, never as counts or results (G28)

| input | house binder | statement at the pin | status here |
|---|---|---|---|
| SUnitGen | `hS : BSD_SchaeferSUnitGen_Q` | BSD_SchaeferSUnitGen.lean:4161 (PARI `bnfcertify` data, per the house docstring) | INPUT, not proved |
| (hγ) | `hγ` | BSD_SchaeferBL5Assembly.lean:97–102 | INPUT, not proved |
| (A10)-at-cut | `hA10 : BSD_A10AtCut_Q` | BSD_SchaeferA10AtCut.lean:74 | INPUT, not proved |
| (hα)-mem | `hαmem` | BSD_SchaeferBL5Assembly.lean:104–110 | INPUT, not proved |
| (FINAL-11b) | `hFIN : BSD_Final11b_Q` | BSD_SchaeferFinal11b.lean:51 | INPUT, not proved |

`BSD_BL5_assembly_Q` (BL5Assembly.lean:95) is **CITED**, with its house qualifier unchanged: *B-L5, conditional
on five named hypotheses.* Its conclusion has two parts:
- site 1: every 2-torsion Sha class lifts to continuous E[2] cohomology;
- site 2: LC-T ≤ LC-I.

## What Brick 4 recounts: the finite face the inputs touch

| id | object | value | type | steward theorem |
|---|---|---|---|---|
| B4-R1 | the (FINAL-11b) condition Λ\*_pin = 0, read on the 128 square-class vectors | holds exactly when e 1 = 0, on 128/128 | PROVED (the reading); the input itself is NOT proved | B4R1_final11b_reading |
| B4-R2 | the cert kernel against both coordinate conditions | {0, 65} has e 1 = 0 and e 3 = 0; the kernel recounted as {0, 65} | PROVED (a consistency check, not a proof of any input) | B4R2_kernel_meets_conditions |
| B4-R3 | masks 3 and 66 | e 1 = 1, so the reading excludes them; 65 has e 1 = 0 | PROVED | B4R3_masks_excluded |
| B4-N1 | non-vacuity | some vector has e 1 = 0 and e 3 = 1, so the two conditions read differently | PROVED | B4N1_conditions_independent |

## Claims, plain (from the house balance sheet; CITED, not recounted by Steward)

Source: README.md:12 and :16 at the pin.
- **143a1:** rank 1 and Ш[2] = 0 are PROVED by the 2-descent Selmer certificate. Its F₂ core is the cert kernel
  that Steward recounted in B3-A2; the descent framework is cited.
- **11a1:** rank 0, PROVED.
- **37a1:** rank 1, PROVED.
- **389a1:** rank 2, PROVED.

Never "BSD solved". **No finiteness claim on BSD, anywhere.** Sha finiteness stays at its socket (K12),
unclaimed.

**Failures filed: none.** Brick 1 (the Hasse primeset) had not landed in the repo at this brick and is not
consumed.
