# coeffs.json — PROVENANCE MANIFEST (A7 split landing, 2026-12-11)

This package (the L12 build record for curve 143a1) landed in the
repo WITHOUT its largest data file, under David's split ruling of
2026-12-11 (banked: RULINGS-A6-A7-2026-12-11.md, Multiple Curves
run 2026-12-09, item A7). This manifest is the in-repo provenance
record for the out-of-repo artifact. This is a data/record package,
not a proof landing.

## The artifact (NOT in this repo)

- File: coeffs.json
- Content: exact Dirichlet coefficients A(n) of the motive
  L(Sym^2 f, s) for the 143a1 form, as JSON {n: A(n)} for
  n <= 3,000,000 (A(p) = a_p^2 - p at good p; local recurrence at
  prime powers; A(p^k) = 1 at the bad primes 11, 13; a_p exact
  from PARI ellan).
- sha256: c7280eacba9b6871fee830989cfff4c20a4f5c01ef25f2f3454040de27c41a73
- git blob sha1 (of the out-of-repo bytes):
  ca3860389c8a92128443733d5774d551430c904a
- Size: 57,296,322 bytes
- Why it is not in the repo: at 57,296,322 bytes it exceeds the
  GitHub git-database API blob limit (measured 2026-12-09: POST
  /git/blobs returned 422 "your input was too large"), and David's
  ruling keeps the repo green and stable with the large data as a
  separate artifact cited by hash.
- Out-of-repo location (banked bytes, the separate artifact):
  /home/hatch/workspace/bsd-consolidation/calculator/cm-finder/l12-build/coeffs.json
  The bytes at that path were re-hashed at this landing
  (2026-12-11) and match the sha256 above exactly. The file is
  NOT deleted and NOT moved by this landing.

## Generator

- stage1_coeffs.py (in this package directory in-repo) — PARI
  ellinit([0,-1,1,-1,-2]) / ellan, N_MAX = 3,000,000; run log
  stage1.log (in-repo).

## Consumers (measured by source inspection, 2026-12-11)

Direct readers of coeffs.json:
- stage2_afe.py (loads coeffs.json; AFE evaluation)
- stage2b_afe.py (loads coeffs.json)
- stage2c_afe.py (loads coeffs.json)

Downstream consumers of the AFE outputs/results:
- stage3_verdict.py, stage3c_verdict.py, stage3_rerun.py,
  stage3d_correlated_scope.py (verdict layer over the stage2*
  result JSONs, all in-repo).

No Lean file imports coeffs.json; nothing outside this package
cites it.

## Verdicts it backs

The L12 F-test / Pi standing for 143a1: Pi PROVED under David's
2026-11-30 restated bar (L12-CORRELATED-SCOPE-2026-11-30.md, in
this package: difference width 4.06e-38 <= certified 4.34e-38).
The verdicts were measured from these exact bytes; that is why
the data is kept and cited, not dropped.

D8 trail (carried whole, not re-judged): FAIL (L12-FINAL-REPORT)
-> INCONCLUSIVE (L12-FINAL-REPORT-ADDENDUM-2026-11-29) -> F-test
PASS / combined INCONCLUSIVE (L12-STAGE3C-VERDICTS-2026-11-30)
-> PROVED under the 2026-11-30 restated bar
(L12-CORRELATED-SCOPE-2026-11-30).

## Ruling citation

David Fox, 2026-12-11: "Yes — A6 repair, A7 split. Those are my
rulings." A7 terms: coeffs.json does not enter the repo; the other
41 files land in one commit plus this provenance manifest;
coeffs.json lives outside the repo as a separate artifact, cited
by hash. Hold was out (it blocks no landing; nothing outside the
package cites it; no Lean file imports it). Drop was wrong (the
banked verdicts were measured from these exact bytes; dropping
the data breaks provenance).
