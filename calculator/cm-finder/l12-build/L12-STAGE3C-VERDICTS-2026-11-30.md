# L12 — Stage 3c verdicts (tail-aware AFE build) — 2026-11-30

Gate 2 completed 2026-11-30 08:51 PST (setting B result banked; the run took
five deaths by runtime restart, zero work lost — banking held every time).
Verdicts computed by stage3c_verdict.py; raw output in stage3c_verdict.json.
Inputs: stage2c L values (R = 96 kernel), Gate 3 C_new (CF-480), Gate 4
Omega v2 (compiled certificate). Nothing refit.

## Gates
- G2' — PASS. |L_A - L_B| = 1.6e-47 (bar <= 5e-37). Hull width 3.32e-39
  (bar <= 1e-36). Tails: A 1.66e-39, B 3.92e-40 (bar <= 1e-38/side);
  t-tail bounds <= 8e-80.
- G3' — FAIL as declared, anchor-limited. Hull midpoint vs PARI lfunsympow
  anchor (30 digits, block-extracted): rel diff 7.03e-19 vs the <= 1e-25 bar.
  The gap is the anchor's own accuracy (~5e-19 on this curve — same
  instrument species as the ellperiods disqualification in stage 3): the
  hull is rigorous at 3.3e-39 with two settings agreeing to 1.6e-47, and a
  200-bitprec lfun attempt returned garbage past 15 digits. Consistency
  holds to every digit PARI can stand behind; the 1e-25 form of the bar is
  not evaluable against PARI here. Consistency-only gate; the two verdicts
  do not depend on it.

## PRIMARY — F-test: PASS
F = 4*area / ((2pi)^2 * kappa * L), area = Omega_new^2 * Im(tau_E).
F interval [0.9999999999999999999999999999999999999943,
            1.0000000000000000000000000000000000000090],
width 1.49e-38 (bar <= 1e-35), CONTAINS 1.
The degree identity deg phi = 4 is confirmed at 1.5e-38 by the tail-aware
AFE + the v2 Omega certificate.

## SECONDARY — subset test: INCONCLUSIVE (overlap-only)
Pi_build  [2.725911944695308410712813167621942537152,
           2.725911944695308410712813167621942537236], width 8.41e-38.
Pi_cert recomputed at the same inputs
          [2.725911944695308410712813167621942537167,
           2.725911944695308410712813167621942537211], width 4.34e-38.
Centers agree to 4.68e-39. The build interval overlaps the certified
interval almost entirely but is ~2x wider (it carries the L-hull width the
residual route does not — the structural excess named in the width audit,
now at 1e-38 scale), so it is not a subset.

## Combined (declared rule: overlap-only on either = INCONCLUSIVE)
INCONCLUSIVE — the primary verdict PASSED; the secondary is overlap-only.
L12's status is David's to rule on this record. The value side is settled
far beyond the original closure: Pi centers agree to 4.68e-39 and the
F identity encloses 1 at 1.49e-38.
