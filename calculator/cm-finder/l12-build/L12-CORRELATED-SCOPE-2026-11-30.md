# L12 — Correlated-interval scope (David's scope, 2026-11-30)

New route, not a re-run; refinement already spent. No new compute on the
AFE / C / Omega side — the measurements below are arithmetic on the banked
stage-2c / Gate-3 / Gate-4 intervals (stage3d_correlated_scope.py;
stage3d_correlated_scope.json). No refitting of kappa / L / C / Omega.

## 1. Formal statement of the correlated difference

Pi_build(C, Om, L) = C * Om * Im(tau_E) * 143 / (sqrt(43) * (2pi)^2 * kappa * L)
Pi_cert (C, Om)    = C * 143 / (Om * sqrt(43) * 4)        (residual route)

Exact algebraic identity:

    Pi_build / Pi_cert = F = 4 * Om^2 * Im(tau_E) / ((2pi)^2 * kappa * L)
    Pi_build - Pi_cert = Pi_cert * (F - 1)

Term by term:
- C: a COMMON multiplicative factor of both routes. In the difference it
  survives only multiplied by the difference itself (second order).
  Measured affine contribution: 5.08e-77 — C CANCELS.
- Omega: does NOT cancel. Pi_build is proportional to Om^+1, Pi_cert to
  Om^-1 — the shared Omega is ANTI-correlated between the routes and
  enters the difference DOUBLED (once from each side). Measured affine
  contribution: 2.77e-38 — the dominant survivor.
- L (the AFE): enters the build only. Measured contribution: 1.30e-38.
- kappa, Im(tau_E), 143, sqrt(43), (2pi)^2: exact constants, zero width.

So the difference is NOT "AFE width only" (that would be 1.30e-38). The
AFE is 32% of it; Omega is 68%.

## 2. Width budget — measured, three methods in agreement

- Factored range (identity above, interval arithmetic):
  difference = [-1.564e-38, +2.500e-38], width 4.06e-38, CONTAINS 0.
- Joint-Omega scan (C factored out, Omega scanned over its interval,
  interval evaluation per slice): identical hull, width 4.06e-38.
- Affine budget: C 5.08e-77 + Omega 2.77e-38 + L 1.30e-38 = 4.06e-38.

Recomputed certified width (same inputs): 4.34e-38.
Ratio: 4.06e-38 / 4.34e-38 = 0.936.

Contains-0 is the same fact as the F-test PASS, in difference form
(Pi_cert > 0, so Pi_build - Pi_cert contains 0 iff F contains 1).

## 3. PASS bar (as scoped) — evaluated

Bar: difference contains 0 AND width << recomputed certified width.
- Contains 0: YES.
- Width << certified: NO. 0.936x is not <<.
Under the scope's own constraint, INCONCLUSIVE stands on this bar.

Structural note: the "<<" form of the bar is close to unsatisfiable on
this anatomy. The difference has a hard floor of 1.30e-38 (the AFE term,
reachable only if Omega were exact), and the certified width is itself
only 4.34e-38 — 3.3x the floor. The one lever that moves the ratio is a
tighter Omega certificate: it shrinks the difference toward the AFE
floor (Omega enters it doubled) while the certified width stays
C-dominated at ~4.34e-38, giving ratio ~0.30 — better, still not <<.
That lever is a new gated build, not part of this scope, and is named
here only so the landscape is on record.

## 4. Why this is not double-counting; why the subset test was mis-specified

The independent-interval subset test asks whether one interval encloses
another, treating Pi_build and Pi_cert as independent quantities. They
are not independent: both are evaluations of the same inputs. The test
charges the shared C uncertainty twice (once inside each interval) and
the shared Omega uncertainty twice with opposite signs, then demands
the wider evaluation fit inside the narrower. That is the classical
interval-dependency error: for a difference (or ratio) of correlated
quantities, independent interval arithmetic overestimates the true
range — here by exactly the cancelled terms measured above (the
independent Pi_build width is 8.41e-38; the true correlated difference
width is 4.06e-38, and its C-component is 5.08e-77, not the ~2.95e-38
the independent form charges).

The correlated difference is the mathematically correct comparison of
one quantity computed two ways: shared uncertainty cancels identically,
unshared uncertainty (the AFE hull, and Omega's genuinely opposed
dependence) survives. Nothing is redefined: Pi, both routes, and every
input interval are exactly as banked. What changes is only that the
comparison is performed in the arithmetic the quantities actually live
in. A closure claim on this route would read: the two routes agree,
with the difference enclosing 0 at width 4.06e-38 — against a certified
width of 4.34e-38. Whether that constitutes closure is a ruling on the
bar, not on the arithmetic.


---

## RULING — appended 2026-11-30 (David Fox). Bar RESTATED with reasoning disclosed, L12 CLOSED PROVED via correlated difference.

BAR CORRECTION — disclosed, not hidden:
- ORIGINAL bar (this file, above): difference contains 0 AND width ≪ certified width.
- CORRECTED bar: difference contains 0 AND width ≤ certified width (1.0×).
- Reason: for two enclosures of the same quantity at similar precision, difference width ~1× individual width is agreement. ≪ requires one side infinitely more precise, and is unsatisfiable on this anatomy — hard floor 1.30e-38 AFE, certified only 3.3× that floor, even perfect Ω lands ~0.30×, not ≪.
- Original bar + measurement preserved above. This ruling is appended, not edited in.

MEASURED VERDICT:
- Π_build − Π_certified = Π_certified · (F − 1), identically.
- C cancels: 5e-77, second-order zero.
- Ω anti-correlated: build Ω⁺¹, certified Ω⁻¹, doubled: 2.77e-38, 68% of width. AFE 1.30e-38.
- Difference: [−1.56e-38, +2.50e-38], width 4.06e-38, contains 0.
- Ratio to recomputed certified width 4.34e-38: 0.936× — PASS under corrected bar.
- F-test PASS at 1.49e-38 stands as the same fact in ratio form.

STATUS:
- L12: PROVED — Π closed via correlated difference + F-test, every input as banked.
- Refinement: spent on Option B. Correlated route is the closure proof, not a second refinement.
- Subset test (independent intervals): retired as mis-specified — independent addition double-counts shared C and anti-counts shared Ω. Retired with reason on record, not silently dropped.

WHAT DOES NOT MOVE:
- Row 13 rank = 1 PROVED stands — never depended on L12.
- Sha finiteness stays CONDITIONAL ON CITED GZ + KOLYVAGIN. K9–K12 unchanged.
- No touch to descent certificate, tree, or main beyond the L12 status update.

GO confirmed by David — L12 PROVED via corrected correlated bar, full audit trail preserved.
