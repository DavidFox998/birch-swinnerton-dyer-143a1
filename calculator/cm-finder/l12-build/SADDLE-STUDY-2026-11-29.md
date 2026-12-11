# Saddle study — what the stage2b precheck bias actually is (2026-11-29)

Research only. No AFE run, no hull use. Opened on David's invitation after
Option B stopped at Gate 1 (precheck grid-vs-quad 3.11e-37 at X=1 n=1,
1.26e-33 at X=9 n=1, bar ≤1e-40; contours ±7/2, h = 0.2, grid range |t| ≤ 48).

## Verdict

There is no saddle in the discretization. The bias is a **finite-range
endpoint effect**: the kernel's t-tail is fat, so at the grid edge |t| = 48
the integrand is still ~1e-35 and the trapezoid sum's endpoint
(Euler–Maclaurin / periodization) terms are ~3e-37 — masquerading as a
discretization bias. Doubling the range at the fired parameters collapses
the error to the true w=0 pole term everywhere measured.

Correction to the gate-1 report: the "strip-growth saddle" label was wrong
as a mechanism. The Γ growth is real, but it acts by fattening the t-tail
(polynomial factor below), not through a strip saddle.

## The tail

Kernel integrand in t (w = c + it):

  |f(t)| ~ Q^{c/2} · |t/2|^{(4+3c)/2} · e^{-3π|t|/4} / (γ(2)·|w|)

The Γ factors decay only as e^{-3π|t|/4} in the imaginary direction, and
the polynomial |t|^{(4+3c)/2} with the Q^{c/2}/γ(2) prefactor (~1e12 at
c = 3.5) keeps |f(48)| ~ 1e-35. The naive e^{-3π|t|/2} tail estimate used
when the contours were chosen was wrong on both the exponent and the
prefactor.

## Error model (measured)

E(c, h, R) ≈ pole term e^{-2πc/h}  +  endpoint term ~ (h²/12)·|f′(R)|
family, with |f(R)| ∝ Q^{c/2} · R^{(4+3c)/2} · e^{-3πR/4}.

- Pole term exact where it dominates: c=2.5 gives 7.77e-35 at h=0.2
  (e^{-78.5} = 7.7e-35) and 5.16e-28 at h=0.25 in production; at R=96 it is
  the measured error at c=3.5 (1.77e-48) and at c=4.5 (4.01e-62 ≈ e^{-141}).
- Endpoint term explains the rest: the c-minimum near c ≈ 3.0 is the
  crossover (pole term falls, endpoint term rises ~e^{8–10 per unit c} —
  the tail's c-dependence (ln Q)/2 + (3/2)ln(R/2) ≈ 9.7 at R=48);
  err_S ≈ 2e-35 constant across n = 2…1000 (endpoint values carry the
  (X/n)^c factor); the X=9 amplification (1.26e-33 at n=1) is the same
  term at (X/n)^c = 2187×.
- Production was never materially contaminated: at (c=2.5, R=40) the
  endpoint term is ~5e-30 in the kernel (~1e-29 in L), under the pole
  term 5.16e-28 and far under the 6.22e-27 hull.
- The h-scaling of the endpoint family (h^{~1.5} at c=3.5, h^{~0.8} at
  c=4.5) is consistent with an endpoint series mixing jump (h¹) and
  derivative (h²) terms; the mixture was not fully resolved. Secondary —
  the range result is decisive.

## Measurements (grid-vs-quad, dps 110, main kernel)

Range test, c=3.5, h=0.2, X=1, n=1:  R=48 → 3.11e-37;  R=96 → 1.77e-48.
R=96 confirmations: X=9 n=1 → 1.77e-48 (was 1.26e-33); X=9 n=7 → 1.77e-48
(was 1.28e-37); X=1 n=1 c=4.5 → 4.01e-62 (was 1.12e-33).
c-scan at R=48, h=0.2, n=1: 2.75 → 3.19e-38; 3.0 → 8.78e-39;
3.25 → 1.36e-38; 3.5 → 3.11e-37; 3.75 → 4.66e-36; 4.0 → 4.17e-35;
4.5 → 1.12e-33; 5.0 → 7.04e-32.
n-scan at R=48 (err_S): 2 → 2.35e-35; 3 → 2.05e-35; 5 → 2.34e-35;
20 → 2.0e-35; 50 → 1.95e-35; 200 → 8.51e-36; 1000 → 2.12e-35.

## What a tail-aware kernel looks like (research output, not a run)

- The control dimension is **range**, not h or c: R=96 at (c=±7/2, h=0.2)
  measures ≤1.77e-48 at every tested point — under the 1e-40 bar with
  ~8 orders to spare — at ×2 grid cost (961 vs 481 points), not the ×45
  the h-route would have cost.
- A rigorous version carries the t-tail as a bounded line in the hull
  budget: ∫_{|t|>R} |f| dt under the majorant above, boundable with the
  same machinery as the n-sum tails. The endpoint term then never enters
  the hull unaccounted.
- Quad remains a diagnostic only (David's ruling stands): every number
  above uses quad solely to expose the grid's error.

Option B stays stopped and spent. L12 stays INCONCLUSIVE. Whether this
becomes a scoped build is David's call, on a new order.
