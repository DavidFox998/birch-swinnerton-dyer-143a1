# L12 width audit + tightening plan (2026-11-29) — scope only, no build run

Target: build Π interval with width ≤ certified − 2.76e-26 =
8.10784e-22, tested against the ORIGINAL certified Π interval
(width 8.10811556448050375e-22). The certified interval is not
recomputed. Needed shaving off the build's C + Ω¹: ≥ 5.19e-26
(2.76e-26 offset allowance + 2.43e-26 AFE hull).

## 1. Decomposition of C's certified width (2.9295e-22), measured

C = L′(E,1)/ĥ(y_K) as a quotient of certified intervals
(L′ width 2.8127e-22; ĥ width 4.34e-67):

- from L′(E,1): 2.9295e-22 — **100.0% of C's width**
- from ĥ(y_K): 4.45e-67 — zero
- division enclosure residual: 1.45e-81 — zero

Dominant term: **L′(E,1), entirely.**

Inside L′ (run_analytic_143.py / analytic.py L_star, iv dps 80,
NCUT = 300, L-series tail bound ≤ 2.0e-66): the width is the
accumulated E1_iv enclosure width, measured 2.81e-22 at production
settings — and **one term dominates: n = 4 contributes 2.8e-22 of
the 2.81e-22** (x = αn ≈ 2.101, just above the series/CF dispatch
threshold x = 2, where the E1 continued fraction converges
slowest; production CF bracket uses 160 levels). Next terms:
n = 5: 2.3e-25; n = 7: 7.4e-30. L′'s width is a truncation-count
choice in the E1 continued fraction, not a machinery floor.

## 2. C: reachable precision (measured on the same machinery)

Raising only the E1 CF level count in E1_iv (same certified
brackets, same tails):

| CF levels | L′ width (measured) | C build width | Π contribution |
|---|---|---|---|
| 160 (production) | 2.81e-22 | 2.93e-22 | 8.108e-22 |
| 320 | 1.43e-31 | 1.49e-31 | 4.1e-31 |
| 480 | 1.03e-38 | 1.07e-38 | 3.0e-38 |
| 640 | 9.67e-45 | 1.01e-44 | 2.8e-44 |

Plan number: **CF levels 480 → C build width ≈ 1.1e-38**
(Π contribution ≈ 3e-38, effectively zero). Floors below this:
L-series tail 2.0e-66, iv rounding at dps 80 — both irrelevant
at 1e-38. Cost: E1 CF at 480 levels × 300 terms — minutes.

## 3. Ω: reachable precision

Certified Ω is a Lean interval trap (OmegaCertE143.lean: AGM
closed form + π by Archimedes tan half-angle recursion, 42
steps), width 4e-26, Π contribution 5.54e-26. Both recursions
converge geometrically, so the trap width is a step-count choice;
the sheet records prototype cross-checks (tanh-sinh, elliptic-K)
agreeing with the certified value to ~1e-41, so the value is
stable far below the trap width. Reachable certified width,
conservative: **1e-35** (nine orders tighter than current, six
orders inside the prototype agreement) → Ω¹ build contribution
≈ 1.4e-35, effectively zero. This is a Lean-certificate
extension (more trap steps) — a real build with its own gate,
not a parameter tweak. Even 1e-30 would contribute only 1.4e-30.

## 4. Totals (Π-scale widths)

Target: ≤ 8.10784e-22.

- **Ω-only** (C left at certified width): build = 8.10756e-22
  (C floor, measured) + ~0 (Ω¹ at 1e-35) + 2.43e-26 (AFE)
  = **8.10780e-22 ≤ target** — closes, by 3.6e-27. Knife-edge:
  spends Ω's whole 5.54e-26 and assumes the center offset stays
  at 1.38e-26 under re-enclosure.
- **Ω + C** (plan: Ω at 1e-35, L′ at CF 480): build ≈ 3e-38 +
  1.4e-35 + 2.43e-26 ≈ **2.43e-26 ≤ target** — closes with
  ~8.08e-22 of slack. Containment then needs only
  |center offset| ≤ ~4.04e-22 against the current 1.38e-26:
  four orders of headroom for center movement under tightening.

No shortfall in either scenario on width. The plan does both
tightenings (the Ω-only margin, 3.6e-27, is thinner than the
plausible center movement when intervals are re-enclosed).

## 5. PASS / FAIL for the tightening itself

- Each tightened interval must be a rigorous enclosure of the
  same quantity, by the same machinery and certificate pattern
  (L′: analytic.py interval arithmetic with its tail bound;
  Ω: the Lean trap certificate, extended).
- **Each new interval must be contained in the old certified
  interval (new ⊆ old).** No value moves outside its certified
  enclosure to buy width. A new interval poking outside the old
  one FAILS the tightening — one of the enclosures is wrong; stop.
- Widths at or below the plan numbers (L′ ≤ 1e-31 at CF 320,
  plan 480 → ~1e-38; Ω ≤ 1e-35).
- Final test unchanged: build Π (cancelled route; tightened C
  and Ω; AFE L hull as computed) against the ORIGINAL certified
  Π interval. PASS = containment; overlap-only = INCONCLUSIVE;
  disjoint = FAIL. The build center is measured in the run —
  the width budget is necessary, and in the Ω + C scenario the
  slack makes it sufficient with four orders to spare.

Open accounting item for David's ruling: whether this build
spends the one (unspent) refinement or stands as the separate
width-budget route named in the closure ruling.

## CORRECTION (David's ruling, 2026-11-29 10:27) — step 4's target was a category error

Step 4 above tested the tightened build against the ORIGINAL
certified interval. That slack is illusory: the certified
interval is derived from C and Ω, so tightening them tightens
the target by the same amount (recomputed certified at the
tightened inputs ≈ 1.4e-35; the tightened build is then nine
orders WIDER than its target). Steps 1–3 stand as measured.
Step 4's containment conclusion is withdrawn. Containment
counts only against the certified interval recomputed at the
same inputs; closing it requires the AFE width itself below
~1.4e-35. The tightening proposal is the refinement (unspent).
Successor scope: L12-AFE-1E-36-PLAN-2026-11-29.md (option B);
option A is closing L12 as INCONCLUSIVE, refinement unspent.
