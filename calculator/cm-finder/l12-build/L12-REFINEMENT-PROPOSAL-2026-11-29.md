# L12 refinement proposal (2026-11-29) — proposed form, NOT run

David's question: what changes in the route to cut enclosure width
below the certified width — where does the ~1e-25 come from, and what
replaces the push-through step? Measured answer (interval arithmetic,
each input interval-ized in turn; all widths at Π scale):

## Where the rerun's excess width (1.35e-25) comes from

| component | width |
|---|---|
| C certified interval (2.93e-22, rel 2.974e-22) | 8.1076e-22 |
| Ω interval counted ×3 — Ω² inside area = Ω²·Im(τ_E), Ω¹ inside B (interval dependency: the three Ω's are treated as independent) | +1.11e-25 |
| L two-setting hull (spread 5.96e-27) | +2.43e-26 |
| **rerun total** | **8.109e-22 (excess +1.35e-25)** |

## What replaces the push-through step

Algebraic cancellation BEFORE interval evaluation:
Π = C·Ω·Im(τ_E)·143 / (√43·(2π)²·κ·L) — Ω enters once instead of
three times. Measured on the same inputs: excess drops from
1.35e-25 to **+2.43e-26** (the L hull alone). That part of the route
change works exactly as intended.

## Why the remaining 2.43e-26 cannot be removed by any route change

The certified enclosure's width decomposes exactly: C-only enclosure
is 5.54e-26 narrower than certified, and one Ω¹ contribution is
5.54e-26. **The certified width is C + Ω¹, nothing else** — the trap
took deg φ = 4 as a cited point, so it carried zero width for the
⟨f,f⟩ factor. Any honest AFE enclosure carries C + Ω¹ + (the AFE's
own width, ≥ 0), and containment of an interval also needs
width ≤ certified width − 2·|center offset| = 8.10812e-22 − 2.76e-26
at the measured offset 1.38e-26. Even with the AFE entering at zero
width, C + Ω¹ alone (8.10812e-22) exceeds that bound. Routing through
L′(E,1) and ĥ(y_K) separately instead of C was also measured: no
saving (rel widths 2.9743e-22 vs C's 2.9740e-22).

**Conclusion: no route change produces containment.** The test as
declared is unsatisfiable once the AFE carries any honest width —
the binding constraint is the certified enclosure's own width
budget (C + Ω¹, zero room for L), not the push-through route.
The cancelled route is a genuine improvement (excess 1.35e-25 →
2.43e-26) but its verdict would still be INCONCLUSIVE, so running
the refinement buys no verdict change.

## Recommendation

Do not spend the refinement. Accept INCONCLUSIVE and close L12:
the FAIL report and the addendum stand; the value is settled
(centers 1.38e-26 apart; κ·L_AFE = ⟨f,f⟩ to −1.29e-27; G0/G1′/G2/G3
all PASS). The refinement stays unspent on the record.
