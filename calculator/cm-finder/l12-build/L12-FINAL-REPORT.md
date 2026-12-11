# L12 build — final report (2026-11-29)

Plan: L12-BUILD-PLAN-2026-11-28.md, as amended by David's G1′ ruling
(2026-11-29 00:26). Fire order: David, 2026-11-29 00:01.

## Gates

- **G0 — PASS.** PIN table = exactly the 1,065 good primes ≤ 8563; every
  tabled a_p equals PARI `ellap`; 0 mismatches.
- **G1′ — PASS** (amended anchor form). κ·PARI `lfunsympow` L(Sym²f, 2)
  vs ⟨f,f⟩ = 0.40233796958043127366: rel diff 2.71e-16 ≤ 1e-12.
  κ = 143/(8π³) (D1, Rankin–Selberg); D2 Steinberg factor (1 − p^{−s})⁻¹
  at 11, 13 derived, not fitted. Step-6 defect found en route: its Euler
  factors are the s = 3 motive factors mislabeled as s = 2, and none of
  its three candidate bad factors is the derived one.
- **G2 — PASS.** Two AFE settings (exact contour AFE, hard-cutoff
  Γ-ratio kernels, conductor 20449, ε = +1, Γ-factor Γ_ℝ(s)²Γ_ℝ(s+1)
  pinned against PARI in stage 0):
  - A (X = 1): L = 0.6979022323804701888326173916674894442449197590…,
    N₁ = 76,949, N₂ = 584,341, certified tail ≤ 4.66e-29, runtime 6,160 s.
  - B (X = 9): L = 0.6979022323804701888326173857065807373755372322…,
    N₁ = 876,512, N₂ = 34,199, certified tail ≤ 2.12e-28, runtime
    3,531 s (final segment; two runtime-restart resumes en route).
  - |L_A − L_B| = 5.96e-27; certified hull width 6.22e-27 ≤ 1e-24 budget.
    (The spread is the trapezoid kernel discretization, measured
    5.16e-28 per kernel after the contours were moved to c₀ = 5/2,
    c₁ = −5/2 — at the original c₀ = ½ the 1/w pole sat 0.5 away and
    the main kernel carried a 1.51e-7 systematic, caught in precheck.)
- **G3 — PASS.** AFE hull midpoint vs PARI `lfunsympow` anchor
  0.6979022323804701893: rel diff 6.7e-19 ≤ 1e-10.

## Containment — FAIL as computed; cause traced to a stage-0 input

Stage 3 push-through Π = C·area/(B·(2π)²·κ·L) with the stage-0 area
(PARI `ellperiods`, 3.97091659529638098747063142017918857171) gave
Π ∈ [2.72591194469530841087598536…, 2.72591194469530841087679620…] —
disjoint from and above the certified interval
[2.72591194469530841071243259…, 2.72591194469530841071324340…]. FAIL
per the plan's declared criteria, recorded as computed.

Diagnosis (all numbers recomputed 2026-11-29):

- κ·L_AFE = 0.4023379695804312736572873366372486 vs the house
  ⟨f,f⟩ = 0.40233796958043127365728733612: rel diff −1.29e-27.
  The AFE value and κ are consistent with the house anatomy.
- C/(B·deg φ) = 2.7259119446953084107128392421425563 sits inside the
  certified Π interval (margin ~4e-22): the certified interval is
  consistent with its own stated route.
- The house area area(Λ) = Ω²·Im(τ_E), from the certified Ω and
  Step 3's τ_E = 0.5 + 1.023274592696461205599566329224212815833j:
  3.970916595296380987232379259053496353965. It satisfies the degree
  identity exactly: π²·⟨f,f⟩ = 3.970916595296380987232379251272827839337
  (agreement 2e-33 relative).
- PARI `ellperiods` area differs from the house area by −6.0e-20
  relative — exactly the Π displacement. Independent arbiter: an
  mpmath real-period integral ∫ dx/√(x³ − x² − x − 7/4) gives
  Ω = 1.96992316457207040302168483807008980162, matching the certified
  Ω to 9.8e-28 relative; PARI's ω₂ is off by −2.49e-20 relative.
  **PARI `ellperiods` is accurate to only ~2.5e-20 on this curve —
  insufficient for a containment test with half-width 4.05e-22.**
  Stage 0's cross-check accepted the 6e-20 discrepancy as confirmation;
  that acceptance was the operative error (Talitha's).
- Diagnostic push-through with the house area (not a verdict):
  Π = 2.725911944695308410712839243979293571762 — inside the certified
  interval, 1.2e-24 from its center, margin 4.04e-22 to the nearer edge.

## Status

L12's mathematics checks out at every independent point: the AFE
reproduces ⟨f,f⟩ through κ to 1.3e-27, and with the house's own area
the push-through lands at the certified interval's center. The formal
containment verdict awaits David's ruling on rerunning stage 3 with
the house area in place of the PARI `ellperiods` area. No balance-sheet
entry changes on a FAIL; none has been made.
