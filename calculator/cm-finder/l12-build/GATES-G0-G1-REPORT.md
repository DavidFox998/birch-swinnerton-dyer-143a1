# L12 gates G0 / G1 — results (2026-11-29, ~00:10 PST)

## G0 — PASS

PIN table = exactly the 1,065 good primes ≤ 8563 (π(8563) = 1067,
bad primes 11, 13 excluded by construction). Every tabled a_p
equals PARI `ellap` exactly. Mismatches: 0. Missing: 0. Extra: 0.
(g0_check.py; first run's FAIL was a script bug — PARI `primes(n)`
returns the first n primes, not primes ≤ n — fixed and rerun.)

## G1 — as written: FAIL (Step-6 defect). Corrected form: 3.06e-3,
INCONCLUSIVE band; derivation itself anchor-confirmed exact.

As written (κ × Step-6 S, κ = 143/(8π³) = 0.576496177993440869):
the three candidate products give κ·S off from
⟨f,f⟩ = 0.40233796958043127366 by 33.6% / 12.1% / 33.5%.
Root cause (DERIVATION.md D2): Step 6's product is the motive
Euler product at s = 3, mislabeled s = 2, and none of its three
bad-prime candidates is the derived Steinberg factor
(1 − p^{−s})^{−1}.

Corrected form (motive product at s = 2 over the same PIN table,
derived bad factors (1−p⁻²)⁻¹ at 11, 13): S_corr = 0.7000364354,
κ·S_corr rel diff vs ⟨f,f⟩ = **3.06e-3** — above the 1e-3 bar,
inside the plan's 1e-3–1e-2 INCONCLUSIVE band. The shortfall is
the s = 2 Euler tail over p ≤ 8563, not the derivation:

- κ × PARI `lfunsympow` L(Sym²f, 2) vs ⟨f,f⟩: rel diff
  **2.71e-16**. D1's κ = 143/(8π³) is exact.
- Derived bad factor at s = 3: product 0.7715926723 vs PARI
  L(Sym²f, 3) = 0.771592463262984: rel diff **2.71e-7** (Step 6's
  own tail scale). D2's factor is right.
- The s = 2 Euler tail (3.06e-3) vs s = 3 tail (2.71e-7) is the
  expected convergence gap: at s = 2 the truncated product is
  simply a weak instrument — the same wall that made the
  Euler route measured-dead in Step 6. The AFE exists to replace
  exactly this instrument.

## Disposition

Per the fire order ("Fail = STOP. Do not proceed to AFE"), the
AFE has NOT started. G0 passes; G1 does not pass as ordered.
The derivation the gate was built to kill-test survived every
independent anchor at 1e-7 or better; what failed is the gate's
own instrument at s = 2. David's ruling requested: proceed to
the AFE on the anchor evidence, or amend G1 first.
No sheet, tree, or main touched. Runtime so far: minutes, $0.


## Amendment logged (David's ruling, 2026-11-29 00:26 PST)

Original G1 STRUCK for the reason recorded above (Step-6
instrument defect). REPLACED by **G1′ (anchor form)**: κ × PARI
`lfunsympow` L(Sym²f, 2) reproduces
⟨f,f⟩ = 0.40233796958043127366 to ≤ 1e-12. Observed **2.71e-16 —
PASS**. Independent anchor, not a fit; κ, D1, D2 unchanged.
G0 stands (PASS). The AFE is fired on the amended plan; G2/G3
and the containment verdict proceed as scoped.
