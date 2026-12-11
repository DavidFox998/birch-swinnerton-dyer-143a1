# Gate 4 scope — Ω Lean trap extension to ≤1e-37 (scoped 2026-11-29, not started)

Certificate: clones/143a1/calculator/analytic-omega/OmegaCertE143.lean
(1,357 lines, assembled from part1/part2a/part2b/part3 + generated
fragments gen_agm.leanfrag / gen_tan.leanfrag). The traps are GENERATED
(omega.py, run_omega_gate.py, omega_cert_data.json) — the extension is a
regeneration with parameter bumps, not a hand edit.

Current certified Ω width: 4e-26 (row 10). Target: ≤1e-37, gate
Ω_new ⊆ Ω_old.

Trap inventory (from omega_cert_data.json):
- e (depressed-cubic root): trap width ~1e-28 (denominator 1e28).
- fp = 3e²/4 − 4/3: propagated from e.
- q, r traps: ~1e-21 scale (independent rational rounding per step,
  looser than their inputs — accumulated rounding, not propagation).
- AGM: 7 steps banked (agm list len 7). AGM convergence is doubly
  exponential; a few more steps crush this term.
- π: tan half-angle / Archimedes chain, 43 entries (tan list len 43,
  ubs len 42).

Extension knobs:
- Root trap digits 28 → ~42 (sign checks by norm_num on 42-digit
  rationals — this is where the compute cost lives).
- q/r rational rounding tightened to match (~1e-40 denominators).
- AGM steps 7 → ~10.
- π chain extended until the π trap ≤ ~1e-40.

Cost character: mechanical regeneration + re-verification; the Lean
norm_num checks on the longer rationals are the long pole (David's
framing: days-scale, its own gate — not re-estimated here).

Gate: the regenerated certificate must satisfy Ω_new ⊆ Ω_old
([1.96992316457207040302168482, 1.96992316457207040302168486]);
poke-out = STOP. Trio-only footprint re-checked on the new file.
Verdict assembly (F-test + subset) waits on this gate; the AFE gates
do not.
