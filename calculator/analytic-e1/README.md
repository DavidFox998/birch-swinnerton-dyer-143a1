# Formalizing E1 Bounds — Lean Certificate for Stage 2
Goal: Lean certificate for L'(E,1) in [0.9456964112002626329968862516..., 0.9456964112002626329971675260...], width 2.8e-22.
Method: E1 kernel bounds + truncated Euler product (true bad-prime factors) + tail via elementary bounds only.
BLOCKED inputs (do NOT use): Branch 1 hGate1 (forall p Hasse OPEN), a_prime_pow at bad primes (wrong at 121,169 by 6.9e-31).
Allowed tail route: |a_p| <= p+1 by counting + tau(n) <= 2*sqrt(n) by divisor pairing -> |a_n| <= 2*n^{5/2} -> tail <= 2e-66.
Toolchain: Lean 4.12.0 declared. Tolerance never widened silently.
