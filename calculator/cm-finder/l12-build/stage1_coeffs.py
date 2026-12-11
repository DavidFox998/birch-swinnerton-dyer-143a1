#!/usr/bin/env python3
"""L12 AFE stage 1: exact Dirichlet coefficients A(n) of motive L(Sym^2 f, s).
A(p) = a_p^2 - p at good p (Satake {alpha^2, p, beta^2}); prime powers by
the local recurrence with e1 = a_p^2 - p, e2 = p*a_p^2 - p^2, e3 = p^3.
At bad p in {11, 13}: A(p^k) = 1 for all k (D2: local factor (1-p^-s)^-1).
a_p from PARI ellan (exact). Banked as JSON {n: A(n)} for n <= N_MAX."""
import json
import sys
from cypari2 import Pari

N_MAX = 3_000_000
OUT = '/home/hatch/workspace/bsd-consolidation/calculator/cm-finder/l12-build/coeffs.json'

pari = Pari()
pari.allocatemem(1024 * 1024 * 1024)
E = pari.ellinit([0, -1, 1, -1, -2])
an = pari.ellan(E, N_MAX)
ap = {}
for p in pari.primes(int(pari.primepi(N_MAX))):
    p = int(p)
    ap[p] = int(an[p - 1])
print(f"a_p banked for {len(ap)} primes <= {N_MAX}; a_11 = {ap[11]}, a_13 = {ap[13]}")

# smallest prime factor sieve
spf = list(range(N_MAX + 1))
for i in range(2, int(N_MAX ** 0.5) + 1):
    if spf[i] == i:
        for j in range(i * i, N_MAX + 1, i):
            if spf[j] == j:
                spf[j] = i

def A_pk(p, k):
    if k == 0:
        return 1
    if p in (11, 13):
        return 1
    a = ap[p]
    e1 = a * a - p
    e2 = p * a * a - p * p
    e3 = p ** 3
    vals = [1, e1]
    for j in range(2, k + 1):
        vals.append(e1 * vals[j - 1] - e2 * vals[j - 2] + (e3 * vals[j - 3] if j >= 3 else 0))
    return vals[k]

A = [0] * (N_MAX + 1)
A[1] = 1
for n in range(2, N_MAX + 1):
    p = spf[n]
    m, k = n, 0
    while m % p == 0:
        m //= p
        k += 1
    A[n] = A_pk(p, k) * (A[m] if m > 1 else 1)

json.dump({str(n): A[n] for n in range(1, N_MAX + 1)}, open(OUT, 'w'))
print(f"banked A(n) for n <= {N_MAX} to coeffs.json")
print("samples: A(1..8) =", [A[n] for n in range(1, 9)], " A(11) =", A[11], " A(13) =", A[13],
      " A(121) =", A[121], " A(169) =", A[169])
# (cross-checks: the s=3 Euler product with these a_p and the D2 bad
# factors already matched PARI in g1_check (c) at 2.71e-7; the stage-2
# AFE identity is checked against PARI L(2) before production.)
