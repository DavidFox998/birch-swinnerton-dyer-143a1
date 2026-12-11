#!/usr/bin/env python3
"""G1: derived kappa x Euler product vs house <f,f> = 0.40233796958043127366.
Evaluates (a) the as-written Step-6 products (s=3 point, three candidate
bad factors), (b) the corrected s=2 product with the D2-derived bad
factor (1-p^-2)^-1, (c) anchor checks vs PARI lfunsympow values.
Run under system python3 (mpmath)."""
import re
import mpmath as mp

mp.mp.dps = 60
txt = open('/home/hatch/workspace/bsd-consolidation/clones/143a1/Towers/BSD/HassePrimeSet.lean').read()
tab = {int(p): int(v) for p, v in re.findall(r'\((\d+),\s*(-?\d+)\)', txt)}
FF = mp.mpf('0.40233796958043127365728733612')
kappa = 143 / (8 * mp.pi ** 3)
print(f"kappa = 143/(8 pi^3) = {mp.nstr(kappa, 25)}")

def prod(s, bad):
    lp = mp.mpf('0')
    for p, a in tab.items():
        if p in (11, 13):
            continue
        lp += -mp.log(1 - (a * a - 2 * p) * mp.mpf(p) ** (-s) + mp.mpf(p) ** (2 - 2 * s)) \
              - mp.log(1 - mp.mpf(p) ** (1 - s))
    return mp.e ** lp * bad(11) * bad(13)

one = lambda p: mp.mpf('1')
print("\n(a) Step-6 as-written (their factors are the s=3 motive factors):")
cands = {
    'full (1-p^-1)(1-p^-2)(1-p^-3)': lambda p: 1 / ((1 - mp.mpf(p) ** -1) * (1 - mp.mpf(p) ** -2) * (1 - mp.mpf(p) ** -3)),
    'two-piece (1-p^-2)(1-p^-3)':    lambda p: 1 / ((1 - mp.mpf(p) ** -2) * (1 - mp.mpf(p) ** -3)),
    'two-piece (1-p^-1)(1-p^-2)':    lambda p: 1 / ((1 - mp.mpf(p) ** -1) * (1 - mp.mpf(p) ** -2)),
}
for name, bf in cands.items():
    S = prod(3, bf)
    r = abs(kappa * S - FF) / FF
    print(f"  {name}: S = {mp.nstr(S, 20)}  kappa*S rel diff = {mp.nstr(r, 3)}")

print("\n(b) Corrected gate: motive product at s=2, derived bad factor (1-p^-2)^-1:")
S2 = prod(2, lambda p: 1 / (1 - mp.mpf(p) ** -2))
r2 = abs(kappa * S2 - FF) / FF
print(f"  S_corr(2) = {mp.nstr(S2, 20)}")
print(f"  kappa*S_corr = {mp.nstr(kappa * S2, 20)}  rel diff vs <f,f> = {mp.nstr(r2, 3)}")
print(f"  G1 (corrected form): {'PASS' if r2 <= mp.mpf('1e-3') else 'FAIL'} at the 1e-3 bar")

print("\n(c) Anchors:")
S3 = prod(3, lambda p: 1 / (1 - mp.mpf(p) ** -3))
pari_L3 = mp.mpf('0.771592463262984')
print(f"  s=3 derived-factor product = {mp.nstr(S3, 20)} vs PARI L(Sym^2,3) = 0.771592463262984,"
      f" rel diff = {mp.nstr(abs(S3 - pari_L3) / pari_L3, 3)}")
pari_L2 = mp.mpf('0.697902232380470')
rk = abs(kappa * pari_L2 - FF) / FF
print(f"  kappa x PARI L(Sym^2,2) rel diff vs <f,f> = {mp.nstr(rk, 3)}")
