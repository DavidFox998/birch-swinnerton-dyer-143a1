#!/usr/bin/env python3
"""L12 AFE stage 0: verify Gamma factor + FE against PARI lfunsympow at
60 digits; bank anchors (L values, period area) for G3 / push-through."""
import json
from cypari2 import Pari

pari = Pari()
pari.allocatemem(1024 * 1024 * 1024)
pari.set_real_precision(60)
E = pari.ellinit([0, -1, 1, -1, -2])
L = pari.lfunsympow(E, 2)
pi = pari.Pi()

def GR(s, shift):  # Gamma_R(s + shift) = pi^{-(s+shift)/2} Gamma((s+shift)/2)
    return pi ** (-(s + shift) / 2) * pari.gamma((s + shift) / 2)

def lam(s, shifts):
    g = pari(1)
    for sh in shifts:
        g *= GR(s, sh)
    return pari(20449) ** (s / 2) * g * pari.lfun(L, s)

out = {}
for s in ('2', '1', '1.3', '1.7', '3'):
    out[f'L({s})'] = str(pari.lfun(L, pari(s)))
print("L(2) =", out['L(2)'])
print("L(1) =", out['L(1)'])

for name, shifts in (('A [0,0,1]', [0, 0, 1]), ('B [0,1,1]', [0, 1, 1])):
    r1 = lam(pari(2), shifts) / lam(pari(1), shifts)
    r2 = lam(pari('1.7'), shifts) / lam(pari('1.3'), shifts)
    print(f"gamma {name}: Lambda(2)/Lambda(1) = {r1}")
    print(f"gamma {name}: Lambda(1.7)/Lambda(1.3) = {r2}")
    out[f'FE_{name}_2v1'] = str(r1)
    out[f'FE_{name}_17v13'] = str(r2)

w = pari.ellperiods(E)
w1, w2 = w[0], w[1]
area = abs((w1.conj() * w2).imag())
out['omega1'] = str(w1)
out['omega2'] = str(w2)
out['area'] = str(area)
print("omega1 =", w1)
print("area   =", area, " vs Step5 3.97091659529638098723")
out['params'] = str(pari.lfunparams(L))
json.dump(out, open('/home/hatch/workspace/bsd-consolidation/calculator/cm-finder/l12-build/stage0.json', 'w'), indent=1)
print("banked stage0.json")
