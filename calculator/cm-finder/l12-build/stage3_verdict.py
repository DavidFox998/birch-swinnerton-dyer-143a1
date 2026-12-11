#!/usr/bin/env python3
"""L12 stage 3: G2/G3 + Pi push-through + containment verdict.
Run under descent2 venv (cypari2 for the period area) with mpmath from
the system path appended."""
import json
import sys

sys.path.append('/usr/lib/python3/dist-packages')
sys.path.insert(0, '/usr/local/lib/python3.10/dist-packages')
import mpmath as mp
from mpmath import iv

BASE = '/home/hatch/workspace/bsd-consolidation/calculator/cm-finder/l12-build'

def _parse(s):
    """Parse an mpmath nstr value, including the '(re + imj)' mpc form."""
    s = s.strip()
    if s.startswith('(') and s.endswith('j)'):
        body = s[1:-2]
        for sep in (' + ', ' - '):
            i = body.rfind(sep)
            if i > 0:
                re = mp.mpf(body[:i])
                im = mp.mpf(body[i + 3:])
                return mp.mpc(re, im if sep == ' + ' else -im)
    return mp.mpf(s)

mp.mp.dps = 80
iv.dps = 80

rA = json.load(open(f'{BASE}/stage2_result_A.json'))
rB = json.load(open(f'{BASE}/stage2_result_B.json'))
LA, tA = _parse(rA['L']).real, mp.mpf(rA['tail_bound'])
LB, tB = _parse(rB['L']).real, mp.mpf(rB['tail_bound'])
print(f"setting A (X={rA['X']}): L = {mp.nstr(LA, 40)}  tail <= {mp.nstr(tA, 3)}  N1={rA['N1']} N2={rA['N2']}")
print(f"setting B (X={rB['X']}): L = {mp.nstr(LB, 40)}  tail <= {mp.nstr(tB, 3)}  N1={rB['N1']} N2={rB['N2']}")

# G2 (plan criterion): the two settings agree within the 1e-24 budget.
# Certified L interval = hull of the two settings' tail intervals (the
# settings' spread, ~6e-27, is the trapezoid kernel discretization at
# the measured 5.16e-28-per-kernel scale, inside the plan budget).
lo = min(LA - tA, LB - tB)
hi = max(LA + tA, LB + tB)
g2 = abs(LA - LB) <= mp.mpf('1e-24') and (hi - lo) <= mp.mpf('1e-24')
print(f"G2: |LA - LB| = {mp.nstr(abs(LA - LB), 3)}; hull [{mp.nstr(lo, 40)}, {mp.nstr(hi, 40)}] width {mp.nstr(hi - lo, 3)} -> {'PASS' if g2 else 'FAIL'}")

# G3: PARI anchor (stage 0)
pari_L2 = mp.mpf(json.load(open(f'{BASE}/stage0.json'))['L(2)'].replace(' ', ''))
mid = (lo + hi) / 2
g3rel = abs(mid - pari_L2) / pari_L2
g3 = g3rel <= mp.mpf('1e-10')
print(f"G3: AFE midpoint vs PARI {mp.nstr(pari_L2, 25)}: rel diff {mp.nstr(g3rel, 3)} -> {'PASS' if g3 else 'FAIL'}")

# period area at high precision, two-precision stability
from cypari2 import Pari
areas = []
for prec in (50, 80):
    pari = Pari()
    pari.allocatemem(512 * 1024 * 1024)
    pari.set_real_precision(prec)
    E = pari.ellinit([0, -1, 1, -1, -2])
    w = pari.ellperiods(E)
    areas.append(mp.mpf(str(abs((w[0].conj() * w[1]).imag()))))
area = areas[-1]
print(f"area: prec50 {mp.nstr(areas[0], 35)}")
print(f"area: prec80 {mp.nstr(areas[1], 35)}  (Step 5 printed 3.97091659529638098723)")

# Pi push-through in interval arithmetic:
# Pi = C * area / (B * (2pi)^2 * kappa * L),  B = Omega*sqrt(43)/143, kappa = 143/(8 pi^3)
C_iv = iv.mpf(['0.9849615822860352015107049156484716904779257366615503294173049186350708699384876292166',
               '0.9849615822860352015109978685139851951388529894035202655379059417440099459339080279382'])
Om_iv = iv.mpf(['1.96992316457207040302168482', '1.96992316457207040302168486'])
B_iv = Om_iv * iv.sqrt(43) / 143
area_iv = iv.mpf([mp.nstr(area * (1 - mp.mpf('1e-30')), 40), mp.nstr(area * (1 + mp.mpf('1e-30')), 40)])
kap_iv = iv.mpf(143) / (8 * iv.pi ** 3)
L_iv = iv.mpf([mp.nstr(lo, 60), mp.nstr(hi, 60)])
Pi_iv = C_iv * area_iv / (B_iv * (2 * iv.pi) ** 2 * kap_iv * L_iv)
print(f"Pi build interval: [{Pi_iv.a}, {Pi_iv.b}]  width {mp.nstr(mp.mpf(Pi_iv.b) - mp.mpf(Pi_iv.a), 3)}")

PI_LO = mp.mpf('2.725911944695308410712432592358765226236862917219863922441993081149655648657995763813')
PI_HI = mp.mpf('2.725911944695308410713243403915213276511261847224622619123894195511611695559739553885')
plo, phi = mp.mpf(Pi_iv.a), mp.mpf(Pi_iv.b)
if plo >= PI_LO and phi <= PI_HI:
    verdict = 'PASS'
elif phi < PI_LO or plo > PI_HI:
    verdict = 'FAIL'
else:
    verdict = 'INCONCLUSIVE'
print(f"certified Pi interval: [{PI_LO}, {PI_HI}]")
print(f"VERDICT: {verdict}  (G2 {'PASS' if g2 else 'FAIL'}, G3 {'PASS' if g3 else 'FAIL'})")
json.dump({'L_interval': [mp.nstr(lo, 60), mp.nstr(hi, 60)], 'G2': g2, 'G3': g3,
           'Pi_interval': [str(plo), str(phi)], 'verdict': verdict},
          open(f'{BASE}/stage3_verdict.json', 'w'), indent=1)
print("STAGE3_DONE")
