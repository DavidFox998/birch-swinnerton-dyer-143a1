#!/usr/bin/env python3
"""L12 stage 3 RERUN (David's ruling, 2026-11-29 07:39): identical to
stage 3 as computed, except the period area is the HOUSE area
Omega^2 * Im(tau_E) from the certified Omega interval and Step 3's
tau_E -- NOT the PARI ellperiods area (off by -6.0e-20 relative,
disqualified at this precision). No other input changes."""
import json

import mpmath as mp
from mpmath import iv

BASE = '/home/hatch/workspace/bsd-consolidation/calculator/cm-finder/l12-build'
mp.mp.dps = 80
iv.dps = 80


def _parse(s):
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


rA = json.load(open(f'{BASE}/stage2_result_A.json'))
rB = json.load(open(f'{BASE}/stage2_result_B.json'))
LA, tA = _parse(rA['L']).real, mp.mpf(rA['tail_bound'])
LB, tB = _parse(rB['L']).real, mp.mpf(rB['tail_bound'])
lo = min(LA - tA, LB - tB)
hi = max(LA + tA, LB + tB)
g2 = abs(LA - LB) <= mp.mpf('1e-24') and (hi - lo) <= mp.mpf('1e-24')
pari_L2 = mp.mpf(json.load(open(f'{BASE}/stage0.json'))['L(2)'].replace(' ', ''))
g3rel = abs((lo + hi) / 2 - pari_L2) / pari_L2
g3 = g3rel <= mp.mpf('1e-10')
print(f"G2 (as computed): |LA - LB| = {mp.nstr(abs(LA - LB), 3)}, hull width {mp.nstr(hi - lo, 3)} -> {'PASS' if g2 else 'FAIL'}")
print(f"G3 (as computed): rel diff {mp.nstr(g3rel, 3)} -> {'PASS' if g3 else 'FAIL'}")

# House area in interval arithmetic: Omega certified interval squared
# times Step 3's Im(tau_E) (37 digits, exact at this scale).
Om_iv = iv.mpf(['1.96992316457207040302168482', '1.96992316457207040302168486'])
Im_tau = iv.mpf('1.023274592696461205599566329224212815833')
area_iv = Om_iv ** 2 * Im_tau
print(f"house area interval: [{area_iv.a}, {area_iv.b}]")

C_iv = iv.mpf(['0.9849615822860352015107049156484716904779257366615503294173049186350708699384876292166',
               '0.9849615822860352015109978685139851951388529894035202655379059417440099459339080279382'])
B_iv = Om_iv * iv.sqrt(43) / 143
kap_iv = iv.mpf(143) / (8 * iv.pi ** 3)
L_iv = iv.mpf([mp.nstr(lo, 60), mp.nstr(hi, 60)])
Pi_iv = C_iv * area_iv / (B_iv * (2 * iv.pi) ** 2 * kap_iv * L_iv)
plo, phi = mp.mpf(Pi_iv.a), mp.mpf(Pi_iv.b)
print(f"Pi rerun interval: [{plo}, {phi}]  width {mp.nstr(phi - plo, 3)}")

PI_LO = mp.mpf('2.725911944695308410712432592358765226236862917219863922441993081149655648657995763813')
PI_HI = mp.mpf('2.725911944695308410713243403915213276511261847224622619123894195511611695559739553885')
center = (plo + phi) / 2
cert_center = (PI_LO + PI_HI) / 2
print(f"Pi rerun center: {mp.nstr(center, 40)}")
print(f"certified center: {mp.nstr(cert_center, 40)}")
print(f"distance from certified center: {mp.nstr(abs(center - cert_center), 3)}")
if plo >= PI_LO and phi <= PI_HI:
    verdict = 'PASS'
elif phi < PI_LO or plo > PI_HI:
    verdict = 'FAIL'
else:
    verdict = 'INCONCLUSIVE'
print(f"VERDICT (rerun): {verdict}")
json.dump({'Pi_interval': [str(plo), str(phi)], 'Pi_center': mp.nstr(center, 60),
           'dist_from_cert_center': mp.nstr(abs(center - cert_center), 5),
           'G2': g2, 'G3': g3, 'verdict': verdict},
          open(f'{BASE}/stage3_rerun_verdict.json', 'w'), indent=1)
print("STAGE3_RERUN_DONE")
