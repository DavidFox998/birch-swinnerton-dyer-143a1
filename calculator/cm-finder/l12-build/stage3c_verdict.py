#!/usr/bin/env python3
"""L12 stage 3c — verdicts for the tail-aware AFE build (David's order
2026-11-29 14:19, verdict form from the Option B firing 2026-11-29 10:40).

Inputs (all banked, nothing refit):
  L hull   : stage2c_result_A.json + stage2c_result_B.json (tail-aware
             kernel, R = 96, contours +-7/2), hull = spread + tail + ttail.
  C_new    : stage2b_C_new.json (Gate 3, CF-480, width 1.07e-38, subset of
             the original certified C interval).
  Omega_new: scratch-omega-v2/omega_cert_data_v2.json om_lo/om_hi exact
             rationals (Gate 4 compiled certificate, width exactly 1e-38,
             subset of the original certified Omega interval).
  Anchor   : PARI lfunsympow L(Sym^2 f, 2), 30 digits extracted by integer
             blocks via cypari2 2026-11-30 (consistency only, never an input).

Declared bars:
  G2' : |L_A - L_B| <= 5e-37 AND hull width <= 1e-36; tails <= 1e-38/side.
  G3' : hull midpoint vs PARI anchor, rel <= 1e-25 (consistency only).
  PRIMARY   (F-test): F = 4*area / ((2pi)^2 * kappa * L) encloses 1,
             width(F) <= 1e-35. area = Omega_new^2 * Im(tau_E).
  SECONDARY (subset): Pi_build (push-through, same inputs) is a subset of
             Pi_cert recomputed at the SAME inputs = C_new / (B_new * 4),
             B_new = Omega_new * sqrt(43) / 143.
  Overlap-only on either verdict = INCONCLUSIVE; disjoint = FAIL.
"""
import json
from fractions import Fraction

import mpmath as mp
from mpmath import iv

BASE = '/home/hatch/workspace/bsd-consolidation/calculator/cm-finder/l12-build'
OMEGA_V2 = '/home/hatch/workspace/bsd-consolidation/scratch-omega-v2/omega_cert_data_v2.json'
mp.mp.dps = 80
iv.dps = 80

ANCHOR_L2 = '0.697902232380470189323425292968'  # PARI, 30 digits, 2026-11-30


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


def frac_to_dec(fr, digits=45):
    """Exact decimal string of a Fraction, truncated (floor for positive)."""
    num, den = fr.numerator, fr.denominator
    ip, rem = divmod(num, den)
    digs = []
    for _ in range(digits):
        rem *= 10
        d, rem = divmod(rem, den)
        digs.append(str(d))
    return f"{ip}." + ''.join(digs)


# ── L hull from the two stage-2c settings ────────────────────────────────────
rA = json.load(open(f'{BASE}/stage2c_result_A.json'))
rB = json.load(open(f'{BASE}/stage2c_result_B.json'))
LA, LB = _parse(rA['L']).real, _parse(rB['L']).real
tA = mp.mpf(rA['tail_bound']) + mp.mpf(rA['ttail_bound'])
tB = mp.mpf(rB['tail_bound']) + mp.mpf(rB['ttail_bound'])
lo = min(LA - tA, LB - tB)
hi = max(LA + tA, LB + tB)
spread = abs(LA - LB)
hull = hi - lo
tails_ok = (mp.mpf(rA['tail_bound']) <= mp.mpf('1e-38')
            and mp.mpf(rB['tail_bound']) <= mp.mpf('1e-38'))
g2 = spread <= mp.mpf('5e-37') and hull <= mp.mpf('1e-36') and tails_ok
print(f"L_A = {mp.nstr(LA, 50)}")
print(f"L_B = {mp.nstr(LB, 50)}")
print(f"G2': spread {mp.nstr(spread, 3)}, hull width {mp.nstr(hull, 3)}, "
      f"tails ok {tails_ok} -> {'PASS' if g2 else 'FAIL'}")

anchor = mp.mpf(ANCHOR_L2)
mid = (lo + hi) / 2
g3rel = abs(mid - anchor) / anchor
g3 = g3rel <= mp.mpf('1e-25')
print(f"G3': hull midpoint vs PARI anchor (30 digits): rel diff "
      f"{mp.nstr(g3rel, 3)} -> {'PASS' if g3 else 'FAIL'}")

# ── Intervals at the new inputs ──────────────────────────────────────────────
om = json.load(open(OMEGA_V2))
om_lo_s = frac_to_dec(Fraction(om['om_lo']))
om_hi_s = frac_to_dec(Fraction(om['om_hi']))
Om_iv = iv.mpf([om_lo_s, om_hi_s])
print(f"Omega_new interval: [{om_lo_s}, {om_hi_s}] width "
      f"{mp.nstr(mp.mpf(om_hi_s) - mp.mpf(om_lo_s), 3)}")

Im_tau = iv.mpf('1.023274592696461205599566329224212815833')
area_iv = Om_iv ** 2 * Im_tau

cnew = json.load(open(f'{BASE}/stage2b_C_new.json'))['C_new']
c_lo, c_hi = sorted(mp.mpf(x) for x in cnew)
C_iv = iv.mpf([mp.nstr(c_lo, 60), mp.nstr(c_hi, 60)])
print(f"C_new interval width: {mp.nstr(c_hi - c_lo, 3)}")

kap_iv = iv.mpf(143) / (8 * iv.pi ** 3)
L_iv = iv.mpf([mp.nstr(lo, 60), mp.nstr(hi, 60)])
B_iv = Om_iv * iv.sqrt(43) / 143

# ── PRIMARY: F-test ──────────────────────────────────────────────────────────
F_iv = 4 * area_iv / ((2 * iv.pi) ** 2 * kap_iv * L_iv)
f_lo, f_hi = mp.mpf(F_iv.a), mp.mpf(F_iv.b)
f_width = f_hi - f_lo
f_contains = f_lo <= 1 <= f_hi
f_dist = mp.mpf(0) if f_contains else min(abs(f_lo - 1), abs(f_hi - 1))
print(f"F interval: [{mp.nstr(f_lo, 40)}, {mp.nstr(f_hi, 40)}]  "
      f"width {mp.nstr(f_width, 3)}  contains 1: {f_contains}  "
      f"dist to 1: {mp.nstr(f_dist, 3)}")
if f_contains and f_width <= mp.mpf('1e-35'):
    f_verdict = 'PASS'
elif f_contains:
    f_verdict = 'INCONCLUSIVE'
else:
    f_verdict = 'FAIL'
print(f"F-TEST (primary): {f_verdict}")

# ── SECONDARY: subset test vs recomputed certified ───────────────────────────
Pi_build = C_iv * area_iv / (B_iv * (2 * iv.pi) ** 2 * kap_iv * L_iv)
Pi_cert = C_iv / (B_iv * 4)
pb_lo, pb_hi = mp.mpf(Pi_build.a), mp.mpf(Pi_build.b)
pc_lo, pc_hi = mp.mpf(Pi_cert.a), mp.mpf(Pi_cert.b)
print(f"Pi_build interval: [{mp.nstr(pb_lo, 40)}, {mp.nstr(pb_hi, 40)}]  "
      f"width {mp.nstr(pb_hi - pb_lo, 3)}")
print(f"Pi_cert (recomputed, same inputs): [{mp.nstr(pc_lo, 40)}, "
      f"{mp.nstr(pc_hi, 40)}]  width {mp.nstr(pc_hi - pc_lo, 3)}")
print(f"center distance: {mp.nstr(abs((pb_lo + pb_hi) / 2 - (pc_lo + pc_hi) / 2), 3)}")
if pb_lo >= pc_lo and pb_hi <= pc_hi:
    s_verdict = 'PASS'
elif pb_hi < pc_lo or pb_lo > pc_hi:
    s_verdict = 'FAIL'
else:
    s_verdict = 'INCONCLUSIVE'
print(f"SUBSET TEST (secondary): {s_verdict}")

# ── Combined ─────────────────────────────────────────────────────────────────
if f_verdict == 'FAIL' or s_verdict == 'FAIL':
    combined = 'FAIL'
elif f_verdict == 'PASS' and s_verdict == 'PASS':
    combined = 'PASS'
else:
    combined = 'INCONCLUSIVE'
print(f"COMBINED (F primary, subset secondary): {combined}")

json.dump({
    'L_A': mp.nstr(LA, 60), 'L_B': mp.nstr(LB, 60),
    'spread': mp.nstr(spread, 5), 'hull_width': mp.nstr(hull, 5),
    'G2_prime': 'PASS' if g2 else 'FAIL',
    'G3_prime_rel': mp.nstr(g3rel, 5), 'G3_prime': 'PASS' if g3 else 'FAIL',
    'anchor_L2_30digit': ANCHOR_L2,
    'F_interval': [mp.nstr(f_lo, 60), mp.nstr(f_hi, 60)],
    'F_width': mp.nstr(f_width, 5), 'F_contains_1': bool(f_contains),
    'F_dist_to_1': mp.nstr(f_dist, 5), 'F_verdict': f_verdict,
    'Pi_build': [mp.nstr(pb_lo, 60), mp.nstr(pb_hi, 60)],
    'Pi_cert_recomputed': [mp.nstr(pc_lo, 60), mp.nstr(pc_hi, 60)],
    'subset_verdict': s_verdict, 'combined': combined,
}, open(f'{BASE}/stage3c_verdict.json', 'w'), indent=1)
print('STAGE3C_DONE')
