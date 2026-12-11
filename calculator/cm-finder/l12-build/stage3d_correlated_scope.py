#!/usr/bin/env python3
"""L12 correlated-interval SCOPE measurement (David's scope, 2026-11-30).
No new compute on the AFE/C/Omega side -- arithmetic on banked intervals.

Pi_build(C, Om, L) = C * Om * ImTau * 143 / (sqrt43 * (2pi)^2 * kappa * L)
Pi_cert (C, Om)    = C * 143 / (Om * sqrt43 * 4)          (residual route)

Exact identity: Pi_build / Pi_cert = F = 4*Om^2*ImTau / ((2pi)^2 kappa L),
so Pi_build - Pi_cert = Pi_cert * (F - 1) identically. C is a common
multiplicative factor of both routes; Om enters build as Om^+1 and
certified as Om^-1 (anti-correlated); L enters the build only.

Measurements:
  (a) factored range: Pi_cert interval x (F interval - 1)  [iv arithmetic]
  (b) joint range over Om: scan Om over its interval, iv-evaluate the
      difference per Om-slice (C, L intervals), union the hulls
  (c) affine budget: centered partial-derivative contributions of C, Om, L
"""
import json
from fractions import Fraction

import mpmath as mp
from mpmath import iv

BASE = '/home/hatch/workspace/bsd-consolidation/calculator/cm-finder/l12-build'
OMEGA_V2 = '/home/hatch/workspace/bsd-consolidation/scratch-omega-v2/omega_cert_data_v2.json'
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


def frac_to_dec(fr, digits=45):
    num, den = fr.numerator, fr.denominator
    ip, rem = divmod(num, den)
    digs = []
    for _ in range(digits):
        rem *= 10
        d, rem = divmod(rem, den)
        digs.append(str(d))
    return f"{ip}." + ''.join(digs)


# ── banked intervals ─────────────────────────────────────────────────────────
rA = json.load(open(f'{BASE}/stage2c_result_A.json'))
rB = json.load(open(f'{BASE}/stage2c_result_B.json'))
LA, LB = _parse(rA['L']).real, _parse(rB['L']).real
tA = mp.mpf(rA['tail_bound']) + mp.mpf(rA['ttail_bound'])
tB = mp.mpf(rB['tail_bound']) + mp.mpf(rB['ttail_bound'])
L_lo, L_hi = min(LA - tA, LB - tB), max(LA + tA, LB + tB)
L_iv = iv.mpf([mp.nstr(L_lo, 60), mp.nstr(L_hi, 60)])

om = json.load(open(OMEGA_V2))
Om_iv = iv.mpf([frac_to_dec(Fraction(om['om_lo'])), frac_to_dec(Fraction(om['om_hi']))])
Om_lo, Om_hi = mp.mpf(Om_iv.a), mp.mpf(Om_iv.b)

cnew = json.load(open(f'{BASE}/stage2b_C_new.json'))['C_new']
c_lo, c_hi = sorted(mp.mpf(x) for x in cnew)
C_iv = iv.mpf([mp.nstr(c_lo, 60), mp.nstr(c_hi, 60)])

Im_tau = iv.mpf('1.023274592696461205599566329224212815833')
kap_iv = iv.mpf(143) / (8 * iv.pi ** 3)
area_iv = Om_iv ** 2 * Im_tau
B_iv = Om_iv * iv.sqrt(43) / 143

Pi_build_iv = C_iv * area_iv / (B_iv * (2 * iv.pi) ** 2 * kap_iv * L_iv)
Pi_cert_iv = C_iv / (B_iv * 4)
cert_w = mp.mpf(Pi_cert_iv.b) - mp.mpf(Pi_cert_iv.a)
print(f"Pi_cert width (recomputed): {mp.nstr(cert_w, 3)}")
print(f"Pi_build width (independent iv): "
      f"{mp.nstr(mp.mpf(Pi_build_iv.b) - mp.mpf(Pi_build_iv.a), 3)}")

F_iv = 4 * area_iv / ((2 * iv.pi) ** 2 * kap_iv * L_iv)

# ── (a) factored range ───────────────────────────────────────────────────────
Diff_a = Pi_cert_iv * (F_iv - 1)
da_lo, da_hi = mp.mpf(Diff_a.a), mp.mpf(Diff_a.b)
print(f"(a) factored difference: [{mp.nstr(da_lo, 4)}, {mp.nstr(da_hi, 4)}] "
      f"width {mp.nstr(da_hi - da_lo, 3)} contains 0: {da_lo <= 0 <= da_hi}")

# ── (b) joint range over Omega (scan, iv per slice) ──────────────────────────
def diff_at(Om_val):
    # C factored out (appears ONCE): diff = C * g(Om, L) with
    # g = Om*ImTau*143/(sqrt43 (2pi)^2 kappa L) - 143/(Om sqrt43 4).
    OmP = iv.mpf([mp.nstr(Om_val, 60), mp.nstr(Om_val, 60)])
    g = (OmP * Im_tau * 143 / (iv.sqrt(43) * (2 * iv.pi) ** 2 * kap_iv * L_iv)
         - 143 / (OmP * iv.sqrt(43) * 4))
    return C_iv * g

N = 400
g_lo, g_hi = mp.inf, -mp.inf
for i in range(N + 1):
    Omv = Om_lo + (Om_hi - Om_lo) * i / N
    d = diff_at(Omv)
    g_lo = min(g_lo, mp.mpf(d.a))
    g_hi = max(g_hi, mp.mpf(d.b))
print(f"(b) joint-Omega difference hull: [{mp.nstr(g_lo, 4)}, {mp.nstr(g_hi, 4)}] "
      f"width {mp.nstr(g_hi - g_lo, 3)} contains 0: {g_lo <= 0 <= g_hi}")

# ── (c) affine budget (plain mpf centered differences) ───────────────────────
def pi_build_f(C, Om, L):
    return C * Om * mp.mpf('1.023274592696461205599566329224212815833') * 143 / (
        mp.sqrt(43) * (2 * mp.pi) ** 2 * (mp.mpf(143) / (8 * mp.pi ** 3)) * L)

def pi_cert_f(C, Om):
    return C * 143 / (Om * mp.sqrt(43) * 4)

C0, Om0, L0 = (c_lo + c_hi) / 2, (Om_lo + Om_hi) / 2, (L_lo + L_hi) / 2
dC = pi_build_f(c_hi, Om0, L0) - pi_cert_f(c_hi, Om0) - (
     pi_build_f(c_lo, Om0, L0) - pi_cert_f(c_lo, Om0))
dOm = pi_build_f(C0, Om_hi, L0) - pi_cert_f(C0, Om_hi) - (
      pi_build_f(C0, Om_lo, L0) - pi_cert_f(C0, Om_lo))
dL = pi_build_f(C0, Om0, L_hi) - pi_cert_f(C0, Om0) - (
     pi_build_f(C0, Om0, L_lo) - pi_cert_f(C0, Om0))
print(f"(c) affine contributions: C {mp.nstr(abs(dC), 3)} | Omega {mp.nstr(abs(dOm), 3)} "
      f"| L (AFE) {mp.nstr(abs(dL), 3)} | total {mp.nstr(abs(dC) + abs(dOm) + abs(dL), 3)}")
print(f"ratio (b) width / certified width: {mp.nstr((g_hi - g_lo) / cert_w, 3)}")

json.dump({
    'Pi_cert_width': mp.nstr(cert_w, 5),
    'diff_factored': [mp.nstr(da_lo, 30), mp.nstr(da_hi, 30)],
    'diff_factored_width': mp.nstr(da_hi - da_lo, 5),
    'diff_joint_omega': [mp.nstr(g_lo, 30), mp.nstr(g_hi, 30)],
    'diff_joint_width': mp.nstr(g_hi - g_lo, 5),
    'diff_contains_0': bool(g_lo <= 0 <= g_hi),
    'affine_C': mp.nstr(abs(dC), 5), 'affine_Omega': mp.nstr(abs(dOm), 5),
    'affine_L': mp.nstr(abs(dL), 5),
    'ratio_to_certified': mp.nstr((g_hi - g_lo) / cert_w, 5),
}, open(f'{BASE}/stage3d_correlated_scope.json', 'w'), indent=1)
print('STAGE3D_DONE')
