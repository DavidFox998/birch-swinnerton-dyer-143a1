#!/usr/bin/env python3
"""L12 AFE stage 2: L(Sym^2 f, 2) by the exact contour AFE, one setting.

  L(2) = sum_n A(n) n^-2 G_X(n) - [gamma(1)/(gamma(2) sqrt(Q))] sum_n A(n) n^-1 Gt_X(n)
  gamma(s) = pi^{-(3s+1)/2} Gamma(s/2)^2 Gamma((s+1)/2),  Q = 20449, eps = +1
  G_X(n)  = (1/2pi i) int_(c0) [Q^{w/2} gamma(2+w)/gamma(2)] (X/n)^w dw/w,  c0 = 1/2
  Gt_X(n) = (1/2pi i) int_(c1) [Q^{-w/2} gamma(1-w)/gamma(1)] (Xn)^w dw/w,  c1 = -3/2

Kernels by trapezoid grid in t (h = 0.2, |t| <= 40), validated against
mpmath.quad. Tails bounded by contour shifting with the majorants
|Gamma(sigma+it)| <= Gamma(sigma) and the explicit Stirling decay for
|t| > 8; |A(n)| <= 4 n^2. Usage: stage2_afe.py X TAG [--precheck]
"""
import json
import sys
import time

import mpmath as mp

mp.mp.dps = 160
Q = mp.mpf(20449)
X = mp.mpf(sys.argv[1])
TAG = sys.argv[2]
PRECHECK = '--precheck' in sys.argv
BASE = '/home/hatch/workspace/bsd-consolidation/calculator/cm-finder/l12-build'
C0 = mp.mpf('3.5')
C1 = mp.mpf('-3.5')
H = mp.mpf('0.2')
M = 240  # t in [-48, 48]


def gamma_L(s):
    return mp.pi ** (-(3 * s + 1) / 2) * mp.gamma(s / 2) ** 2 * mp.gamma((s + 1) / 2)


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


G2 = gamma_L(2)
G1 = gamma_L(1)
PREF = G1 / (G2 * mp.sqrt(Q))

# ---------- kernel grids ----------
TS = [H * j for j in range(-M, M + 1)]
KMAIN = []
KDUAL = []
for t in TS:
    w = C0 + 1j * t
    KMAIN.append(Q ** (w / 2) * gamma_L(2 + w) / G2 / w)
    w = C1 + 1j * t
    KDUAL.append(Q ** (-w / 2) * gamma_L(1 - w) / G1 / w)


def kern_main(n):
    ln = mp.log(X / n)
    r = mp.exp(1j * H * ln)
    s = KMAIN[M]
    term = mp.mpc(1)
    for j in range(1, M + 1):
        term *= r
        s += KMAIN[M + j] * term
    term = mp.mpc(1)
    for j in range(1, M + 1):
        term /= r
        s += KMAIN[M - j] * term
    return H / (2 * mp.pi) * (X / n) ** C0 * s


def kern_dual(n):
    ln = mp.log(X * n)
    r = mp.exp(1j * H * ln)
    s = KDUAL[M]
    term = mp.mpc(1)
    for j in range(1, M + 1):
        term *= r
        s += KDUAL[M + j] * term
    term = mp.mpc(1)
    for j in range(1, M + 1):
        term /= r
        s += KDUAL[M - j] * term
    return H / (2 * mp.pi) * (X * n) ** C1 * s


def kern_main_quad(n):
    f = lambda t: (Q ** ((C0 + 1j * t) / 2) * gamma_L(2 + C0 + 1j * t) / G2
                   / (C0 + 1j * t) * (X / n) ** (C0 + 1j * t))
    return mp.quad(f, [-48, 0, 48]) / (2 * mp.pi)


def kern_dual_quad(n):
    f = lambda t: (Q ** (-(C1 + 1j * t) / 2) * gamma_L(1 - C1 - 1j * t) / G1
                   / (C1 + 1j * t) * (X * n) ** (C1 + 1j * t))
    return mp.quad(f, [-48, 0, 48]) / (2 * mp.pi)


# ---------- tail bounds ----------
def rfac(sig, t):
    """|Gamma(sig + i t/2)| / Gamma(sig) majorant."""
    at = abs(t)
    if at <= 8:
        return mp.mpf(1)
    v = (mp.sqrt(2 * mp.pi) * (sig + at / 2) ** (sig - mp.mpf('0.5'))
         * mp.exp(-mp.pi * at / 4) * mp.exp(mp.mpf(1) / 24) / mp.gamma(sig))
    return min(mp.mpf(1), v)


_JCACHE = {}


def Jbound(cabs, sreal):
    """(1/2pi) int prod_i r_i(t) dt/|c+it| for gamma_L(sreal + (c+it)),
    contour real part c (bound uses |c|)."""
    key = (str(cabs), str(sreal))
    if key in _JCACHE:
        return _JCACHE[key]
    val = _Jbound_raw(cabs, sreal)
    _JCACHE[key] = val
    return val


def _Jbound_raw(cabs, sreal):
    s1 = sreal / 2
    s2 = (sreal + 1) / 2
    inner = 2 * mp.asinh(8 / abs(cabs))  # int_{-8}^{8} dt/sqrt(c^2+t^2), r = 1
    f = lambda t: rfac(s1, t) ** 2 * rfac(s2, t) / mp.sqrt(cabs ** 2 + t ** 2)
    outer = 2 * mp.quad(f, [8, 200])
    return (inner + outer) / (2 * mp.pi)


def tail_main(N):
    best = None
    for c in (2, 3, 4, 6, 8, 10, 12, 16, 20):
        c = mp.mpf(c)
        b = (Q ** (c / 2) * gamma_L(2 + c) / G2 * Jbound(c, 2 + c)
             * (X ** c * (N ** (-c) + N ** (1 - c) / (c - 1))))
        best = b if best is None or b < best else best
    return 4 * best


def tail_dual(N):
    best = None
    for cp in (3, 4, 6, 8, 10, 12, 16, 20):
        cp = mp.mpf(cp)
        b = (Q ** (mp.mpf(7) / 4 + cp / 2) * gamma_L(mp.mpf(9) / 2 + cp) / G1
             * Jbound(mp.mpf(7) / 2 + cp, mp.mpf(9) / 2 + cp)
             * (X ** (-cp) * (N ** (1 - cp) + N ** (2 - cp) / (cp - 2))))
        best = b if best is None or b < best else best
    return 4 * PREF * best


def pick_N(tailf, target=mp.mpf('1e-38')):
    N = 2000
    while N <= 3_000_000:
        if tailf(N) <= target:
            return N
        N = int(N * 1.5) + 1
    return None


if PRECHECK:
    mp.mp.dps = 80
    for n in (1, 7, 100, 5000, 50000):
        d1 = abs(kern_main(n) - kern_main_quad(n))
        d2 = abs(kern_dual(n) - kern_dual_quad(n))
        print(f"kernel check n={n}: main grid-vs-quad {mp.nstr(d1, 3)}, dual {mp.nstr(d2, 3)}")
    A = {int(k): int(v) for k, v in json.load(open(f'{BASE}/coeffs.json')).items() if int(k) <= 4000}
    sm = sum(A[n] * mp.mpf(n) ** -2 * kern_main(n) for n in range(1, 4001))
    sd = sum(A[n] * mp.mpf(n) ** -1 * kern_dual(n) for n in range(1, 4001))
    Lpre = sm - PREF * sd
    print("precheck L(2) ~", mp.nstr(Lpre, 18), " PARI 0.6979022323804701893")
    print("tail bounds at 4000: main", mp.nstr(tail_main(4000), 3), " dual", mp.nstr(tail_dual(4000), 3))
    sys.exit(0)

# ---------- production ----------
N1 = pick_N(tail_main)
N2 = pick_N(tail_dual)
print(f"setting X={X}: N1 = {N1} (tail {mp.nstr(tail_main(N1), 3)}), "
      f"N2 = {N2} (tail {mp.nstr(tail_dual(N2), 3)})", flush=True)
if N1 is None or N2 is None:
    print("TAIL TARGET NOT MET within banked coefficients")
    sys.exit(1)

A = {int(k): int(v) for k, v in json.load(open(f'{BASE}/coeffs.json')).items()}
prog_path = f'{BASE}/stage2b_progress_{TAG}.json'
try:
    prog = json.load(open(prog_path))
except Exception:
    prog = {'main_done': 0, 'main_sum': '0', 'dual_done': 0, 'dual_sum': '0'}
sm = _parse(prog['main_sum'])
sd = _parse(prog['dual_sum'])
t0 = time.time()
BLOCK = 1000
n = prog['main_done']
while n < N1:
    hi = min(n + BLOCK, N1)
    for k in range(n + 1, hi + 1):
        sm += A[k] * mp.mpf(k) ** -2 * kern_main(k)
    n = hi
    prog.update({'main_done': n, 'main_sum': mp.nstr(sm, 165)})
    json.dump(prog, open(prog_path, 'w'))
    print(f"main {n}/{N1}  ({time.time() - t0:.0f}s)", flush=True)
n = prog['dual_done']
while n < N2:
    hi = min(n + BLOCK, N2)
    for k in range(n + 1, hi + 1):
        sd += A[k] * mp.mpf(k) ** -1 * kern_dual(k)
    n = hi
    prog.update({'dual_done': n, 'dual_sum': mp.nstr(sd, 165)})
    json.dump(prog, open(prog_path, 'w'))
    print(f"dual {n}/{N2}  ({time.time() - t0:.0f}s)", flush=True)

L = sm - PREF * sd
tb = tail_main(N1) + tail_dual(N2)
res = {'X': str(X), 'N1': N1, 'N2': N2, 'L': mp.nstr(L, 165),
       'tail_bound': mp.nstr(tb, 5), 'runtime_s': time.time() - t0}
json.dump(res, open(f'{BASE}/stage2b_result_{TAG}.json', 'w'), indent=1)
print("RESULT", res)
print("STAGE2_DONE_" + TAG)
