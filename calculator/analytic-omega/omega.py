"""Real period Omega of an elliptic curve over Q, from the model's
invariant differential dx/(2y + a1 x + a3).

Route: exact rational change of variables to short form
Y^2 = X^3 + A X + B (u = 1, so dx/(2y + a1 x + a3) = dX/(2Y)
exactly), then the period is the loop integral of dX/(2Y) over
the real component(s), i.e. the integral of 1/sqrt(f) over each
component's x-range, f = X^3 + A X + B.

Three computations, required to agree:
  quad    -- tanh-sinh quadrature of 1/sqrt(f) (mpmath, 80 digits)
  formula -- complete elliptic integral K closed forms in the roots
  agm     -- same closed forms with K evaluated by the
             arithmetic-geometric mean instead of mpmath.ellipk
Published values are check targets only, never inputs.
"""
from fractions import Fraction
import mpmath as mp

mp.mp.dps = 80


def b_invariants(a):
    a1, a2, a3, a4, a6 = a
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    return b2, b4, b6, b8


def discriminant(a):
    b2, b4, b6, b8 = b_invariants(a)
    return -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6


def short_form(a):
    """Exact A, B (Fractions) with Y^2 = X^3 + A X + B, u = 1."""
    b2, b4, b6, _ = b_invariants(a)
    c4 = b2 * b2 - 24 * b4
    c6 = -b2 ** 3 + 36 * b2 * b4 - 216 * b6
    A = Fraction(-c4, 48)
    B = Fraction(-c6, 864)
    # independent check: discriminant of the short form
    assert -16 * (4 * A ** 3 + 27 * B ** 2) == discriminant(a)
    return A, B


def K_agm(m):
    """Complete elliptic integral K(k), m = k^2, via the AGM:
    K = pi / (2 * AGM(1, sqrt(1 - m)))."""
    a = mp.mpf(1)
    b = mp.sqrt(1 - m)
    for _ in range(200):
        an = (a + b) / 2
        b = mp.sqrt(a * b)
        a = an
        if a - b < mp.mpf(10) ** (-75):
            break
    return mp.pi / (2 * a)


def real_period(a):
    A, B = short_form(a)
    disc = discriminant(a)
    Af, Bf = mp.mpf(A.numerator) / A.denominator, mp.mpf(B.numerator) / B.denominator
    f = lambda t: t ** 3 + Af * t + Bf
    roots = mp.polyroots([1, 0, Af, Bf])
    out = {"disc": disc, "A": str(A), "B": str(B)}
    if disc < 0:
        # one real root e; complex pair alpha +- i beta
        e = [r for r in roots if abs(mp.im(r)) < mp.mpf(10) ** (-40)][0]
        e = mp.re(e)
        z = [r for r in roots if abs(mp.im(r)) >= mp.mpf(10) ** (-40)][0]
        alpha, beta = mp.re(z), abs(mp.im(z))
        p = e - alpha
        q = mp.sqrt(p * p + beta * beta)
        m = (q - p) / (2 * q)
        quad_raw = mp.quad(lambda t: 1 / mp.sqrt(f(t)), [e, mp.inf])
        assert abs(mp.im(quad_raw)) < mp.mpf(10) ** (-40), "quad drifted complex"
        quad = mp.re(quad_raw)
        form = 2 * mp.ellipk(m) / mp.sqrt(q)
        agm = 2 * K_agm(m) / mp.sqrt(q)
        out.update(components=1, quad=quad, formula=form, agm=agm)
    else:
        rs = sorted(mp.re(r) for r in roots)
        e3, e2, e1 = rs[0], rs[1], rs[2]
        m = (e2 - e3) / (e1 - e3)
        den = mp.sqrt(e1 - e3)
        q1 = mp.quad(lambda t: 1 / mp.sqrt(f(t)), [e1, mp.inf])
        q2 = mp.quad(lambda t: 1 / mp.sqrt(f(t)), [e3, e2])
        assert abs(mp.im(q1)) < mp.mpf(10) ** (-40), "quad drifted complex"
        assert abs(mp.im(q2)) < mp.mpf(10) ** (-40), "quad drifted complex"
        quad = mp.re(q1) + mp.re(q2)
        form = 4 * mp.ellipk(m) / den
        agm = 4 * K_agm(m) / den
        out.update(components=2, quad=quad, formula=form, agm=agm)
    vals = [out["quad"], out["formula"], out["agm"]]
    out["spread"] = max(vals) - min(vals)
    out["omega"] = out["quad"]
    return out
