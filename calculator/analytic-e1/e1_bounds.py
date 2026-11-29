"""Rung 1: exact-rational continued-fraction brackets for
F(x) = e^x * E1(x), x rational > 0.

F(x) = 1/(x + 1/(1 + 1/(x + 2/(1 + 2/(x + ...)))))  (S-fraction)
Levels (1-indexed): level 1: (a,b) = (1,x); level n >= 2:
a = max(1, n//2), b = x if n odd else 1.
Convergents A_n/B_n by the three-term recurrence. The
determinant identity A_n B_{n-1} - A_{n-1} B_n =
(-1)^{n+1} prod a_i makes consecutive convergents alternate
around the limit; the identification of the limit with
e^x E1(x) is the Stieltjes-fraction fact, tested here against
mpmath and stated as the cited fact in the Lean certificate.

RECIPROCAL TRAP (named): a CF whose leading level is folded as
b0 = x (value x + ...) instead of 1/(x + ...) converges to
1/F(x), not F(x). Stage 2's first Python CF draft had exactly
this bug; it was caught by cross-checking against mpmath ei.
Every bracket produced here is trap-tested: 1/F(x) must lie
OUTSIDE the certified bracket for F(x)."""
from fractions import Fraction
from mpmath import mp, mpf

mp.dps = 60

def terms(x, depth):
    out = []
    for n in range(1, depth + 1):
        if n == 1:
            out.append((Fraction(1), x))
        else:
            m = max(1, n // 2)
            b = x if n % 2 == 1 else Fraction(1)
            out.append((Fraction(m), b))
    return out

def convergents(x, depth):
    A_prev, A_cur = Fraction(1), Fraction(0)
    B_prev, B_cur = Fraction(0), Fraction(1)
    convs = []
    prod_a = Fraction(1)
    for (a, b) in terms(x, depth):
        prod_a *= a
        A_new = b * A_cur + a * A_prev
        B_new = b * B_cur + a * B_prev
        A_prev, B_prev, A_cur, B_cur = A_cur, B_cur, A_new, B_new
        convs.append((A_cur, B_cur, prod_a))
    return convs

def bracket(x, depth):
    """[lo, hi] = the bracket from convergents depth-1, depth
    (consecutive, alternating). Returns Fractions."""
    convs = convergents(x, depth)
    (A1, B1, _), (A2, B2, _) = convs[-2], convs[-1]
    c1, c2 = A1 / B1, A2 / B2
    return min(c1, c2), max(c1, c2)

def F_mp(xfrac):
    x = mpf(xfrac.numerator) / xfrac.denominator
    return mp.e ** x * (-mp.ei(-x))

def trap_value(xfrac):
    """What the reciprocal-trap CF returns as 'F': 1/F(x)."""
    return 1 / F_mp(xfrac)

if __name__ == '__main__':
    samples = [Fraction(1, 2), Fraction(1), Fraction(3, 2), Fraction(2),
               Fraction(5, 2), Fraction(21, 4), Fraction(10), Fraction(40)]
    lines = []
    allok = True
    for x in samples:
        lo, hi = bracket(x, 60)
        F = F_mp(x)
        flo, fhi = mpf(lo.numerator) / lo.denominator, mpf(hi.numerator) / hi.denominator
        inside = flo <= F <= fhi
        trap = trap_value(x)
        trap_out = not (flo <= trap <= fhi)
        width = fhi - flo
        # determinant identity check at depth 60
        convs = convergents(x, 60)
        A_n, B_n, prod = convs[-1]
        A_m, B_m, _ = convs[-2]
        det = A_n * B_m - A_m * B_n
        det_expected = ((-1) ** (60 + 1)) * prod
        det_ok = det == det_expected
        allok &= inside and trap_out and det_ok
        lines.append(f"x={x}: bracket width={mp.nstr(width, 3)}, contains e^x*E1(x): {inside}, "
                     f"trap 1/F outside bracket: {trap_out}, determinant identity: {det_ok}")
        print(lines[-1])
    print("RUNG 1 PYTHON TESTS:", "PASS" if allok else "FAIL")
    with open('/home/hatch/workspace/bsd-consolidation/clones/143a1/calculator/analytic-e1/e1-bounds-test-transcript.txt', 'w') as f:
        f.write("\n".join(lines) + "\nRUNG 1 PYTHON TESTS: " + ("PASS" if allok else "FAIL") + "\n")
    # literals for the Lean test at x = 5/2, depths 40/41
    convs = convergents(Fraction(5, 2), 41)
    for d in (40, 41):
        A, B, _ = convs[d - 1]
        print(f"LEANTEST depth {d}: A={A.numerator} B={A.denominator} / C={B.numerator} D={B.denominator}")
