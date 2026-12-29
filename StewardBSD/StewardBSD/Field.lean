/-! # The independent counter for L = ℚ(θ), θ³ − 4θ² − 16θ − 112 = 0

Steward's own arithmetic, written from the definition of L and nothing else. It imports nothing from the house
trees and uses no Mathlib.
- An element is `⟨a, b, c, d⟩`, standing for (a + bθ + cθ²)/d with integers a, b, c and denominator d > 0.
- Products reduce θ³ = 4θ² + 16θ + 112 and θ⁴ = 32θ² + 176θ + 448.
- The norm is the determinant of multiplication by the element, divided by d³.
- Integrality (membership in 𝓞_L) is read off the characteristic polynomial: its coefficients are
  tr/d, m₂/d² and det/d³, and the element is integral exactly when all three are integers.

Every fact in Brick 2 is a finite integer computation checked by the kernel (`decide`). -/
namespace StewardBSD

structure El where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

/-- The cubic's coefficients, f = X³ + f2·X² + f1·X + f0. -/
def f2 : Int := -4
def f1 : Int := -16
def f0 : Int := -112

/-- Product of numerators (a + bθ + cθ²)(a' + b'θ + c'θ²), reduced. -/
def mulN (x y : Int × Int × Int) : Int × Int × Int :=
  let (a, b, c) := x
  let (a', b', c') := y
  let t3 := b * c' + c * b'   -- coefficient of θ³
  let t4 := c * c'            -- coefficient of θ⁴
  (a * a' + 112 * t3 + 448 * t4, a * b' + b * a' + 16 * t3 + 176 * t4, a * c' + b * b' + c * a' + 4 * t3 + 32 * t4)

def El.num (x : El) : Int × Int × Int := (x.a, x.b, x.c)
def mk (n : Int × Int × Int) (d : Int) : El := ⟨n.1, n.2.1, n.2.2, d⟩

def mul (x y : El) : El := mk (mulN x.num y.num) (x.d * y.d)
def add (x y : El) : El := ⟨x.a * y.d + y.a * x.d, x.b * y.d + y.b * x.d, x.c * y.d + y.c * x.d, x.d * y.d⟩
def neg (x : El) : El := ⟨-x.a, -x.b, -x.c, x.d⟩
def ofInt (n : Int) : El := ⟨n, 0, 0, 1⟩
def θ : El := ⟨0, 1, 0, 1⟩

/-- Equality of the elements denoted (cross-multiplication; denominators are positive). -/
def same (x y : El) : Bool := x.a * y.d == y.a * x.d && x.b * y.d == y.b * x.d && x.c * y.d == y.c * x.d

/-- The multiplication matrix of a numerator in the basis 1, θ, θ²: its columns are x, x·θ, x·θ². -/
def mcols (n : Int × Int × Int) : (Int × Int × Int) × (Int × Int × Int) × (Int × Int × Int) :=
  (n, mulN n (0, 1, 0), mulN n (0, 0, 1))

def det3 (m : (Int × Int × Int) × (Int × Int × Int) × (Int × Int × Int)) : Int :=
  let ((a1, a2, a3), (b1, b2, b3), (c1, c2, c3)) := m
  a1 * (b2 * c3 - c2 * b3) - b1 * (a2 * c3 - c2 * a3) + c1 * (a2 * b3 - b2 * a3)

def tr3 (m : (Int × Int × Int) × (Int × Int × Int) × (Int × Int × Int)) : Int :=
  let ((a1, _, _), (_, b2, _), (_, _, c3)) := m
  a1 + b2 + c3

/-- Sum of the principal 2×2 minors. -/
def min2 (m : (Int × Int × Int) × (Int × Int × Int) × (Int × Int × Int)) : Int :=
  let ((a1, a2, a3), (b1, b2, b3), (c1, c2, c3)) := m
  (a1 * b2 - b1 * a2) + (a1 * c3 - c1 * a3) + (b2 * c3 - c2 * b3)

/-- The norm of x, as the exact rational det(numerator)/d³, given as (numerator, denominator). -/
def normQ (x : El) : Int × Int := (det3 (mcols x.num), x.d ^ 3)

/-- `N(x) = q` for an integer q. -/
def normIs (x : El) (q : Int) : Bool := det3 (mcols x.num) == q * x.d ^ 3

/-- x lies in 𝓞_L: its characteristic polynomial has integer coefficients. -/
def integral (x : El) : Bool :=
  let m := mcols x.num
  tr3 m % x.d == 0 && min2 m % (x.d ^ 2) == 0 && det3 m % (x.d ^ 3) == 0

/-- The cubic at an integer, and its discriminant for x³ + bx² + cx + d. -/
def fAt (r : Int) : Int := r ^ 3 + f2 * r ^ 2 + f1 * r + f0
def disc : Int := f2 ^ 2 * f1 ^ 2 - 4 * f1 ^ 3 - 4 * f2 ^ 3 * f0 - 27 * f0 ^ 2 + 18 * f2 * f1 * f0

end StewardBSD
