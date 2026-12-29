/-!
# The recount — Steward Hasse 143a1

The independent counting function of this brick. Core Lean only: nothing
here is imported from the tree the ledger was extracted from, and nothing
from Mathlib — a stranger needs only this file and the ledger to recount.

The curve is E : y² + y = x³ − x² − x − 2 (Cremona label 143a1).
For an odd prime p, the affine point count is

  #E(F_p) = Σ_{x ∈ F_p} #{y ∈ F_p : y² + y = f(x)},   f(x) = x³ − x² − x − 2.

For each x, the values y² + y are counted through z = 2y + 1, a bijection
of F_p (p odd): y² + y = c ⟺ z² = 1 + 4c. So #{y} = #{z : z² = 1 + 4·f(x)},
and the number of square roots of a residue is read off by Euler's
criterion. `recount` is that character sum. `brute` is the same count by
direct enumeration of all pairs (x, y) — slow, and used in this brick only
as the cross-check on the small primes (see Verify.lean), where the two
are proved equal. The agreement of `recount` with every ledger entry is
the brick's main theorem (Ledger.lean / Bands).
-/

/-- Right-hand side of E: y² + y = x³ − x² − x − 2, reduced mod p (Nat arithmetic). -/
def fMod (p x : Nat) : Nat :=
  let x2 := (x * x) % p
  let x3 := (x2 * x) % p
  (x3 + 2 * p - (x2 + x + 2)) % p

/-- Modular exponentiation by squaring: powMod p a e = a^e % p.
    All intermediates stay below p². The fuel (64) bounds the bit loop;
    the loop exits as soon as the exponent is consumed (at most 13
    iterations for any exponent below 2^13). Plain `a ^ e` is NOT used:
    measured at this pin it builds the full power (a ~20,000-digit
    intermediate at p = 9929) and was OOM-killed in benchmarking. -/
def powMod (p a e : Nat) : Nat :=
  go 64 a e 1
where
  go (fuel : Nat) (a e acc : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | fuel + 1 =>
        if e = 0 then acc
        else
          let acc' := if e % 2 = 1 then (acc * a) % p else acc
          go fuel ((a * a) % p) (e / 2) acc'

/-- Number of square roots of d in F_p (p odd), by Euler's criterion:
    1 if d = 0, 2 if d is a nonzero square, 0 otherwise. -/
def sqRoots (p d : Nat) : Nat :=
  if d % p = 0 then 1
  else if powMod p d ((p - 1) / 2) = 1 then 2
  else 0

/-- The recount: affine #E(F_p) as a character sum (see the file header). -/
def recount (p : Nat) : Nat :=
  (List.range p).foldl (fun acc x => acc + sqRoots p ((1 + 4 * fMod p x) % p)) 0

/-- Direct enumeration: count the pairs (x, y), x y < p, satisfying the
    equation mod p. The obvious count, at O(p²); the cross-check anchor. -/
def brute (p : Nat) : Nat :=
  (List.range p).foldl (fun acc x =>
    acc + (List.range p).countP (fun y => (y * y + y) % p == fMod p x)) 0
