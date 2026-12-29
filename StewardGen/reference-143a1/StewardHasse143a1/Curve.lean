import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum.Prime
import StewardHasse143a1.Recount

/-!
# The curve, stated over F_p — Steward Hasse 143a1

The specification the ledger counts: E : y² + y = x³ − x² − x − 2 over
ZMod p, as a Finset of affine points. The brick's counting is done by the
Nat functions in Recount.lean (`brute` is this same set counted by
enumeration over `List.range p`; `recount` is the fast form proved equal
to it on the small-prime prefix in Verify.lean). The two bridge examples
below tie the ZMod statement to the Nat count at the two smallest
ledger primes, by `decide`.
-/

/-- The affine points of E over `ZMod p`, as a Finset. -/
def E143Points (p : ℕ) [Fact p.Prime] : Finset (ZMod p × ZMod p) :=
  Finset.univ.filter fun pt => pt.2 ^ 2 + pt.2 = pt.1 ^ 3 - pt.1 ^ 2 - pt.1 - 2

private instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩

/-- Bridge at p = 17: the ZMod point set has the Nat enumeration's count. -/
example : (E143Points 17).card = brute 17 := by decide

/-- Bridge at p = 19. -/
example : (E143Points 19).card = brute 19 := by decide
