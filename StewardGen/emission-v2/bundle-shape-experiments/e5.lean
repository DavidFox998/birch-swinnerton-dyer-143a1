import StewardHasse37a1.Ledger
import StewardHasse37a1.Prime9973
import StewardHasse37a1.Prime9967
-- e5: simp-only assembly over List.all_cons with the prime theorems as rewrite rules (no options)
def b2 : List Entry := [⟨9967, 9965, "a", "b"⟩, ⟨9973, 9819, "a", "b"⟩]
theorem b2_recount : b2.all (fun e => decide (recount e.p = e.count)) = true := by
  simp only [b2, List.all_cons, List.all_nil, prime9967_recount, prime9973_recount, Bool.and_true]
#print axioms b2_recount
