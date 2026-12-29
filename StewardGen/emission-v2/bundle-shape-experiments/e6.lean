import StewardHasse37a1.Ledger
import StewardHasse37a1.Prime9973
-- e6: the term the kernel must check, built directly: Eq.mpr-free, projections reduced by show
def b1 : List Entry := [⟨9973, 9819, "a", "b"⟩]
theorem b1_recount : b1.all (fun e => decide (recount e.p = e.count)) = true := by
  rw [List.all_eq_true]
  intro e he
  simp only [b1, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl
  show decide (recount 9973 = 9819) = true
  exact prime9973_recount
