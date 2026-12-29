import StewardHasse37a1.Ledger
import StewardHasse37a1.Prime9973
-- e2: through structure projections, as the bundle goal looks after rfl
example : decide (recount (Entry.p ⟨9973, 9819, "a", "b"⟩) = Entry.count ⟨9973, 9819, "a", "b"⟩) = true := prime9973_recount
