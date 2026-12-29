import StewardHasse143a1.Ledger
import StewardHasse143a1.Recount

/-- Chunk 01 of the ledger: 16 entries, primes 17 .. 79. -/
def chunk01 : List Entry := [
  ⟨17, 21, "BSD/BSD_Genesis736_CLOSED.lean", "BSD_E143_card_p17"⟩,
  ⟨19, 17, "BSD/BSD_Genesis736_CLOSED.lean", "BSD_E143_card_p19"⟩,
  ⟨23, 16, "BSD/BSD_Genesis736_CLOSED.lean", "BSD_E143_card_p23"⟩,
  ⟨29, 31, "BSD/BSD_Genesis736_CLOSED.lean", "BSD_E143_card_p29"⟩,
  ⟨31, 34, "BSD/BSD_Genesis738_CLOSED.lean", "BSD_E143_card_p31"⟩,
  ⟨37, 48, "BSD/BSD_Genesis738_CLOSED.lean", "BSD_E143_card_p37"⟩,
  ⟨41, 31, "BSD/BSD_Genesis738_CLOSED.lean", "BSD_E143_card_p41"⟩,
  ⟨43, 47, "BSD/BSD_Genesis738_CLOSED.lean", "BSD_E143_card_p43"⟩,
  ⟨47, 51, "BSD/BSD_Genesis738_CLOSED.lean", "BSD_E143_card_p47"⟩,
  ⟨53, 51, "BSD/BSD_Genesis738_CLOSED.lean", "BSD_E143_card_p53"⟩,
  ⟨59, 60, "BSD/BSD_Genesis738_CLOSED.lean", "BSD_E143_card_p59"⟩,
  ⟨61, 63, "BSD/BSD_Genesis738_CLOSED.lean", "BSD_E143_card_p61"⟩,
  ⟨67, 68, "BSD/BSD_Genesis738_CLOSED.lean", "BSD_E143_card_p67"⟩,
  ⟨71, 80, "BSD/BSD_Genesis739_CLOSED.lean", "BSD_E143_card_p71"⟩,
  ⟨73, 89, "BSD/BSD_Genesis739_CLOSED.lean", "BSD_E143_card_p73"⟩,
  ⟨79, 71, "BSD/BSD_Genesis739_CLOSED.lean", "BSD_E143_card_p79"⟩
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem chunk01_p17 : decide (recount 17 = 21) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem chunk01_p19 : decide (recount 19 = 17) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem chunk01_p23 : decide (recount 23 = 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem chunk01_p29 : decide (recount 29 = 31) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem chunk01_p31 : decide (recount 31 = 34) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem chunk01_p37 : decide (recount 37 = 48) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem chunk01_p41 : decide (recount 41 = 31) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem chunk01_p43 : decide (recount 43 = 47) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem chunk01_p47 : decide (recount 47 = 51) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem chunk01_p53 : decide (recount 53 = 51) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem chunk01_p59 : decide (recount 59 = 60) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem chunk01_p61 : decide (recount 61 = 63) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem chunk01_p67 : decide (recount 67 = 68) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem chunk01_p71 : decide (recount 71 = 80) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem chunk01_p73 : decide (recount 73 = 89) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem chunk01_p79 : decide (recount 79 = 71) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem chunk01_recount : chunk01.all (fun e => decide (recount e.p = e.count)) = true := by
  rw [List.all_eq_true]
  intro e he
  simp only [chunk01, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chunk01_p17
  · exact chunk01_p19
  · exact chunk01_p23
  · exact chunk01_p29
  · exact chunk01_p31
  · exact chunk01_p37
  · exact chunk01_p41
  · exact chunk01_p43
  · exact chunk01_p47
  · exact chunk01_p53
  · exact chunk01_p59
  · exact chunk01_p61
  · exact chunk01_p67
  · exact chunk01_p71
  · exact chunk01_p73
  · exact chunk01_p79
