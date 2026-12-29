import StewardHasse143a1.Ledger
import StewardHasse143a1.Recount

/-- The cross-check list: every ledger entry at a prime ≤ 200. -/
def xcheckList : List Entry := [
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
  ⟨79, 71, "BSD/BSD_Genesis739_CLOSED.lean", "BSD_E143_card_p79"⟩,
  ⟨83, 83, "BSD/BSD_Genesis740_CLOSED.lean", "BSD_E143_card_p83"⟩,
  ⟨89, 96, "BSD/BSD_Genesis740_CLOSED.lean", "BSD_E143_card_p89"⟩,
  ⟨97, 110, "BSD/BSD_Genesis740_CLOSED.lean", "BSD_E143_card_p97"⟩,
  ⟨101, 83, "BSD/BSD_Genesis741_CLOSED.lean", "BSD_E143_card_p101"⟩,
  ⟨103, 95, "BSD/BSD_Genesis741_CLOSED.lean", "BSD_E143_card_p103"⟩,
  ⟨107, 99, "BSD/BSD_Genesis741_CLOSED.lean", "BSD_E143_card_p107"⟩,
  ⟨109, 105, "BSD/BSD_Genesis741_CLOSED.lean", "BSD_E143_card_p109"⟩,
  ⟨113, 112, "BSD/BSD_Genesis741_CLOSED.lean", "BSD_E143_card_p113"⟩,
  ⟨127, 135, "BSD/BSD_Genesis742_CLOSED.lean", "BSD_E143_card_p127"⟩,
  ⟨131, 113, "BSD/BSD_Genesis742_CLOSED.lean", "BSD_E143_card_p131"⟩,
  ⟨137, 154, "BSD/BSD_Genesis742_CLOSED.lean", "BSD_E143_card_p137"⟩,
  ⟨139, 121, "BSD/BSD_Genesis742_CLOSED.lean", "BSD_E143_card_p139"⟩,
  ⟨149, 135, "BSD/BSD_Genesis742_CLOSED.lean", "BSD_E143_card_p149"⟩,
  ⟨151, 147, "BSD/BSD_Genesis743_CLOSED.lean", "BSD_E143_card_p151"⟩,
  ⟨157, 152, "BSD/BSD_Genesis743_CLOSED.lean", "BSD_E143_card_p157"⟩,
  ⟨163, 167, "BSD/BSD_Genesis743_CLOSED.lean", "BSD_E143_card_p163"⟩,
  ⟨167, 163, "BSD/BSD_Genesis743_CLOSED.lean", "BSD_E143_card_p167"⟩,
  ⟨173, 181, "BSD/BSD_Genesis743_CLOSED.lean", "BSD_E143_card_p173"⟩,
  ⟨179, 194, "BSD/BSD_Genesis743_CLOSED.lean", "BSD_E143_card_p179"⟩,
  ⟨181, 174, "BSD/BSD_Genesis743_CLOSED.lean", "BSD_E143_card_p181"⟩,
  ⟨191, 206, "BSD/BSD_Genesis743_CLOSED.lean", "BSD_E143_card_p191"⟩,
  ⟨193, 217, "BSD/BSD_Genesis744_CLOSED.lean", "BSD_E143_card_p193"⟩,
  ⟨197, 207, "BSD/BSD_Genesis744_CLOSED.lean", "BSD_E143_card_p197"⟩,
  ⟨199, 203, "BSD/BSD_Genesis744_CLOSED.lean", "BSD_E143_card_p199"⟩
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem xcheck_p17 : decide (brute 17 = recount 17) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem xcheck_p19 : decide (brute 19 = recount 19) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem xcheck_p23 : decide (brute 23 = recount 23) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem xcheck_p29 : decide (brute 29 = recount 29) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem xcheck_p31 : decide (brute 31 = recount 31) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem xcheck_p37 : decide (brute 37 = recount 37) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem xcheck_p41 : decide (brute 41 = recount 41) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem xcheck_p43 : decide (brute 43 = recount 43) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem xcheck_p47 : decide (brute 47 = recount 47) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem xcheck_p53 : decide (brute 53 = recount 53) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem xcheck_p59 : decide (brute 59 = recount 59) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem xcheck_p61 : decide (brute 61 = recount 61) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem xcheck_p67 : decide (brute 67 = recount 67) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem xcheck_p71 : decide (brute 71 = recount 71) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem xcheck_p73 : decide (brute 73 = recount 73) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem xcheck_p79 : decide (brute 79 = recount 79) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem xcheck_p83 : decide (brute 83 = recount 83) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem xcheck_p89 : decide (brute 89 = recount 89) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem xcheck_p97 : decide (brute 97 = recount 97) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem xcheck_p101 : decide (brute 101 = recount 101) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem xcheck_p103 : decide (brute 103 = recount 103) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem xcheck_p107 : decide (brute 107 = recount 107) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem xcheck_p109 : decide (brute 109 = recount 109) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem xcheck_p113 : decide (brute 113 = recount 113) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem xcheck_p127 : decide (brute 127 = recount 127) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem xcheck_p131 : decide (brute 131 = recount 131) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem xcheck_p137 : decide (brute 137 = recount 137) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem xcheck_p139 : decide (brute 139 = recount 139) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem xcheck_p149 : decide (brute 149 = recount 149) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem xcheck_p151 : decide (brute 151 = recount 151) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem xcheck_p157 : decide (brute 157 = recount 157) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem xcheck_p163 : decide (brute 163 = recount 163) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem xcheck_p167 : decide (brute 167 = recount 167) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem xcheck_p173 : decide (brute 173 = recount 173) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem xcheck_p179 : decide (brute 179 = recount 179) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem xcheck_p181 : decide (brute 181 = recount 181) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem xcheck_p191 : decide (brute 191 = recount 191) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem xcheck_p193 : decide (brute 193 = recount 193) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem xcheck_p197 : decide (brute 197 = recount 197) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem xcheck_p199 : decide (brute 199 = recount 199) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem recount_eq_brute_small : xcheckList.all (fun e => decide (brute e.p = recount e.p)) = true := by
  rw [List.all_eq_true]
  intro e he
  simp only [xcheckList, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact xcheck_p17
  · exact xcheck_p19
  · exact xcheck_p23
  · exact xcheck_p29
  · exact xcheck_p31
  · exact xcheck_p37
  · exact xcheck_p41
  · exact xcheck_p43
  · exact xcheck_p47
  · exact xcheck_p53
  · exact xcheck_p59
  · exact xcheck_p61
  · exact xcheck_p67
  · exact xcheck_p71
  · exact xcheck_p73
  · exact xcheck_p79
  · exact xcheck_p83
  · exact xcheck_p89
  · exact xcheck_p97
  · exact xcheck_p101
  · exact xcheck_p103
  · exact xcheck_p107
  · exact xcheck_p109
  · exact xcheck_p113
  · exact xcheck_p127
  · exact xcheck_p131
  · exact xcheck_p137
  · exact xcheck_p139
  · exact xcheck_p149
  · exact xcheck_p151
  · exact xcheck_p157
  · exact xcheck_p163
  · exact xcheck_p167
  · exact xcheck_p173
  · exact xcheck_p179
  · exact xcheck_p181
  · exact xcheck_p191
  · exact xcheck_p193
  · exact xcheck_p197
  · exact xcheck_p199

set_option maxHeartbeats 0 in
set_option maxRecDepth 1048576 in
theorem brute_499 : brute 499 = recount 499 := by decide +kernel
