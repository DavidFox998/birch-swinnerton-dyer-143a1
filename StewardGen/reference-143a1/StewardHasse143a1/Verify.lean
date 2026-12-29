import StewardHasse143a1.Ledger
import StewardHasse143a1.Recount
import StewardHasse143a1.Chunk01
import StewardHasse143a1.Chunk02
import StewardHasse143a1.Chunk03
import StewardHasse143a1.Chunk04
import StewardHasse143a1.Chunk05
import StewardHasse143a1.Chunk06
import StewardHasse143a1.Chunk07
import StewardHasse143a1.Chunk08
import StewardHasse143a1.Chunk09
import StewardHasse143a1.Chunk10
import StewardHasse143a1.Chunk11
import StewardHasse143a1.Chunk12
import StewardHasse143a1.Chunk13
import StewardHasse143a1.Chunk14
import StewardHasse143a1.Chunk15
import StewardHasse143a1.Chunk16
import StewardHasse143a1.Chunk17
import StewardHasse143a1.Chunk18
import StewardHasse143a1.Chunk19
import StewardHasse143a1.Chunk20
import StewardHasse143a1.Chunk21
import StewardHasse143a1.Chunk22
import StewardHasse143a1.Chunk23
import StewardHasse143a1.Chunk24
import StewardHasse143a1.Chunk25
import StewardHasse143a1.Chunk26
import StewardHasse143a1.Chunk27
import StewardHasse143a1.Chunk28
import StewardHasse143a1.Chunk29
import StewardHasse143a1.Chunk30
import StewardHasse143a1.Chunk31
import StewardHasse143a1.Chunk32
import StewardHasse143a1.Chunk33
import StewardHasse143a1.Chunk34
import StewardHasse143a1.Chunk35
import StewardHasse143a1.Chunk36
import StewardHasse143a1.Chunk37
import StewardHasse143a1.Chunk38
import StewardHasse143a1.Chunk39
import StewardHasse143a1.Chunk40
import StewardHasse143a1.Chunk41
import StewardHasse143a1.Chunk42
import StewardHasse143a1.Chunk43
import StewardHasse143a1.Chunk44
import StewardHasse143a1.Chunk45
import StewardHasse143a1.Chunk46
import StewardHasse143a1.Chunk47
import StewardHasse143a1.Chunk48
import StewardHasse143a1.Chunk49
import StewardHasse143a1.Chunk50
import StewardHasse143a1.Chunk51
import StewardHasse143a1.Chunk52
import StewardHasse143a1.Chunk53
import StewardHasse143a1.Chunk54
import StewardHasse143a1.Chunk55
import StewardHasse143a1.Chunk56
import StewardHasse143a1.Chunk57
import StewardHasse143a1.Chunk58
import StewardHasse143a1.Chunk59
import StewardHasse143a1.Chunk60
import StewardHasse143a1.Chunk61
import StewardHasse143a1.Chunk62
import StewardHasse143a1.Chunk63
import StewardHasse143a1.Chunk64
import StewardHasse143a1.Chunk65
import StewardHasse143a1.Chunk66
import StewardHasse143a1.Chunk67
import StewardHasse143a1.Chunk68
import StewardHasse143a1.Chunk69
import StewardHasse143a1.Chunk70
import StewardHasse143a1.Chunk71
import StewardHasse143a1.Chunk72
import StewardHasse143a1.Chunk73
import StewardHasse143a1.Chunk74
import StewardHasse143a1.Chunk75
import StewardHasse143a1.Chunk76
import StewardHasse143a1.Chunk77
import StewardHasse143a1.CrossCheck

/-!
# Verification — Steward Hasse 143a1

The master recount theorem. `ledger` is the concatenation of the chunk
lists; `ledger_recount` is assembled from the chunk theorems by
`List.all_append` (no second kernel pass over the entries), and
`ledger_length` pins the entry count. The enumeration cross-checks
(fast recount = direct enumeration on the small primes) live in
CrossCheck.lean.
-/

/-- The full ledger: the chunks concatenated, in prime order. -/
def ledger : List Entry :=
  chunk01 ++ chunk02 ++ chunk03 ++ chunk04 ++ chunk05 ++ chunk06 ++ chunk07 ++ chunk08 ++ chunk09 ++ chunk10 ++ chunk11 ++ chunk12 ++ chunk13 ++ chunk14 ++ chunk15 ++ chunk16 ++ chunk17 ++ chunk18 ++ chunk19 ++ chunk20 ++ chunk21 ++ chunk22 ++ chunk23 ++ chunk24 ++ chunk25 ++ chunk26 ++ chunk27 ++ chunk28 ++ chunk29 ++ chunk30 ++ chunk31 ++ chunk32 ++ chunk33 ++ chunk34 ++ chunk35 ++ chunk36 ++ chunk37 ++ chunk38 ++ chunk39 ++ chunk40 ++ chunk41 ++ chunk42 ++ chunk43 ++ chunk44 ++ chunk45 ++ chunk46 ++ chunk47 ++ chunk48 ++ chunk49 ++ chunk50 ++ chunk51 ++ chunk52 ++ chunk53 ++ chunk54 ++ chunk55 ++ chunk56 ++ chunk57 ++ chunk58 ++ chunk59 ++ chunk60 ++ chunk61 ++ chunk62 ++ chunk63 ++ chunk64 ++ chunk65 ++ chunk66 ++ chunk67 ++ chunk68 ++ chunk69 ++ chunk70 ++ chunk71 ++ chunk72 ++ chunk73 ++ chunk74 ++ chunk75 ++ chunk76 ++ chunk77

/-- The ledger holds exactly 1,223 entries. -/
theorem ledger_length : ledger.length = 1223 := by decide +kernel

/-- The master recount theorem: the recount agrees with every ledger entry. -/
theorem ledger_recount : ledger.all (fun e => decide (recount e.p = e.count)) = true := by
  simp only [ledger, List.all_append, chunk01_recount, chunk02_recount, chunk03_recount, chunk04_recount, chunk05_recount, chunk06_recount, chunk07_recount, chunk08_recount, chunk09_recount, chunk10_recount, chunk11_recount, chunk12_recount, chunk13_recount, chunk14_recount, chunk15_recount, chunk16_recount, chunk17_recount, chunk18_recount, chunk19_recount, chunk20_recount, chunk21_recount, chunk22_recount, chunk23_recount, chunk24_recount, chunk25_recount, chunk26_recount, chunk27_recount, chunk28_recount, chunk29_recount, chunk30_recount, chunk31_recount, chunk32_recount, chunk33_recount, chunk34_recount, chunk35_recount, chunk36_recount, chunk37_recount, chunk38_recount, chunk39_recount, chunk40_recount, chunk41_recount, chunk42_recount, chunk43_recount, chunk44_recount, chunk45_recount, chunk46_recount, chunk47_recount, chunk48_recount, chunk49_recount, chunk50_recount, chunk51_recount, chunk52_recount, chunk53_recount, chunk54_recount, chunk55_recount, chunk56_recount, chunk57_recount, chunk58_recount, chunk59_recount, chunk60_recount, chunk61_recount, chunk62_recount, chunk63_recount, chunk64_recount, chunk65_recount, chunk66_recount, chunk67_recount, chunk68_recount, chunk69_recount, chunk70_recount, chunk71_recount, chunk72_recount, chunk73_recount, chunk74_recount, chunk75_recount, chunk76_recount, chunk77_recount, Bool.and_true]

/-- The master theorem in ∀ form: any entry of the ledger recounts to its count. -/
theorem ledger_recount_all (e : Entry) (he : e ∈ ledger) : recount e.p = e.count :=
  of_decide_eq_true (List.all_eq_true.mp ledger_recount e he)
