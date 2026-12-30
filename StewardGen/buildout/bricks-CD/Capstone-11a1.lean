import StewardLocal11a1.Verify
import StewardLocal11a1.QBlock
import StewardLocal11a1.RankBlock

/-!
# Capstone — Steward Local 11a1 (Brick D)

The steward record of 11a1, assembled. **It proves nothing new.** `stewardRecord` lists each
item at its measured type with its source; `capstone_assembly` is the assembly identity of results
already landed in this tree (Verify.lean, QBlock.lean, RankBlock.lean) and nothing more.

| item | type |
|---|---|
| counts #E(F_p), 1,223 primes | PROVED per entry (Brick A; re-derived here as `ledger_count_all`) |
| a_p = p − #affine | PROVED per entry (`ledger_ap_all`) |
| Q | COMPUTED in Lean from cited local inputs (semistable: Q derived from N by the cited Steinberg rule) |
| rank | CITED (RankBlock.lean) |
| token map | CITED (map hash, 8,559/8,559 recount) |

## Named sockets, verbatim

- Deriving the additive exponents from first principles (Tate/Kodaira type → Sym² exponent) inside Lean is a named open socket.
- The analytic side, full BSD for 11a1, is a named open socket.

## Fence

No finiteness claim on BSD, anywhere.
-/

/-- One line of the steward record. -/
structure RecordLine where
  item : String
  typing : ValType
  value : String
  source : String
  deriving DecidableEq, Repr

/-- The steward record of 11a1, each line at its measured type. -/
def stewardRecord : List RecordLine := [
  ⟨"counts #E(F_p) (affine)", ValType.proved, "1,223/1,223 primes 17..9973",
    "Brick A tree pin 3af155acdf7f710b408ec3ba015ccb2c75726d43ff0b95de63331aafd8bad364; gate report StewardGen/gate-reports/GATE-REPORT-11a1.md (sha256 d63749b536cd18fad5e999fe17aa16670c90716b68bdb9482068ed1a1b573647); Brick A GATE PASS all seven (fleet), per the COMMAND-STEWARD-BUILDOUT-2026-12-29.md header (Talitha), sha256 050a85fd; re-derived in this tree as ledger_count_all"⟩,
  ⟨"a_p", ValType.proved, "a_p = p - #affine at 1,223 primes",
    "APrime<p>.lean x 1,223, ledger_ap (Verify.lean); Brick B GATE PASS all seven (fleet, incl. the Q amendment), per the COMMAND-STEWARD-BUILDOUT-2026-12-29.md header (Talitha), sha256 050a85fd; the Brick B fleet reports are not staged in the repo at this head"⟩,
  ⟨"Q", ValType.computed, "Q = 121",
    "qComputed (QBlock.lean) over cited local data (D5.html:6068 banked); semistable: Q derived from N by the cited Steinberg rule"⟩,
  ⟨"rank", ValType.cited, "0",
    "D5.html:6071 (the curve's D5 record, Rank row)"⟩,
  ⟨"token map", ValType.cited, "8,559 tokens, map hash 4454613918847101b3452395681619af964a8ea290ec575aaa867fbbd66ffa97",
    "StewardGen/token-map.json; StewardGen/tokenmap/RECORD-TOKENMAP.md; token map GATE PASS, 8,559/8,559 stranger recount, per the COMMAND-STEWARD-BUILDOUT-2026-12-29.md header (Talitha), sha256 050a85fd"⟩
]

/-- The named sockets, verbatim. -/
def sockets : List String := [
  "Deriving the additive exponents from first principles (Tate/Kodaira type → Sym² exponent) inside Lean is a named open socket.",
  "The analytic side, full BSD for 11a1, is a named open socket."
]

/-- The standing fence, verbatim. -/
def fence : String := "No finiteness claim on BSD, anywhere."

/-- The assembly identity: the landed results of this tree, together. Proves nothing new. -/
theorem capstone_assembly :
    (∀ e, e ∈ ledger → recount e.p = e.count) ∧ (∀ e, e ∈ ledger → ap e.p = e.ap) ∧
      qComputed = 121 ∧ rankRecord.typing = ValType.cited :=
  ⟨ledger_count_all, ledger_ap_all, q_computed_eq, rank_typing_cited⟩

/-- Every record line carries its source. -/
theorem capstone_sourced : stewardRecord.all (fun l => l.source != "") = true := by
  decide +kernel

/-- No rank line is typed PROVED. -/
theorem capstone_rank_not_proved :
    stewardRecord.all (fun l => l.item != "rank" || l.typing != ValType.proved) = true := by
  decide +kernel
