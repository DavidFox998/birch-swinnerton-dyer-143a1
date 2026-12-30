import StewardLocal36a1.Verify
import StewardLocal36a1.QBlock
import StewardLocal36a1.RankBlock

/-!
# Capstone — Steward Local 36a1 (Brick D)

The steward record of 36a1, assembled. **It proves nothing new.** `stewardRecord` lists each
item at its measured type with its source; `capstone_assembly` is the assembly identity of results
already landed in this tree (Verify.lean, QBlock.lean, RankBlock.lean) and nothing more.

| item | type |
|---|---|
| counts #E(F_p), 1,223 primes | PROVED per entry (Brick A; re-derived here as `ledger_count_all`) |
| a_p = p − #affine | PROVED per entry (`ledger_ap_all`) |
| Q | COMPUTED in Lean from cited local inputs (additive: consistency of the cited inputs, not an independent derivation) |
| rank | CITED (RankBlock.lean) |
| token map | CITED (map hash, 8,559/8,559 recount) |

## Named sockets, verbatim

- Deriving the additive exponents from first principles (Tate/Kodaira type → Sym² exponent) inside Lean is a named open socket.
- The analytic side, full BSD for 36a1, is a named open socket.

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

/-- The steward record of 36a1, each line at its measured type. -/
def stewardRecord : List RecordLine := [
  ⟨"counts #E(F_p) (affine)", ValType.proved, "1,223/1,223 primes 17..9973",
    "Brick A tree pin 44aa5f428a1682c02b6dfcca128cd80183a6f9d407f4e7ff26e9578ec1fb9d26; gate report StewardGen/gate-reports/GATE-REPORT-36a1.md (sha256 04c7078a69a1337d5d0bbacdd3e2aee4dc31c7068825eae914286a9769b63c01); Brick A GATE PASS all seven (fleet), per the COMMAND-STEWARD-BUILDOUT-2026-12-29.md header (Talitha), sha256 050a85fd; re-derived in this tree as ledger_count_all"⟩,
  ⟨"a_p", ValType.proved, "a_p = p - #affine at 1,223 primes",
    "APrime<p>.lean x 1,223, ledger_ap (Verify.lean); Brick B GATE PASS all seven (fleet, incl. the Q amendment), per the COMMAND-STEWARD-BUILDOUT-2026-12-29.md header (Talitha), sha256 050a85fd; the Brick B fleet reports are not staged in the repo at this head"⟩,
  ⟨"Q", ValType.computed, "Q = 36",
    "qComputed (QBlock.lean) over cited local data (D5.html:6100 banked); additive: consistency of the cited inputs, not an independent derivation"⟩,
  ⟨"rank", ValType.cited, "0",
    "D5.html:6103 (the curve's D5 record, Rank row)"⟩,
  ⟨"token map", ValType.cited, "8,559 tokens, map hash 4454613918847101b3452395681619af964a8ea290ec575aaa867fbbd66ffa97",
    "StewardGen/token-map.json; StewardGen/tokenmap/RECORD-TOKENMAP.md; token map GATE PASS, 8,559/8,559 stranger recount, per the COMMAND-STEWARD-BUILDOUT-2026-12-29.md header (Talitha), sha256 050a85fd"⟩
]

/-- The named sockets, verbatim. -/
def sockets : List String := [
  "Deriving the additive exponents from first principles (Tate/Kodaira type → Sym² exponent) inside Lean is a named open socket.",
  "The analytic side, full BSD for 36a1, is a named open socket."
]

/-- The standing fence, verbatim. -/
def fence : String := "No finiteness claim on BSD, anywhere."

/-- The assembly identity: the landed results of this tree, together. Proves nothing new. -/
theorem capstone_assembly :
    (∀ e, e ∈ ledger → recount e.p = e.count) ∧ (∀ e, e ∈ ledger → ap e.p = e.ap) ∧
      qComputed = 36 ∧ rankRecord.typing = ValType.cited :=
  ⟨ledger_count_all, ledger_ap_all, q_computed_eq, rank_typing_cited⟩

/-- Every record line carries its source. -/
theorem capstone_sourced : stewardRecord.all (fun l => l.source != "") = true := by
  decide +kernel

/-- No rank line is typed PROVED. -/
theorem capstone_rank_not_proved :
    stewardRecord.all (fun l => l.item != "rank" || l.typing != ValType.proved) = true := by
  decide +kernel
