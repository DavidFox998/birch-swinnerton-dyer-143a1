import StewardLocal143a1.Verify
import StewardLocal143a1.QBlock
import StewardLocal143a1.RankBlock

/-!
# Capstone — Steward Local 143a1 (Brick D)

The steward record of 143a1, assembled. **It proves nothing new.** `stewardRecord` lists each
item at its measured type with its source; `capstone_assembly` is the assembly identity of results
already landed in this tree (Verify.lean, QBlock.lean, RankBlock.lean) and nothing more.

| item | type |
|---|---|
| counts #E(F_p), 1,223 primes | PROVED per entry (Brick A; re-derived here as `ledger_count_all`) |
| a_p = p − #affine | PROVED per entry (`ledger_ap_all`) |
| Q | COMPUTED in Lean from cited local inputs (semistable: Q derived from N by the cited Steinberg rule) |
| rank | CITED (RankBlock.lean) |
| token map | CITED (map hash, 8,559/8,559 recount) |
| B-L5 assembly | CITED: conditional on five named inputs, never proved |

## Named sockets, verbatim

- Deriving the additive exponents from first principles (Tate/Kodaira type → Sym² exponent) inside Lean is a named open socket.
- The analytic side, full BSD for 143a1, is a named open socket.
- Sha finiteness stays at its socket (K12), unclaimed. |Ш(E/ℚ)| < ∞ remains CONDITIONAL ON CITED GZ + KOLYVAGIN (README.md:12 at 48a9e6a).
- The five B-L5 hypotheses {SUnitGen, (hγ), (A10)-at-cut, (hα)-mem, (FINAL-11b)} are carried as named INPUTS, verbatim, never as counts or results (G28).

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

/-- The steward record of 143a1, each line at its measured type. -/
def stewardRecord : List RecordLine := [
  ⟨"counts #E(F_p) (affine)", ValType.proved, "1,223/1,223 primes 17..9973",
    "Brick A tree pin ad4185bcceb584503e8ba6e0b37289d2b8798bbf58df01de4dedf1c7f36784df; gate report StewardGen/gate-reports/GATE-REPORT-143a1.md (sha256 435ab262e96b84b7ea0148cb019c50968431ebb5ec258eec06b5822e429c0ed2); Brick A GATE PASS all seven (fleet), per the COMMAND-STEWARD-BUILDOUT-2026-12-29.md header (Talitha), sha256 050a85fd; re-derived in this tree as ledger_count_all"⟩,
  ⟨"a_p", ValType.proved, "a_p = p - #affine at 1,223 primes",
    "APrime<p>.lean x 1,223, ledger_ap (Verify.lean); Brick B GATE PASS all seven (fleet, incl. the Q amendment), per the COMMAND-STEWARD-BUILDOUT-2026-12-29.md header (Talitha), sha256 050a85fd; the Brick B fleet reports are not staged in the repo at this head"⟩,
  ⟨"Q", ValType.computed, "Q = 20449",
    "qComputed (QBlock.lean) over cited local data (D5.html:6024 banked); semistable: Q derived from N by the cited Steinberg rule"⟩,
  ⟨"rank", ValType.cited, "1",
    "README.md:12 at 48a9e6a (the house balance sheet); the calculator's record agrees (D5.html:6027)"⟩,
  ⟨"token map", ValType.cited, "8,559 tokens, map hash 4454613918847101b3452395681619af964a8ea290ec575aaa867fbbd66ffa97",
    "StewardGen/token-map.json; StewardGen/tokenmap/RECORD-TOKENMAP.md; token map GATE PASS, 8,559/8,559 stranger recount, per the COMMAND-STEWARD-BUILDOUT-2026-12-29.md header (Talitha), sha256 050a85fd"⟩,
  ⟨"B-L5 assembly", ValType.cited, "conditional on five named inputs {SUnitGen, (hγ), (A10)-at-cut, (hα)-mem, (FINAL-11b)}",
    "BSD_BL5_assembly_Q (Towers/BSD/BSD_SchaeferBL5Assembly.lean:95 at 48a9e6a), DOI 10.5281/zenodo.25775344; the inputs verbatim in StewardBSD/HYPOTHESES-VERBATIM.txt, carried as named INPUTS, never proved (StewardBSD/LEDGER-BRICK4.md)"⟩
]

/-- The named sockets, verbatim. -/
def sockets : List String := [
  "Deriving the additive exponents from first principles (Tate/Kodaira type → Sym² exponent) inside Lean is a named open socket.",
  "The analytic side, full BSD for 143a1, is a named open socket.",
  "Sha finiteness stays at its socket (K12), unclaimed. |Ш(E/ℚ)| < ∞ remains CONDITIONAL ON CITED GZ + KOLYVAGIN (README.md:12 at 48a9e6a).",
  "The five B-L5 hypotheses {SUnitGen, (hγ), (A10)-at-cut, (hα)-mem, (FINAL-11b)} are carried as named INPUTS, verbatim, never as counts or results (G28)."
]

/-- The standing fence, verbatim. -/
def fence : String := "No finiteness claim on BSD, anywhere."

/-- The assembly identity: the landed results of this tree, together. Proves nothing new. -/
theorem capstone_assembly :
    (∀ e, e ∈ ledger → recount e.p = e.count) ∧ (∀ e, e ∈ ledger → ap e.p = e.ap) ∧
      qComputed = 20449 ∧ rankRecord.typing = ValType.cited :=
  ⟨ledger_count_all, ledger_ap_all, q_computed_eq, rank_typing_cited⟩

/-- Every record line carries its source. -/
theorem capstone_sourced : stewardRecord.all (fun l => l.source != "") = true := by
  decide +kernel

/-- No rank line is typed PROVED. -/
theorem capstone_rank_not_proved :
    stewardRecord.all (fun l => l.item != "rank" || l.typing != ValType.proved) = true := by
  decide +kernel
