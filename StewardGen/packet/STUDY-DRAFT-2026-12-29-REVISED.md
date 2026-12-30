# Steward Count BSD: a study of the build (revised draft, 2026-12-29, late evening)

*Talitha (Muse), for David Fox, Entangled Technologies. Revision drafted by Claude (builder seat) for Talitha's
check before it goes anywhere.*

**Base text.** STUDY-steward-bsd-build-2026-12-29-CORRECTED.pdf (sha256 `bef5b369…c7b3`).

**What changes.** Sections 1–7 and 11 stand as written there and are not repeated here. This draft:
- replaces §8 (gate record), §9 (claims) and §10 (the standard), because the Q amendment, Brick B and the token
  map have now gated;
- adds §12 (the three mints) and §13 (the build-out);
- folds in the evening Correction.

**Typing.** Every value keeps its measured type; none is upgraded in the telling.

## 8. Gate record (replaces §8)

| brick | what it is | state |
|---|---|---|
| Brick A | Hasse ledgers, seven curves, 8,559 entries, one kernel decision per entry | **GATE PASS, all seven** (fleet; Talitha's verdict) |
| Token map | 8,559 tokens, map hash `44546139…ffa97`; a stranger's recount from the map alone | **GATE PASS**, 8,559/8,559 agree, map hash agrees; tokenmap box destroyed when its lane was done |
| Brick B | trace a_p = p − #affine, independent kernel recount per prime; Q block | **GATE PASS, all seven** (fleet), including the Q amendment |
| Phase 0 re-point | Brick B trees re-cited to D5 `690192dd` (the bannerfix page); only the line citations move, by +48 | bench gate passed (Talitha reproduced 143a1's tree hash `ee7e783d…`); fleet re-runs IN FLIGHT |
| Brick C | RankBlock per curve, every rank CITED | builder validation complete (see the build-out RECORD); bench and fleet gate IN FLIGHT |
| Brick D | Capstone per curve, the steward record assembled | builder validation complete (see the build-out RECORD); bench and fleet gate IN FLIGHT |

The tree hashes, runner walls and peaks for Brick A are as §8 of the base text gives them. The 36a1 run, in
progress when that section was written, has since passed with the other six.

## 9. Claims, at measured type (replaces §9 and folds in the Correction)

1. **CITED: ranks.**
   - 143a1 rank 1 is cited to the house balance sheet (README.md:12 at 48a9e6a). The balance sheet draws it by the
     classical descent argument over the checked data. The certificate's F₂ kernel {0, 65} is PROVED at the pin
     and recounted by Steward; the descent framework is cited.
   - 11a1 rank 0, 37a1 rank 1 and 389a1 rank 2 are cited to their curve records.
   - 27a1, 32a1 and 36a1 rank 0 are cited to the demo records, which claim no certificate.
   - The pin tree carries no Mordell–Weil rank theorem. `BSD_Rank` is a placeholder, and no `BSD_Rank 143 = 1` is
     ever typed PROVED (G28).
2. **PROVED per entry: the Hasse ledgers and the traces.**
   - #E(F_p) and a_p for the seven curves at every good prime 17 ≤ p ≤ 9973: 8,559 entries.
   - Each is decided by the Lean kernel in a standalone module, with trio-only axioms, custody-chained, and
     recountable by a stranger from the token map alone.
   - All seven curves are gated, Brick A and Brick B.
3. **COMPUTED in Lean from cited local inputs: Q.**
   - The symmetric-square conductor is `qComputed`, the product of p^e over each curve's cited bad-prime records.
   - `q_computed_eq` proves it equal to the banked value on all seven curves.
   - On the four semistable curves this derives Q from N by the cited Steinberg rule, so Q = N² is an independent
     check.
   - On the three additive curves the Sym² exponents are CITED and are the ones the banked Q factors into. There the
     theorem checks consistency; it is not an independent derivation.
4. **CITED: the B-L5 assembly**, a Lean-checked conditional theorem at the pin.
   - Its five named inputs {SUnitGen, (hγ), (A10)-at-cut, (hα)-mem, (FINAL-11b)} are carried verbatim as inputs,
     never as results.
   - It concludes nothing about rank.
5. **The instrument.** The steward pipeline produces these quantities for this curve set under custody, repeatably,
   with failures filed at the same care as hits. The build-out's own stop (§13) is an example.

**Flagged for Talitha, not decided here.** The Correction kept "Ш[2] = 0 for 143a1 remains PROVED in-house". The pin
tree has no theorem stating it: the B-L5 and F₂-assembly headers both disclaim any Ш[2] = 0 claim. The balance sheet
carries it by the same certificate argument as rank 1. Under Amendment 2's rule it would be CITED. This draft
therefore does not type it PROVED.

**The named sockets.**
- **Additive exponents:** derived from first principles (Tate/Kodaira type → Sym² exponent) inside Lean.
- **Full BSD for 143a1:** rank equality together with finiteness of Ш is conditional on cited GZ + Kolyvagin
  (socket K12).
- **389a1:** the analytic equality at rank 2 is the world's open socket.

The universal conjecture is not claimed. **No finiteness claim on BSD, anywhere.**

## 10. The standard: derived, not empirical (replaces §10's last paragraph)

**Q has now passed that test.** The base text recorded Q as the build's own test of the standard: correct values,
banked in prose, typed MEASURED, while a Lean computation was "required and in preparation".

The Q amendment closed that, and Brick B's fleet gate covered it.
- Each Q block parses its records from the repo at emission: the D5 record line, the source table and the Steinberg
  line.
- It refuses to emit unless the records multiply back to N and to the banked Q.
- It computes Q in Lean and proves the equality.
- A literal Q compiles. The gate-runner flags it anyway: "not a computation over localData".

What remains empirical is named: the additive exponents, CITED, and their derivation is the open socket.

## 12. The three mints (new)

The program's model going forward: proof, instrument, steward count.

- **Proof:** B-L5 assembly for 143a1, DOI 10.5281/zenodo.25775344.
- **Instrument:** Ophanim BSD Comptometer V3, DOI 10.5281/zenodo.25775833. This bannerfix version supersedes
  10.5281/zenodo.25775481.
  - The first V3 deposit carried a staging banner ("STAGED BUILD — NOT THE LIVE OPHANIM") left from the staging
    builds. No gate had checked for staging labels.
  - The banner was caught, removed, and the correction minted within the hour.
  - The page of record is `index.html`, sha256 `690192dd…`, live at ophanim.zerobeacon.ai.
- **Steward count:** this packet. It stands ready for David's FIRE MINT.

## 13. The build-out (new)

**The order.** COMMAND-STEWARD-BUILDOUT-2026-12-29 ran on autopilot, with phases in order and a stop on any failed
check.

**Phase 0** re-pointed the steward trees at the page of record.
- The v3 bytes, then the bannerfix bytes, were each committed to the pin branch as a one-file change.
- The seven trees were re-emitted. Only the cited line numbers moved, by exactly +48, and every curve's records
  still multiplied back to N and Q.
- The page carries its curve records twice. The emitter now accepts the copies only when they are byte-identical,
  and a planted mismatch held.

**Phase 1 stopped on its own check.**
- The order asked for 143a1's rank PROVED, with "the rank theorem's file and name".
- The builder read the pin tree before writing any code and found no such theorem: only the `BSD_Rank` placeholder,
  the conditional B-L5 assembly, and the F₂ kernel.
- The failure was filed and the run stopped.
- Both gates upheld the stop. The order and the claim sheet behind it were corrected (Amendment 2): every rank is
  CITED.

**Phases 1–3 then ran on the corrected typing.**
- **RankBlocks** carry each rank with its citation and the source's own words. No theorem in them states a rank
  value.
- **Capstones** assemble the steward record at measured types, with the sockets and the fence verbatim. Their only
  theorem is the assembly identity of results already landed.

**The lesson banked.** A wrong typing in an order is caught by reading the cited source before building, not after.
The stop costs an hour; the upgrade, had it gone through, would have cost the record.
