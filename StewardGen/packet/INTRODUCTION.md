# Steward Count BSD: introduction to the packet

*Entangled Technologies · David Fox · 2026-12-29. Draft for David's own words. Assembled by Claude (builder seat);
not minted, not sent.*

> "The proof, the instrument, and the count — the model for the opera going forward."
> (David's framing, as relayed by Talitha, 2026-12-29)

This packet is the third of three. Together they show one piece of Clay mathematics three ways.

**The proof.** The house's Lean development for the elliptic curve 143a1 (y² + y = x³ − x² − x − 2, conductor 143 =
11 × 13) ends at the B-L5 assembly. B-L5 is a machine-checked theorem that holds on five named assumptions, and
those assumptions are stated in full and never hidden. It is minted as **10.5281/zenodo.25775344**.

**The instrument.** The Ophanim BSD Comptometer is a calculator. It starts from a curve's coefficients and works out
the conductor, the local data, the ranks as the records carry them, the period and the L-value. It says which label
every number carries.
- Live at **ophanim.zerobeacon.ai**.
- Minted as **10.5281/zenodo.25775833**. The page of record has sha256 `690192dd…`.

**The steward count.** This packet. Steward is a counter who trusts nothing because it is written down. For seven
curves (143a1, 11a1, 37a1, 389a1, 27a1, 32a1, 36a1) he recounts every finite quantity the calculator shows from a
pinned source, in small Lean programs, on rented machines.
- **#E(F_p) and a_p** at all 8,559 good primes from 17 to 9973, each decided by the Lean kernel in its own module.
- **Q**, the symmetric-square conductor, computed in Lean from cited local data.

Each value carries one of four labels, and a label is never upgraded:
- *PROVED*: checked here by the Lean kernel;
- *COMPUTED*: calculated in Lean from cited inputs;
- *MEASURED*: taken from an outside instrument;
- *CITED*: a published or house result, used as given.

**What is claimed, plainly.**
- The 8,559 counts and traces: PROVED, entry by entry.
- Q: COMPUTED in Lean for all seven curves. On the four semistable curves this derives Q from N. On the three
  additive curves it checks that the cited inputs agree.
- The ranks are CITED:
  - 143a1 rank 1, to the house balance sheet (its 2-descent certificate's kernel is PROVED in the house tree and
    recounted by Steward);
  - 11a1 rank 0, 37a1 rank 1 and 389a1 rank 2, to their records;
  - the three additive curves' rank 0, to demo records that claim no certificate.

No rank is typed PROVED: the house tree has no Lean theorem stating one.

**What is not claimed.** The Birch and Swinnerton-Dyer conjecture is not solved here, for these curves or any
other. Sha finiteness is not claimed. **No finiteness claim on BSD, anywhere.** The open questions are named as
sockets:
- the additive exponents from first principles;
- the analytic side of BSD for each curve;
- for 143a1, the Gross–Zagier + Kolyvagin route.

**How to check it yourself.** Do not believe it; recount it.
1. Clone `DavidFox998/birch-swinnerton-dyer-143a1` and check out branch `steward-count-bsd`.
2. Emit any curve's tree with `python3 StewardGen/emit_local.py <curve> --layers CD`.
3. Run `python3 StewardGen/gate_runner.py <curve> <tree> --out <dir>`.

The runner builds the tree and censuses `sorry` two ways. It prints the axioms of every theorem, which must be the
classical trio or fewer. It re-reads every cited source and compares. It ends with one line, `GATE: PENDING
TALITHA`, because the verdict is always a person's.
