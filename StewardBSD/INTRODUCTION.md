# Meet Steward: a plain-language introduction

*Entangled Technologies · David Fox · 2026-12-28*

**What this is.** This submission carries two proofs about one elliptic curve, *143a1*: y² + y = x³ − x² − x − 2
(its Cremona label; the conductor is 143 = 11 × 13).
- The **tree proof** is the house's machine-checked Lean development, `Towers/BSD/`.
- The **steward proof** is a second, independent recount of the tree's finite arithmetic, `StewardBSD/`.

Each one checks the other.

**Who Steward is.** Steward is a counter. He does not trust a number because it is written down. He recounts it
himself, from the pinned source, in a small Lean program that uses nothing but Lean's own core. That means no
large math library and no code from the tree he is checking. Before he counts, Steward writes down the rules he
will count by. If his count ever disagrees with the tree, he files the disagreement and stops; he never smooths
it over. Every value he reports carries one of four labels:
- *PROVED*: checked here by the Lean kernel;
- *COMPUTED*: calculated but not machine-proved;
- *MEASURED*: taken from an outside instrument;
- *CITED*: a published or house result used as given.

A label is never upgraded.

**What the BSD conjecture asks, in one breath.** An elliptic curve has rational points. The Birch and
Swinnerton-Dyer conjecture predicts how many independent ones there are (the *rank*) from a single analytic
object, the curve's L-function. It also predicts a precise formula that ties several other quantities together,
one of them a mysterious group called Sha (Ш). It is one of the Millennium Prize Problems. **It is not solved
here, and nothing in this submission claims to solve it.**

**What is proved, plainly.**
- **143a1:** rank 1, and the 2-part of Sha is zero.
- **11a1:** rank 0.
- **37a1:** rank 1.
- **389a1:** rank 2.

These are proved in the house tree. Steward's bricks recount the finite core that 143a1's result rests on:
- the field, the units and the primes above 2, 11 and 13 (Brick 2);
- the 10 local rows and their kernel {0, 65}, and the full table of 128 sign checks (Brick 3).

Every one of Steward's recounts agreed with the tree.

**What is not claimed.** Steward makes no claim that Sha is finite. The house's B-L5 step rests on five named
assumptions: SUnitGen, (hγ), (A10)-at-cut, (hα)-mem and (FINAL-11b). Steward carries them word for word as
inputs and never presents them as results. In Brick 4 he checks what they would mean on his 128 counted vectors.
He does not prove them.

**The AI program that explains it.** Steward comes with an explainer program built on the Ophanim BSD
Comptometer. It is a calculator that starts from a curve's a-invariants and works out:
- the conductor;
- the rank by descent;
- the period traps;
- the L-value;
- a balance sheet that has never yet declared a curve "CLOSED".

It can walk a reader through each step and say which label every number carries.
- Live: **ophanim.zerobeacon.ai**
- Record: JSP-000003
- Archive DOI: **10.5281/zenodo.24708601**

**How to check it yourself.** Clone `DavidFox998/birch-swinnerton-dyer-143a1`, check out branch
`steward-count-bsd`, enter `StewardBSD/` and run `sh gate.sh`. The gate:
- builds the tree;
- confirms there is no `sorry` and no `native_decide`;
- prints the axioms of every theorem, which must be the classical trio only;
- byte-compares the five carried assumptions against the tree.
