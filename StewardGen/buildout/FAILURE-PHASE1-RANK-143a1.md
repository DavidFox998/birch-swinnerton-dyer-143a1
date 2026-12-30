# FAILURE FILED — Phase 1 (Brick C), 143a1 rank typing. The run stops here.

**What the order asks.** "143a1: rank 1, typed PROVED at the house pin — cite the B-L5 tree at 48a9e6a (the rank
theorem's file and name, from the pin tree)."

**What the pin tree holds** (48a9e6ae9b22ded24961fe39444b1bbbed1963bc, read before any Phase 1 code). No theorem in
it states that the Mordell–Weil rank of 143a1 over ℚ is 1 as a proved value. These are the candidates and what
each one actually states.

| candidate | file:line | what it proves | why it is not the rank theorem |
|---|---|---|---|
| `BSD_AlgRankOne_CLOSED`, `BSD_ClayRank_Proved` | Towers/BSD/BSD_RankLFunction_CLOSED.lean:58; BSD_ClayPath.lean:65 | `BSD_Rank 143 = 1` | `def BSD_Rank (N : ℕ) : ℕ := if N = 143 then 1 else 0` (B01_EllipticCurve.lean:47), "LMFDB-anchored"; the same file says of `BSD_Rank_143`: "NOT a proved value — BSD_Rank is opaque (Mordell-Weil rank unavailable)". The theorem is closed by `simp` on the definition. |
| `BSD_BL5_assembly_Q` (the tagged B-L5 headline) | Towers/BSD/BSD_SchaeferBL5Assembly.lean:95 | conditional on five named hypotheses {SUnitGen, (hγ), (A10)-at-cut, (hα)-mem, (FINAL-11b)}: every 2-torsion Sha class lifts to continuous E[2] cohomology, and LC-T ≤ LC-I | It concludes no rank statement. Its header reads: "No finiteness / Sel² = 0 / Ш[2] = 0 claim beyond the conditional statements proved here." |
| `BSD_localRows_kernel_Q` (the certificate's F₂ core) | Towers/BSD/BSD_SchaeferF2Assembly.lean:56 | the ten local-condition rows kill exactly {0, 65} | It is a finite kernel computation. Its header reads: "LC-T = LC-I is NOT claimed here", "No finiteness / Sel² = 0 / Ш[2] = 0 claim". |
| `rank_EK_le_one_of_corankOne` | Quarantine/PipeRankTransport.lean:31 | rank over K ≤ 1, under a corank-one input | It is conditional, it is about K, and it is in Quarantine. |

**What the house says** (README.md:12 at 48a9e6a, the balance sheet): "rank E(ℚ) = 1 is PROVED — by the 2-descent
Selmer certificate … The certificate's finite F₂ linear-algebra core is machine-checked in Lean (trio-only, 0 sorry);
the descent framework (Schaefer–Simon; Tate local duality) is cited." Brick 4 carried this claim as CITED
(LEDGER-BRICK4.md, "Claims, plain … CITED, not recounted by Steward"). The D5 record row ("1 — PROVED (2-descent,
tight)", D5.html:6027 on 690192dd) is the calculator restating the same balance-sheet claim.

**Why this stops the phase.** Typing 143a1's rank PROVED with "the rank theorem's file and name" would put a
Lean citation on a value that no Lean theorem at the pin proves. That is an upgrade, which the order's standing
discipline forbids: "never upgraded. A disagreement files the failure and stops that phase." Brick D (Phase 2)
assembles rank "as Brick C types it", so it cannot proceed. Phase 3 (the packet) needs both bricks. The run stops
after Phase 0.

**Typings the record supports, for Talitha's ruling.** No RankBlock was built.
1. **CITED, as Brick 4 carried it:** rank 1, CITED to the house balance sheet (README.md:12 at 48a9e6a), with the F₂
   core named as the Lean-checked part (`BSD_localRows_kernel_Q`) and the descent framework named as cited.
2. **Conditional:** rank 1 conditional on B-L5's five named inputs. This needs a Lean bridge from the B-L5
   conclusions to a rank statement, and **no such bridge exists at the pin**. It would be new house work, not
   steward assembly.
3. **Split typing:** the kernel {0, 65} PROVED (`BSD_localRows_kernel_Q`, and Steward's own recount B3-A2), and rank 1
   CITED on top of it.

**The other six curves are not blocked by this finding.** Their ranks are carried in their D5 records and would be
typed CITED line by line: 37a1 1 (D5.html:6043), 389a1 2 (:6057), 11a1 0 (:6071), 27a1 / 32a1 / 36a1 0 "in the demo
record (ellrank) … no certificate claimed" (:6084, :6094, :6103). Line numbers are on 690192dd. Phase 1 was stopped
as a whole, as the order directs, so none of these RankBlocks was built either.
