import Towers.BSD.BSD_Stage0_Sockets
import Towers.BSD.BSD_KolyvaginDescent
import Towers.BSD.Pipe_K9BoltIn_Rehearsal
import Towers.BSD.TrackA_Stage2B_K10
import Towers.BSD.TrackA_Stage2B_K11

/-!
# BSD_Stage0_Bridge — Stage 0 assembly (ASM) and the K13/K14 boundary

## ASM — the assembly, proved

`ASM_143a1` below is the assembly GZ-S + K9 + K10 + K11 ⟹
GroundedK12, PROVED in Stage 0 as pure logic over the socket
statements — with exactly two exceptions, named and cited as
their own sockets in BSD_Stage0_Sockets (the order's rule):
`ASM_STEP_RankFromSelmer` (the rank conclusion: Selmer corank 1
+ ĥ(y_K) ≠ 0 ⟹ grounded rank 1) and `ASM_STEP_AllPrimes` (the
all-primes assembly: 3-primary finiteness ⟹ full finiteness).
The proof itself consumes: GZ-S only through the positivity of
its certified ĥ(y_K) interval (interval arithmetic: the lower
endpoint is a positive decimal), and K11's boundary-form data,
to which the two step sockets are applied. K9 was carried
as a named hypothesis of the assembly until the SIGN CONVERT
ASM K9 ruling (2026-12-05): the assembly now takes its K9
input from the proved term `pipe_K9_boltin`
(Pipe_K9BoltIn_Rehearsal), not a hypothesis. K10 was carried
the same way until the SIGN CONVERT ASM K10 ruling
(2026-12-06): the assembly now takes its K10 input from the
proved term `trackA_K10_statement` (TrackA_Stage2B_K10),
not a hypothesis. K11 was carried as a cited socket of
the assembly until the SIGN CONVERT ASM K11 ruling
(2026-12-06): the assembly now cites the named input
`corankOneInput143a1` and derives the K11 socket in-proof
from the proved term `trackA_K11_of_corank_one`
(TrackA_Stage2B_K11); the input itself remains the named
open item behind the socket (Mordell–Weil finite
generation, B2), not a fact this file discharges.

## The K13/K14 boundary — stated explicitly, per the order

The bridge to BSD_KolyvaginDescent stops at a real boundary,
and this file states it rather than working around it:

**The legacy objects are opaque anchors.** `BSD_Rank_143_overK`
is an `opaque` ℕ and `BSD_Sha_143_overK` / `BSD_Sha_143_overQ`
are `opaque` Types. No theorem can identify the grounded
`rank_EK` (a Cardinal, the ℚ-dimension of ℚ ⊗[ℤ] E(K)) with the
opaque `BSD_Rank_143_overK`, nor the boundary-form Sha with the
opaque `BSD_Sha_143_overK` — opaque anchors admit no
identification theorem, by construction. Therefore Stage 0 does
NOT derive K13/K14 from the grounded layer, and does not claim
the grounded K12 companion implies the legacy socket
`BSD_KolyvaginConclusion_K`. What Stage 0 proves instead:

- the grounded assembly itself (ASM, above), over grounded
  objects — the grounded path is canonical for all new work;
- the descent *arithmetic* is rank-API-agnostic:
  `cardinal_rank_descent_general` below is K13's general lemma
  re-run at Cardinal level, so the shape of the descent is
  already in place for the day the rank API is genuine on both
  sides (Stage 8 migration).

## Legacy socket — SUPERSEDED marker

`BSD_KolyvaginConclusion_K` (in BSD_KolyvaginDescent.lean,
UNEDITED by Stage 0) is retained solely as the existing
hypothesis of K13/K14. It is marked SUPERSEDED for new work in
the Stage 0 reliance list: new work cites `GroundedK12_143a1`.
Removal/migration of the legacy socket is a Stage 8 gate item
(order §0.5). K13/K14 still build, untouched — that is gate 4
of the Stage 0 report, verified by git diff.
-/

namespace Towers.BSD

/-- **ASM — the Stage 0 assembly, PROVED.**

    GZ-S + K9 + K10 + K11 + the two named residual steps
    ⟹ GroundedK12_143a1.

    Pure logic over the socket statements, apart from the two
    residual steps, which are hypotheses here precisely because
    they are real mathematics (see BSD_Stage0_Sockets). The
    ĥ(y_K) ≠ 0 input to the rank step is discharged in-proof
    from GZ-S's certified interval: its lower endpoint
    0.9601353273… is a positive decimal, so any hY in the
    interval is positive, hence ≠ 0 — interval arithmetic, not
    a citation.

    Conversion (SIGN CONVERT ASM K9, 2026-12-05): the K9
    input is no longer a hypothesis of this assembly — the
    proof takes it from the proved term `pipe_K9_boltin`.
    GZ-S, K10, K11 and the two residual steps remain cited
    hypotheses, unchanged.

    Conversion (SIGN CONVERT ASM K10, 2026-12-06): the K10
    input is no longer a hypothesis of this assembly — the
    proof takes it from the proved term
    `trackA_K10_statement`. GZ-S, K11 and the two residual
    steps remain cited hypotheses, unchanged.

    Conversion (SIGN CONVERT ASM K11, 2026-12-06): the K11
    socket is no longer a hypothesis of this assembly — the
    proof derives it from the proved term
    `trackA_K11_of_corank_one`, applied to the named input
    `corankOneInput143a1`, which is a hypothesis of this
    assembly and remains the named open item behind the
    socket (B2). GZ-S and the two residual steps remain
    cited hypotheses, unchanged. -/
theorem ASM_143a1 {Lp hY : ℝ}
    (hGZ : GZ_S_143a1 Lp hY)
    (hcor : corankOneInput143a1)
    (hRank : ASM_STEP_RankFromSelmer)
    (hAll : ASM_STEP_AllPrimes) :
    GroundedK12_143a1 := by
  have _hK9 : K9_EulerSystem_143a1 := pipe_K9_boltin
  have _hK10 : K10_FiniteSingular_143a1 := trackA_K10_statement
  have hK11 : K11_SelmerBound_143a1 := trackA_K11_of_corank_one hcor
  obtain ⟨Sha, Sel, _, _, hex, h3, hcor, hfin3⟩ := hK11
  have hY0 : hY ≠ 0 := by
    have hle : GZ_hY_lo ≤ hY := (Set.mem_Icc.mp hGZ.1).1
    have hpos : (0 : ℝ) < GZ_hY_lo := by norm_num [GZ_hY_lo]
    exact ne_of_gt (hpos.trans_le hle)
  exact ⟨hRank Sha Sel hex h3 hcor hY hY0,
    Sha, Sel, _, _, hex, hAll Sha hfin3⟩

/-- **Rank descent, Cardinal form** — K13's general lemma
    (`BSD_rank_descent_general`) re-run against grounded,
    Cardinal-valued rank: if the rank over the extension is 1,
    the rank below is at most the rank above, and the rank
    below is at least 1, then the rank below is exactly 1.
    Pure arithmetic, as in K13. This is the descent's shape
    over the grounded rank API; the identification of the two
    sides' rank objects for 143a1 itself is the boundary
    stated in the header, not a Stage 0 claim. -/
theorem cardinal_rank_descent_general {a b : Cardinal}
    (hb : b = 1) (hmono : a ≤ b) (hlb : 1 ≤ a) : a = 1 := by
  rw [hb] at hmono
  exact le_antisymm hmono hlb

end Towers.BSD
