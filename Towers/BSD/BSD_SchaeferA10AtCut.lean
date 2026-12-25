import Towers.BSD.BSD_SchaeferBridgePlumbing
import Towers.BSD.BSD_SchaeferKummerLift
import Towers.BSD.BSD_SchaeferLocalLift
import Towers.BSD.BSD_KolyvaginGrounding

namespace Towers.BSD

/-! # (A10)-at-cut: the named socket at the Selmer cut,
    and the site-1 glue closing B-I1(β)-Selmer

David's RULING 1 (T-MEP 2026-12-24 22:38 PST), on the
identification of BI1B-RECORD-2026-12-24 §6:
`hbridge`-at-cut(f) ⟺ `Krho(ψ_f) ≤ ker ψ_f` ⟺
`ContQ(ψ_f)` — the bridge socket at Selmer `f` is
(A10) at the cut, verbatim. The counterexample
search was negative and the statement is not
claimed false; its discharge is a separate
programme, priced after B-L5 assembly.

This file NAMES the socket. `BSD_A10AtCut_Q` is
the §6.1 banked form — BridgePlumbing's bridge
hypothesis restricted to Selmer `f`, no widening —
carried as a hypothesis ARGUMENT on every consumer,
exactly as `BSD_SchaeferSUnitGen_Q` is carried:
a named `Prop`, never an axiom, never an instance,
never silent.

Balance-sheet qualifier, riding every B-L5
statement: **conditional on three named hypotheses
{SUnitGen, (hγ), (A10)-at-cut}**.

The glue: with the socket named, site 1 is
supplied. B-L2 lifts a 2-torsion Sha class
abstractly; B-L3a puts the lift in `Selmer2`;
the at-cut socket feeds the landed plumbing
(`BSD_contQ_extractedHom_of_bridge_Q` + β-1) at
that Selmer class, producing the continuous lift
B-I1(β)-Selmer asks for.

## Honesty lines

Model-internal. (A10)-at-cut is NAMED here, not
proved and not discharged; its discharge is a
separate programme after assembly. (BRIDGE)
wholesale (883439e) is untouched, unconsumed, and
not discharged — (A10)-at-cut is its own named
socket at the cut. (β) conditional in the tree is
unchanged. (hγ) is held at (★), carried as a named
hypothesis, not discharged; (γ) fires only at 3/3
with (hγ)'s own discharge. No finiteness /
Sel² = 0 / Ш[2] = 0 claim beyond the conditional
statements proved here. -/

/-- **(A10)-at-cut** — the named third hypothesis
    of the B-L5 end state (David's RULING 1,
    T-MEP 2026-12-24 22:38 PST), in the banked
    exact form of BI1B-RECORD-2026-12-24 §6.1:
    BridgePlumbing's bridge existential, restricted
    to Selmer cocycles `f`. For such an `f`, every
    `τ ∈ Krho(ψ_f)` with `ψ_f τ ≠ 1` admits a
    detecting place: `τ` lies in the decomposition
    group at `𝔮` and fixes every local halving
    there.

    This statement is (A10) at the cut (§6.2: it is
    equivalent, by landed implications, to
    `Krho(ψ_f) ≤ ker ψ_f` and to `ContQ(ψ_f)`).
    It is carried as a hypothesis ARGUMENT on every
    consuming theorem, never as an axiom and never
    as an instance, and the axiom census of every
    consumer must show the classical trio only.
    Its discharge is a separate programme, priced
    after B-L5 assembly; it is NOT proved here. -/
def BSD_A10AtCut_Q : Prop :=
  ∀ (f : BSD_cocycleSubgroupE2_Q),
    (QuotientAddGroup.mk'
        (AddMonoidHom.range BSD_coboundaryE2_Q)) f
      ∈ BSD_Selmer2_Q →
    ∀ τ : BSD_FixSubgroup_Q,
      τ ∈ BSD_Krho_Q (BSD_extractedHom_Q f) →
      (BSD_extractedHom_Q f) τ ≠ 1 →
      ∃ 𝔮 : BSD_PlaceQ, τ.1 ∈ BSD_decompGroup_Q 𝔮.1 ∧
        ∀ P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1),
          BSD_galoisAction_Q τ.1
              (BSD_kummerHalving_Q (BSD_decompGroup_Q 𝔮.1) P)
            = BSD_kummerHalving_Q (BSD_decompGroup_Q 𝔮.1) P

/-- **Selmer classes are continuous, conditional on
    (A10)-at-cut**: the at-cut form of
    `BSD_selmer_le_H1_cont_of_bridge_Q`. A Selmer
    class has a representative `f`;
    `BSD_contQ_extractedHom_of_bridge_Q` makes its
    extracted hom continuous from the at-cut socket
    at that `f`; β-1
    (`BSD_mem_H1_cont_of_cont_extractedHom_Q`) puts
    the class in `BSD_H1_contQ`. The socket is the
    hypothesis argument `hA10` — named, not
    discharged. -/
theorem BSD_selmer_le_H1_cont_of_A10AtCut_Q
    (hA10 : BSD_A10AtCut_Q) :
    BSD_Selmer2_Q ≤ BSD_H1_contQ := by
  intro x hx
  obtain ⟨f, hf⟩ := QuotientAddGroup.mk'_surjective
    (AddMonoidHom.range BSD_coboundaryE2_Q) x
  have hSel : QuotientAddGroup.mk'
        (AddMonoidHom.range BSD_coboundaryE2_Q) f
      ∈ BSD_Selmer2_Q := hf ▸ hx
  exact BSD_mem_H1_cont_of_cont_extractedHom_Q f
    (BSD_contQ_extractedHom_of_bridge_Q f hSel
      (hA10 f hSel)) x hf

/-- **B-I1(β)-Selmer, conditional on (A10)-at-cut**
    — site 1 of the B-L5 assembly, supplied. The
    statement is the banked consumer form
    (BI1B-RECORD-2026-12-24 §4.2): a 2-torsion Sha
    class admits a continuous `E[2]`-lift. Assembly:
    B-L2 (`BSD_exists_inclE2_of_two_nsmul_Q`) lifts
    abstractly; Sha membership is everywhere-local
    triviality (`BSD_mem_sha_iff_Q`), so B-L3a
    (`BSD_mem_selmer2_of_inclE2_Q`) puts the lift in
    `Selmer2`; the at-cut socket then gives its
    continuity. Conditional on the named hypothesis
    `hA10` only — one of the three named hypotheses
    {SUnitGen, (hγ), (A10)-at-cut} of the B-L5 end
    state. -/
theorem BSD_BI1_beta_selmer_of_A10AtCut_Q
    (hA10 : BSD_A10AtCut_Q)
    (x : BSD_H1_model_Q) (hxSha : x ∈ BSD_Sha_Q)
    (hx2 : 2 • x = 0) :
    ∃ y : BSD_H1_contQ, BSD_H1_inclE2_Q y.1 = x := by
  obtain ⟨y₀, hy₀⟩ :=
    BSD_exists_inclE2_of_two_nsmul_Q x hx2
  have hxloc : ∀ 𝔮 : BSD_PlaceQ,
      BSD_restriction_Q (BSD_decompGroup_Q 𝔮.1) x = 0 :=
    (BSD_mem_sha_iff_Q x).mp hxSha
  have hy₀S : y₀ ∈ BSD_Selmer2_Q :=
    BSD_mem_selmer2_of_inclE2_Q x hxloc y₀ hy₀
  have hy₀C : y₀ ∈ BSD_H1_contQ :=
    BSD_selmer_le_H1_cont_of_A10AtCut_Q hA10 hy₀S
  exact ⟨⟨y₀, hy₀C⟩, hy₀⟩

end Towers.BSD
