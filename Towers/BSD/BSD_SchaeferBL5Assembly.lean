import Towers.BSD.BSD_SchaeferGammaRed
import Towers.BSD.BSD_SchaeferA10AtCut
import Towers.BSD.BSD_SchaeferFinal11b

namespace Towers.BSD

/-! # B-L5 ASSEMBLY — the assembled end state over
    FIVE named hypotheses

David's RULING 1 (T-MEP 2026-12-27 20:01 PST): the
assembly fires with (FINAL-11b) carried as the
named fifth explicit hypothesis. The face is FIVE
exactly: {SUnitGen, (hγ), (A10)-at-cut, (hα)-mem,
(FINAL-11b)} — each a hypothesis ARGUMENT at its
exact consumer form, named and visible in the
headline's signature; no axiom, no instance,
nothing silent. (KLG) is NOT consumed in this
file; no Agreement/(GEN₂)/(BR)/(SQ) route or input
is used anywhere.

Site 1 (B-I1(β)-Selmer) is supplied by the landed
at-cut glue `BSD_BI1_beta_selmer_of_A10AtCut_Q`
(`d4bdcd8`). Site 2 (B-I1(γ), the transport
`LC-T ≤ LC-I`) is assembled here from γ-red's
per-class mem lemma: the (β) site is supplied by
(FINAL-11b) via the (e) tail
(`BSD_betaMem_of_final11b_Q`, packaged per class
in `BSD_gammaTransport_mem_of_final11b_Q`), the
(α) site by the carried (hα)-mem in its exact
`hc` form, the (γ-out) site by the carried (hγ).
Site 2 goes through the mem lemma, not
`BSD_gammaTransport_Q`: the carried (hα)-mem is
the `hc` form — the mem lemma's exact consumer
shape — while the transport's own `hα` parameter
is the bare ∀ form (refuted as a standalone,
MEM-RECORD §R2; never consumed here).

Balance-sheet qualifier, riding this file's
statements: **B-L5, conditional on five named
hypotheses {SUnitGen, (hγ), (A10)-at-cut,
(hα)-mem, (FINAL-11b)}.** No finiteness /
Sel² = 0 / Ш[2] = 0 claim beyond the conditional
statements proved here. Model-internal. Local
only; push/mint are David's. -/

/-- **B-L5 site 2 (B-I1(γ)) over the five-input
    face**: the transport `LC-T ≤ LC-I`, assembled
    from γ-red's per-class mem lemma with the β
    site supplied by (FINAL-11b). Consumes four of
    the five named inputs (SUnitGen, (hγ),
    (hα)-mem, (FINAL-11b)); (A10)-at-cut is site
    1's input and does not enter here. No
    hypothesis is discharged. -/
theorem BSD_BL5_site2_Q
    (hS : BSD_SchaeferSUnitGen_Q)
    (hγ : ∀ c : BSD_H1_contQ,
      (∀ 𝔮 : BSD_PlaceQ, c ∈ BSD_localCondCont_Q
        (BSD_decompGroup_Q 𝔮.1)) →
      ∀ 𝔭 : BSD_SchaeferPrimeOutsideS_Q,
        Even (BSD_valuationParity_Q 𝔭.1
          (Additive.toMul (BSD_comparison_Q c))))
    (hαmem : ∀ c : BSD_H1_contQ,
      (∀ 𝔮 : BSD_PlaceQ, c ∈ BSD_localCondCont_Q
        (BSD_decompGroup_Q 𝔮.1)) →
      ∀ e : Fin 7 → ZMod 2,
        BSD_SchaeferCoordHom_Q e = BSD_comparison_Q c
          → e 3 = 0)
    (hFIN : BSD_Final11b_Q) :
    BSD_localCondT_Q ≤ BSD_localCondAlg_Q := by
  intro x hx
  rw [BSD_mem_localCondT_Q] at hx
  obtain ⟨c, hc, rfl⟩ := hx
  exact BSD_gammaTransport_mem_of_final11b_Q hS hFIN
    c hc (hγ c hc) (hαmem c hc)

/-- **B-L5 ASSEMBLY — the assembled end state.**
    Conditional on the five named hypotheses
    {SUnitGen, (hγ), (A10)-at-cut, (hα)-mem,
    (FINAL-11b)}, each carried as a named
    hypothesis argument at its exact consumer
    form, named and visible in this signature:

    * site 1 (B-I1(β)-Selmer): every 2-torsion
      Sha class admits a continuous `E[2]`-lift —
      supplied by the at-cut glue under (A10)-at-cut
      alone;
    * site 2 (B-I1(γ)): `LC-T ≤ LC-I` — supplied
      by γ-red under SUnitGen, (hγ), (hα)-mem and
      (FINAL-11b).

    No hypothesis is discharged here and no
    further input is consumed: the axiom census
    of this theorem is the classical trio, with
    the five inputs present as arguments only. -/
theorem BSD_BL5_assembly_Q
    (hS : BSD_SchaeferSUnitGen_Q)
    (hγ : ∀ c : BSD_H1_contQ,
      (∀ 𝔮 : BSD_PlaceQ, c ∈ BSD_localCondCont_Q
        (BSD_decompGroup_Q 𝔮.1)) →
      ∀ 𝔭 : BSD_SchaeferPrimeOutsideS_Q,
        Even (BSD_valuationParity_Q 𝔭.1
          (Additive.toMul (BSD_comparison_Q c))))
    (hA10 : BSD_A10AtCut_Q)
    (hαmem : ∀ c : BSD_H1_contQ,
      (∀ 𝔮 : BSD_PlaceQ, c ∈ BSD_localCondCont_Q
        (BSD_decompGroup_Q 𝔮.1)) →
      ∀ e : Fin 7 → ZMod 2,
        BSD_SchaeferCoordHom_Q e = BSD_comparison_Q c
          → e 3 = 0)
    (hFIN : BSD_Final11b_Q) :
    (∀ x : BSD_H1_model_Q, x ∈ BSD_Sha_Q →
        2 • x = 0 →
        ∃ y : BSD_H1_contQ, BSD_H1_inclE2_Q y.1 = x) ∧
      BSD_localCondT_Q ≤ BSD_localCondAlg_Q :=
  ⟨fun x hx hx2 =>
      BSD_BI1_beta_selmer_of_A10AtCut_Q hA10 x hx hx2,
    BSD_BL5_site2_Q hS hγ hαmem hFIN⟩

end Towers.BSD
