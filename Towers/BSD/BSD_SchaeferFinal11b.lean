import Towers.BSD.BSD_SchaeferGammaRed

namespace Towers.BSD

/-! # (FINAL-11b): the fifth named hypothesis of the
    B-L5 end state, and the (e) tail — (hβ)-mem in
    γ-red's consumer shape, supplied by (FINAL-11b)

David's RULING 1 (T-MEP 2026-12-27 20:01 PST):
(FINAL-11b) is CARRIED as a named fifth explicit
hypothesis of the B-L5 end state. The face is FIVE
exactly: {SUnitGen, (hγ), (A10)-at-cut, (hα)-mem,
(FINAL-11b)}.

(FINAL-11b) is the statement `Λ*_pin (Φ c) = 0` for
every continuous Selmer class `c` — the
(A-SIGNED-β) content. SCOPE-RECIPROCITY-RECORD-
2026-12-27 proved, by landed identities alone,
(FINAL-11b) ⟺ (A-SIGNED-β) (via
`Λ̂(res_11b c) = legPinA_11b (Φ c) = Λ*_pin (Φ c)`,
the legbook sum identity of SCOPE-LEGBOOK-RECORD);
the reciprocity search for a proof was DISPROVED
(masks 3, 66 are genuine global classes with
`Λ* = 1` — the vanishing is an image statement, not
a product formula); S-G4 does not cut it
(SCOPE-SG4-RECORD-2026-12-27); its only bridge,
B-I1(γ)(⊆), is circular (Probe A). It is therefore
carried, exactly as (A10)-at-cut and SUnitGen are
carried: a named `Prop`, a hypothesis ARGUMENT on
every consumer, never an axiom, never an instance,
never silent. Its discharge is a separate programme
after assembly. (KLG) is NOT consumed in this file.

Balance-sheet qualifier, riding every B-L5 statement
from here: **conditional on five named hypotheses
{SUnitGen, (hγ), (A10)-at-cut, (hα)-mem,
(FINAL-11b)}**. No finiteness / Sel² = 0 / Ш[2] = 0
claim beyond the conditional statements proved
here. Model-internal. -/

/-- **(FINAL-11b)** — the fifth named hypothesis of
    the B-L5 end state (David's RULING 1, T-MEP
    2026-12-27 20:01 PST), in its exact form: the
    pinned `Λ*` of the comparison value of every
    continuous Selmer class vanishes. Carried as a
    hypothesis ARGUMENT on every consuming theorem,
    never as an axiom and never as an instance, and
    the axiom census of every consumer must show
    the classical trio only. It is NOT proved here
    and NOT discharged here. -/
def BSD_Final11b_Q : Prop :=
  ∀ c : BSD_H1_contQ,
    (∀ 𝔮 : BSD_PlaceQ, c ∈ BSD_localCondCont_Q
      (BSD_decompGroup_Q 𝔮.1)) →
    BSD_LambdaStarPin_Q
      (Additive.toMul (BSD_comparison_Q c)) = 0

/-- **(hβ)-mem in γ-red's re-routed consumer shape,
    supplied by (FINAL-11b)** — the (e) tail's
    deliverable and, per MEM-RECORD-2026-12-24 §3,
    the S-G4 discharge corollary in this lane's
    form: the discharge IS the (hβ)-mem theorem
    itself in consumer shape. γ-red's β site
    consumes `SUnitGen → Λ*_pin (Φ c) = 0` at each
    `hc` class; the carried (FINAL-11b) supplies
    the vanishing directly — its statement is in
    `hc` form, so the consumer shape's SUnitGen
    antecedent is met by the named input. The only
    hypothesis consumed is `hFIN`, named and
    visible. -/
theorem BSD_betaMem_of_final11b_Q
    (hFIN : BSD_Final11b_Q) :
    ∀ c : BSD_H1_contQ,
      (∀ 𝔮 : BSD_PlaceQ, c ∈ BSD_localCondCont_Q
        (BSD_decompGroup_Q 𝔮.1)) →
      BSD_SchaeferSUnitGen_Q →
      BSD_LambdaStarPin_Q
        (Additive.toMul (BSD_comparison_Q c)) = 0 :=
  fun c hc _hS => hFIN c hc

/-- **γ-red firing per class, (FINAL-11b) named.**
    The per-class transport with the β site
    supplied by the fifth hypothesis: under
    SUnitGen, (γ-out) and (α) at the class, and
    (FINAL-11b), `Φ c ∈ LC-I`. The end-state inputs
    the γ site touches are all named arguments:
    `hS` (SUnitGen), `hγ` ((hγ) at this class),
    `hα` (the (hα)-mem per-class instance), `hFIN`
    ((FINAL-11b)). -/
theorem BSD_gammaTransport_mem_of_final11b_Q
    (hS : BSD_SchaeferSUnitGen_Q)
    (hFIN : BSD_Final11b_Q)
    (c : BSD_H1_contQ)
    (hc : ∀ 𝔮 : BSD_PlaceQ, c ∈ BSD_localCondCont_Q
      (BSD_decompGroup_Q 𝔮.1))
    (hγ : ∀ 𝔭 : BSD_SchaeferPrimeOutsideS_Q,
      Even (BSD_valuationParity_Q 𝔭.1
        (Additive.toMul (BSD_comparison_Q c))))
    (hα : ∀ e : Fin 7 → ZMod 2,
      BSD_SchaeferCoordHom_Q e = BSD_comparison_Q c
        → e 3 = 0) :
    BSD_comparison_Q c ∈ BSD_localCondAlg_Q :=
  BSD_gammaTransport_mem_Q hS c hc hγ hα
    (fun _hS => hFIN c hc)

end Towers.BSD
