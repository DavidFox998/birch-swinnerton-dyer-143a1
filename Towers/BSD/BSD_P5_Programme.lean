/-
BSD P5 CONTINUITY PROGRAMME (David Fox T-MEP, 2027-01-01 19:17 PST).
Lane: lane-p5-programme, worktree clones/143a1-p5-programme, base
fe7279e (B-I1 wave head), pin Lean/Mathlib v4.36.0.  TauCeti READ-ONLY.

SCOPE.  Census of the three discharge routes for the named input
`BSD_SelmerContE2` (ContClass, 60b154a) now that P0-P4 stand
(record §§21/24).  This module lands the two bricks the census found
buildable; it does NOT assert `BSD_SelmerContE2` or U(ξ) anywhere
(Axiom-Zero: hypothesis arguments only), and P5's statement is not
weakened.

(1) `BSD_Psi_injective` (Routes 1+3): the TauCeti comparison Ψ is
    INJECTIVE.  Beyond the P4 boundary iff this is the first
    beyond-`≤` content: a continuous cocycle that is an abstract
    coboundary is a continuous coboundary, because the coboundary
    point lies in the finite discrete module `BSD_E2` itself
    (landed `BSD_cocycleInclCont_coboundary` read backwards through
    the injectivity of the cocycle inclusion).  Hence
    `BSD_Selmer2Cont_K43` is (via Ψ) a subgroup of `BSD_Selmer2`
    with the SAME cardinality type as its image; the excess is
    exactly the cokernel-side quotient, and injectivity alone does
    NOT kill it (banked finite probe
    `out/P5_ROUTE3_EXCESS_PROBE.py`: injective Ψ with excess of
    index 2).
(2) `BSD_decomp_fixing_subgroupOf_le_ker_chi` (Route 2): β1 in
    subgroup form -- for a Selmer class ξ and a place 𝔓 there is a
    finite Galois field F(𝔓,ξ) with
    (D₂ ⊓ decompGroup 𝔓 ⊓ F.fixingSubgroup) read in D₂ ≤ ker χ_ξ.
    This is the exact local-continuity input.  The step from this
    family (one F per place) to ONE layer for ξ is U(ξ) itself:
    the pure generation/density implication is FALSE in abstract
    profinite groups (banked probe `out/P5_ROUTE2_DECOMP_PROBE.py`),
    and the arithmetic rescue (Chebotarev in the quotient
    D₂/ker χ_ξ) presupposes ker χ_ξ open -- circular.  No global
    brick is claimed from (2).
-/
import Towers.BSD.BSD_BI1_SelmerTransport
import Towers.BSD.BSD_HMW_Step2a_SelmerContinuity

namespace Towers.BSD

open scoped Pointwise

/-- The cocycle inclusion `Z¹_cont → Z¹_abs` is injective:
`BSD_Phi` is surjective, so a continuous cocycle is determined by
its values along `BSD_Phi`. -/
theorem BSD_cocycleInclCont_injective :
    Function.Injective BSD_cocycleInclCont := by
  intro z w h
  apply Subtype.ext
  funext τ
  have h2 := congrFun (congrArg Subtype.val h) (BSD_Phi.symm τ)
  have e1 : (BSD_cocycleInclCont z).1 (BSD_Phi.symm τ)
      = z.1 τ := by
    show z.1 (BSD_Phi (BSD_Phi.symm τ)) = z.1 τ
    rw [ContinuousMulEquiv.apply_symm_apply]
  have e2 : (BSD_cocycleInclCont w).1 (BSD_Phi.symm τ)
      = w.1 τ := by
    show w.1 (BSD_Phi (BSD_Phi.symm τ)) = w.1 τ
    rw [ContinuousMulEquiv.apply_symm_apply]
  rw [e1, e2] at h2
  exact h2

/-- **Ψ is injective (Routes 1+3 brick).** If a continuous class
maps to zero in the abstract `H¹`, its representing cocycle is an
abstract coboundary `BSD_coboundaryE2 P`; by
`BSD_cocycleInclCont_coboundary` the same `P` exhibits it as a
continuous coboundary, so the class was zero. -/
theorem BSD_Psi_eq_zero (η : TauCeti.ContCohomology.H1
    (TauCeti.AbsoluteGaloisGroup BSD_K43) BSD_E2)
    (hη : BSD_Psi η = 0) : η = 0 := by
  induction η using QuotientAddGroup.induction_on with
  | _ z =>
    rw [BSD_Psi_mk] at hη
    have hmem : BSD_cocycleInclCont z ∈
        AddMonoidHom.range BSD_coboundaryE2 :=
      QuotientAddGroup.eq_zero_iff _ |>.mp hη
    obtain ⟨P, hP⟩ := hmem
    have hz : z = BSD_contCoboundaryZ1 P := by
      apply BSD_cocycleInclCont_injective
      rw [BSD_cocycleInclCont_coboundary]
      exact hP.symm
    have hB1 : (z.1 : TauCeti.AbsoluteGaloisGroup BSD_K43 → BSD_E2) ∈
        TauCeti.ContCohomology.B1
          (TauCeti.AbsoluteGaloisGroup BSD_K43) BSD_E2 := by
      rw [hz]
      exact AddMonoidHom.mem_range.mpr ⟨P, rfl⟩
    show (z : TauCeti.ContCohomology.H1
      (TauCeti.AbsoluteGaloisGroup BSD_K43) BSD_E2) = 0
    exact TauCeti.ContCohomology.H1pi_eq_zero_iff.mpr hB1

/-- **Ψ injective**, from `BSD_Psi_eq_zero`. -/
theorem BSD_Psi_injective : Function.Injective BSD_Psi := by
  intro η ζ h
  have h0 : BSD_Psi (η - ζ) = 0 := by rw [map_sub, h, sub_self]
  exact sub_eq_zero.mp (BSD_Psi_eq_zero _ h0)

/-- **β1 in subgroup form (Route 2 brick).** For a Selmer class `ξ`
and a place `𝔓`, some finite Galois field `F` has
`(BSD_D2 ⊓ BSD_decompGroup 𝔓.1 ⊓ F.fixingSubgroup)`, read inside
`BSD_D2`, contained in `ker (BSD_chi ξ)`.  This is
`BSD_selmer_chi_vanishes_on_fixingSubgroup` restated as the
inclusion the (failed) global assembly would consume; the field
depends on `𝔓` (and on `ξ`), and no uniformity is claimed. -/
theorem BSD_decomp_fixing_subgroupOf_le_ker_chi
    (ξ : BSD_H1_E2) (hξ : ξ ∈ BSD_Selmer2) (𝔓 : BSD_PlaceK) :
    ∃ F : IntermediateField BSD_K43 BSD_Kbar43,
      FiniteDimensional BSD_K43 F ∧ IsGalois BSD_K43 F ∧
      (BSD_D2 ⊓ BSD_decompGroup 𝔓.1 ⊓ F.fixingSubgroup).subgroupOf
          BSD_D2 ≤ MonoidHom.ker (BSD_chi ξ) := by
  obtain ⟨F, hFfin, hFgal, hF⟩ :=
    BSD_selmer_chi_vanishes_on_fixingSubgroup ξ hξ 𝔓
  refine ⟨F, hFfin, hFgal, ?_⟩
  intro d hd
  have hd2 : (d : BSD_GK) ∈ BSD_D2 := d.2
  have hdm := hd
  rw [Subgroup.mem_subgroupOf] at hdm
  have hdecomp : (d : BSD_GK) ∈ BSD_decompGroup 𝔓.1 :=
    (Subgroup.mem_inf.mp (Subgroup.mem_inf.mp hdm).1).2
  have hfix : (d : BSD_GK) ∈ F.fixingSubgroup :=
    (Subgroup.mem_inf.mp hdm).2
  exact hF (d : BSD_GK) hd2 hdecomp hfix

end Towers.BSD

-- Axiom census (gate, pin v4.36.0)
#print axioms Towers.BSD.BSD_cocycleInclCont_injective
#print axioms Towers.BSD.BSD_Psi_eq_zero
#print axioms Towers.BSD.BSD_Psi_injective
#print axioms Towers.BSD.BSD_decomp_fixing_subgroupOf_le_ker_chi
