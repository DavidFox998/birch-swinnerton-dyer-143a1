/-
B-I1 component P3 (χ-corollary of B-I1.2/B-I1.3, census
`out/BI1-LANE1A-CENSUS.md` §1, B-I1.3 (χ-form)).
Built in the B-I1 wave (T-MEP 2027-01-01 18:32 PST) on lane branch
`lane-bi1-wave`, pin v4.36.0. Depends on P0-P2 (landed in this wave)
and on the LANDED consumption `BSD_VAN_ContClass.lean` (commit
`60b154a`). Draft: `out/bi1-drafts/BSD_BI1_ChiCorollary.lean`.
All six draft statements are byte-identical; the wave supplied the
proofs. No statement repair was forced. (Internal note: the R2
factorization uses the pin's `QuotientGroup.lift (φ) (HN : N ≤ φ.ker)`
signature, not the older pointwise form the draft's TODO envisaged.)
Added import: `Mathlib.FieldTheory.KrullTopology` content arrives
transitively; `open Topology` added for `𝓝`.

SCOPE, PLAINLY: every theorem in this file is CONDITIONAL on a
continuous representative for the class in question. The hypothesis
`BSD_SelmerContE2` (equivalently B-I1.3) is NOT proved here and NOT
asserted here; the Phase 1 probe verdict on it is in the build
record §21. This file is the priced P3 factorization
(40-80 ln at gate): IF a Selmer class has a continuous representative,
THEN `ker (BSD_chi ξ)` is open.
-/
import Towers.BSD.BSD_BI1_CocycleComparison
import Towers.BSD.BSD_VAN_ContClass
import Towers.BSD.BSD_HMW_Step2a_Continuity

namespace Towers.BSD

open IntermediateField
open Topology

/-! ## P3 -- the χ-corollary

Census (χ-form of B-I1.3): `∀ ξ ∈ BSD_Selmer2, IsOpen
(MonoidHom.ker (BSD_chi ξ))` in `BSD_D2` (Krull topology) -- via
B-I1.2(c): a continuous representative factors through a finite
Galois layer, so `BSD_chi ξ` (Continuity:156) factors through the
finite quotient `BSD_D2 ⧸ fixingSubgroup L`, i.e. its kernel is open.
This is exactly the input §8 of the build record isolated
(`BSD_chiLevel_of_ker_isOpen`, landed).

TWO ROUTES, both drafted:
(R1) the landed consumption: `BSD_ContClassE2 ξ` already gives
     `BSD_ChiLevel ξ` (`BSD_chiLevel_of_contClass`, ContClass,
     landed gated), and `BSD_ChiLevel ξ` unfolds to a finite layer
     (its own `BSD_chiLevelField ξ`) inside the kernel.
(R2) the census's named route: factorization of `BSD_chi ξ` through
     `BSD_D2 ⧸ (fixingSubgroup L).subgroupOf BSD_D2` via TauCeti's
     `quotientFixingSubgroupEquiv` (vendored Quotient.lean). -/

/-- **P3, continuous representative from Ψ-surjectivity at a class.**
Bridge between the P2 form of B-I1.3 and the landed predicate form:
if `ξ = BSD_Psi η` for a continuous class `η`, then `ξ` has a
continuous representative in the landed sense (`BSD_ContClassE2`,
ContClass:58). A representing continuous cocycle of `η` maps under
`BSD_cocycleInclCont` to a house cocycle representing `ξ`
(`BSD_Psi_mk`), and a continuous cocycle vanishes on the fixing
subgroup of a finite layer (a continuous map from a profinite group
to a finite discrete type is locally constant; the layer is supplied
by the cocycle's continuity at `1`). -/
theorem BSD_contClassE2_of_psi_eq {ξ : BSD_H1_E2}
    {η : TauCeti.ContCohomology.H1
      (TauCeti.AbsoluteGaloisGroup BSD_K43) BSD_E2}
    (h : BSD_Psi η = ξ) : BSD_ContClassE2 ξ := by
  induction η using QuotientAddGroup.induction_on with
  | _ z =>
    have hzcont : Continuous z.1 :=
      (TauCeti.ContCohomology.mem_Z1_iff.mp z.2).1
    have hz1 : z.1 1 = 0 :=
      groupCohomology.map_one_of_isCocycle₁
        (TauCeti.ContCohomology.mem_Z1_iff.mp z.2).2
    have hsopen : IsOpen (z.1 ⁻¹' {0}) :=
      hzcont.isOpen_preimage _ (isOpen_discrete _)
    have hsmem : (z.1 ⁻¹' {0}) ∈ 𝓝 (1 : TauCeti.AbsoluteGaloisGroup BSD_K43) :=
      hsopen.mem_nhds (by simpa using hz1)
    have htmem : (BSD_Phi ⁻¹' (z.1 ⁻¹' {0})) ∈ 𝓝 (1 : BSD_GK) := by
      have hc : Continuous BSD_Phi := BSD_Phi.continuous
      have h1 : BSD_Phi (1 : BSD_GK) = 1 := map_one _
      have ht := hc.tendsto (1 : BSD_GK)
      rw [h1] at ht
      exact ht hsmem
    obtain ⟨E, hEfin, hEnorm, hEsub⟩ :=
      (krullTopology_mem_nhds_one_iff_of_normal BSD_K43 BSD_Kbar43 _).mp htmem
    haveI : FiniteDimensional BSD_K43 E := hEfin
    haveI : Normal BSD_K43 E := hEnorm
    have hsep : Algebra.IsSeparable BSD_K43 E := inferInstance
    have hgal : IsGalois BSD_K43 E := isGalois_iff.mpr ⟨hsep, hEnorm⟩
    refine ⟨BSD_cocycleInclCont z, ⟨E, hEfin, hgal, ?_⟩, ?_⟩
    · intro σ hσ
      have h1 : BSD_Phi σ ∈ z.1 ⁻¹' {0} := hEsub hσ
      exact h1
    · rw [← h]
      exact BSD_Psi_mk z

theorem BSD_exists_layer_le_ker_chi_of_contClass
    {ξ : BSD_H1_E2} (hξ : BSD_ContClassE2 ξ) :
    ∃ L : IntermediateField BSD_K43 BSD_Kbar43,
      FiniteDimensional BSD_K43 L ∧ IsGalois BSD_K43 L ∧
      (L.fixingSubgroup).subgroupOf BSD_D2 ≤
        MonoidHom.ker (BSD_chi ξ) := by
  obtain ⟨f, ⟨N, hNfin, hNgal, hvan⟩, hf⟩ := hξ
  exact ⟨N, hNfin, hNgal,
    BSD_fixingSubgroup_subgroupOf_le_ker_chi ξ f hf N hvan⟩

theorem BSD_ker_chi_isOpen_of_contClass {ξ : BSD_H1_E2}
    (hξ : BSD_ContClassE2 ξ) :
    IsOpen ((MonoidHom.ker (BSD_chi ξ) : Subgroup BSD_D2) :
      Set BSD_D2) := by
  obtain ⟨L, hLfin, hLgal, hLle⟩ :=
    BSD_exists_layer_le_ker_chi_of_contClass hξ
  haveI : FiniteDimensional BSD_K43 L := hLfin
  have hopen : IsOpen
      (((L.fixingSubgroup).subgroupOf BSD_D2 : Subgroup BSD_D2) :
        Set BSD_D2) :=
    Subgroup.subgroupOf_isOpen BSD_D2 L.fixingSubgroup
      (IntermediateField.fixingSubgroup_isOpen L)
  exact Subgroup.isOpen_mono hLle hopen

theorem BSD_chiLevel_of_contClass' {ξ : BSD_H1_E2}
    (hξ : BSD_ContClassE2 ξ) : BSD_ChiLevel ξ :=
  BSD_chiLevel_of_contClass ξ hξ

/-- **P3, factorization form (R2).** Under a continuous
representative with layer `L`, `BSD_chi ξ` factors through the
finite quotient `BSD_D2 ⧸ (L.fixingSubgroup).subgroupOf BSD_D2`:
there is a hom from that quotient to `Multiplicative BSD_E2` whose
composition with the quotient map is `BSD_chi ξ`. The quotient is
finite (it is a quotient of `Gal(↥L/BSD_K43)` via TauCeti's
`quotientFixingSubgroupEquiv`, vendored Quotient.lean). Compare the
landed abstract factorization `BSD_K3_4a_chi_closed`
(Continuity:238), whose quotient is by `ker (BSD_chi ξ)` itself;
R2's quotient is by a NAMED layer subgroup inside the kernel. -/
theorem BSD_chi_factors_through_layer {ξ : BSD_H1_E2}
    {L : IntermediateField BSD_K43 BSD_Kbar43}
    [FiniteDimensional BSD_K43 L] [IsGalois BSD_K43 L]
    (hL : (L.fixingSubgroup).subgroupOf BSD_D2 ≤
      MonoidHom.ker (BSD_chi ξ)) :
    ∃ φ : (BSD_D2 ⧸ (L.fixingSubgroup).subgroupOf BSD_D2) →*
        Multiplicative BSD_E2,
      φ.comp (QuotientGroup.mk' _) = BSD_chi ξ := by
  refine ⟨QuotientGroup.lift ((L.fixingSubgroup).subgroupOf BSD_D2)
    (BSD_chi ξ) hL, ?_⟩
  apply MonoidHom.ext
  intro d
  exact QuotientGroup.lift_mk' _ hL d

theorem BSD_ker_chi_isOpen_of_selmerCont
    (h : BSD_SelmerContE2) {ξ : BSD_H1_E2} (hξ : ξ ∈ BSD_Selmer2) :
    IsOpen ((MonoidHom.ker (BSD_chi ξ) : Subgroup BSD_D2) :
      Set BSD_D2) :=
  BSD_ker_chi_isOpen_of_contClass (h ξ hξ)

end Towers.BSD

-- Axiom census (gate, pin v4.36.0)
#print axioms Towers.BSD.BSD_contClassE2_of_psi_eq
#print axioms Towers.BSD.BSD_exists_layer_le_ker_chi_of_contClass
#print axioms Towers.BSD.BSD_ker_chi_isOpen_of_contClass
#print axioms Towers.BSD.BSD_chiLevel_of_contClass'
#print axioms Towers.BSD.BSD_chi_factors_through_layer
#print axioms Towers.BSD.BSD_ker_chi_isOpen_of_selmerCont
