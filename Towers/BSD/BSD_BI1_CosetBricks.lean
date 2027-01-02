/-
B-I1 Lane 1b bricks B1, B2, B3, B5 (census `out/BI1-LANE1B-CENSUS.md` §(1)).
Built in the B-I1 wave (T-MEP 2027-01-01 18:32 PST) on lane branch
`lane-bi1-wave`, pin v4.36.0. Statements are the §22 draft's, byte-identical;
the wave supplied the proofs (draft: `out/bi1-drafts/BSD_BI1_CosetBricks.lean`).
Two non-statement repairs were forced by the pin's API: the added import
`Mathlib.Algebra.Group.Pointwise.Set.Basic` and `open scoped Pointwise`
(the pointwise set-smul instances are scoped at v4.36.0).
Imports are the landed modules only; these bricks are elementary
(cosets, Krull basis, index arithmetic) and need no TauCeti.

CHAIN (census §(1)): uniform layer L → C_L closed (B2) → C_L ≤ K_ξ
(the U(ξ) input, NOT a brick) → [K_ξ : C_L] finite (B3) → finite
coset union (B1) → IsClosed K_ξ → (landed B0,
`BSD_chiLevel_of_ker_isClosed`, ChiLevelClosure:166) `BSD_ChiLevel ξ`.
B5 is the assembly of B1+B2+B3 into B0's hypothesis, CONDITIONAL on
U(ξ), which is stated here as a named hypothesis type, never proved:
U(ξ) is the first unbuildable link (census §(2)); it is equivalent in
strength to P5 / `BSD_SelmerContE2` (build record §21).
-/
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Towers.BSD.BSD_VAN_ChiLevelClosure
import Towers.BSD.BSD_HMW_Step2a_Continuity

namespace Towers.BSD

open IntermediateField

open scoped Pointwise

/-- The character kernel, abbreviated as in the census:
`K_ξ := ker (BSD_chi ξ) ≤ BSD_D2`. -/
noncomputable abbrev BSD_Kchi (ξ : BSD_H1_E2) : Subgroup BSD_D2 :=
  MonoidHom.ker (BSD_chi ξ)

/-- The layer candidate, abbreviated as in the census:
`C_L := (BSD_D2 ⊓ L.fixingSubgroup)` read inside `BSD_D2`. -/
noncomputable abbrev BSD_CL
    (L : IntermediateField BSD_K43 BSD_Kbar43) : Subgroup BSD_D2 :=
  (BSD_D2 ⊓ L.fixingSubgroup).subgroupOf BSD_D2

/-- **U(ξ) -- the uniform finite layer, as a NAMED HYPOTHESIS**
(census §(1), brick U; Lane 1c's layer form of the socket). This is
a definition of the input's shape only. No theorem in this file or
in the programme proves `BSD_U` for any Selmer class; B5 consumes it
as a hypothesis. Statement verbatim from the census:
`∃ L, FiniteDimensional ∧ IsGalois ∧ ∀ σ ∈ BSD_D2,
σ ∈ L.fixingSubgroup → (⟨σ,·⟩ : BSD_D2) ∈ ker (BSD_chi ξ)`. -/
def BSD_U (ξ : BSD_H1_E2) : Prop :=
  ∃ L : IntermediateField BSD_K43 BSD_Kbar43,
    FiniteDimensional BSD_K43 L ∧ IsGalois BSD_K43 L ∧
    ∀ σ : BSD_GK, ∀ hσ : σ ∈ BSD_D2, σ ∈ L.fixingSubgroup →
      (⟨σ, hσ⟩ : BSD_D2) ∈ MonoidHom.ker (BSD_chi ξ)

/-- **B1 (coset-union closedness)** -- census §(1), buildable
~40-70 ln. A subgroup containing a closed subgroup at finite
relative index is a finite union of its left cosets, each closed. -/
theorem BSD_isClosed_of_isClosed_subgroup_finiteRelIndex
    (C K : Subgroup BSD_D2) (hCK : C ≤ K)
    (hC : IsClosed (C : Set BSD_D2))
    (hfin : C.IsFiniteRelIndex K) :
    IsClosed (K : Set BSD_D2) := by
  have : Finite (K ⧸ C.subgroupOf K) := Subgroup.finite_quotient_of_finiteIndex
  choose r hr using fun q : K ⧸ C.subgroupOf K => Quotient.exists_rep q
  have hset : (K : Set BSD_D2) =
      ⋃ q : K ⧸ C.subgroupOf K, (r q).1 • (C : Set BSD_D2) := by
    ext x
    constructor
    · intro hx
      rw [Set.mem_iUnion]
      refine ⟨QuotientGroup.mk (⟨x, hx⟩ : K), ?_⟩
      have hqq : ⟦r (QuotientGroup.mk (⟨x, hx⟩ : K))⟧ = ⟦(⟨x, hx⟩ : K)⟧ := hr _
      have hq := QuotientGroup.eq.mp hqq
      have hmem : (r (QuotientGroup.mk (⟨x, hx⟩ : K))).1⁻¹ * x ∈ C := hq
      refine Set.mem_smul_set.mpr
        ⟨(r (QuotientGroup.mk (⟨x, hx⟩ : K))).1⁻¹ * x, hmem, ?_⟩
      simp [smul_eq_mul]
    · intro hx
      rw [Set.mem_iUnion] at hx
      obtain ⟨q, hq⟩ := hx
      rw [Set.mem_smul_set] at hq
      obtain ⟨z, hz, rfl⟩ := hq
      rw [smul_eq_mul]
      exact mul_mem (r q).2 (hCK hz)
  rw [hset]
  exact isClosed_iUnion_of_finite fun q => hC.leftCoset _

/-- **B2 (`C_L` closed)** -- census §(1), buildable ~20-35 ln.
For a finite-dimensional layer `L`, the candidate `C_L` is closed
in `BSD_D2`. (Census note: closedness in fact needs no finiteness --
`InfiniteGalois.fixingSubgroup_isClosed`, Galois/Infinite:62, holds
for ANY intermediate field; the finite-dimensional form is stated
because that is the chain's shape.) -/
theorem BSD_CL_isClosed
    (L : IntermediateField BSD_K43 BSD_Kbar43)
    [FiniteDimensional BSD_K43 L] :
    IsClosed ((BSD_CL L : Subgroup BSD_D2) : Set BSD_D2) := by
  have hD2 : IsClosed (BSD_D2 : Set BSD_GK) := by
    rw [BSD_D2_eq_fixingSubgroup_E2CoordField]
    exact InfiniteGalois.fixingSubgroup_isClosed _
  have hinf : IsClosed ((BSD_D2 ⊓ L.fixingSubgroup : Subgroup BSD_GK) : Set BSD_GK) :=
    hD2.inter (InfiniteGalois.fixingSubgroup_isClosed _)
  have hcoe : ((BSD_CL L : Subgroup BSD_D2) : Set BSD_D2) =
      Subtype.val ⁻¹' ((BSD_D2 ⊓ L.fixingSubgroup : Subgroup BSD_GK) : Set BSD_GK) := rfl
  rw [hcoe]
  exact hinf.preimage continuous_subtype_val

/-- **B3 (`C_L` finite relative index)** -- census §(1), buildable
~20-30 ln. Whenever `C_L ≤ K_ξ`, the relative index of `C_L` in
`K_ξ` is finite. -/
theorem BSD_CL_isFiniteRelIndex
    (ξ : BSD_H1_E2)
    (L : IntermediateField BSD_K43 BSD_Kbar43)
    [FiniteDimensional BSD_K43 L]
    (h : BSD_CL L ≤ BSD_Kchi ξ) :
    (BSD_CL L).IsFiniteRelIndex (BSD_Kchi ξ) := by
  have hfix : L.fixingSubgroup.FiniteIndex := by
    rw [Subgroup.finiteIndex_iff, ← IntermediateField.finrank_eq_fixingSubgroup_index]
    exact Module.finrank_pos.ne'
  haveI : BSD_D2.FiniteIndex := BSD_D2_finiteIndex
  haveI : L.fixingSubgroup.FiniteIndex := hfix
  haveI : (BSD_CL L).FiniteIndex := Subgroup.instFiniteIndex_subgroupOf _ _
  exact Subgroup.isFiniteRelIndex_of_finiteIndex

/-- **B5 (assembly)** -- census §(1), buildable ~15-25 ln.
U(ξ) ⟹ `IsClosed (ker (BSD_chi ξ))`, composing B2+B3+B1 for the
layer supplied by U(ξ). Conditional on its face: `BSD_U ξ` is a
hypothesis. -/
theorem BSD_isClosed_ker_chi_of_U {ξ : BSD_H1_E2}
    (hU : BSD_U ξ) :
    IsClosed ((MonoidHom.ker (BSD_chi ξ) : Subgroup BSD_D2) :
      Set BSD_D2) := by
  obtain ⟨L, hfin, hgal, hle⟩ := hU
  haveI : FiniteDimensional BSD_K43 L := hfin
  haveI : IsGalois BSD_K43 L := hgal
  have hle' : BSD_CL L ≤ BSD_Kchi ξ := by
    intro d hd
    have hd2 : (d : BSD_GK) ∈ BSD_D2 ⊓ L.fixingSubgroup := hd
    exact hle (d : BSD_GK) hd2.1 hd2.2
  exact BSD_isClosed_of_isClosed_subgroup_finiteRelIndex _ _
    hle' (BSD_CL_isClosed L) (BSD_CL_isFiniteRelIndex ξ L hle')

/-- **B5 + B0 (the consumption endpoint).** U(ξ) ⟹ `BSD_ChiLevel ξ`,
through the LANDED bridge `BSD_chiLevel_of_ker_isClosed`
(ChiLevelClosure:166 -- census brick B0, house-landed, no work).
This is the 1b-route analogue of the landed 1c consumption
`BSD_chiLevel_of_contClass`; the two routes meet at B0/§8. -/
theorem BSD_chiLevel_of_U {ξ : BSD_H1_E2} (hU : BSD_U ξ) :
    BSD_ChiLevel ξ :=
  BSD_chiLevel_of_ker_isClosed ξ (BSD_isClosed_ker_chi_of_U hU)

/-- **B5, Selmer form.** The conditional assembly at exactly the
classes the composition consumes: `(∀ ξ ∈ BSD_Selmer2, BSD_U ξ)`
would discharge χ-LEVEL at Selmer classes. The ∀-hypothesis is
P5-strength (build record §21) and is NOT supplied here. -/
theorem BSD_chiLevel_selmer_of_U_all
    (hU : ∀ ξ : BSD_H1_E2, ξ ∈ BSD_Selmer2 → BSD_U ξ) :
    ∀ ξ : BSD_H1_E2, ξ ∈ BSD_Selmer2 → BSD_ChiLevel ξ :=
  fun ξ hξ => BSD_chiLevel_of_U (hU ξ hξ)

end Towers.BSD

-- Axiom census (gate, pin v4.36.0)
#print axioms Towers.BSD.BSD_isClosed_of_isClosed_subgroup_finiteRelIndex
#print axioms Towers.BSD.BSD_CL_isClosed
#print axioms Towers.BSD.BSD_CL_isFiniteRelIndex
#print axioms Towers.BSD.BSD_isClosed_ker_chi_of_U
#print axioms Towers.BSD.BSD_chiLevel_of_U
#print axioms Towers.BSD.BSD_chiLevel_selmer_of_U_all
