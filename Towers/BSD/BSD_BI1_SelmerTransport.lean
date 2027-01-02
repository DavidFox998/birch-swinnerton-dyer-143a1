/-
B-I1 component P4 (Selmer transport bookkeeping, census
`out/BI1-LANE1A-CENSUS.md` §1, B-I1.3 (cont-Selmer form) and §3 P4).
Built in the B-I1 wave (T-MEP 2027-01-01 18:32 PST) on lane branch
`lane-bi1-wave`, pin v4.36.0. Depends on P0-P2 and on P3
(`BSD_BI1_ChiCorollary`, for the boundary theorem). Pattern ported:
`BSD_SchaeferSelmerCont.lean` (91 ln, landed, ℚ-model).
Draft: `out/bi1-drafts/BSD_BI1_SelmerTransport.lean`.

SCOPE, PLAINLY: P4 DEFINES the continuous Selmer subgroup of the K43
model and proves its membership characterization, the transport
inclusion, and the conditional Kummer-range inclusion. It does NOT
prove `BSD_Psi '' BSD_Selmer2Cont_K43 = BSD_Selmer2`: that equality
is B-I1.3 (P5), the subject of the §21 truth probe (verdict
UNDECIDED, re-probed in this wave). The boundary theorem states the
equality's exact equivalence with `BSD_SelmerContE2`; neither side
is discharged here.

FORCED REPAIRS (statement diffs):
(1) Added import `Towers.BSD.BSD_BI1_ChiCorollary`: the draft's
    boundary theorem consumes P3's `BSD_contClassE2_of_psi_eq`,
    which the draft's import list (P0-P2 only) does not reach.
(2) `BSD_Psi_image_selmer2Cont_le`: the draft's `(… : Set _)`
    underscores → the explicit `Set (TauCeti.ContCohomology.H1
    (TauCeti.AbsoluteGaloisGroup BSD_K43) BSD_E2)` and
    `Set BSD_H1_E2` — the underscores do not elaborate at the pin
    (same repair as P1's stabilizer statement).
Auxiliary declarations added by the wave:
`BSD_isLocallyConstant_of_vanishing`, `BSD_contZ1OfHouse`,
`BSD_cocycleInclCont_contZ1OfHouse` (a continuous house cocycle —
one vanishing on a finite layer's fixing subgroup — read over the
continuous group; used in the boundary theorem's reverse direction).
All five draft declarations keep their names and mathematical
statements.
-/
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Towers.BSD.BSD_BI1_CocycleComparison
import Towers.BSD.BSD_BI1_ChiCorollary

namespace Towers.BSD
open scoped Pointwise
/-- A house cocycle vanishing on the fixing subgroup of a finite
layer is locally constant for the Krull topology. -/
theorem BSD_isLocallyConstant_of_vanishing
    (f : BSD_cocycleSubgroupE2)
    (N : IntermediateField BSD_K43 BSD_Kbar43)
    [FiniteDimensional BSD_K43 N]
    (hvan : ∀ σ : BSD_GK, σ ∈ N.fixingSubgroup → f.1 σ = 0) :
    IsLocallyConstant f.1 := by
  have hUopen : IsOpen (N.fixingSubgroup : Set BSD_GK) :=
    IntermediateField.fixingSubgroup_isOpen N
  have hconst : ∀ σ ρ : BSD_GK, ρ ∈ N.fixingSubgroup →
      f.1 (σ * ρ) = f.1 σ := by
    intro σ ρ hρ
    have h := f.2 σ ρ
    rw [hvan ρ hρ, map_zero, add_zero] at h
    exact h
  intro s
  have hfib : f.1 ⁻¹' s =
      ⋃ σ ∈ {σ | f.1 σ ∈ s}, σ • (N.fixingSubgroup : Set BSD_GK) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_smul_set]
    constructor
    · intro hy
      exact ⟨y, hy, 1, Subgroup.one_mem _, by rw [smul_eq_mul, mul_one]⟩
    · rintro ⟨σ, hσ, u, hu, rfl⟩
      rw [smul_eq_mul, hconst σ u hu]
      exact hσ
  rw [hfib]
  exact isOpen_biUnion fun σ _ => (Homeomorph.mulLeft σ).isOpenMap _ hUopen

/-- The continuous cocycle over the continuous group attached to a
continuous house cocycle. -/
noncomputable def BSD_contZ1OfHouse (f : BSD_cocycleSubgroupE2)
    (N : IntermediateField BSD_K43 BSD_Kbar43)
    [FiniteDimensional BSD_K43 N]
    (hvan : ∀ σ : BSD_GK, σ ∈ N.fixingSubgroup → f.1 σ = 0) :
    TauCeti.ContCohomology.Z1
      (TauCeti.AbsoluteGaloisGroup BSD_K43) BSD_E2 :=
  ⟨fun τ => f.1 (BSD_Phi.symm τ),
    TauCeti.ContCohomology.mem_Z1_iff.mpr
      ⟨(BSD_isLocallyConstant_of_vanishing f N hvan).continuous.comp
          BSD_Phi.symm.continuous,
        by
          intro a b
          show f.1 (BSD_Phi.symm (a * b)) =
            a • f.1 (BSD_Phi.symm b) + f.1 (BSD_Phi.symm a)
          rw [map_mul]
          have h := f.2 (BSD_Phi.symm a) (BSD_Phi.symm b)
          show f.1 (BSD_Phi.symm a * BSD_Phi.symm b) =
            a • f.1 (BSD_Phi.symm b) + f.1 (BSD_Phi.symm a)
          rw [h]
          have hs : a • f.1 (BSD_Phi.symm b) =
              BSD_galoisActionE2 (BSD_Phi.symm a) (f.1 (BSD_Phi.symm b)) := rfl
          rw [hs]
          exact add_comm _ _⟩⟩

theorem BSD_cocycleInclCont_contZ1OfHouse (f : BSD_cocycleSubgroupE2)
    (N : IntermediateField BSD_K43 BSD_Kbar43)
    [FiniteDimensional BSD_K43 N]
    (hvan : ∀ σ : BSD_GK, σ ∈ N.fixingSubgroup → f.1 σ = 0) :
    BSD_cocycleInclCont (BSD_contZ1OfHouse f N hvan) = f := by
  apply Subtype.ext
  funext σ
  show f.1 (BSD_Phi.symm (BSD_Phi σ)) = f.1 σ
  rw [ContinuousMulEquiv.symm_apply_apply]

noncomputable def BSD_Selmer2Cont_K43 :
    AddSubgroup (TauCeti.ContCohomology.H1
      (TauCeti.AbsoluteGaloisGroup BSD_K43) BSD_E2) :=
  BSD_Selmer2.comap BSD_Psi

theorem BSD_mem_selmer2Cont_K43_iff
    (η : TauCeti.ContCohomology.H1
      (TauCeti.AbsoluteGaloisGroup BSD_K43) BSD_E2) :
    η ∈ BSD_Selmer2Cont_K43 ↔
      ∀ 𝔓 : BSD_PlaceK,
        BSD_restrictionE2 (BSD_decompGroup 𝔓.1) (BSD_Psi η) ∈
          BSD_localCond (BSD_decompGroup 𝔓.1) := by
  show η ∈ BSD_Selmer2.comap BSD_Psi ↔ _
  rw [AddSubgroup.mem_comap]
  exact BSD_mem_selmer2_iff _

theorem BSD_Psi_image_selmer2Cont_le :
    BSD_Psi '' (BSD_Selmer2Cont_K43 :
      Set (TauCeti.ContCohomology.H1
        (TauCeti.AbsoluteGaloisGroup BSD_K43) BSD_E2)) ⊆
      (BSD_Selmer2 : Set BSD_H1_E2) := by
  rintro ξ ⟨η, hη, rfl⟩
  exact AddSubgroup.mem_comap.mp hη

theorem BSD_kummer_range_le_selmer2Cont_K43
    (P : BSD_kummerDomain ⊤) (η : TauCeti.ContCohomology.H1
      (TauCeti.AbsoluteGaloisGroup BSD_K43) BSD_E2)
    (hη : BSD_Psi η = BSD_kummerClassGlobal P) :
    η ∈ BSD_Selmer2Cont_K43 := by
  show η ∈ BSD_Selmer2.comap BSD_Psi
  rw [AddSubgroup.mem_comap, hη]
  exact BSD_kummerClassGlobal_mem_selmer2 P

theorem BSD_selmer2Cont_image_eq_iff_selmerCont :
    (BSD_Selmer2Cont_K43.map BSD_Psi) = BSD_Selmer2 ↔
      BSD_SelmerContE2 := by
  constructor
  · intro hEq ξ hξ
    have hmem : ξ ∈ BSD_Selmer2Cont_K43.map BSD_Psi := hEq ▸ hξ
    obtain ⟨η, hη, hPsiη⟩ := AddSubgroup.mem_map.mp hmem
    exact BSD_contClassE2_of_psi_eq hPsiη
  · intro hCont
    apply AddSubgroup.ext
    intro ξ
    constructor
    · intro hmem
      obtain ⟨η, hη, rfl⟩ := AddSubgroup.mem_map.mp hmem
      exact AddSubgroup.mem_comap.mp hη
    · intro hξ
      obtain ⟨f, ⟨N, hNfin, hNgal, hvan⟩, hfξ⟩ := hCont ξ hξ
      haveI : FiniteDimensional BSD_K43 N := hNfin
      have hPsi : BSD_Psi
          ((BSD_contZ1OfHouse f N hvan : TauCeti.ContCohomology.Z1
            (TauCeti.AbsoluteGaloisGroup BSD_K43) BSD_E2) :
            TauCeti.ContCohomology.H1
              (TauCeti.AbsoluteGaloisGroup BSD_K43) BSD_E2) = ξ := by
        rw [BSD_Psi_mk, BSD_cocycleInclCont_contZ1OfHouse]
        exact hfξ
      refine AddSubgroup.mem_map.mpr
        ⟨((BSD_contZ1OfHouse f N hvan : TauCeti.ContCohomology.Z1
            (TauCeti.AbsoluteGaloisGroup BSD_K43) BSD_E2) :
            TauCeti.ContCohomology.H1
              (TauCeti.AbsoluteGaloisGroup BSD_K43) BSD_E2),
          ?_, hPsi⟩
      show ((BSD_contZ1OfHouse f N hvan : TauCeti.ContCohomology.Z1
            (TauCeti.AbsoluteGaloisGroup BSD_K43) BSD_E2) :
            TauCeti.ContCohomology.H1
              (TauCeti.AbsoluteGaloisGroup BSD_K43) BSD_E2) ∈
          BSD_Selmer2Cont_K43
      rw [BSD_mem_selmer2Cont_K43_iff]
      intro 𝔓
      rw [hPsi]
      exact (BSD_mem_selmer2_iff ξ).mp hξ 𝔓
end Towers.BSD

-- Axiom census (gate, pin v4.36.0)
#print axioms Towers.BSD.BSD_mem_selmer2Cont_K43_iff
#print axioms Towers.BSD.BSD_Psi_image_selmer2Cont_le
#print axioms Towers.BSD.BSD_kummer_range_le_selmer2Cont_K43
#print axioms Towers.BSD.BSD_selmer2Cont_image_eq_iff_selmerCont
