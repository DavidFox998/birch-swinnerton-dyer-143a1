/-
B-I1 component P2 (Proposition B-I1.2, census `out/BI1-LANE1A-CENSUS.md` §1).
Built in the B-I1 wave (T-MEP 2027-01-01 18:32 PST) on lane branch
`lane-bi1-wave`, pin v4.36.0. Depends on P0 (`BSD_Phi`) and P1 (discrete
module). TauCeti READ-ONLY. Draft: `out/bi1-drafts/BSD_BI1_CocycleComparison.lean`.

This module states Ψ and clauses (a),(b),(c) of B-I1.2. It does NOT
state B-I1.3 (surjectivity at Selmer classes): that is P5, the subject
of the §21 truth probe (verdict UNDECIDED, re-probed in this wave);
nothing here asserts it.

FORCED REPAIRS (statement diffs):
(1) `BSD_cocycleInclCont_coboundary`: the draft applied
    `BSD_cocycleInclCont` to `TauCeti.ContCohomology.d0 … P`, a bare
    function `G → M`, not an element of `Z1`. Before: that term.
    After: `BSD_cocycleInclCont (BSD_contCoboundaryZ1 P)`, where the
    new auxiliary `BSD_contCoboundaryZ1 P` is `d0 … P` bundled with
    its `B1 ≤ Z1` membership. The mathematical statement is unchanged.
(2) `BSD_Psi`: the draft's defining term (`QuotientAddGroup.mk' _ ∘ₐ
    BSD_cocycleInclCont`, marked in the draft itself as "the shape
    only") does not typecheck as a map out of `H¹_cont`. After:
    `QuotientAddGroup.map _ _ BSD_cocycleInclCont
    BSD_inclCont_range_le`, the house pattern of `BSD_H1_inclE2`
    (Model:304). In `BSD_Psi_mk` the draft's
    `QuotientAddGroup.mk' _ z` is spelled `(z : H¹_cont …)` — the
    same term (`H1pi` is an abbrev for `QuotientAddGroup.mk'`), in
    the coercion spelling the pin's `QuotientAddGroup.induction_on`
    produces; the `mk'` spelling does not rewrite against it.
(3) `BSD_Psi_local` / `BSD_Psi_restriction_D2`: the draft's subgroup
    `(BSD_Phi '' BSD_D2)` is a `Set`, not a `Subgroup`, and
    `TauCeti.ContCohomology.restriction` does not exist at the pin.
    After: the subgroup is the new `BSD_D2cont := BSD_D2.map
    BSD_Phi.toMulEquiv` (carrier set `BSD_Phi '' BSD_D2`), and
    restriction is TauCeti's actual `explicitRes1`. `BSD_Psi_local`
    is built by the same `QuotientAddGroup.map` pattern at the
    subgroup, via the new `BSD_cocycleInclCont_local`.
Auxiliary declarations added by the wave (no draft content removed):
`BSD_contCoboundaryZ1`, `BSD_inclCont_range_le`, `BSD_D2cont`,
`BSD_Phi_mem_D2cont` (+ its coe/mul rules), `BSD_cocycleInclCont_local`,
`BSD_contCoboundaryZ1_local`, `BSD_cocycleInclCont_local_coboundary`,
`BSD_inclCont_local_range_le`, `BSD_Psi_local_mk`,
`BSD_Psi_local_explicitRes1_mk`, `BSD_kummerCocycleGlobal_isLocallyConstant`,
`BSD_kummerZ1`, `BSD_cocycleInclCont_kummerZ1`. The proof of the
restriction clause goes through `simp only` with the named mk lemmas:
plain `rw` with `explicitRes1_mk` / `BSD_restrictionE2_mk'` at these
H¹-quotient types blows the isDefEq heartbeat budget at the pin (the
hazard the house Model header records for bundled H¹ terms).
-/
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Towers.BSD.BSD_BI1_E2DiscreteModule
import Towers.BSD.BSD_VAN_ContClass
import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality

namespace Towers.BSD
open TauCeti
open scoped Pointwise
noncomputable def BSD_cocycleInclCont :
    TauCeti.ContCohomology.Z1
        (TauCeti.AbsoluteGaloisGroup BSD_K43) BSD_E2 →+
      BSD_cocycleSubgroupE2 where
  toFun z := ⟨fun σ => z.1 (BSD_Phi σ), by
    intro σ τ
    show z.1 (BSD_Phi (σ * τ)) = z.1 (BSD_Phi σ) +
      BSD_galoisActionE2 σ (z.1 (BSD_Phi τ))
    rw [map_mul]
    have hz := (TauCeti.ContCohomology.mem_Z1_iff.mp z.2).2
    have h := hz (BSD_Phi σ) (BSD_Phi τ)
    have hs : (BSD_Phi σ) • z.1 (BSD_Phi τ) =
        BSD_galoisActionE2 σ (z.1 (BSD_Phi τ)) := by
      show BSD_galoisActionE2 (BSD_Phi.symm (BSD_Phi σ)) (z.1 (BSD_Phi τ)) = _
      rw [ContinuousMulEquiv.symm_apply_apply]
    rw [h, hs]
    exact add_comm _ _⟩
  map_zero' := by
    ext σ
    rfl
  map_add' := by
    intro z w
    ext σ
    rfl
/-- The Z1-element of a continuous coboundary. -/
noncomputable def BSD_contCoboundaryZ1 (P : BSD_E2) :
    TauCeti.ContCohomology.Z1
      (TauCeti.AbsoluteGaloisGroup BSD_K43) BSD_E2 :=
  ⟨TauCeti.ContCohomology.d0 _ _ P,
    TauCeti.ContCohomology.B1_le_Z1 _ _
      (AddMonoidHom.mem_range.mpr ⟨P, rfl⟩)⟩
theorem BSD_cocycleInclCont_coboundary (P : BSD_E2) :
    BSD_cocycleInclCont (BSD_contCoboundaryZ1 P) =
      BSD_coboundaryE2 P := by
  apply Subtype.ext
  funext σ
  show (BSD_Phi σ) • P - P = BSD_galoisActionE2 σ P - P
  congr 1
  show BSD_galoisActionE2 (BSD_Phi.symm (BSD_Phi σ)) P = _
  rw [ContinuousMulEquiv.symm_apply_apply]
theorem BSD_inclCont_range_le :
    (TauCeti.ContCohomology.B1
        (TauCeti.AbsoluteGaloisGroup BSD_K43) BSD_E2).addSubgroupOf
      (TauCeti.ContCohomology.Z1
        (TauCeti.AbsoluteGaloisGroup BSD_K43) BSD_E2) ≤
      (AddMonoidHom.range BSD_coboundaryE2).comap BSD_cocycleInclCont := by
  intro z hz
  rw [AddSubgroup.mem_addSubgroupOf] at hz
  rw [AddSubgroup.mem_comap]
  obtain ⟨P, hP⟩ := (AddMonoidHom.mem_range.mp hz)
  have hz1 : z = BSD_contCoboundaryZ1 P := Subtype.ext hP.symm
  rw [hz1, BSD_cocycleInclCont_coboundary]
  exact AddMonoidHom.mem_range.mpr ⟨P, rfl⟩
noncomputable def BSD_Psi :
    TauCeti.ContCohomology.H1
        (TauCeti.AbsoluteGaloisGroup BSD_K43) BSD_E2 →+ BSD_H1_E2 :=
  QuotientAddGroup.map _ _ BSD_cocycleInclCont BSD_inclCont_range_le
theorem BSD_Psi_mk (z : TauCeti.ContCohomology.Z1
    (TauCeti.AbsoluteGaloisGroup BSD_K43) BSD_E2) :
    BSD_Psi (z : TauCeti.ContCohomology.H1
      (TauCeti.AbsoluteGaloisGroup BSD_K43) BSD_E2) =
      QuotientAddGroup.mk' _ (BSD_cocycleInclCont z) :=
  rfl

/-- The transported `BSD_D2` on the continuous side. -/
noncomputable def BSD_D2cont : Subgroup (TauCeti.AbsoluteGaloisGroup BSD_K43) :=
  BSD_D2.map (BSD_Phi.toMulEquiv)

/-- The element of `BSD_D2cont` over `σ ∈ BSD_D2`. -/
noncomputable def BSD_Phi_mem_D2cont (σ : BSD_D2) : BSD_D2cont :=
  ⟨BSD_Phi σ, Subgroup.mem_map.mpr ⟨σ.1, σ.2, rfl⟩⟩

theorem BSD_Phi_mem_D2cont_coe (σ : BSD_D2) :
    ((BSD_Phi_mem_D2cont σ : BSD_D2cont) :
      TauCeti.AbsoluteGaloisGroup BSD_K43) = BSD_Phi σ := rfl

theorem BSD_Phi_mem_D2cont_mul (σ τ : BSD_D2) :
    BSD_Phi_mem_D2cont (σ * τ) = BSD_Phi_mem_D2cont σ * BSD_Phi_mem_D2cont τ := by
  apply Subtype.ext
  show BSD_Phi ((σ * τ : BSD_D2) : BSD_GK) = BSD_Phi σ * BSD_Phi τ
  rw [Subgroup.coe_mul]
  exact map_mul _ _ _

noncomputable def BSD_cocycleInclCont_local :
    TauCeti.ContCohomology.Z1 BSD_D2cont BSD_E2 →+
      BSD_cocycleSubgroupOfE2 BSD_D2 where
  toFun z := ⟨fun σ => z.1 (BSD_Phi_mem_D2cont σ), by
    intro σ τ
    show z.1 (BSD_Phi_mem_D2cont (σ * τ)) = z.1 (BSD_Phi_mem_D2cont σ) +
      BSD_galoisActionE2 σ.1 (z.1 (BSD_Phi_mem_D2cont τ))
    have hz := (TauCeti.ContCohomology.mem_Z1_iff.mp z.2).2
    have h := hz (BSD_Phi_mem_D2cont σ) (BSD_Phi_mem_D2cont τ)
    rw [← BSD_Phi_mem_D2cont_mul] at h
    have hs : (BSD_Phi_mem_D2cont σ) • z.1 (BSD_Phi_mem_D2cont τ) =
        BSD_galoisActionE2 σ.1 (z.1 (BSD_Phi_mem_D2cont τ)) := by
      show BSD_galoisActionE2
          (BSD_Phi.symm ((BSD_Phi_mem_D2cont σ : BSD_D2cont) :
            TauCeti.AbsoluteGaloisGroup BSD_K43)) _ = _
      rw [BSD_Phi_mem_D2cont_coe, ContinuousMulEquiv.symm_apply_apply]
    rw [h, hs]
    exact add_comm _ _⟩
  map_zero' := by
    ext σ
    rfl
  map_add' := by
    intro z w
    ext σ
    rfl

/-- The local Z1-element of a continuous coboundary. -/
noncomputable def BSD_contCoboundaryZ1_local (P : BSD_E2) :
    TauCeti.ContCohomology.Z1 BSD_D2cont BSD_E2 :=
  ⟨TauCeti.ContCohomology.d0 _ _ P,
    TauCeti.ContCohomology.B1_le_Z1 _ _
      (AddMonoidHom.mem_range.mpr ⟨P, rfl⟩)⟩

theorem BSD_cocycleInclCont_local_coboundary (P : BSD_E2) :
    BSD_cocycleInclCont_local (BSD_contCoboundaryZ1_local P) =
      BSD_coboundaryOfE2 BSD_D2 P := by
  apply Subtype.ext
  funext σ
  show (BSD_Phi_mem_D2cont σ) • P - P = BSD_galoisActionE2 σ.1 P - P
  congr 1
  show BSD_galoisActionE2
      (BSD_Phi.symm ((BSD_Phi_mem_D2cont σ : BSD_D2cont) :
        TauCeti.AbsoluteGaloisGroup BSD_K43)) P = _
  rw [BSD_Phi_mem_D2cont_coe, ContinuousMulEquiv.symm_apply_apply]

theorem BSD_inclCont_local_range_le :
    (TauCeti.ContCohomology.B1 BSD_D2cont BSD_E2).addSubgroupOf
      (TauCeti.ContCohomology.Z1 BSD_D2cont BSD_E2) ≤
      (AddMonoidHom.range (BSD_coboundaryOfE2 BSD_D2)).comap
        BSD_cocycleInclCont_local := by
  intro z hz
  rw [AddSubgroup.mem_addSubgroupOf] at hz
  rw [AddSubgroup.mem_comap]
  obtain ⟨P, hP⟩ := (AddMonoidHom.mem_range.mp hz)
  have hz1 : z = BSD_contCoboundaryZ1_local P := Subtype.ext hP.symm
  rw [hz1, BSD_cocycleInclCont_local_coboundary]
  exact AddMonoidHom.mem_range.mpr ⟨P, rfl⟩

noncomputable def BSD_Psi_local :
    TauCeti.ContCohomology.H1 BSD_D2cont BSD_E2 →+ BSD_H1_localE2 BSD_D2 :=
  QuotientAddGroup.map _ _ BSD_cocycleInclCont_local
    BSD_inclCont_local_range_le

theorem BSD_Psi_local_mk (z : TauCeti.ContCohomology.Z1 BSD_D2cont BSD_E2) :
    BSD_Psi_local (z : TauCeti.ContCohomology.H1 BSD_D2cont BSD_E2) =
      QuotientAddGroup.mk' _ (BSD_cocycleInclCont_local z) :=
  rfl

theorem BSD_Psi_local_explicitRes1_mk
    (z : TauCeti.ContCohomology.Z1
      (TauCeti.AbsoluteGaloisGroup BSD_K43) BSD_E2) :
    BSD_Psi_local (TauCeti.ContCohomology.explicitRes1
        (TauCeti.AbsoluteGaloisGroup BSD_K43) BSD_E2 BSD_D2cont
        (z : TauCeti.ContCohomology.H1
          (TauCeti.AbsoluteGaloisGroup BSD_K43) BSD_E2)) =
      QuotientAddGroup.mk' _ (BSD_cocycleInclCont_local
        (TauCeti.ContCohomology.cocyclesMap1
          (TauCeti.AbsoluteGaloisGroup BSD_K43) BSD_E2 BSD_D2cont BSD_E2
          (ContinuousMonoidHom.subgroupSubtype BSD_D2cont)
          (AddMonoidHom.id BSD_E2) continuous_id
          (TauCeti.ContCohomology.id_subgroupSubtype_smul _ _ _) z)) := by
  simp only [TauCeti.ContCohomology.explicitRes1_mk]
  rfl

theorem BSD_Psi_restriction_D2
    (η : TauCeti.ContCohomology.H1
      (TauCeti.AbsoluteGaloisGroup BSD_K43) BSD_E2) :
    BSD_restrictionE2 BSD_D2 (BSD_Psi η) =
      BSD_Psi_local (TauCeti.ContCohomology.explicitRes1
        (TauCeti.AbsoluteGaloisGroup BSD_K43) BSD_E2 BSD_D2cont η) := by
  induction η using QuotientAddGroup.induction_on with
  | _ z =>
    rw [BSD_Psi_mk]
    show QuotientAddGroup.mk' _
        (BSD_restrictCocycleE2 BSD_D2 (BSD_cocycleInclCont z)) = _
    simp only [BSD_Psi_local_explicitRes1_mk]
    congr 1

/-- The Kummer cocycle of `P`, read on the house side, is locally
constant for the Krull topology: it is constant on cosets of the
fixing subgroup of the coordinate field of the chosen halving. -/
theorem BSD_kummerCocycleGlobal_isLocallyConstant (P : BSD_kummerDomain ⊤) :
    IsLocallyConstant (BSD_kummerCocycleGlobal P).1 := by
  classical
  set Q := BSD_kummerHalving ⊤ P with hQ
  let L : IntermediateField BSD_K43 BSD_Kbar43 :=
    IntermediateField.adjoin BSD_K43 {BSD_xCoord Q, BSD_yCoord Q}
  haveI : Algebra.IsAlgebraic BSD_K43 BSD_Kbar43 :=
    AlgebraicClosure.isAlgebraic BSD_K43
  haveI : FiniteDimensional BSD_K43 L :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      isAlgebraic_iff_isIntegral.mp (Algebra.IsAlgebraic.isAlgebraic x)
  have hUopen : IsOpen (L.fixingSubgroup : Set BSD_GK) :=
    IntermediateField.fixingSubgroup_isOpen L
  have hfix : ∀ ρ : BSD_GK, ρ ∈ L.fixingSubgroup →
      BSD_galoisAction ρ Q = Q := by
    intro ρ hρ
    apply BSD_point_eq_of_coords
    · rw [BSD_xCoord_galois]
      exact ((IntermediateField.mem_fixingSubgroup_iff L ρ).mp hρ) _
        (IntermediateField.subset_adjoin BSD_K43 _ (by simp))
    · rw [BSD_yCoord_galois]
      exact ((IntermediateField.mem_fixingSubgroup_iff L ρ).mp hρ) _
        (IntermediateField.subset_adjoin BSD_K43 _ (by simp))
  have hconst : ∀ σ : BSD_GK, ∀ ρ : BSD_GK, ρ ∈ L.fixingSubgroup →
      (BSD_kummerCocycleGlobal P).1 (σ * ρ) = (BSD_kummerCocycleGlobal P).1 σ := by
    intro σ ρ hρ
    apply Subtype.ext
    show BSD_galoisAction (σ * ρ) Q - Q = BSD_galoisAction σ Q - Q
    rw [← BSD_galoisAction_mul, hfix ρ hρ]
  intro s
  have hfib : (BSD_kummerCocycleGlobal P).1 ⁻¹' s =
      ⋃ σ ∈ {σ | (BSD_kummerCocycleGlobal P).1 σ ∈ s},
        σ • (L.fixingSubgroup : Set BSD_GK) := by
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

/-- The continuous cocycle over the continuous group whose
`BSD_cocycleInclCont` is the global Kummer cocycle of `P`. -/
noncomputable def BSD_kummerZ1 (P : BSD_kummerDomain ⊤) :
    TauCeti.ContCohomology.Z1
      (TauCeti.AbsoluteGaloisGroup BSD_K43) BSD_E2 :=
  ⟨fun τ => (BSD_kummerCocycleGlobal P).1 (BSD_Phi.symm τ),
    TauCeti.ContCohomology.mem_Z1_iff.mpr
      ⟨(BSD_kummerCocycleGlobal_isLocallyConstant P).continuous.comp
          BSD_Phi.symm.continuous,
        by
          intro a b
          show (BSD_kummerCocycleGlobal P).1 (BSD_Phi.symm (a * b)) =
            a • (BSD_kummerCocycleGlobal P).1 (BSD_Phi.symm b) +
              (BSD_kummerCocycleGlobal P).1 (BSD_Phi.symm a)
          rw [map_mul]
          have h := (BSD_kummerCocycleGlobal P).2
            (BSD_Phi.symm a) (BSD_Phi.symm b)
          show (BSD_kummerCocycleGlobal P).1
              (BSD_Phi.symm a * BSD_Phi.symm b) =
            a • (BSD_kummerCocycleGlobal P).1 (BSD_Phi.symm b) +
              (BSD_kummerCocycleGlobal P).1 (BSD_Phi.symm a)
          rw [h]
          have hs : a • (BSD_kummerCocycleGlobal P).1 (BSD_Phi.symm b) =
              BSD_galoisActionE2 (BSD_Phi.symm a)
                ((BSD_kummerCocycleGlobal P).1 (BSD_Phi.symm b)) := rfl
          rw [hs]
          exact add_comm _ _⟩⟩

theorem BSD_cocycleInclCont_kummerZ1 (P : BSD_kummerDomain ⊤) :
    BSD_cocycleInclCont (BSD_kummerZ1 P) = BSD_kummerCocycleGlobal P := by
  apply Subtype.ext
  funext σ
  show (BSD_kummerCocycleGlobal P).1 (BSD_Phi.symm (BSD_Phi σ)) =
    (BSD_kummerCocycleGlobal P).1 σ
  rw [ContinuousMulEquiv.symm_apply_apply]

theorem BSD_Psi_kummerClassGlobal (P : BSD_kummerDomain ⊤) :
    ∃ η : TauCeti.ContCohomology.H1
        (TauCeti.AbsoluteGaloisGroup BSD_K43) BSD_E2,
      BSD_Psi η = BSD_kummerClassGlobal P :=
  ⟨(BSD_kummerZ1 P : TauCeti.ContCohomology.H1
      (TauCeti.AbsoluteGaloisGroup BSD_K43) BSD_E2), by
    rw [BSD_Psi_mk, BSD_cocycleInclCont_kummerZ1]
    rfl⟩

end Towers.BSD

-- Axiom census (gate, pin v4.36.0)
#print axioms Towers.BSD.BSD_cocycleInclCont_coboundary
#print axioms Towers.BSD.BSD_Psi_mk
#print axioms Towers.BSD.BSD_Psi_restriction_D2
#print axioms Towers.BSD.BSD_Psi_kummerClassGlobal
