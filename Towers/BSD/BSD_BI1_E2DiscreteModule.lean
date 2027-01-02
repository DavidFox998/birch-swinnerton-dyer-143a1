/-
B-I1 component P1 (Proposition B-I1.1, census `out/BI1-LANE1A-CENSUS.md` §1).
Built in the B-I1 wave (T-MEP 2027-01-01 18:32 PST) on lane branch
`lane-bi1-wave`, pin v4.36.0. Depends on P0 (`BSD_Phi`, landed in this
wave). TauCeti READ-ONLY. Draft: `out/bi1-drafts/BSD_BI1_E2DiscreteModule.lean`.

FORCED REPAIRS (statement diffs, all elaboration-level):
(1) `BSD_E2_actionOnContGroup`: draft `noncomputable def` →
    `noncomputable instance` — the draft's own stabilizer and
    `ContinuousSMul` statements quantify over the action's `SMul`,
    which is only in scope if the action is an instance.
(2) Two instance declarations added before it: the discrete topology
    on `BSD_E2` (`TopologicalSpace BSD_E2 := ⊥`, `DiscreteTopology
    BSD_E2`) — no topology instance on `BSD_E2` exists in the house
    tree, and the draft's `ContinuousSMul` statement presupposes one
    (TauCeti's pattern, Coefficients.lean:106-108).
(3) `BSD_E2_stabilizer_isOpen`: the draft's `(… : Set _)` →
    `(… : Set (TauCeti.AbsoluteGaloisGroup BSD_K43))` — the
    underscore does not elaborate at the pin.
Theorem names and mathematical content are otherwise the draft's.
-/
import Towers.BSD.BSD_BI1_GroupIdent
import Towers.BSD.BSD_HMW_Step2a_Model
import Towers.BSD.BSD_HMW_Step2a_Continuity
import Towers.BSD.BSD_HMW_Step2a_TorsionFinite

namespace Towers.BSD

/-! ## P1 -- Proposition B-I1.1 (coefficient identification)

Census statement, in substance verbatim: `BSD_E2`, equipped with the
action transported along `Φ` from `BSD_galoisActionE2` (Model:168), is
a DISCRETE `AbsoluteGaloisGroup BSD_K43`-module in TauCeti's sense:
`ContinuousSMul (AbsoluteGaloisGroup BSD_K43) BSD_E2` for the discrete
topology on the finite type `BSD_E2` (`BSD_E2_finite`,
TorsionFinite:86). Equivalently: every point stabilizer is open --
witnessed by the house's finite Galois E[2]-coordinate field
(`BSD_E2CoordField`; `BSD_D2` is its fixing subgroup cut to the action
kernel, Continuity:34, `BSD_D2_eq_ker_actionPerm` Continuity:81).

TauCeti has NO E[2] coefficient system (census §2b: only `UnitsCoeff`
and `KummerCoeff` = μₙ). P1 is NEW coefficient work against TauCeti's
generic `ContCohomology` API. The μ₂ ≠ E[2] shortcut is a type error
in mathematics (census risk 3) and is not used.
Pattern copied: `TauCeti.unitsCoeff_continuousSMul`
(vendored Coefficients.lean:112). -/

/-- **P1, the transported action.** The `AbsoluteGaloisGroup BSD_K43`
action on `BSD_E2`, transported along `BSD_Phi` (P0) from
`BSD_galoisActionE2`. Stated as a `DistribMulAction` bundled object;
the scalar action itself is `BSD_galoisActionE2 (BSD_Phi.symm τ)`. -/
-- The discrete topology on `BSD_E2` (forced repair (2); see header),
-- and discreteness in that topology.
instance : TopologicalSpace BSD_E2 := ⊥
instance : DiscreteTopology BSD_E2 := ⟨rfl⟩

noncomputable instance BSD_E2_actionOnContGroup :
    DistribMulAction (TauCeti.AbsoluteGaloisGroup BSD_K43) BSD_E2 where
  smul τ P := BSD_galoisActionE2 (BSD_Phi.symm τ) P
  one_smul P := by
    show BSD_galoisActionE2 (BSD_Phi.symm 1) P = P
    rw [map_one]
    exact BSD_galoisActionE2_one P
  mul_smul τ ρ P := by
    show BSD_galoisActionE2 (BSD_Phi.symm (τ * ρ)) P =
      BSD_galoisActionE2 (BSD_Phi.symm τ) (BSD_galoisActionE2 (BSD_Phi.symm ρ) P)
    rw [map_mul, BSD_galoisActionE2_mul]
  smul_add τ P Q := by
    show BSD_galoisActionE2 (BSD_Phi.symm τ) (P + Q) =
      BSD_galoisActionE2 (BSD_Phi.symm τ) P + BSD_galoisActionE2 (BSD_Phi.symm τ) Q
    exact map_add _ _ _
  smul_zero τ := by
    show BSD_galoisActionE2 (BSD_Phi.symm τ) 0 = 0
    exact map_zero _

/-- **P1, point stabilizers are open** (the equivalent form in the
census statement). For every `P : BSD_E2`, the stabilizer of `P`
under the transported action is open in
`AbsoluteGaloisGroup BSD_K43`: it contains the image under `BSD_Phi`
of `BSD_D2`, which is open (a fixing subgroup of the finite
E[2]-coordinate field, via P0's `BSD_Phi_image_D2`), and `BSD_D2`
fixes every point of `BSD_E2` by definition (Continuity:34). -/
theorem BSD_E2_stabilizer_isOpen (P : BSD_E2) :
    IsOpen ((MulAction.stabilizer
      (TauCeti.AbsoluteGaloisGroup BSD_K43) P :
        Set (TauCeti.AbsoluteGaloisGroup BSD_K43))) := by
  haveI : Finite BSD_E2 := BSD_E2_finite
  haveI : Finite BSD_E2CoordSet :=
    Set.Finite.union (Set.finite_range _) (Set.finite_range _)
  haveI : Algebra.IsAlgebraic BSD_K43 BSD_Kbar43 :=
    AlgebraicClosure.isAlgebraic BSD_K43
  haveI : FiniteDimensional BSD_K43 BSD_E2CoordField :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      isAlgebraic_iff_isIntegral.mp (Algebra.IsAlgebraic.isAlgebraic x)
  have hD2open : IsOpen (BSD_D2 : Set BSD_GK) := by
    rw [BSD_D2_eq_fixingSubgroup_E2CoordField]
    exact IntermediateField.fixingSubgroup_isOpen BSD_E2CoordField
  have himg : IsOpen (BSD_Phi '' (BSD_D2 : Set BSD_GK)) :=
    BSD_Phi.toHomeomorph.isOpenMap _ hD2open
  let H : Subgroup (TauCeti.AbsoluteGaloisGroup BSD_K43) :=
    BSD_D2.map (BSD_Phi.toMulEquiv)
  have hHopen : IsOpen (H : Set (TauCeti.AbsoluteGaloisGroup BSD_K43)) := by
    have hcoe : (H : Set (TauCeti.AbsoluteGaloisGroup BSD_K43)) =
        BSD_Phi '' (BSD_D2 : Set BSD_GK) := Subgroup.coe_map _ _
    rw [hcoe]; exact himg
  refine Subgroup.isOpen_mono (H₁ := H) ?_ hHopen
  intro τ hτ
  rw [Subgroup.mem_map] at hτ
  obtain ⟨σ, hσ, hστ⟩ := hτ
  rw [MulAction.mem_stabilizer_iff]
  show BSD_galoisActionE2 (BSD_Phi.symm τ) P = P
  have hsymm : BSD_Phi.symm τ = σ := by
    rw [← hστ]
    exact ContinuousMulEquiv.symm_apply_apply _ _
  rw [hsymm]
  exact (BSD_mem_D2.mp hσ) P

/-- **P1, main statement (B-I1.1).** With the discrete topology on the
finite type `BSD_E2`, the transported action is continuous:
`ContinuousSMul (AbsoluteGaloisGroup BSD_K43) BSD_E2`. -/
instance BSD_E2_continuousSMul :
    ContinuousSMul (TauCeti.AbsoluteGaloisGroup BSD_K43) BSD_E2 :=
  continuousSMul_iff_stabilizer_isOpen.mpr BSD_E2_stabilizer_isOpen

end Towers.BSD

-- Axiom census (gate, pin v4.36.0)
#print axioms Towers.BSD.BSD_E2_stabilizer_isOpen
