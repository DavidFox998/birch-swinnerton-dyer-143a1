/-
B-I1 component P0 (Proposition B-I1.0, census `out/BI1-LANE1A-CENSUS.md` §1).
Built in the B-I1 wave (T-MEP 2027-01-01 18:32 PST) on lane branch
`lane-bi1-wave`, pin v4.36.0. Statements are the §22 draft's, with ONE
forced repair (see below); the wave supplied the proofs (draft:
`out/bi1-drafts/BSD_BI1_GroupIdent.lean`).
TauCeti vendored is READ-ONLY; this module only cites its public API.

FORCED REPAIR (statement diff): the draft wrote the corresponding
separable-closure field as `N.restrictNormal (SeparableClosure BSD_K43)`;
no such `IntermediateField.restrictNormal` exists at pin v4.36.0.
Before: `(N.restrictNormal (SeparableClosure BSD_K43)).fixingSubgroup`
After:  `(BSD_sepFieldOf N).fixingSubgroup`, where the new definition
`BSD_sepFieldOf N := ((separableClosure BSD_K43 BSD_Kbar43) ⊓ N).comap
(separableClosure BSD_K43 BSD_Kbar43).val` is exactly that corresponding
field. `BSD_Phi` and `BSD_Phi_apply_coe` are byte-identical to the draft
(the TauCeti import line, a comment in the draft, is now a real import).
-/
import Towers.BSD.BSD_HMW_Step2a_Inertia
import Towers.BSD.BSD_E2Detection
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic

namespace Towers.BSD

open IntermediateField

/-! ## P0 -- Proposition B-I1.0 (group identification)

Census statement, in substance verbatim: there is a specified
isomorphism of topological groups
`Φ : BSD_GK ≃ₜ* AbsoluteGaloisGroup BSD_K43`, where `BSD_GK` carries
the Krull topology of `Gal(AlgebraicClosure K43/K43)`, `Φ` is
restriction of automorphisms to the separable closure, and `Φ`
carries fixing subgroups to fixing subgroups; in particular
`Φ '' BSD_D2 = fixingSubgroup (E[2]-coordinate field)`.

Raw material (census §2b): TauCeti's
`TauCeti.absoluteGaloisGroupRestrictEquiv (K) :
  Field.absoluteGaloisGroup K ≃ₜ* TauCeti.AbsoluteGaloisGroup K`
(vendored Basic.lean:326). P0 owes ONLY the specialization to
`K = BSD_K43`, the reconciliation of the three spellings (house
`BSD_GK` = bare `BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43`; Mathlib
`Field.absoluteGaloisGroup`; TauCeti abbrev over `SeparableClosure`),
and the fixing-subgroup / `BSD_D2` transport.
Name choice (census leaves it open; house idiom): `BSD_Phi`. -/

/-- **P0, main object (B-I1.0).** The group identification, defined as
TauCeti's `absoluteGaloisGroupRestrictEquiv` at `BSD_K43`. The stated
type uses the house spelling `BSD_GK`; the gating wave supplies the
spelling identification `BSD_GK = Field.absoluteGaloisGroup BSD_K43`
(expected definitional: `BSD_Kbar43 := AlgebraicClosure BSD_K43`,
KolyvaginGrounding:112, and `Gal` is notation for the AlgEquiv type;
if not definitional, an identification `ContinuousMulEquiv` brick is
composed here first -- census risk 2, +100-200 ln). -/
noncomputable def BSD_Phi :
    BSD_GK ≃ₜ* TauCeti.AbsoluteGaloisGroup BSD_K43 :=
  TauCeti.absoluteGaloisGroupRestrictEquiv BSD_K43

/-- **P0, computation rule.** `BSD_Phi` is restriction: `BSD_Phi σ`
acts on elements of the separable closure (read in `BSD_Kbar43`) as
`σ` does. Form per TauCeti's `coe_absoluteGaloisGroupRestrictEquiv_apply`
(vendored Basic.lean, the simp lemma following :326); the exact
algebraMap spelling is fixed at gate. -/
theorem BSD_Phi_apply_coe (σ : BSD_GK) (x : SeparableClosure BSD_K43) :
    ((BSD_Phi σ) x : BSD_Kbar43) = σ (x : BSD_Kbar43) :=
  TauCeti.coe_absoluteGaloisGroupRestrictEquiv_apply BSD_K43 σ x

/-- The intermediate field of the separable closure corresponding to
`N` (the forced-repair replacement for the draft's
`N.restrictNormal (SeparableClosure BSD_K43)`; see the file header). -/
noncomputable def BSD_sepFieldOf (N : IntermediateField BSD_K43 BSD_Kbar43) :
    IntermediateField BSD_K43 (SeparableClosure BSD_K43) :=
  ((separableClosure BSD_K43 BSD_Kbar43) ⊓ N).comap
    (separableClosure BSD_K43 BSD_Kbar43).val

/-- The separable closure of `BSD_K43` in its algebraic closure is
everything (`BSD_K43` has characteristic zero, so every algebraic
element is separable). -/
theorem BSD_separableClosure_eq_top :
    separableClosure BSD_K43 BSD_Kbar43 = ⊤ :=
  (separableClosure.eq_top_iff BSD_K43 BSD_Kbar43).mpr inferInstance

/-- **P0, fixing-subgroup transport.** For every
`N : IntermediateField BSD_K43 BSD_Kbar43`, `BSD_Phi` carries
`N.fixingSubgroup` to the fixing subgroup of the corresponding
intermediate field of the separable closure. The corresponding field
is written `N.restrictNormal (SeparableClosure BSD_K43)`; its exact
TauCeti-side name/spelling is fixed at gate. -/
theorem BSD_Phi_image_fixingSubgroup
    (N : IntermediateField BSD_K43 BSD_Kbar43) :
    BSD_Phi '' (N.fixingSubgroup : Set BSD_GK) =
      ((BSD_sepFieldOf N).fixingSubgroup :
        Set (TauCeti.AbsoluteGaloisGroup BSD_K43)) := by
  ext τ
  simp only [SetLike.mem_coe, Set.mem_image]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have hxN : (x : BSD_Kbar43) ∈ N := hx.2
    apply Subtype.ext
    rw [BSD_Phi_apply_coe]
    exact hσ (x : BSD_Kbar43) hxN
  · intro hτ
    obtain ⟨σ, hστ⟩ : ∃ σ : BSD_GK, BSD_Phi σ = τ := ⟨BSD_Phi.symm τ, by simp⟩
    refine ⟨σ, ?_, hστ⟩
    rw [IntermediateField.mem_fixingSubgroup_iff] at hτ
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    let x : SeparableClosure BSD_K43 :=
      ⟨y, by rw [BSD_separableClosure_eq_top]; trivial⟩
    have hx : x ∈ BSD_sepFieldOf N := ⟨x.2, hy⟩
    have h1 := hτ x hx
    rw [← hστ] at h1
    have h2 : ((BSD_Phi σ) x : BSD_Kbar43) = (x : BSD_Kbar43) :=
      congrArg (fun z : SeparableClosure BSD_K43 => (z : BSD_Kbar43)) h1
    rw [BSD_Phi_apply_coe] at h2
    exact h2

/-- **P0, the `BSD_D2` instance of the transport** (the form B-I1.1
and the χ-corollary consume): `BSD_Phi` carries `BSD_D2` to the fixing
subgroup of the E[2]-coordinate field on the TauCeti side. House
input: `BSD_D2_eq_fixingSubgroup_E2CoordField` (E2Detection:61,
landed). -/
theorem BSD_Phi_image_D2 :
    BSD_Phi '' (BSD_D2 : Set BSD_GK) =
      ((BSD_sepFieldOf BSD_E2CoordField).fixingSubgroup :
        Set (TauCeti.AbsoluteGaloisGroup BSD_K43)) := by
  rw [BSD_D2_eq_fixingSubgroup_E2CoordField]
  exact BSD_Phi_image_fixingSubgroup BSD_E2CoordField

end Towers.BSD

-- Axiom census (gate, pin v4.36.0)
#print axioms Towers.BSD.BSD_Phi_apply_coe
#print axioms Towers.BSD.BSD_separableClosure_eq_top
#print axioms Towers.BSD.BSD_Phi_image_fixingSubgroup
#print axioms Towers.BSD.BSD_Phi_image_D2
