import Towers.BSD.BSD_VAN_LocusGen

/-!
# VAN continuation — χ-LEVEL: the exact reduction

Scoped in `BUILD-COMPOSITION-RECORD-2027-01-01.md`
§3. The frozen condition `BSD_ChiLevel ξ` (brick A1-2)
is here reduced exactly, in both directions, to a
single subgroup inclusion:

  `BSD_ChiLevel ξ ↔
     (BSD_chiLevelField ξ).fixingSubgroup ⊓ BSD_D2
       ≤ BSD_Hxi ξ`.

The banked index sandwich (bricks A1-1/A1-2) gives
only `(BSD_Hxi ξ).normalCore ≤
(BSD_chiLevelField ξ).fixingSubgroup` — also proved
here — one inequality short: the discharge of
χ-LEVEL is exactly the statement that the fixing
subgroup of the χ-level field does not exceed the
Krull closure of `H_ξ`, i.e. that `normalCore H_ξ`
is already closed. At the pin v4.36.0 no
finite-index-implies-closed lemma exists for this
fixing subgroup, and the abstract `H¹` (brick
M-Selmer model) contains Sha classes, so the
Kummer-halving openness argument covers only the
Kummer image and cannot discharge the inclusion at
Selmer classes. χ-LEVEL rests at this reduction:
the missing input is the continuity of the abstract
holomorph homomorphism at Selmer classes, named in
the build record §3.
-/

namespace Towers.BSD

open NumberField IntermediateField WeierstrassCurve Polynomial
open scoped Pointwise

noncomputable section

/-- The easy side of the sandwich, in-tree: the
normal core of `H_ξ` fixes the χ-level field
pointwise, by the definitions of `fixedField` and
`fixingSubgroup`. -/
theorem BSD_normalCore_Hxi_le_fixingSubgroup_chiLevelField
    (ξ : BSD_H1_E2) :
    (BSD_Hxi ξ).normalCore
      ≤ (BSD_chiLevelField ξ).fixingSubgroup := by
  intro g hg
  rw [IntermediateField.mem_fixingSubgroup_iff
    (BSD_chiLevelField ξ) g]
  intro x hx
  rw [BSD_chiLevelField] at hx
  exact (IntermediateField.mem_fixedField_iff
    (BSD_Hxi ξ).normalCore x).mp hx g hg

/-- **χ-LEVEL, exactly reduced.** The frozen
condition holds if and only if the `D₂`-part of the
fixing subgroup of the χ-level field is contained
in `H_ξ`. -/
theorem BSD_chiLevel_iff (ξ : BSD_H1_E2) :
    BSD_ChiLevel ξ ↔
      (BSD_chiLevelField ξ).fixingSubgroup ⊓ BSD_D2
        ≤ BSD_Hxi ξ := by
  constructor
  · intro hL σ hσ
    have hker : (⟨σ, hσ.2⟩ : BSD_D2)
        ∈ MonoidHom.ker (BSD_chi ξ) := hL σ hσ.2 hσ.1
    exact BSD_mem_Hxi.mpr ⟨hσ.2, hker⟩
  · intro h σ hσ hfix
    have hH : σ ∈ BSD_Hxi ξ := h ⟨hfix, hσ⟩
    obtain ⟨hg, hker⟩ := BSD_mem_Hxi.mp hH
    have hsub : (⟨σ, hg⟩ : BSD_D2) = ⟨σ, hσ⟩ :=
      Subtype.ext rfl
    rwa [hsub] at hker

end

end Towers.BSD
