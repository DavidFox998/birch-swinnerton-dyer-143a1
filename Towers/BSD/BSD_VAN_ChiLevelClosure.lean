import Towers.BSD.BSD_VAN_ChiLevel
import Towers.BSD.BSD_E2Detection
import Mathlib.FieldTheory.Galois.Infinite

/-!
# VAN continuation — χ-LEVEL: the closedness reduction

Scoped in `BUILD-COMPOSITION-RECORD-2027-01-01.md`
§7. The discharge of χ-LEVEL (§3 of that record) is
the Krull-closedness of `normalCore H_ξ`. At the pin
v4.36.0 the infinite Galois correspondence is stated
for closed subgroups
(`IntermediateField.fixingSubgroup_fixedField`,
ClosedSubgroup form), and from it the fixing
subgroup of a fixed field is exactly the topological
closure:

  `fixingSubgroup (fixedField H) = H.topologicalClosure`

(`BSD_fixingSubgroup_fixedField_eq_topologicalClosure`
below). Composing with the exact reduction of
`BSD_VAN_ChiLevel` (`BSD_chiLevel_iff`), χ-LEVEL is
therefore equivalent to the single closedness
inclusion

  `(BSD_Hxi ξ).normalCore.topologicalClosure
     ≤ BSD_Hxi ξ`

(`BSD_chiLevel_iff_topologicalClosure_normalCore`).
Sufficient bridges are banked with it: closedness of
`H_ξ` in `BSD_GK` implies χ-LEVEL
(`BSD_chiLevel_of_topologicalClosure_Hxi_le`), and
closedness — or openness — of `ker χ_ξ` in `BSD_D2`
transports to closedness of `H_ξ` in `BSD_GK`, since
`H_ξ = (ker χ_ξ).map D₂.subtype` and `D₂` is itself
a fixing subgroup, hence closed, so the subtype
inclusion is a closed embedding
(`BSD_Hxi_isClosed_of_ker_isClosed`,
`BSD_chiLevel_of_ker_isClosed`,
`BSD_chiLevel_of_ker_isOpen`).

What is NOT proved here, and is the exact remaining
input for the discharge: that for a Selmer class `ξ`
of the abstract in-tree `H¹` (`BSD_cocycleSubgroupE2`
is the group of all set-theoretic cocycles), `ker χ_ξ`
is Krull-closed — equivalently open, equivalently
`χ_ξ` is continuous for the Krull topology on
`BSD_D2`. `BSD_K3_4a_chi_closed` gives only the
abstract finite quotient `D₂ ⧸ ker χ_ξ`; a hom to a
finite group from a profinite group is continuous
iff its kernel is open, and the abstract model does
not carry that. See the build record §8.
-/

namespace Towers.BSD

open NumberField IntermediateField WeierstrassCurve Polynomial
open scoped Pointwise

noncomputable section

/-- **The fixing subgroup of a fixed field is the
topological closure.** At the pin: the closed side
is `IntermediateField.fixingSubgroup_fixedField`
(ClosedSubgroup form); the closure is the least
closed subgroup above `H`
(`Subgroup.topologicalClosure_minimal`), and every
fixing subgroup is closed
(`InfiniteGalois.fixingSubgroup_isClosed`), so
`fixedField` cannot distinguish `H` from its
closure. -/
theorem BSD_fixingSubgroup_fixedField_eq_topologicalClosure
    (H : Subgroup BSD_GK) :
    (IntermediateField.fixedField H).fixingSubgroup
      = H.topologicalClosure := by
  have h1 : H.topologicalClosure
      ≤ (IntermediateField.fixedField H).fixingSubgroup :=
    Subgroup.topologicalClosure_minimal H
      ((IntermediateField.le_fixedField_iff_le_fixingSubgroup H
        (IntermediateField.fixedField H)).mp le_rfl)
      (InfiniteGalois.fixingSubgroup_isClosed _)
  have hff : IntermediateField.fixedField H
      = IntermediateField.fixedField H.topologicalClosure := by
    apply le_antisymm
    · intro x hx
      refine (IntermediateField.mem_fixedField_iff _ x).mpr ?_
      intro g hg
      exact (IntermediateField.mem_fixingSubgroup_iff
        (IntermediateField.fixedField H) g).mp (h1 hg) x hx
    · intro x hx
      refine (IntermediateField.mem_fixedField_iff _ x).mpr ?_
      intro g hg
      exact (IntermediateField.mem_fixedField_iff _ x).mp hx g
        (Subgroup.le_topologicalClosure H hg)
  rw [hff]
  exact InfiniteGalois.fixingSubgroup_fixedField
    ⟨H.topologicalClosure, Subgroup.isClosed_topologicalClosure H⟩

/-- **χ-LEVEL is the closedness of the normal core.**
The frozen condition holds if and only if the
topological closure of `normalCore H_ξ` adds nothing
outside `H_ξ`. (The `⊓ BSD_D2` of `BSD_chiLevel_iff`
is redundant: the closure of the core already lies
in `BSD_D2`, which is closed.) -/
theorem BSD_chiLevel_iff_topologicalClosure_normalCore
    (ξ : BSD_H1_E2) :
    BSD_ChiLevel ξ ↔
      (BSD_Hxi ξ).normalCore.topologicalClosure
        ≤ BSD_Hxi ξ := by
  have hfix : (BSD_chiLevelField ξ).fixingSubgroup
      = (BSD_Hxi ξ).normalCore.topologicalClosure :=
    BSD_fixingSubgroup_fixedField_eq_topologicalClosure _
  have hle : (BSD_Hxi ξ).normalCore.topologicalClosure
      ≤ BSD_D2 :=
    Subgroup.topologicalClosure_minimal _
      (le_trans (Subgroup.normalCore_le _) (BSD_Hxi_le_D2 ξ))
      (by
        rw [BSD_D2_eq_fixingSubgroup_E2CoordField]
        exact InfiniteGalois.fixingSubgroup_isClosed _)
  rw [BSD_chiLevel_iff, hfix, inf_eq_left.mpr hle]

/-- **Closedness of `H_ξ` discharges χ-LEVEL.** If
`H_ξ` is Krull-closed in `BSD_GK`, the core's closure
is trapped below it by monotonicity. -/
theorem BSD_chiLevel_of_topologicalClosure_Hxi_le
    (ξ : BSD_H1_E2)
    (h : (BSD_Hxi ξ).topologicalClosure ≤ BSD_Hxi ξ) :
    BSD_ChiLevel ξ := by
  rw [BSD_chiLevel_iff_topologicalClosure_normalCore]
  exact le_trans
    (Subgroup.topologicalClosure_mono
      (Subgroup.normalCore_le _)) h

/-- **Closedness transports from `ker χ_ξ` to
`H_ξ`.** `H_ξ` is the image of `ker χ_ξ` under the
subtype inclusion `BSD_D2 ↪ BSD_GK`; `BSD_D2` is a
fixing subgroup, hence closed, so the inclusion is a
closed embedding and carries closed sets to closed
sets. -/
theorem BSD_Hxi_isClosed_of_ker_isClosed (ξ : BSD_H1_E2)
    (hker : IsClosed
      ((MonoidHom.ker (BSD_chi ξ) : Subgroup BSD_D2)
        : Set BSD_D2)) :
    IsClosed ((BSD_Hxi ξ : Subgroup BSD_GK)
      : Set BSD_GK) := by
  have hD2 : IsClosed (BSD_D2 : Set BSD_GK) := by
    rw [BSD_D2_eq_fixingSubgroup_E2CoordField]
    exact InfiniteGalois.fixingSubgroup_isClosed _
  have hmap : ((BSD_Hxi ξ : Subgroup BSD_GK) : Set BSD_GK)
      = Subtype.val ''
        ((MonoidHom.ker (BSD_chi ξ) : Subgroup BSD_D2)
          : Set BSD_D2) := by
    ext g
    constructor
    · intro hg
      obtain ⟨hg2, hker'⟩ := BSD_mem_Hxi.mp hg
      exact ⟨⟨g, hg2⟩, hker', rfl⟩
    · rintro ⟨d, hd, rfl⟩
      exact BSD_mem_Hxi.mpr ⟨d.2, hd⟩
  rw [hmap]
  exact hD2.isClosedEmbedding_subtypeVal.isClosedMap _ hker

/-- **χ-LEVEL from closedness of `ker χ_ξ` in
`BSD_D2`** — the continuity input in its closed
form. -/
theorem BSD_chiLevel_of_ker_isClosed (ξ : BSD_H1_E2)
    (hker : IsClosed
      ((MonoidHom.ker (BSD_chi ξ) : Subgroup BSD_D2)
        : Set BSD_D2)) :
    BSD_ChiLevel ξ :=
  BSD_chiLevel_of_topologicalClosure_Hxi_le ξ
    (Subgroup.topologicalClosure_minimal _
      le_rfl (BSD_Hxi_isClosed_of_ker_isClosed ξ hker))

/-- **χ-LEVEL from openness of `ker χ_ξ` in
`BSD_D2`** — the continuity input in its open form
(an open subgroup is closed). For a hom to a finite
discrete group this openness is exactly Krull
continuity of `χ_ξ`. -/
theorem BSD_chiLevel_of_ker_isOpen (ξ : BSD_H1_E2)
    (hker : IsOpen
      ((MonoidHom.ker (BSD_chi ξ) : Subgroup BSD_D2)
        : Set BSD_D2)) :
    BSD_ChiLevel ξ :=
  BSD_chiLevel_of_ker_isClosed ξ
    (Subgroup.isClosed_of_isOpen _ hker)

end

end Towers.BSD
