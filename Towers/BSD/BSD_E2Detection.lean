/-
# BSD_E2Detection — VAN Lane E: E[2]-detection (T1's side condition)

The identification listed as unlanded in the bridge scope
(SCOPE-BRIDGE-RECORD-2026-12-30, §3) and flagged as the third
unclosed step (step grade) of the β2 trace by Lane C's audit
(AUDIT-VAN-EQUIVALENCE-RECORD-2026-12-31, §2 row T1-sc):

  `BSD_D2` is the fixing subgroup of the field obtained by
  adjoining all `E[2]`-coordinates to `BSD_K43`.

Hence finite-level restriction detects `BSD_D2`-membership as
soon as the target field contains the `E[2]`-coordinates
(`BSD_ker_restrictHom_le_D2`) — the side condition T1 of the
(R1) trace discharges by enlarging `N₀`.

Ingredients: B3's coordinate API (`BSD_xCoord_galois`,
`BSD_yCoord_galois`, TorsionReduction), B5-(A′)'s
`BSD_point_eq_of_coords` (ProjReduction), B2's
`BSD_restrictHom_ker` (FiniteBridge), and `BSD_D2` with
`BSD_mem_D2` (Continuity). Mathlib at pin v4.36.0:
`IntermediateField.mem_fixingSubgroup_iff`,
`IntermediateField.forall_mem_adjoin_smul_eq_self_iff`.
-/

import Towers.BSD.BSD_HMW_Step2a_Continuity
import Towers.BSD.BSD_HMW_Step2a_TorsionReduction
import Towers.BSD.BSD_HMW_Step2a_ProjReduction
import Towers.BSD.BSD_HMW_Step2a_FiniteBridge

namespace Towers.BSD

/-- The `E[2]`-coordinates in `BSD_Kbar43`: every x- and
    y-coordinate of every 2-torsion point. (The y-coordinates
    are in fact `0` or `-1/2`, hence in `BSD_K43` — B3,
    `BSD_two_mul_yCoord_of_ne` — but the full coordinate set
    is the literal generating set of the bridge scope's
    statement.) -/
noncomputable def BSD_E2CoordSet : Set BSD_Kbar43 :=
  Set.range (fun P : BSD_E2 => BSD_xCoord P.1) ∪
    Set.range (fun P : BSD_E2 => BSD_yCoord P.1)

/-- The field of definition of `E[2]`: `BSD_K43` adjoin all
    `E[2]`-coordinates. -/
noncomputable def BSD_E2CoordField :
    IntermediateField BSD_K43 BSD_Kbar43 :=
  IntermediateField.adjoin BSD_K43 BSD_E2CoordSet

theorem BSD_xCoord_mem_E2CoordField (P : BSD_E2) :
    BSD_xCoord P.1 ∈ BSD_E2CoordField :=
  IntermediateField.subset_adjoin BSD_K43 _
    (Set.mem_union_left _ ⟨P, rfl⟩)

theorem BSD_yCoord_mem_E2CoordField (P : BSD_E2) :
    BSD_yCoord P.1 ∈ BSD_E2CoordField :=
  IntermediateField.subset_adjoin BSD_K43 _
    (Set.mem_union_right _ ⟨P, rfl⟩)

/-- **(E2-DET) — T1's side condition.** `D₂` is exactly the
    fixing subgroup of the `E[2]`-coordinate field. -/
theorem BSD_D2_eq_fixingSubgroup_E2CoordField :
    BSD_D2 = BSD_E2CoordField.fixingSubgroup := by
  ext σ
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro hσ
    have hgen : ∀ x ∈ BSD_E2CoordSet, σ • x = x := by
      rintro x (⟨P, rfl⟩ | ⟨P, rfl⟩)
      · rw [AlgEquiv.smul_def, ← BSD_xCoord_galois,
          ← BSD_galoisActionE2_apply, BSD_mem_D2.mp hσ P]
      · rw [AlgEquiv.smul_def, ← BSD_yCoord_galois,
          ← BSD_galoisActionE2_apply, BSD_mem_D2.mp hσ P]
    intro x hx
    rw [BSD_E2CoordField] at hx
    have h := (IntermediateField.forall_mem_adjoin_smul_eq_self_iff
      BSD_K43 (S := BSD_E2CoordSet) σ).mpr hgen x hx
    rwa [AlgEquiv.smul_def] at h
  · intro hσ
    rw [BSD_mem_D2]
    intro P
    apply Subtype.ext
    show (BSD_galoisActionE2 σ P).1 = P.1
    rw [BSD_galoisActionE2_apply]
    apply BSD_point_eq_of_coords
    · rw [BSD_xCoord_galois]
      exact hσ _ (BSD_xCoord_mem_E2CoordField P)
    · rw [BSD_yCoord_galois]
      exact hσ _ (BSD_yCoord_mem_E2CoordField P)

/-- **(E2-DET-cons) — the consumption form T1 applies.** If a
    finite Galois intermediate field `M` contains the
    `E[2]`-coordinate field, restriction to `M` detects
    `BSD_D2`: its kernel lies inside `BSD_D2`. -/
theorem BSD_ker_restrictHom_le_D2
    (M : IntermediateField BSD_K43 BSD_Kbar43)
    [FiniteDimensional BSD_K43 M] [IsGalois BSD_K43 M]
    (hM : BSD_E2CoordField ≤ M) :
    (BSD_restrictHom M).ker ≤ BSD_D2 := by
  rw [BSD_restrictHom_ker, BSD_D2_eq_fixingSubgroup_E2CoordField]
  exact IntermediateField.fixingSubgroup_antitone hM

end Towers.BSD
