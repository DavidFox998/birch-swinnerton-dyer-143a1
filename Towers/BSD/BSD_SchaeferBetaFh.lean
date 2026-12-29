import Towers.BSD.BSD_SchaeferContAssembly
import Towers.BSD.BSD_SchaeferRoots

/-!
# β-2: Fh-finiteness for extracted homs

For `h : Fix →* Multiplicative E[2]` — in particular for
`h = BSD_extractedHom_Q f` with `f` any cocycle, no
continuity assumed — the fixed field `BSD_Fh_Q h` is
finite-dimensional over ℚ.

Route: `ker h` has finite index in `Fix` (its range lies
in the finite group `Multiplicative E[2]`), `Fix` has
finite index in `Gal(K̄/ℚ)` (it is the kernel of the
permutation action on the finite set `E[2]`), so the
subgroup of `Gal(K̄/ℚ)` whose fixed field is `Fh` has
finite index; Mathlib's `finrank_eq_fixingSubgroup_index`
then gives `finrank ℚ Fh = index`, which is nonzero, so
`Fh` is finite-dimensional. No continuity of `h` is used
or claimed; no closedness of `ker h` is asserted.

## Honesty lines

Model-internal. B-I1 OPEN. (KLG)/(GEN₂) OPEN both
directions; bypassed — no fenced statement is referenced.
-/

namespace Towers.BSD

/-- The permutation action of `Gal(K̄/ℚ)` on `E[2]`,
    as a group hom. -/
noncomputable def BSD_e2PermHom_Q :
    (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ) →* Equiv.Perm ↥BSD_E2_Q where
  toFun σ :=
    { toFun := fun P => BSD_galoisActionE2_Q σ P
      invFun := fun P => BSD_galoisActionE2_Q σ⁻¹ P
      left_inv := fun P => by
        show BSD_galoisActionE2_Q σ⁻¹
            (BSD_galoisActionE2_Q σ P) = P
        rw [BSD_galoisActionE2_Q_mul, inv_mul_cancel]
        exact BSD_galoisActionE2_Q_one P
      right_inv := fun P => by
        show BSD_galoisActionE2_Q σ
            (BSD_galoisActionE2_Q σ⁻¹ P) = P
        rw [BSD_galoisActionE2_Q_mul, mul_inv_cancel]
        exact BSD_galoisActionE2_Q_one P }
  map_one' := by
    ext P
    simp only [Equiv.coe_fn_mk, Equiv.Perm.coe_one, id_eq,
      BSD_galoisActionE2_Q_one]
  map_mul' := by
    intro σ τ
    ext P
    simp only [Equiv.Perm.coe_mul, Function.comp_apply,
      Equiv.coe_fn_mk, BSD_galoisActionE2_Q_mul]

/-- The permutation hom acts as the Galois action on
    `E[2]`. -/
theorem BSD_e2PermHom_Q_apply
    (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ) (P : ↥BSD_E2_Q) :
    BSD_e2PermHom_Q σ P = BSD_galoisActionE2_Q σ P :=
  rfl

/-- `Fix` is the kernel of the permutation action on
    `E[2]`; in particular it has finite index. -/
theorem BSD_fixSubgroup_eq_ker_e2Perm_Q :
    BSD_FixSubgroup_Q = MonoidHom.ker BSD_e2PermHom_Q := by
  ext σ
  constructor
  · intro hσ
    have hσ' : BSD_FixE2_Q σ := hσ
    rw [MonoidHom.mem_ker]
    ext P
    simp only [BSD_e2PermHom_Q_apply, Equiv.Perm.coe_one,
      id_eq]
    simpa using hσ' P
  · intro hσ
    have h1 : BSD_e2PermHom_Q σ = 1 := MonoidHom.mem_ker.mp hσ
    show BSD_FixE2_Q σ
    intro P
    have h3 : (BSD_e2PermHom_Q σ) P
        = (1 : Equiv.Perm ↥BSD_E2_Q) P := by rw [h1]
    simpa only [BSD_e2PermHom_Q_apply, Equiv.Perm.coe_one,
      id_eq] using h3

/-- Fh-finiteness: for every hom `h : Fix →*
    Multiplicative E[2]` (no continuity assumed), the
    fixed field `BSD_Fh_Q h` is finite-dimensional
    over ℚ. -/
theorem BSD_Fh_finiteDimensional_of_hom_Q
    (h : BSD_FixSubgroup_Q →* Multiplicative BSD_E2_Q) :
    FiniteDimensional ℚ (BSD_Fh_Q h) := by
  classical
  haveI hFixFin : (BSD_FixSubgroup_Q).FiniteIndex := by
    rw [BSD_fixSubgroup_eq_ker_e2Perm_Q]
    infer_instance
  haveI hKerFin : (MonoidHom.ker h).FiniteIndex := by
    infer_instance
  haveI hHFin : ((MonoidHom.ker h).map
      (Subgroup.subtype BSD_FixSubgroup_Q)).FiniteIndex := by
    rw [Subgroup.finiteIndex_iff, Subgroup.index_map_subtype]
    exact Nat.mul_ne_zero (Subgroup.index_ne_zero)
      (Subgroup.index_ne_zero)
  have hle : ((MonoidHom.ker h).map
        (Subgroup.subtype BSD_FixSubgroup_Q))
      ≤ (BSD_Fh_Q h).fixingSubgroup :=
    (IntermediateField.le_fixedField_iff_le_fixingSubgroup
      _ _).mp le_rfl
  haveI : (BSD_Fh_Q h).fixingSubgroup.FiniteIndex :=
    Subgroup.finiteIndex_of_le hle
  by_contra hinf
  have hfr : Module.finrank ℚ (BSD_Fh_Q h)
      = (BSD_Fh_Q h).fixingSubgroup.index :=
    IntermediateField.finrank_eq_fixingSubgroup_index
      (E' := BSD_KbarQ) (L := BSD_Fh_Q h)
  rw [Module.finrank_of_infinite_dimensional hinf] at hfr
  exact Subgroup.index_ne_zero hfr.symm

/-- β-2, as priced: Fh-finiteness for the extracted hom
    of an arbitrary cocycle `f`. -/
theorem BSD_Fh_finiteDimensional_Q
    (f : BSD_cocycleSubgroupE2_Q) :
    FiniteDimensional ℚ (BSD_Fh_Q (BSD_extractedHom_Q f)) :=
  BSD_Fh_finiteDimensional_of_hom_Q _

end Towers.BSD
