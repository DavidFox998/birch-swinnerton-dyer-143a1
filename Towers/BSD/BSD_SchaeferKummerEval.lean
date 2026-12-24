/-
# Schaefer Kummer theory: the eval anchor (Track 2B, Brick 3)

The companion map of the compositum-δ brick (Step 0,
(D8)): evaluation at the chosen root `r₀` attached
to `ι₀ = BSD_schaeferEmb0_Q`. It sends the invariant
subalgebra `TA_D` at `D = BSD_decompGroup_Q 𝔮.1`
into the compositum `BSD_compositum_Q 𝔮` — an element
of `TA_D` is `D`-invariant, and evaluation at `r₀`
then lands in the fixed field of the relative
decomposition group — and it induces a map on square
classes anchoring `BSD_SqClassesInv_Q D` to
`BSD_SqClassesOf_Q (BSD_compositum_Q 𝔮)`. At a
generic local point the anchor sends the readout
class to the class of the local compositum readout
unit `4 * pointX P.1 - ι₀ θ` (G3c's readout, for
local points). At a 2-torsion point the compositum
readout element is `0` (Step 0, (O4)); the anchor
theorem is stated for the generic case only.

No (LIFT), no Agreement, no (GEN₂) statement is used
as a hypothesis anywhere in this file. (KLG)/(GEN₂)
OPEN both directions; bypassed, not decided.
Model-internal.
-/

import Towers.BSD.BSD_SchaeferKummerComp
import Towers.BSD.BSD_SchaeferGammaTransfer
import Towers.BSD.BSD_SchaeferEmbedding

attribute [local instance] Algebra.TensorProduct.rightAlgebra

namespace Towers.BSD

/-- The root `r₀` attached to the chosen embedding
    `ι₀`: the root `ι₀ θ`. -/
noncomputable def BSD_root0OfEmb_Q : BSD_SchaeferRootSet_Q :=
  BSD_schaeferEmbEquivRoots_Q BSD_schaeferEmb0_Q

theorem BSD_root0OfEmb_val_Q :
    (BSD_root0OfEmb_Q).1
      = BSD_schaeferEmb0_Q BSD_SchaeferTheta_Q :=
  rfl

/-- Evaluation at `r₀`: the algebra map
    `TA →ₐ[ℚ] K̄` splitting at the chosen root. -/
noncomputable def BSD_tensorEvalAtRoot_Q :
    BSD_SchaeferTensor_Q →ₐ[ℚ] BSD_KbarQ :=
  (Pi.evalAlgHom ℚ
    (fun _ : BSD_SchaeferRootSet_Q => BSD_KbarQ)
    BSD_root0OfEmb_Q).comp BSD_splitHom_Q

theorem BSD_tensorEvalAtRoot_apply_Q
    (t : BSD_SchaeferTensor_Q) :
    BSD_tensorEvalAtRoot_Q t
      = BSD_splitHom_Q t BSD_root0OfEmb_Q :=
  rfl

/-- Evaluation at `r₀` sends the invariant
    subalgebra at `D = BSD_decompGroup_Q 𝔮.1` into
    the compositum: a relative-decomposition element
    fixes `r₀` (it fixes `L` pointwise, and
    `r₀ = ι₀ θ ∈ L`) and acts on `TA_D` trivially. -/
theorem BSD_tensorEvalAtRoot_mem_compositum_Q
    (𝔮 : BSD_PlaceQ)
    (t : ↥(BSD_tensorInvSub_Q (BSD_decompGroup_Q 𝔮.1))) :
    BSD_tensorEvalAtRoot_Q t.1 ∈ BSD_compositum_Q 𝔮 := by
  rw [BSD_compositum_Q, IntermediateField.mem_fixedField_iff]
  intro σ hσ
  obtain ⟨hD, hfix⟩ :=
    (BSD_mem_decompGroupRel_Q 𝔮 BSD_Lfield_Q σ).mp hσ
  have hmem0 : BSD_schaeferEmb0_Q BSD_SchaeferTheta_Q
      ∈ BSD_Lfield_Q :=
    (AlgHom.mem_fieldRange).mpr
      ⟨BSD_SchaeferTheta_Q, rfl⟩
  have hσs : σ.symm ∈ BSD_decompGroupRel_Q 𝔮
      BSD_Lfield_Q := inv_mem hσ
  obtain ⟨-, hfixs⟩ :=
    (BSD_mem_decompGroupRel_Q 𝔮 BSD_Lfield_Q σ.symm).mp hσs
  have hr0act : BSD_rootAct_Q σ.symm BSD_root0OfEmb_Q
      = BSD_root0OfEmb_Q := by
    apply Subtype.ext
    rw [BSD_rootAct_val_Q, BSD_root0OfEmb_val_Q]
    exact hfixs _ hmem0
  have h1 : σ (BSD_splitHom_Q t.1 BSD_root0OfEmb_Q)
      = BSD_splitHom_Q (BSD_tensorAct_Q σ t.1)
        BSD_root0OfEmb_Q := by
    calc σ (BSD_splitHom_Q t.1 BSD_root0OfEmb_Q)
        = BSD_piAct_Q σ (BSD_splitHom_Q t.1)
          BSD_root0OfEmb_Q := by
          rw [BSD_piAct_Q, hr0act]
      _ = BSD_splitHom_Q (BSD_tensorAct_Q σ t.1)
          BSD_root0OfEmb_Q := by
          rw [BSD_split_intertwine_Q]
  rw [BSD_tensorEvalAtRoot_apply_Q, h1,
    t.2 ⟨σ, hD⟩]

/-- **The eval anchor**: the algebra map from the
    invariant subalgebra `TA_D` to the compositum,
    evaluation at `r₀`. -/
noncomputable def BSD_tensorInvEval_Q (𝔮 : BSD_PlaceQ) :
    (↥(BSD_tensorInvSub_Q (BSD_decompGroup_Q 𝔮.1)))
      →ₐ[ℚ] (BSD_compositum_Q 𝔮) where
  toFun t := ⟨BSD_tensorEvalAtRoot_Q t.1,
    BSD_tensorEvalAtRoot_mem_compositum_Q 𝔮 t⟩
  map_one' := by
    apply Subtype.ext
    show BSD_tensorEvalAtRoot_Q
        ((1 : ↥(BSD_tensorInvSub_Q
          (BSD_decompGroup_Q 𝔮.1))).1)
      = ((1 : ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ)
    rw [Subalgebra.coe_one, map_one]
    rfl
  map_mul' x y := by
    apply Subtype.ext
    show BSD_tensorEvalAtRoot_Q ((x * y).1)
      = BSD_tensorEvalAtRoot_Q x.1
        * BSD_tensorEvalAtRoot_Q y.1
    rw [Subalgebra.coe_mul, map_mul]
  map_add' x y := by
    apply Subtype.ext
    show BSD_tensorEvalAtRoot_Q ((x + y).1)
      = BSD_tensorEvalAtRoot_Q x.1
        + BSD_tensorEvalAtRoot_Q y.1
    rw [Subalgebra.coe_add, map_add]
  map_zero' := by
    apply Subtype.ext
    show BSD_tensorEvalAtRoot_Q
        ((0 : ↥(BSD_tensorInvSub_Q
          (BSD_decompGroup_Q 𝔮.1))).1)
      = ((0 : ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ)
    rw [Subalgebra.coe_zero, map_zero]
    rfl
  commutes' r := by
    apply Subtype.ext
    show BSD_tensorEvalAtRoot_Q
        ((algebraMap ℚ (↥(BSD_tensorInvSub_Q
          (BSD_decompGroup_Q 𝔮.1))) r).1)
      = ((algebraMap ℚ (↥(BSD_compositum_Q 𝔮)) r :
          ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ)
    rw [Subalgebra.coe_algebraMap, AlgHom.commutes,
      IntermediateField.coe_algebraMap_apply]

theorem BSD_tensorInvEval_apply_Q (𝔮 : BSD_PlaceQ)
    (t : ↥(BSD_tensorInvSub_Q (BSD_decompGroup_Q 𝔮.1))) :
    ((BSD_tensorInvEval_Q 𝔮 t : ↥(BSD_compositum_Q 𝔮)) :
      BSD_KbarQ) = BSD_tensorEvalAtRoot_Q t.1 :=
  rfl

/-- The square-class group of a general intermediate
    field carries its quotient commutative group
    structure (G3c defined the type; the group
    structure is the quotient one). -/
noncomputable instance (F : IntermediateField ℚ BSD_KbarQ) :
    CommGroup (BSD_SqClassesOf_Q F) :=
  inferInstanceAs (CommGroup
    ((↥F)ˣ ⧸ BSD_SqSubOf_Q F))

/-- The eval anchor on units. -/
noncomputable def BSD_tensorInvEvalUnits_Q (𝔮 : BSD_PlaceQ) :
    (↥(BSD_tensorInvSub_Q (BSD_decompGroup_Q 𝔮.1)))ˣ →*
      (↥(BSD_compositum_Q 𝔮))ˣ :=
  Units.map (BSD_tensorInvEval_Q 𝔮).toRingHom.toMonoidHom

theorem BSD_tensorInvEvalUnits_apply_Q (𝔮 : BSD_PlaceQ)
    (ũ : (↥(BSD_tensorInvSub_Q
      (BSD_decompGroup_Q 𝔮.1)))ˣ) :
    ((BSD_tensorInvEvalUnits_Q 𝔮 ũ :
      (↥(BSD_compositum_Q 𝔮))ˣ) : BSD_KbarQ)
      = BSD_tensorEvalAtRoot_Q (ũ.1 : BSD_SchaeferTensor_Q) :=
  rfl

/-- The eval anchor on square classes:
    `TA_Dˣ/TA_Dˣ² → (compositum)ˣ/(compositum)ˣ²`. -/
noncomputable def BSD_evalClassInv_Q (𝔮 : BSD_PlaceQ) :
    BSD_SqClassesInv_Q (BSD_decompGroup_Q 𝔮.1) →*
      BSD_SqClassesOf_Q (BSD_compositum_Q 𝔮) :=
  QuotientGroup.map (BSD_SqSubInv_Q (BSD_decompGroup_Q 𝔮.1))
    (BSD_SqSubOf_Q (BSD_compositum_Q 𝔮))
    (BSD_tensorInvEvalUnits_Q 𝔮)
    (by
      intro u hu
      rw [Subgroup.mem_comap]
      induction hu using Subgroup.closure_induction with
      | mem v hv =>
        obtain ⟨w, rfl⟩ := hv
        rw [map_mul]
        exact BSD_SqSubOf_mem_Q _ _
      | one =>
        rw [map_one]
        exact Subgroup.one_mem _
      | mul x y _ _ hx hy =>
        rw [map_mul]
        exact Subgroup.mul_mem _ hx hy
      | inv x _ hx =>
        rw [map_inv]
        exact Subgroup.inv_mem _ hx)

theorem BSD_evalClassInv_apply_Q (𝔮 : BSD_PlaceQ)
    (ũ : (↥(BSD_tensorInvSub_Q
      (BSD_decompGroup_Q 𝔮.1)))ˣ) :
    BSD_evalClassInv_Q 𝔮 (BSD_classOfInv_Q _ ũ)
      = BSD_classOfComp_Q 𝔮 (BSD_tensorInvEvalUnits_Q 𝔮 ũ) :=
  QuotientGroup.map_mk _ _ _ _ _

open Classical in
/-- The local compositum readout unit at a
    non-2-torsion local point: the unit of the
    compositum at `4 * pointX P.1 - ι₀ θ`. G3c's
    `BSD_readoutCompUnit_Q` is the global-point form;
    this is the local form at `D`. Nonvanishing: if
    `4 * pointX P.1 = ι₀ θ` then `4 * pointX P.1` is
    the root `r₀`, so `2 • P.1 = 0` by the fiber
    lemma — excluded. -/
noncomputable def BSD_readoutCompUnitLocal_Q
    (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0) :
    (↥(BSD_compositum_Q 𝔮))ˣ :=
  Units.mk0
    ⟨4 * BSD_pointX_Q P.1
      - BSD_schaeferEmb0_Q BSD_SchaeferTheta_Q, by
      apply sub_mem
      · rw [BSD_compositum_Q,
          IntermediateField.mem_fixedField_iff]
        intro σ hσ
        obtain ⟨hD, -⟩ :=
          (BSD_mem_decompGroupRel_Q 𝔮 BSD_Lfield_Q σ).mp hσ
        have hfix : BSD_galoisAction_Q σ P.1 = P.1 :=
          (BSD_mem_fixedPoints_Q.mp
            (AddSubgroup.mem_inf.mp P.2).1) ⟨σ, hD⟩
        have h := BSD_pointX_galois_Q σ P.1
        rw [hfix] at h
        rw [map_mul, map_ofNat, ← h]
      · have hle := BSD_Lfield_le_compositum_Q 𝔮
        exact hle ((AlgHom.mem_fieldRange).mpr
          ⟨BSD_SchaeferTheta_Q, rfl⟩)⟩
    (by
      intro hcon
      apply hP2
      apply
        BSD_two_smul_eq_zero_of_four_mul_pointX_mem_rootSet_Q
        P.1
      have h2 : (4 * BSD_pointX_Q P.1
          - BSD_schaeferEmb0_Q BSD_SchaeferTheta_Q) = 0 :=
        congrArg (fun x : ↥(BSD_compositum_Q 𝔮) =>
          (x : BSD_KbarQ)) hcon
      have h1 : (4 * BSD_pointX_Q P.1)
          = (BSD_root0OfEmb_Q).1 := by
        rw [BSD_root0OfEmb_val_Q]
        exact sub_eq_zero.mp h2
      rw [h1]
      exact (BSD_root0OfEmb_Q).2)

open Classical in
/-- **The anchor at the readout**: the eval anchor
    sends the generic readout class in `TA_D` to the
    class of the local compositum readout unit. -/
theorem BSD_evalClassInv_readoutGen_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP : P ≠ 0) (hP2 : 2 • P.1 ≠ 0) :
    BSD_evalClassInv_Q 𝔮
        (BSD_classOfInv_Q _ (BSD_readoutInvUnit_Q 𝔮 P))
      = BSD_classOfComp_Q 𝔮
        (BSD_readoutCompUnitLocal_Q 𝔮 P hP2) := by
  rw [BSD_readoutInvUnit_of_gen_Q 𝔮 P hP hP2,
    BSD_evalClassInv_apply_Q]
  congr 1
  apply Units.ext
  apply Subtype.ext
  have hval : ((BSD_readoutInvUnitGen_Q _ P hP hP2).1 :
        BSD_SchaeferTensor_Q)
      = ((BSD_tensorInvIncl_Q _
          (BSD_readoutInvUnitGen_Q _ P hP hP2) :
        BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q) :=
    rfl
  rw [BSD_tensorInvEvalUnits_apply_Q,
    BSD_tensorEvalAtRoot_apply_Q, hval,
    ← BSD_tensorSplit_apply_Q,
    BSD_tensorSplit_readoutInvUnitGen_Q,
    BSD_root0OfEmb_val_Q]
  rfl

end Towers.BSD
