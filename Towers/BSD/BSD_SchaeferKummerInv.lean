import Towers.BSD.BSD_SchaeferKummerOf

namespace Towers.BSD

/-! # The Kummer δ on the invariant subalgebra (compositum-δ brick, part 1)

For a subgroup `D ≤ BSD_galoisGroup_Q`, the
`D`-invariant subalgebra of the tensor algebra `TA`,

  `BSD_tensorInvSub_Q D = {t : TA | ∀ σ : D,
    BSD_tensorAct_Q σ.1 t = t}`,

is Schaefer's étale algebra `L ⊗[ℚ] K0^D` in the
tree's types (STATED-G3B-RECORD-2026-12-23, (LU-D):
`(TAˣ)^D = (L ⊗ K0^D)ˣ`). This brick builds the
Kummer connecting hom on its square classes,

  `BSD_kummerDeltaInv_Q (D) (H) (hH : H ≤ D) :
    BSD_SqClassesInv_Q D →* BSD_H1Mu2Of_Q H`,

by the G3a construction with the diagonal unit
replaced by an arbitrary invariant unit: a chosen
root in `TAˣ` (`BSD_sqSurjUnits_Q`), the cocycle
`σ ↦ σβ * β⁻¹` (μ₂-valued since the unit is
`D`-invariant, hence `H`-invariant), root
independence by the G3a argument verbatim. Also
landed: agreement with G3a's `BSD_kummerDeltaOf_Q`
on diagonal classes, and the kernel
characterization (the δ-class of an invariant unit
dies at `H` iff the unit is the square of an
`H`-invariant unit of `TA`).

This is the δ the local sign identity (SI) of
S-G4/S-G5 consumes; the readout units and the
T1-compatibility are the companion brick
`BSD_SchaeferKummerComp`. The δ does NOT live on
the compositum field's square classes
`BSD_SqClassesOf_Q (BSD_compositum_Q 𝔮)`: no
diagonal `C → TA` exists, the K̄-root construction
lands in the wrong H¹-component, and lifts through
`L ⊗ K0^D → C` are obstructed by `ker μ` — the
three obstructions are banked in
TRACK2B-RECORD-2026-12-24.md (Step 0, (O1)–(O3)).

Honesty lines. Model-internal. Identification OPEN,
B-I1 owed. (KLG)/(GEN₂) OPEN both directions;
bypassed, not decided. No Sel² = 0 / Ш[2] = 0
claim. No finiteness claim. `δ_inv` is NOT claimed
injective or surjective for general `D`, `H`.
-/

/-- **The `D`-invariant subalgebra of `TA`**: the
    tensors fixed by every `σ ∈ D` under
    `BSD_tensorAct_Q`. Schaefer's étale algebra
    `L ⊗[ℚ] K0^D` in the tree's types. -/
def BSD_tensorInvSub_Q (D : Subgroup BSD_galoisGroup_Q) :
    Subalgebra ℚ BSD_SchaeferTensor_Q where
  carrier := {t | ∀ σ : D, BSD_tensorAct_Q σ.1 t = t}
  mul_mem' := by
    intro a b ha hb σ
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_mul, ha σ, hb σ]
  one_mem' := by
    intro σ
    exact map_one _
  add_mem' := by
    intro a b ha hb σ
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, ha σ, hb σ]
  zero_mem' := by
    intro σ
    exact map_zero _
  algebraMap_mem' := by
    intro r σ
    exact AlgHom.commutes (BSD_tensorAct_Q σ.1) r

/-- Membership in the invariant subalgebra is the
    invariance condition. -/
theorem BSD_mem_tensorInvSub_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (t : BSD_SchaeferTensor_Q) :
    t ∈ BSD_tensorInvSub_Q D ↔
      ∀ σ : D, BSD_tensorAct_Q σ.1 t = t :=
  Iff.rfl

/-- The inclusion of invariant units into `TAˣ`. -/
noncomputable def BSD_tensorInvIncl_Q
    (D : Subgroup BSD_galoisGroup_Q) :
    (↥(BSD_tensorInvSub_Q D))ˣ →* BSD_SchaeferTensor_Qˣ :=
  Units.map (BSD_tensorInvSub_Q D).val.toMonoidHom

/-- The included unit, at the level of `TA`. -/
theorem BSD_tensorInvIncl_val_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (ũ : (↥(BSD_tensorInvSub_Q D))ˣ) :
    ((BSD_tensorInvIncl_Q D ũ : BSD_SchaeferTensor_Qˣ) :
      BSD_SchaeferTensor_Q) = (ũ.1 : BSD_SchaeferTensor_Q) :=
  rfl

/-- **Invariance of included units**: for `H ≤ D`,
    every `σ ∈ H` fixes `BSD_tensorInvIncl_Q D ũ`. -/
theorem BSD_tensorActUnits_tensorInvIncl_Q
    {D H : Subgroup BSD_galoisGroup_Q} (hH : H ≤ D)
    (ũ : (↥(BSD_tensorInvSub_Q D))ˣ) (σ : H) :
    BSD_tensorActUnits_Q σ.1 (BSD_tensorInvIncl_Q D ũ)
      = BSD_tensorInvIncl_Q D ũ := by
  apply Units.ext
  rw [BSD_tensorActUnits_apply_Q, BSD_tensorInvIncl_val_Q]
  exact ũ.1.2 ⟨σ.1, hH σ.2⟩

/-- The subgroup of squares of invariant units. -/
noncomputable def BSD_SqSubInv_Q
    (D : Subgroup BSD_galoisGroup_Q) :
    Subgroup (↥(BSD_tensorInvSub_Q D))ˣ :=
  Subgroup.closure (Set.range (fun u : (↥(BSD_tensorInvSub_Q D))ˣ => u * u))

/-- Every square lies in the square subgroup. -/
theorem BSD_SqSubInv_mem_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (u : (↥(BSD_tensorInvSub_Q D))ˣ) :
    u * u ∈ BSD_SqSubInv_Q D :=
  Subgroup.subset_closure ⟨u, rfl⟩

/-- **Square classes of the invariant subalgebra**:
    `(↥TA_D)ˣ / (↥TA_D)ˣ²`. -/
def BSD_SqClassesInv_Q
    (D : Subgroup BSD_galoisGroup_Q) : Type :=
  (↥(BSD_tensorInvSub_Q D))ˣ ⧸ BSD_SqSubInv_Q D

noncomputable instance (D : Subgroup BSD_galoisGroup_Q) :
    CommGroup (BSD_SqClassesInv_Q D) :=
  inferInstanceAs (CommGroup
    ((↥(BSD_tensorInvSub_Q D))ˣ ⧸ BSD_SqSubInv_Q D))

/-- The canonical projection of an invariant unit to
    its square class. -/
noncomputable def BSD_classOfInv_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (u : (↥(BSD_tensorInvSub_Q D))ˣ) :
    BSD_SqClassesInv_Q D :=
  QuotientGroup.mk u

/-- A chosen square root in `TAˣ` of an invariant
    unit (squaring is surjective on `TAˣ`,
    `BSD_sqSurjUnits_Q`). -/
noncomputable def BSD_kummerRootInv_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (ũ : (↥(BSD_tensorInvSub_Q D))ˣ) :
    BSD_SchaeferTensor_Qˣ :=
  Classical.choose (BSD_sqSurjUnits_Q (BSD_tensorInvIncl_Q D ũ))

theorem BSD_kummerRootInv_sq_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (ũ : (↥(BSD_tensorInvSub_Q D))ˣ) :
    (BSD_kummerRootInv_Q D ũ) ^ 2
      = BSD_tensorInvIncl_Q D ũ :=
  Classical.choose_spec (BSD_sqSurjUnits_Q (BSD_tensorInvIncl_Q D ũ))

/-- The Kummer cocycle over `H ≤ D` of an invariant
    unit, from an explicit square root in `TAˣ`.
    μ₂-valued because the unit is `H`-invariant. -/
noncomputable def BSD_tensorKummerCocycleInvOf_Q
    {D H : Subgroup BSD_galoisGroup_Q} (hH : H ≤ D)
    (ũ : (↥(BSD_tensorInvSub_Q D))ˣ)
    (β : BSD_SchaeferTensor_Qˣ)
    (hβ : β ^ 2 = BSD_tensorInvIncl_Q D ũ) :
    BSD_cocycleSubgroupMu2Of_Q H :=
  ⟨fun σ => ⟨BSD_tensorActUnits_Q σ.1 β * β⁻¹, by
    have h1 : (BSD_tensorActUnits_Q σ.1 β) ^ 2
        = BSD_tensorInvIncl_Q D ũ := by
      rw [← map_pow, hβ,
        BSD_tensorActUnits_tensorInvIncl_Q hH ũ σ]
    have h2 : (β⁻¹) ^ 2
        = (BSD_tensorInvIncl_Q D ũ)⁻¹ := by
      rw [inv_pow, hβ]
    show (BSD_tensorActUnits_Q σ.1 β * β⁻¹) ^ 2 = 1
    rw [mul_pow, h1, h2, mul_inv_cancel]⟩, by
    intro σ τ
    apply Subtype.ext
    show BSD_tensorActUnits_Q (σ.1 * τ.1) β * β⁻¹
      = (BSD_tensorActUnits_Q σ.1 β * β⁻¹)
        * BSD_tensorActUnits_Q σ.1
          (BSD_tensorActUnits_Q τ.1 β * β⁻¹)
    exact BSD_unitsCocycle_id_Q β σ.1 τ.1⟩

/-- The Kummer cocycle over `H`, from the chosen
    root. -/
noncomputable def BSD_tensorKummerCocycleInv_Q
    {D H : Subgroup BSD_galoisGroup_Q} (hH : H ≤ D)
    (ũ : (↥(BSD_tensorInvSub_Q D))ˣ) :
    BSD_cocycleSubgroupMu2Of_Q H :=
  BSD_tensorKummerCocycleInvOf_Q hH ũ
    (BSD_kummerRootInv_Q D ũ) (BSD_kummerRootInv_sq_Q D ũ)

/-- The Kummer class over `H` of an invariant unit. -/
noncomputable def BSD_kummerClassInv_Q
    {D H : Subgroup BSD_galoisGroup_Q} (hH : H ≤ D)
    (ũ : (↥(BSD_tensorInvSub_Q D))ˣ) :
    BSD_H1Mu2Of_Q H :=
  BSD_H1Mu2Of_mk'_Q H (BSD_tensorKummerCocycleInv_Q hH ũ)

/-- **Root independence over `H`**: the Kummer class
    of an invariant unit does not depend on the
    chosen root in `TAˣ`. The G3a argument
    (`BSD_kummerClassMu2Of_indep_Q`) verbatim. -/
theorem BSD_kummerClassInv_indep_Q
    {D H : Subgroup BSD_galoisGroup_Q} (hH : H ≤ D)
    (ũ : (↥(BSD_tensorInvSub_Q D))ˣ)
    (β β' : BSD_SchaeferTensor_Qˣ)
    (hβ : β ^ 2 = BSD_tensorInvIncl_Q D ũ)
    (hβ' : β' ^ 2 = BSD_tensorInvIncl_Q D ũ) :
    BSD_H1Mu2Of_mk'_Q H
        (BSD_tensorKummerCocycleInvOf_Q hH ũ β hβ)
      = BSD_H1Mu2Of_mk'_Q H
        (BSD_tensorKummerCocycleInvOf_Q hH ũ β' hβ') := by
  classical
  set w : BSD_SchaeferTensor_Qˣ := β⁻¹ * β' with hw
  have hw2 : w ^ 2 = 1 := by
    rw [hw, mul_pow, inv_pow, hβ, hβ', inv_mul_cancel]
  have hβ'w : β * w = β' := by
    rw [hw, mul_inv_cancel_left]
  have hcoc : BSD_tensorKummerCocycleInvOf_Q hH ũ β' hβ'
      = BSD_tensorKummerCocycleInvOf_Q hH ũ β hβ
        * BSD_coboundaryMu2Of_Q H ⟨w, hw2⟩ := by
    ext σ
    show ((BSD_tensorActUnits_Q σ.1 β' * β'⁻¹
        : BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
      = (((BSD_tensorActUnits_Q σ.1 β * β⁻¹)
          * (BSD_tensorActUnits_Q σ.1 w * w⁻¹)
        : BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
    rw [← hβ'w, map_mul, mul_inv_rev,
      mul_comm (w⁻¹) (β⁻¹), mul_mul_mul_comm]
  rw [hcoc, map_mul]
  have h1 : BSD_H1Mu2Of_mk'_Q H
      (BSD_coboundaryMu2Of_Q H ⟨w, hw2⟩) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨⟨w, hw2⟩, rfl⟩
  rw [h1, mul_one]

/-- The Kummer connecting hom over `H`, before
    quotienting: `(↥TA_D)ˣ →* H¹(H, μ₂(TA))`. -/
noncomputable def BSD_kummerPreInv_Q
    {D H : Subgroup BSD_galoisGroup_Q} (hH : H ≤ D) :
    (↥(BSD_tensorInvSub_Q D))ˣ →* BSD_H1Mu2Of_Q H where
  toFun := BSD_kummerClassInv_Q hH
  map_one' := by
    have h1 : (1 : BSD_SchaeferTensor_Qˣ) ^ 2
        = BSD_tensorInvIncl_Q D 1 := by
      rw [one_pow, map_one]
    have hcoc : BSD_tensorKummerCocycleInvOf_Q hH
        (1 : (↥(BSD_tensorInvSub_Q D))ˣ)
        (1 : BSD_SchaeferTensor_Qˣ) h1 = 1 := by
      ext σ
      show ((BSD_tensorActUnits_Q σ.1 1
          * (1 : BSD_SchaeferTensor_Qˣ)⁻¹
          : BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
        = ((1 : BSD_SchaeferTensor_Qˣ)
          : BSD_SchaeferTensor_Q)
      rw [BSD_tensorActUnits_one_Q, inv_one, mul_one]
    show BSD_H1Mu2Of_mk'_Q H
      (BSD_tensorKummerCocycleInvOf_Q hH 1
        (BSD_kummerRootInv_Q D 1)
        (BSD_kummerRootInv_sq_Q D 1)) = 1
    rw [BSD_kummerClassInv_indep_Q hH 1 (BSD_kummerRootInv_Q D 1)
      1 (BSD_kummerRootInv_sq_Q D 1) h1, hcoc, map_one]
  map_mul' := by
    intro ũ v
    have hsq : (BSD_kummerRootInv_Q D ũ
        * BSD_kummerRootInv_Q D v) ^ 2
        = BSD_tensorInvIncl_Q D (ũ * v) := by
      rw [mul_pow, BSD_kummerRootInv_sq_Q,
        BSD_kummerRootInv_sq_Q, ← map_mul]
    have hcoc : BSD_tensorKummerCocycleInvOf_Q hH (ũ * v)
        (BSD_kummerRootInv_Q D ũ * BSD_kummerRootInv_Q D v)
        hsq
        = BSD_tensorKummerCocycleInvOf_Q hH ũ
            (BSD_kummerRootInv_Q D ũ)
            (BSD_kummerRootInv_sq_Q D ũ)
          * BSD_tensorKummerCocycleInvOf_Q hH v
            (BSD_kummerRootInv_Q D v)
            (BSD_kummerRootInv_sq_Q D v) := by
      ext σ
      show ((BSD_tensorActUnits_Q σ.1
            (BSD_kummerRootInv_Q D ũ
              * BSD_kummerRootInv_Q D v)
          * (BSD_kummerRootInv_Q D ũ
              * BSD_kummerRootInv_Q D v)⁻¹
          : BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
        = (((BSD_tensorActUnits_Q σ.1
              (BSD_kummerRootInv_Q D ũ)
              * (BSD_kummerRootInv_Q D ũ)⁻¹)
            * (BSD_tensorActUnits_Q σ.1
              (BSD_kummerRootInv_Q D v)
              * (BSD_kummerRootInv_Q D v)⁻¹)
          : BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
      rw [map_mul, mul_inv_rev,
        mul_comm (BSD_kummerRootInv_Q D v)⁻¹
          (BSD_kummerRootInv_Q D ũ)⁻¹,
        mul_mul_mul_comm]
    show BSD_H1Mu2Of_mk'_Q H
        (BSD_tensorKummerCocycleInvOf_Q hH (ũ * v)
          (BSD_kummerRootInv_Q D (ũ * v))
          (BSD_kummerRootInv_sq_Q D (ũ * v)))
      = BSD_H1Mu2Of_mk'_Q H
          (BSD_tensorKummerCocycleInvOf_Q hH ũ
            (BSD_kummerRootInv_Q D ũ)
            (BSD_kummerRootInv_sq_Q D ũ))
        * BSD_H1Mu2Of_mk'_Q H
          (BSD_tensorKummerCocycleInvOf_Q hH v
            (BSD_kummerRootInv_Q D v)
            (BSD_kummerRootInv_sq_Q D v))
    rw [BSD_kummerClassInv_indep_Q hH (ũ * v)
      (BSD_kummerRootInv_Q D (ũ * v))
      (BSD_kummerRootInv_Q D ũ * BSD_kummerRootInv_Q D v)
      (BSD_kummerRootInv_sq_Q D (ũ * v)) hsq, hcoc, map_mul]

/-- The square subgroup lies in the kernel of the
    invariant Kummer hom: the root of a square `ũ * ũ`
    may be taken to be `ũ` itself, which is
    `H`-invariant, so its cocycle is `1`. -/
theorem BSD_sqSubInv_le_kerInv_Q
    {D H : Subgroup BSD_galoisGroup_Q} (hH : H ≤ D) :
    BSD_SqSubInv_Q D ≤ (BSD_kummerPreInv_Q hH).ker := by
  rw [BSD_SqSubInv_Q, Subgroup.closure_le]
  intro x hx
  obtain ⟨ũ, rfl⟩ := hx
  show ũ * ũ ∈ (BSD_kummerPreInv_Q hH).ker
  rw [MonoidHom.mem_ker]
  have hsq : (BSD_tensorInvIncl_Q D ũ) ^ 2
      = BSD_tensorInvIncl_Q D (ũ * ũ) := by
    rw [pow_two, ← map_mul]
  have hcoc : BSD_tensorKummerCocycleInvOf_Q hH (ũ * ũ)
      (BSD_tensorInvIncl_Q D ũ) hsq = 1 := by
    ext σ
    show ((BSD_tensorActUnits_Q σ.1
        (BSD_tensorInvIncl_Q D ũ)
        * (BSD_tensorInvIncl_Q D ũ)⁻¹
        : BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
      = ((1 : BSD_SchaeferTensor_Qˣ)
        : BSD_SchaeferTensor_Q)
    rw [BSD_tensorActUnits_tensorInvIncl_Q hH ũ σ,
      mul_inv_cancel]
  show BSD_H1Mu2Of_mk'_Q H
    (BSD_tensorKummerCocycleInvOf_Q hH (ũ * ũ)
      (BSD_kummerRootInv_Q D (ũ * ũ))
      (BSD_kummerRootInv_sq_Q D (ũ * ũ))) = 1
  rw [BSD_kummerClassInv_indep_Q hH (ũ * ũ)
    (BSD_kummerRootInv_Q D (ũ * ũ))
    (BSD_tensorInvIncl_Q D ũ)
    (BSD_kummerRootInv_sq_Q D (ũ * ũ)) hsq, hcoc, map_one]

/-- **The Kummer connecting hom on invariant square
    classes** δ_inv : `(↥TA_D)ˣ/(↥TA_D)ˣ² →*
    H¹(H, μ₂(TA))` for `H ≤ D`. -/
noncomputable def BSD_kummerDeltaInv_Q
    {D H : Subgroup BSD_galoisGroup_Q} (hH : H ≤ D) :
    BSD_SqClassesInv_Q D →* BSD_H1Mu2Of_Q H :=
  QuotientGroup.lift (BSD_SqSubInv_Q D)
    (BSD_kummerPreInv_Q hH) (BSD_sqSubInv_le_kerInv_Q hH)

theorem BSD_kummerDeltaInv_apply_Q
    {D H : Subgroup BSD_galoisGroup_Q} (hH : H ≤ D)
    (ũ : (↥(BSD_tensorInvSub_Q D))ˣ) :
    BSD_kummerDeltaInv_Q hH (BSD_classOfInv_Q D ũ)
      = BSD_kummerPreInv_Q hH ũ :=
  QuotientGroup.lift_mk (BSD_SqSubInv_Q D)
    (BSD_sqSubInv_le_kerInv_Q hH) ũ

/-- **δ_inv from any root**: the δ-class of an
    invariant unit is the class of the cocycle of
    ANY square root of it in `TAˣ`. The workhorse
    form for compatibilities. -/
theorem BSD_kummerDeltaInv_of_root_Q
    {D H : Subgroup BSD_galoisGroup_Q} (hH : H ≤ D)
    (ũ : (↥(BSD_tensorInvSub_Q D))ˣ)
    (β : BSD_SchaeferTensor_Qˣ)
    (hβ : β ^ 2 = BSD_tensorInvIncl_Q D ũ) :
    BSD_kummerDeltaInv_Q hH (BSD_classOfInv_Q D ũ)
      = BSD_H1Mu2Of_mk'_Q H
        (BSD_tensorKummerCocycleInvOf_Q hH ũ β hβ) := by
  rw [BSD_kummerDeltaInv_apply_Q]
  show BSD_H1Mu2Of_mk'_Q H
      (BSD_tensorKummerCocycleInvOf_Q hH ũ
        (BSD_kummerRootInv_Q D ũ)
        (BSD_kummerRootInv_sq_Q D ũ))
    = BSD_H1Mu2Of_mk'_Q H
      (BSD_tensorKummerCocycleInvOf_Q hH ũ β hβ)
  exact BSD_kummerClassInv_indep_Q hH ũ
    (BSD_kummerRootInv_Q D ũ) β
    (BSD_kummerRootInv_sq_Q D ũ) hβ

/-! ## Diagonal agreement

The diagonal unit of `a : Lˣ` is invariant under
every subgroup; its invariant Kummer class is
G3a's class. -/

/-- The diagonal unit, as a unit of the invariant
    subalgebra (it is fixed by every `σ`). -/
noncomputable def BSD_diagUnitInv_Q
    (D : Subgroup BSD_galoisGroup_Q) (a : BSD_SchaeferL_Qˣ) :
    (↥(BSD_tensorInvSub_Q D))ˣ where
  val := ⟨(BSD_diagUnit_Q a : BSD_SchaeferTensor_Q), fun σ => by
    rw [← BSD_tensorActUnits_apply_Q,
      BSD_tensorActUnits_diagUnit_Q]⟩
  inv := ⟨(BSD_diagUnit_Q a⁻¹ : BSD_SchaeferTensor_Q), fun σ => by
    rw [← BSD_tensorActUnits_apply_Q,
      BSD_tensorActUnits_diagUnit_Q]⟩
  val_inv := by
    apply Subtype.ext
    show (BSD_diagUnit_Q a : BSD_SchaeferTensor_Q)
        * (BSD_diagUnit_Q a⁻¹ : BSD_SchaeferTensor_Q)
      = (1 : BSD_SchaeferTensor_Q)
    rw [← Units.val_mul, ← BSD_diagUnit_mul_Q, mul_inv_cancel,
      BSD_diagUnit_one_Q, Units.val_one]
  inv_val := by
    apply Subtype.ext
    show (BSD_diagUnit_Q a⁻¹ : BSD_SchaeferTensor_Q)
        * (BSD_diagUnit_Q a : BSD_SchaeferTensor_Q)
      = (1 : BSD_SchaeferTensor_Q)
    rw [← Units.val_mul, ← BSD_diagUnit_mul_Q, inv_mul_cancel,
      BSD_diagUnit_one_Q, Units.val_one]

/-- The inclusion of the diagonal invariant unit is
    the diagonal unit. -/
theorem BSD_tensorInvIncl_diagUnitInv_Q
    (D : Subgroup BSD_galoisGroup_Q) (a : BSD_SchaeferL_Qˣ) :
    BSD_tensorInvIncl_Q D (BSD_diagUnitInv_Q D a)
      = BSD_diagUnit_Q a :=
  Units.ext rfl

/-- **Diagonal agreement (D4)**: δ_inv at a diagonal
    class is G3a's δ at the same subgroup `H`. -/
theorem BSD_kummerDeltaInv_diagUnit_Q
    {D H : Subgroup BSD_galoisGroup_Q} (hH : H ≤ D)
    (a : BSD_SchaeferL_Qˣ) :
    BSD_kummerDeltaInv_Q hH
        (BSD_classOfInv_Q D (BSD_diagUnitInv_Q D a))
      = BSD_kummerDeltaOf_Q H (BSD_SchaeferClassOf_Q a) := by
  have hroot : (BSD_kummerRoot_Q a) ^ 2
      = BSD_tensorInvIncl_Q D (BSD_diagUnitInv_Q D a) := by
    rw [BSD_tensorInvIncl_diagUnitInv_Q]
    exact BSD_kummerRoot_sq_Q a
  rw [BSD_kummerDeltaInv_of_root_Q hH _
    (BSD_kummerRoot_Q a) hroot,
    BSD_kummerDeltaOf_apply_Q]
  show BSD_H1Mu2Of_mk'_Q H
      (BSD_tensorKummerCocycleInvOf_Q hH
        (BSD_diagUnitInv_Q D a) (BSD_kummerRoot_Q a) hroot)
    = BSD_H1Mu2Of_mk'_Q H
      (BSD_tensorKummerCocycleSub_Q H a)
  congr 1

/-! ## Kernel characterization -/

/-- **Kernel of δ_inv (D5)**: the δ-class of an
    invariant unit `ũ` at `H ≤ D` is `1` iff `ũ` is
    the square of an `H`-invariant unit of `TA`. -/
theorem BSD_kummerDeltaInv_eq_one_iff_Q
    {D H : Subgroup BSD_galoisGroup_Q} (hH : H ≤ D)
    (ũ : (↥(BSD_tensorInvSub_Q D))ˣ) :
    BSD_kummerDeltaInv_Q hH (BSD_classOfInv_Q D ũ) = 1 ↔
      ∃ γ : BSD_SchaeferTensor_Qˣ,
        (∀ σ : H, BSD_tensorActUnits_Q σ.1 γ = γ)
        ∧ γ ^ 2 = BSD_tensorInvIncl_Q D ũ := by
  constructor
  · intro h
    rw [BSD_kummerDeltaInv_apply_Q] at h
    have hmk : BSD_H1Mu2Of_mk'_Q H
        (BSD_tensorKummerCocycleInv_Q hH ũ) = 1 := h
    have hmem : BSD_tensorKummerCocycleInv_Q hH ũ
        ∈ MonoidHom.range (BSD_coboundaryMu2Of_Q H) :=
      (QuotientGroup.eq_one_iff _).mp hmk
    obtain ⟨⟨w, hw2⟩, hw⟩ := hmem
    -- the coboundary equation, at the level of TAˣ values
    have hcob : ∀ σ : H,
        BSD_tensorActUnits_Q σ.1 (BSD_kummerRootInv_Q D ũ)
          * (BSD_kummerRootInv_Q D ũ)⁻¹
          = BSD_tensorActUnits_Q σ.1 w * w⁻¹ := by
      intro σ
      apply Units.ext
      have hσ := congrArg
        (fun v : BSD_mu2Tensor_Q =>
          (v.1 : BSD_SchaeferTensor_Q))
        (congrFun (congrArg Subtype.val hw) σ)
      simpa [BSD_tensorKummerCocycleInv_Q,
        BSD_tensorKummerCocycleInvOf_Q,
        BSD_coboundaryMu2Of_Q, BSD_mu2ActOf_apply_Q,
        Units.val_mul, Units.val_inv_eq_inv_val,
        Subgroup.coe_mul, Subgroup.coe_inv]
        using hσ.symm
    have hβσ : ∀ σ : H,
        BSD_tensorActUnits_Q σ.1 (BSD_kummerRootInv_Q D ũ)
          = BSD_tensorActUnits_Q σ.1 w
            * (w⁻¹ * BSD_kummerRootInv_Q D ũ) := by
      intro σ
      calc BSD_tensorActUnits_Q σ.1
            (BSD_kummerRootInv_Q D ũ)
          = (BSD_tensorActUnits_Q σ.1
                (BSD_kummerRootInv_Q D ũ)
              * (BSD_kummerRootInv_Q D ũ)⁻¹)
            * BSD_kummerRootInv_Q D ũ := by
            rw [inv_mul_cancel_right]
        _ = BSD_tensorActUnits_Q σ.1 w
            * (w⁻¹ * BSD_kummerRootInv_Q D ũ) := by
          rw [hcob σ, mul_assoc]
    refine ⟨w⁻¹ * BSD_kummerRootInv_Q D ũ, ?_, ?_⟩
    · intro σ
      rw [map_mul, map_inv, hβσ σ, inv_mul_cancel_left]
    · have hw2' : (w⁻¹) ^ 2 = 1 := by
        rw [inv_pow, hw2, inv_one]
      calc (w⁻¹ * BSD_kummerRootInv_Q D ũ) ^ 2
          = (w⁻¹) ^ 2 * (BSD_kummerRootInv_Q D ũ) ^ 2 :=
            mul_pow _ _ _
        _ = BSD_tensorInvIncl_Q D ũ := by
          rw [hw2', one_mul, BSD_kummerRootInv_sq_Q]
  · rintro ⟨γ, hγinv, hγ⟩
    rw [BSD_kummerDeltaInv_of_root_Q hH ũ γ hγ]
    have hcoc : BSD_tensorKummerCocycleInvOf_Q hH ũ γ
        hγ = 1 := by
      ext σ
      show ((BSD_tensorActUnits_Q σ.1 γ * γ⁻¹
          : BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
        = ((1 : BSD_SchaeferTensor_Qˣ)
          : BSD_SchaeferTensor_Q)
      rw [hγinv σ, mul_inv_cancel]
    rw [hcoc, map_one]

end Towers.BSD
