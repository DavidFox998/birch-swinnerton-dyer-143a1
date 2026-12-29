import Towers.BSD.BSD_SchaeferKummer

/-!
# μ₂-Kummer theory at a general subgroup (G3a)

The generalization of the μ₂-Kummer apparatus of
`BSD_SchaeferKummer` — built there for the whole group
`BSD_galoisGroup_Q` and for `BSD_FixSubgroup_Q` — to an
arbitrary subgroup `H ≤ BSD_galoisGroup_Q`: the restricted
μ₂ action, the hand-rolled `H¹(H, μ₂(L ⊗[ℚ] KbarQ))`
(cocycle subgroup, coboundaries, quotient), restriction
from the whole group and along `H ≤ K`, and the Kummer
connecting hom

  `BSD_kummerDeltaOf_Q (H) : BSD_SchaeferSqClasses_Q
    →* BSD_H1Mu2Of_Q H`

built from the same chosen square root in the tensor
algebra, independent of the choice. Its domain is the
landed square classes `Lˣ/Lˣ²` — the form the tree's
types take at every subgroup: `δ_G` and `δ_Fix` both
have this domain, and the diagonal-unit construction
has no analogue for the units of a general fixed field
in the model's types.

Recovery of the existing instances: at
`H = BSD_FixSubgroup_Q` every object here is the landed
Fix object (definitional equalities, stated as theorems
at the end); at `H = ⊤` the cocycle and H¹ groups are
canonically isomorphic to the landed whole-group ones,
and `δ_⊤` corresponds to `δ_G` under the isomorphism.
Landed statements are unchanged; this file only adds.

`δ_H` is NOT claimed injective for general `H` (a tensor
fixed by `H` alone need not be diagonal) and NOT claimed
surjective.

## Honesty lines

Model-internal. Identification OPEN, B-I1 owed.
(KLG)/(GEN₂) OPEN both directions; bypassed, not
decided. No Sel² = 0 / Ш[2] = 0 claim. No finiteness
claim. This brick closes gap (G1) of
STOPPED-G3-RECORD-2026-12-23.md: μ₂-cohomology and a
Kummer δ at a general subgroup.
-/

namespace Towers.BSD

/-- The μ₂ action restricted to a subgroup `H` of the
    absolute group. -/
noncomputable def BSD_mu2ActOf_Q (H : Subgroup BSD_galoisGroup_Q)
    (σ : ↥H) : BSD_mu2Tensor_Q →* BSD_mu2Tensor_Q :=
  BSD_mu2Act_Q σ.1

theorem BSD_mu2ActOf_apply_Q (H : Subgroup BSD_galoisGroup_Q)
    (σ : ↥H) (u : BSD_mu2Tensor_Q) :
    (BSD_mu2ActOf_Q H σ u).1 = BSD_tensorActUnits_Q σ.1 u.1 :=
  BSD_mu2Act_apply_Q σ.1 u

theorem BSD_mu2ActOf_comp_Q (H : Subgroup BSD_galoisGroup_Q)
    (σ τ : ↥H) (u : BSD_mu2Tensor_Q) :
    BSD_mu2ActOf_Q H (σ * τ) u
      = BSD_mu2ActOf_Q H σ (BSD_mu2ActOf_Q H τ u) :=
  BSD_mu2Act_comp_Q σ.1 τ.1 u

/-- 1-cocycles of a subgroup `H` with values in
    μ₂(L ⊗ KbarQ), same hand-rolled style as
    `BSD_cocycleSubgroupMu2_Q` and
    `BSD_cocycleSubgroupMu2Fix_Q`. -/
noncomputable def BSD_cocycleSubgroupMu2Of_Q
    (H : Subgroup BSD_galoisGroup_Q) :
    Subgroup (↥H → BSD_mu2Tensor_Q) where
  carrier := { f | ∀ σ τ, f (σ * τ)
    = f σ * BSD_mu2ActOf_Q H σ (f τ) }
  one_mem' := by
    intro σ τ
    simp only [Pi.one_apply, map_one, mul_one]
  mul_mem' := by
    intro f g hf hg σ τ
    simp only [Set.mem_setOf_eq] at hf hg ⊢
    simp only [Pi.mul_apply, hf, hg, map_mul]
    rw [mul_mul_mul_comm]
  inv_mem' := by
    intro f hf σ τ
    simp only [Set.mem_setOf_eq] at hf
    simp only [Pi.inv_apply, hf, map_inv, mul_inv_rev,
      mul_comm]

/-- Coboundaries over a subgroup `H`. -/
noncomputable def BSD_coboundaryMu2Of_Q
    (H : Subgroup BSD_galoisGroup_Q) :
    BSD_mu2Tensor_Q →* BSD_cocycleSubgroupMu2Of_Q H where
  toFun := fun u => ⟨fun σ => BSD_mu2ActOf_Q H σ u * u⁻¹, by
    intro σ τ
    have key : (BSD_mu2ActOf_Q H σ u * u⁻¹)
        * (BSD_mu2ActOf_Q H σ (BSD_mu2ActOf_Q H τ u)
          * (BSD_mu2ActOf_Q H σ u)⁻¹)
        = BSD_mu2ActOf_Q H σ (BSD_mu2ActOf_Q H τ u) * u⁻¹ := by
      calc (BSD_mu2ActOf_Q H σ u * u⁻¹)
            * (BSD_mu2ActOf_Q H σ (BSD_mu2ActOf_Q H τ u)
              * (BSD_mu2ActOf_Q H σ u)⁻¹)
          = (BSD_mu2ActOf_Q H σ u
              * BSD_mu2ActOf_Q H σ (BSD_mu2ActOf_Q H τ u))
            * (u⁻¹ * (BSD_mu2ActOf_Q H σ u)⁻¹) :=
            mul_mul_mul_comm _ _ _ _
        _ = BSD_mu2ActOf_Q H σ (BSD_mu2ActOf_Q H τ u)
            * (BSD_mu2ActOf_Q H σ u
              * (u⁻¹ * (BSD_mu2ActOf_Q H σ u)⁻¹)) := by
            rw [mul_comm (BSD_mu2ActOf_Q H σ u)
              (BSD_mu2ActOf_Q H σ (BSD_mu2ActOf_Q H τ u)),
              mul_assoc]
        _ = BSD_mu2ActOf_Q H σ (BSD_mu2ActOf_Q H τ u)
            * u⁻¹ := by
            rw [mul_comm u⁻¹ (BSD_mu2ActOf_Q H σ u)⁻¹,
              ← mul_assoc (BSD_mu2ActOf_Q H σ u)
                (BSD_mu2ActOf_Q H σ u)⁻¹ u⁻¹,
              mul_inv_cancel, one_mul]
    show BSD_mu2ActOf_Q H (σ * τ) u * u⁻¹
      = (BSD_mu2ActOf_Q H σ u * u⁻¹)
        * BSD_mu2ActOf_Q H σ (BSD_mu2ActOf_Q H τ u * u⁻¹)
    rw [BSD_mu2ActOf_comp_Q, map_mul, map_inv]
    exact key.symm⟩
  map_one' := by
    ext σ
    show ((BSD_mu2ActOf_Q H σ 1 * (1 : BSD_mu2Tensor_Q)⁻¹).1
        : BSD_SchaeferTensor_Q)
      = ((1 : BSD_mu2Tensor_Q).1 : BSD_SchaeferTensor_Q)
    simp [BSD_mu2ActOf_Q]
  map_mul' := by
    intro u v
    have keyμ : ∀ σ : ↥H,
        BSD_mu2ActOf_Q H σ (u * v) * (u * v)⁻¹
          = (BSD_mu2ActOf_Q H σ u * u⁻¹)
            * (BSD_mu2ActOf_Q H σ v * v⁻¹) := by
      intro σ
      rw [map_mul, mul_inv_rev, mul_comm v⁻¹ u⁻¹,
        mul_mul_mul_comm]
    ext σ
    show ((BSD_mu2ActOf_Q H σ (u * v) * (u * v)⁻¹).1
        : BSD_SchaeferTensor_Q)
      = (((BSD_mu2ActOf_Q H σ u * u⁻¹)
          * (BSD_mu2ActOf_Q H σ v * v⁻¹)).1
        : BSD_SchaeferTensor_Q)
    exact congrArg (fun w : BSD_mu2Tensor_Q =>
      (w.1 : BSD_SchaeferTensor_Q)) (keyμ σ)

/-- H¹ of a subgroup `H` with μ₂ coefficients. -/
noncomputable def BSD_H1Mu2Of_Q
    (H : Subgroup BSD_galoisGroup_Q) : Type :=
  BSD_cocycleSubgroupMu2Of_Q H
    ⧸ MonoidHom.range (BSD_coboundaryMu2Of_Q H)

noncomputable instance (H : Subgroup BSD_galoisGroup_Q) :
    CommGroup (BSD_H1Mu2Of_Q H) :=
  inferInstanceAs (CommGroup
    (BSD_cocycleSubgroupMu2Of_Q H
      ⧸ MonoidHom.range (BSD_coboundaryMu2Of_Q H)))

/-- The class map Z¹(H) →* H¹(H). -/
noncomputable def BSD_H1Mu2Of_mk'_Q
    (H : Subgroup BSD_galoisGroup_Q) :
    BSD_cocycleSubgroupMu2Of_Q H →* BSD_H1Mu2Of_Q H :=
  QuotientGroup.mk' _

/-- Restriction of cocycles from `BSD_galoisGroup_Q` to a
    subgroup `H`. -/
noncomputable def BSD_restrictCocycleMu2Of_Q
    (H : Subgroup BSD_galoisGroup_Q) :
    BSD_cocycleSubgroupMu2_Q →* BSD_cocycleSubgroupMu2Of_Q H
    where
  toFun := fun f => ⟨fun σ => f.1 σ.1, by
    intro σ τ
    apply Subtype.ext
    show (f.1 (σ.1 * τ.1)).1
      = (f.1 σ.1).1 * BSD_tensorActUnits_Q σ.1 (f.1 τ.1).1
    exact congrArg Subtype.val (f.2 σ.1 τ.1)⟩
  map_one' := by
    ext σ
    rfl
  map_mul' := by
    intro f g
    ext σ
    rfl

/-- Coboundaries restrict to coboundaries. -/
theorem BSD_restrict_range_le_Mu2Of_Q
    (H : Subgroup BSD_galoisGroup_Q) :
    MonoidHom.range BSD_coboundaryMu2_Q
    ≤ (MonoidHom.range (BSD_coboundaryMu2Of_Q H)).comap
      (BSD_restrictCocycleMu2Of_Q H) := by
  intro x hx
  obtain ⟨u, rfl⟩ := hx
  rw [Subgroup.mem_comap]
  exact ⟨u, by
    ext σ
    rfl⟩

/-- **Restriction on H¹** to a subgroup `H`:
    H¹(BSD_galoisGroup_Q, μ₂(TA)) → H¹(H, μ₂(TA)). -/
noncomputable def BSD_restrictionMu2Of_Q
    (H : Subgroup BSD_galoisGroup_Q) :
    BSD_H1Mu2_Q →* BSD_H1Mu2Of_Q H :=
  QuotientGroup.map (MonoidHom.range BSD_coboundaryMu2_Q)
    (MonoidHom.range (BSD_coboundaryMu2Of_Q H))
    (BSD_restrictCocycleMu2Of_Q H)
    (BSD_restrict_range_le_Mu2Of_Q H)

theorem BSD_restrictionMu2Of_mk'_Q
    (H : Subgroup BSD_galoisGroup_Q)
    (ξ : BSD_cocycleSubgroupMu2_Q) :
    BSD_restrictionMu2Of_Q H (BSD_H1Mu2_mk'_Q ξ)
      = BSD_H1Mu2Of_mk'_Q H (BSD_restrictCocycleMu2Of_Q H ξ) :=
  QuotientGroup.map_mk' _ _ _ _ _

/-- Restriction of cocycles along `H ≤ K`: from `K` to
    the smaller subgroup `H`. -/
noncomputable def BSD_restrictCocycleMu2Res_Q
    {H K : Subgroup BSD_galoisGroup_Q} (h : H ≤ K) :
    BSD_cocycleSubgroupMu2Of_Q K
      →* BSD_cocycleSubgroupMu2Of_Q H where
  toFun := fun f => ⟨fun σ => f.1 ⟨σ.1, h σ.2⟩, by
    intro σ τ
    apply Subtype.ext
    show (f.1 (⟨σ.1, h σ.2⟩ * ⟨τ.1, h τ.2⟩)).1
      = (f.1 ⟨σ.1, h σ.2⟩).1
        * BSD_tensorActUnits_Q σ.1 (f.1 ⟨τ.1, h τ.2⟩).1
    exact congrArg Subtype.val
      (f.2 ⟨σ.1, h σ.2⟩ ⟨τ.1, h τ.2⟩)⟩
  map_one' := by
    ext σ
    rfl
  map_mul' := by
    intro f g
    ext σ
    rfl

/-- Coboundaries over `K` restrict to coboundaries
    over `H`. -/
theorem BSD_restrict_range_le_Mu2Res_Q
    {H K : Subgroup BSD_galoisGroup_Q} (h : H ≤ K) :
    MonoidHom.range (BSD_coboundaryMu2Of_Q K)
    ≤ (MonoidHom.range (BSD_coboundaryMu2Of_Q H)).comap
      (BSD_restrictCocycleMu2Res_Q h) := by
  intro x hx
  obtain ⟨u, rfl⟩ := hx
  rw [Subgroup.mem_comap]
  exact ⟨u, by
    ext σ
    rfl⟩

/-- **Restriction on H¹** along `H ≤ K`:
    H¹(K, μ₂(TA)) → H¹(H, μ₂(TA)). -/
noncomputable def BSD_restrictionMu2Res_Q
    {H K : Subgroup BSD_galoisGroup_Q} (h : H ≤ K) :
    BSD_H1Mu2Of_Q K →* BSD_H1Mu2Of_Q H :=
  QuotientGroup.map (MonoidHom.range (BSD_coboundaryMu2Of_Q K))
    (MonoidHom.range (BSD_coboundaryMu2Of_Q H))
    (BSD_restrictCocycleMu2Res_Q h)
    (BSD_restrict_range_le_Mu2Res_Q h)

theorem BSD_restrictionMu2Res_mk'_Q
    {H K : Subgroup BSD_galoisGroup_Q} (h : H ≤ K)
    (ξ : BSD_cocycleSubgroupMu2Of_Q K) :
    BSD_restrictionMu2Res_Q h (BSD_H1Mu2Of_mk'_Q K ξ)
      = BSD_H1Mu2Of_mk'_Q H
        (BSD_restrictCocycleMu2Res_Q h ξ) :=
  QuotientGroup.map_mk' _ _ _ _ _

/-- The Kummer cocycle over a subgroup `H`, from an
    explicit square root. -/
noncomputable def BSD_tensorKummerCocycleOfOf_Q
    (H : Subgroup BSD_galoisGroup_Q) (a : BSD_SchaeferL_Qˣ)
    (β : BSD_SchaeferTensor_Qˣ)
    (hβ : β ^ 2 = BSD_diagUnit_Q a) :
    BSD_cocycleSubgroupMu2Of_Q H :=
  ⟨fun σ => ⟨BSD_tensorActUnits_Q σ.1 β * β⁻¹, by
    have h1 : (BSD_tensorActUnits_Q σ.1 β) ^ 2
        = BSD_diagUnit_Q a := by
      rw [← map_pow, hβ, BSD_tensorActUnits_diagUnit_Q]
    have h2 : (β⁻¹) ^ 2 = (BSD_diagUnit_Q a)⁻¹ := by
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

/-- The Kummer cocycle over `H`, from the chosen root. -/
noncomputable def BSD_tensorKummerCocycleSub_Q
    (H : Subgroup BSD_galoisGroup_Q) (a : BSD_SchaeferL_Qˣ) :
    BSD_cocycleSubgroupMu2Of_Q H :=
  BSD_tensorKummerCocycleOfOf_Q H a (BSD_kummerRoot_Q a)
    (BSD_kummerRoot_sq_Q a)

/-- The Kummer class over `H`. -/
noncomputable def BSD_kummerClassMu2Of_Q
    (H : Subgroup BSD_galoisGroup_Q) (a : BSD_SchaeferL_Qˣ) :
    BSD_H1Mu2Of_Q H :=
  BSD_H1Mu2Of_mk'_Q H (BSD_tensorKummerCocycleSub_Q H a)

/-- Root independence over `H`. -/
theorem BSD_kummerClassMu2Of_indep_Q
    (H : Subgroup BSD_galoisGroup_Q) (a : BSD_SchaeferL_Qˣ)
    (β β' : BSD_SchaeferTensor_Qˣ)
    (hβ : β ^ 2 = BSD_diagUnit_Q a)
    (hβ' : β' ^ 2 = BSD_diagUnit_Q a) :
    BSD_H1Mu2Of_mk'_Q H (BSD_tensorKummerCocycleOfOf_Q H a β hβ)
      = BSD_H1Mu2Of_mk'_Q H
        (BSD_tensorKummerCocycleOfOf_Q H a β' hβ') := by
  classical
  set w : BSD_SchaeferTensor_Qˣ := β⁻¹ * β' with hw
  have hw2 : w ^ 2 = 1 := by
    rw [hw, mul_pow, inv_pow, hβ, hβ', inv_mul_cancel]
  have hβ'w : β * w = β' := by
    rw [hw, mul_inv_cancel_left]
  have hcoc : BSD_tensorKummerCocycleOfOf_Q H a β' hβ'
      = BSD_tensorKummerCocycleOfOf_Q H a β hβ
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
    quotienting: Lˣ →* H¹(H, μ₂(TA)). -/
noncomputable def BSD_kummerPreOf_Q
    (H : Subgroup BSD_galoisGroup_Q) :
    BSD_SchaeferL_Qˣ →* BSD_H1Mu2Of_Q H where
  toFun := BSD_kummerClassMu2Of_Q H
  map_one' := by
    have h1 : (1 : BSD_SchaeferTensor_Qˣ) ^ 2
        = BSD_diagUnit_Q 1 := by
      rw [one_pow, BSD_diagUnit_one_Q]
    have hcoc : BSD_tensorKummerCocycleOfOf_Q H 1
        (1 : BSD_SchaeferTensor_Qˣ) h1 = 1 := by
      ext σ
      show ((BSD_tensorActUnits_Q σ.1 1
          * (1 : BSD_SchaeferTensor_Qˣ)⁻¹
          : BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
        = ((1 : BSD_SchaeferTensor_Qˣ)
          : BSD_SchaeferTensor_Q)
      rw [BSD_tensorActUnits_one_Q, inv_one, mul_one]
    show BSD_H1Mu2Of_mk'_Q H
      (BSD_tensorKummerCocycleOfOf_Q H 1 (BSD_kummerRoot_Q 1)
        (BSD_kummerRoot_sq_Q 1)) = 1
    rw [BSD_kummerClassMu2Of_indep_Q H 1 (BSD_kummerRoot_Q 1) 1
      (BSD_kummerRoot_sq_Q 1) h1, hcoc, map_one]
  map_mul' := by
    intro a b
    have hsq : (BSD_kummerRoot_Q a * BSD_kummerRoot_Q b) ^ 2
        = BSD_diagUnit_Q (a * b) := by
      rw [mul_pow, BSD_kummerRoot_sq_Q, BSD_kummerRoot_sq_Q,
        ← BSD_diagUnit_mul_Q]
    have hcoc : BSD_tensorKummerCocycleOfOf_Q H (a * b)
        (BSD_kummerRoot_Q a * BSD_kummerRoot_Q b) hsq
        = BSD_tensorKummerCocycleOfOf_Q H a
            (BSD_kummerRoot_Q a) (BSD_kummerRoot_sq_Q a)
          * BSD_tensorKummerCocycleOfOf_Q H b
            (BSD_kummerRoot_Q b) (BSD_kummerRoot_sq_Q b) := by
      ext σ
      show ((BSD_tensorActUnits_Q σ.1
            (BSD_kummerRoot_Q a * BSD_kummerRoot_Q b)
          * (BSD_kummerRoot_Q a * BSD_kummerRoot_Q b)⁻¹
          : BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
        = (((BSD_tensorActUnits_Q σ.1 (BSD_kummerRoot_Q a)
              * (BSD_kummerRoot_Q a)⁻¹)
            * (BSD_tensorActUnits_Q σ.1 (BSD_kummerRoot_Q b)
              * (BSD_kummerRoot_Q b)⁻¹)
          : BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
      rw [map_mul, mul_inv_rev,
        mul_comm (BSD_kummerRoot_Q b)⁻¹ (BSD_kummerRoot_Q a)⁻¹,
        mul_mul_mul_comm]
    show BSD_H1Mu2Of_mk'_Q H
        (BSD_tensorKummerCocycleOfOf_Q H (a * b)
          (BSD_kummerRoot_Q (a * b))
          (BSD_kummerRoot_sq_Q (a * b)))
      = BSD_H1Mu2Of_mk'_Q H
          (BSD_tensorKummerCocycleOfOf_Q H a
            (BSD_kummerRoot_Q a) (BSD_kummerRoot_sq_Q a))
        * BSD_H1Mu2Of_mk'_Q H
          (BSD_tensorKummerCocycleOfOf_Q H b
            (BSD_kummerRoot_Q b) (BSD_kummerRoot_sq_Q b))
    rw [BSD_kummerClassMu2Of_indep_Q H (a * b)
      (BSD_kummerRoot_Q (a * b))
      (BSD_kummerRoot_Q a * BSD_kummerRoot_Q b)
      (BSD_kummerRoot_sq_Q (a * b)) hsq, hcoc, map_mul]

/-- The square subgroup lies in the kernel of the
    `H`-Kummer hom. -/
theorem BSD_sqSub_le_kerOf_Q
    (H : Subgroup BSD_galoisGroup_Q) :
    BSD_SchaeferSqSub_Q ≤ (BSD_kummerPreOf_Q H).ker := by
  rw [BSD_SchaeferSqSub_Q, Subgroup.closure_le]
  intro x hx
  obtain ⟨d, rfl⟩ := hx
  show d * d ∈ (BSD_kummerPreOf_Q H).ker
  rw [MonoidHom.mem_ker]
  have hsq : (BSD_diagUnit_Q d) ^ 2
      = BSD_diagUnit_Q (d * d) := by
    rw [BSD_diagUnit_mul_Q, pow_two]
  have hcoc : BSD_tensorKummerCocycleOfOf_Q H (d * d)
      (BSD_diagUnit_Q d) hsq = 1 := by
    ext σ
    show ((BSD_tensorActUnits_Q σ.1 (BSD_diagUnit_Q d)
        * (BSD_diagUnit_Q d)⁻¹
        : BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
      = ((1 : BSD_SchaeferTensor_Qˣ)
        : BSD_SchaeferTensor_Q)
    rw [BSD_tensorActUnits_diagUnit_Q, mul_inv_cancel]
  show BSD_H1Mu2Of_mk'_Q H
    (BSD_tensorKummerCocycleOfOf_Q H (d * d)
      (BSD_kummerRoot_Q (d * d))
      (BSD_kummerRoot_sq_Q (d * d))) = 1
  rw [BSD_kummerClassMu2Of_indep_Q H (d * d)
    (BSD_kummerRoot_Q (d * d)) (BSD_diagUnit_Q d)
    (BSD_kummerRoot_sq_Q (d * d)) hsq, hcoc, map_one]

/-- **The Kummer connecting hom over `H`** δ_H :
    Lˣ/Lˣ² →* H¹(H, μ₂(L ⊗ KbarQ)). -/
noncomputable def BSD_kummerDeltaOf_Q
    (H : Subgroup BSD_galoisGroup_Q) :
    BSD_SchaeferSqClasses_Q →* BSD_H1Mu2Of_Q H :=
  QuotientGroup.lift BSD_SchaeferSqSub_Q (BSD_kummerPreOf_Q H)
    (BSD_sqSub_le_kerOf_Q H)

theorem BSD_kummerDeltaOf_apply_Q
    (H : Subgroup BSD_galoisGroup_Q) (a : BSD_SchaeferL_Qˣ) :
    BSD_kummerDeltaOf_Q H (BSD_SchaeferClassOf_Q a)
      = BSD_kummerPreOf_Q H a :=
  QuotientGroup.lift_mk BSD_SchaeferSqSub_Q
    (BSD_sqSub_le_kerOf_Q H) a

/-- **Restriction ∘ δ = δ_H**: restriction of the global
    Kummer class to `H` is the `H`-Kummer class (the
    generalization of `BSD_restriction_kummerDelta_Q`). -/
theorem BSD_restrictionMu2Of_kummerDelta_Q
    (H : Subgroup BSD_galoisGroup_Q) (a : BSD_SchaeferL_Qˣ) :
    BSD_restrictionMu2Of_Q H
        (BSD_kummerDelta_Q (BSD_SchaeferClassOf_Q a))
      = BSD_kummerDeltaOf_Q H (BSD_SchaeferClassOf_Q a) := by
  have hres : BSD_restrictCocycleMu2Of_Q H
        (BSD_tensorKummerCocycle_Q a)
      = BSD_tensorKummerCocycleSub_Q H a := by
    ext σ
    rfl
  rw [BSD_kummerDelta_apply_Q]
  show BSD_restrictionMu2Of_Q H
      (BSD_H1Mu2_mk'_Q (BSD_tensorKummerCocycle_Q a))
    = BSD_kummerDeltaOf_Q H (BSD_SchaeferClassOf_Q a)
  rw [BSD_restrictionMu2Of_mk'_Q, BSD_kummerDeltaOf_apply_Q,
    hres]
  rfl

/-- **Restriction along `H ≤ K` commutes with δ**: the
    restriction of the `K`-Kummer class of `a` to `H` is
    the `H`-Kummer class of `a`. -/
theorem BSD_restrictionMu2Res_kummerDelta_Q
    {H K : Subgroup BSD_galoisGroup_Q} (h : H ≤ K)
    (a : BSD_SchaeferL_Qˣ) :
    BSD_restrictionMu2Res_Q h
        (BSD_kummerDeltaOf_Q K (BSD_SchaeferClassOf_Q a))
      = BSD_kummerDeltaOf_Q H (BSD_SchaeferClassOf_Q a) := by
  have hres : BSD_restrictCocycleMu2Res_Q h
        (BSD_tensorKummerCocycleSub_Q K a)
      = BSD_tensorKummerCocycleSub_Q H a := by
    ext σ
    rfl
  rw [BSD_kummerDeltaOf_apply_Q]
  show BSD_restrictionMu2Res_Q h
      (BSD_H1Mu2Of_mk'_Q K (BSD_tensorKummerCocycleSub_Q K a))
    = BSD_kummerDeltaOf_Q H (BSD_SchaeferClassOf_Q a)
  rw [BSD_restrictionMu2Res_mk'_Q, BSD_kummerDeltaOf_apply_Q,
    hres]
  rfl

/-! ## Recovery: the Fix instance

At `H = BSD_FixSubgroup_Q` the general objects are the
landed Fix objects, definitionally. -/

theorem BSD_cocycleSubgroupMu2Of_fix_Q :
    BSD_cocycleSubgroupMu2Of_Q BSD_FixSubgroup_Q
      = BSD_cocycleSubgroupMu2Fix_Q :=
  rfl

theorem BSD_coboundaryMu2Of_fix_Q :
    BSD_coboundaryMu2Of_Q BSD_FixSubgroup_Q
      = BSD_coboundaryMu2Fix_Q :=
  rfl

theorem BSD_H1Mu2Of_fix_Q :
    BSD_H1Mu2Of_Q BSD_FixSubgroup_Q = BSD_H1Mu2Fix_Q :=
  rfl

theorem BSD_restrictCocycleMu2Of_fix_Q :
    BSD_restrictCocycleMu2Of_Q BSD_FixSubgroup_Q
      = BSD_restrictCocycleMu2_Q :=
  rfl

theorem BSD_restrictionMu2Of_fix_Q :
    BSD_restrictionMu2Of_Q BSD_FixSubgroup_Q
      = BSD_restrictionMu2_Q :=
  rfl

theorem BSD_kummerDeltaOf_fix_Q :
    BSD_kummerDeltaOf_Q BSD_FixSubgroup_Q
      = BSD_kummerDeltaFix_Q :=
  rfl

/-! ## Recovery: the whole-group instance

At `H = ⊤` the general cocycle and H¹ groups are
canonically isomorphic to the landed whole-group ones. -/

/-- The cocycle groups at `⊤` and at the whole group are
    isomorphic, by evaluating at `⟨σ, mem_top⟩`. -/
noncomputable def BSD_cocycleMu2OfTopEquiv_Q :
    BSD_cocycleSubgroupMu2Of_Q ⊤
      ≃* BSD_cocycleSubgroupMu2_Q where
  toFun := fun f => ⟨fun σ => f.1 ⟨σ, Subgroup.mem_top σ⟩, by
    intro σ τ
    exact f.2 ⟨σ, Subgroup.mem_top σ⟩
      ⟨τ, Subgroup.mem_top τ⟩⟩
  invFun := fun g => ⟨fun σ => g.1 σ.1, by
    intro σ τ
    exact g.2 σ.1 τ.1⟩
  left_inv := fun f => by
    ext σ
    rfl
  right_inv := fun g => by
    ext σ
    rfl
  map_mul' := fun f g => by
    ext σ
    rfl

theorem BSD_cocycleMu2OfTopEquiv_coboundary_Q
    (u : BSD_mu2Tensor_Q) :
    BSD_cocycleMu2OfTopEquiv_Q (BSD_coboundaryMu2Of_Q ⊤ u)
      = BSD_coboundaryMu2_Q u := by
  ext σ
  rfl

theorem BSD_cocycleMu2OfTopEquiv_symm_coboundary_Q
    (u : BSD_mu2Tensor_Q) :
    BSD_cocycleMu2OfTopEquiv_Q.symm (BSD_coboundaryMu2_Q u)
      = BSD_coboundaryMu2Of_Q ⊤ u := by
  ext σ
  rfl

/-- The forward H¹ map at `⊤`, induced by the cocycle
    isomorphism. -/
noncomputable def BSD_H1Mu2OfTopMap_Q :
    BSD_H1Mu2Of_Q ⊤ →* BSD_H1Mu2_Q :=
  QuotientGroup.map
    (MonoidHom.range (BSD_coboundaryMu2Of_Q ⊤))
    (MonoidHom.range BSD_coboundaryMu2_Q)
    BSD_cocycleMu2OfTopEquiv_Q.toMonoidHom (by
      intro x hx
      obtain ⟨u, rfl⟩ := hx
      exact ⟨u, (BSD_cocycleMu2OfTopEquiv_coboundary_Q u).symm⟩)

/-- The backward H¹ map at `⊤`. -/
noncomputable def BSD_H1Mu2OfTopMapInv_Q :
    BSD_H1Mu2_Q →* BSD_H1Mu2Of_Q ⊤ :=
  QuotientGroup.map
    (MonoidHom.range BSD_coboundaryMu2_Q)
    (MonoidHom.range (BSD_coboundaryMu2Of_Q ⊤))
    BSD_cocycleMu2OfTopEquiv_Q.symm.toMonoidHom (by
      intro x hx
      obtain ⟨u, rfl⟩ := hx
      exact ⟨u,
        (BSD_cocycleMu2OfTopEquiv_symm_coboundary_Q u).symm⟩)

theorem BSD_H1Mu2OfTopMap_mk'_Q
    (ξ : BSD_cocycleSubgroupMu2Of_Q ⊤) :
    BSD_H1Mu2OfTopMap_Q (BSD_H1Mu2Of_mk'_Q ⊤ ξ)
      = BSD_H1Mu2_mk'_Q (BSD_cocycleMu2OfTopEquiv_Q ξ) :=
  QuotientGroup.map_mk' _ _ _ _ _

theorem BSD_H1Mu2OfTopMapInv_mk'_Q
    (ξ : BSD_cocycleSubgroupMu2_Q) :
    BSD_H1Mu2OfTopMapInv_Q (BSD_H1Mu2_mk'_Q ξ)
      = BSD_H1Mu2Of_mk'_Q ⊤
        (BSD_cocycleMu2OfTopEquiv_Q.symm ξ) :=
  QuotientGroup.map_mk' _ _ _ _ _

/-- The H¹ groups at `⊤` and at the whole group are
    isomorphic, induced by the cocycle isomorphism. -/
noncomputable def BSD_H1Mu2OfTopEquiv_Q :
    BSD_H1Mu2Of_Q ⊤ ≃* BSD_H1Mu2_Q where
  toFun := BSD_H1Mu2OfTopMap_Q
  invFun := BSD_H1Mu2OfTopMapInv_Q
  left_inv := fun x => by
    obtain ⟨ξ, rfl⟩ :=
      QuotientGroup.mk'_surjective
        (MonoidHom.range (BSD_coboundaryMu2Of_Q ⊤)) x
    show BSD_H1Mu2OfTopMapInv_Q
        (BSD_H1Mu2OfTopMap_Q (BSD_H1Mu2Of_mk'_Q ⊤ ξ))
      = BSD_H1Mu2Of_mk'_Q ⊤ ξ
    rw [BSD_H1Mu2OfTopMap_mk'_Q, BSD_H1Mu2OfTopMapInv_mk'_Q,
      MulEquiv.symm_apply_apply]
  right_inv := fun x => by
    obtain ⟨ξ, rfl⟩ :=
      QuotientGroup.mk'_surjective
        (MonoidHom.range BSD_coboundaryMu2_Q) x
    show BSD_H1Mu2OfTopMap_Q
        (BSD_H1Mu2OfTopMapInv_Q (BSD_H1Mu2_mk'_Q ξ))
      = BSD_H1Mu2_mk'_Q ξ
    rw [BSD_H1Mu2OfTopMapInv_mk'_Q, BSD_H1Mu2OfTopMap_mk'_Q,
      MulEquiv.apply_symm_apply]
  map_mul' := fun x y => map_mul BSD_H1Mu2OfTopMap_Q x y

theorem BSD_H1Mu2OfTopEquiv_mk'_Q
    (ξ : BSD_cocycleSubgroupMu2Of_Q ⊤) :
    BSD_H1Mu2OfTopEquiv_Q (BSD_H1Mu2Of_mk'_Q ⊤ ξ)
      = BSD_H1Mu2_mk'_Q (BSD_cocycleMu2OfTopEquiv_Q ξ) :=
  BSD_H1Mu2OfTopMap_mk'_Q ξ

/-- **Recovery of δ_G**: under the canonical isomorphism
    H¹(⊤, μ₂) ≃* H¹(G_ℚ, μ₂), the general δ at `⊤` is the
    landed whole-group Kummer hom `BSD_kummerDelta_Q`. -/
theorem BSD_H1Mu2OfTopEquiv_kummerDelta_Q
    (a : BSD_SchaeferL_Qˣ) :
    BSD_H1Mu2OfTopEquiv_Q
        (BSD_kummerDeltaOf_Q ⊤ (BSD_SchaeferClassOf_Q a))
      = BSD_kummerDelta_Q (BSD_SchaeferClassOf_Q a) := by
  have hres : BSD_cocycleMu2OfTopEquiv_Q
        (BSD_tensorKummerCocycleSub_Q ⊤ a)
      = BSD_tensorKummerCocycle_Q a := by
    ext σ
    rfl
  rw [BSD_kummerDeltaOf_apply_Q, BSD_kummerDelta_apply_Q]
  show BSD_H1Mu2OfTopEquiv_Q
      (BSD_H1Mu2Of_mk'_Q ⊤ (BSD_tensorKummerCocycleSub_Q ⊤ a))
    = BSD_H1Mu2_mk'_Q (BSD_tensorKummerCocycle_Q a)
  rw [BSD_H1Mu2OfTopEquiv_mk'_Q, hres]

end Towers.BSD
