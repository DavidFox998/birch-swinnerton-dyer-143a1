import Towers.BSD.BSD_SchaeferKummerInv
import Towers.BSD.BSD_SchaeferDecompAssembly
import Towers.BSD.BSD_SchaeferHfunLocal
import Towers.BSD.BSD_SchaeferHfunRatioLocal
import Towers.BSD.BSD_SchaeferContNorm
import Towers.BSD.BSD_SchaeferRoots

attribute [local instance] Algebra.TensorProduct.rightAlgebra

namespace Towers.BSD

/-! # The compositum-δ brick, part 2: readout units and T1-compatibility

The local sign identity (SI) for the invariant
Kummer δ of `BSD_SchaeferKummerInv`: for a place
`𝔮`, `D := BSD_decompGroup_Q 𝔮.1`, and a local
Kummer-domain point `P`,

  `BSD_kummerDeltaInv_Q (inf_le_right : Fix ⊓ D ≤ D)
     (BSD_classOfInv_Q D (BSD_readoutInvUnit_Q 𝔮 P))
   = BSD_T1Shadow_Q 𝔮 (BSD_kummerClass_Q D P)`,

where `BSD_T1Shadow_Q` is the (T1)-shadow
(restriction of an E[2]-cocycle to `Fix ⊓ D`,
then `BSD_T1Of_Q`, then the class) and
`BSD_readoutInvUnit_Q 𝔮 P` is the readout unit of
`P` in the invariant subalgebra `TA_D`: split form
`r ↦ 4 * BSD_pointX_Q P.1 - r.1` at generic points,
and at 2-torsion points the classical regularized
form (the value at the point's own root is the
inverse product of the other two factors — the
hfun root degenerates there, by landed
(MISSING-1)). The β-component computation is the
local form of `BSD_beta_component_Q`, with the
landed local hfun identities
(`BSD_hfun_sq_local_Q`, `BSD_hfun_ratio_local_Q`)
in place of the global ones; at the 2-torsion root
the component is computed from the other two roots
via the product identity `BSD_signVec_prod_Q`.

Honesty lines. Model-internal. Identification OPEN,
B-I1 owed. (KLG)/(GEN₂) OPEN both directions;
bypassed, not decided. No Sel² = 0 / Ш[2] = 0
claim. No finiteness claim. (LIFT) is not consumed.
The compatibility is the generator step of the
S-G4/S-G5 channel; the row readout (MISSING-3) is
a separate, still-named step.
-/

/-! ## The fiber fact

If `4 * pointX R` is a root of the Schaefer cubic,
then `R` is 2-torsion: `BSD_pointOfRoot_Q` puts a
2-torsion point at the same x-coordinate, and two
points with the same x-coordinate are equal or
negatives (`Affine.Point.X_eq_iff`). -/
open Classical in
theorem BSD_two_smul_eq_zero_of_four_mul_pointX_mem_rootSet_Q
    (R : BSD_E143Points BSD_KbarQ)
    (hR : (4 * BSD_pointX_Q R)
      ∈ BSD_SchaeferCubic_Q.rootSet BSD_KbarQ) :
    2 • R = 0 := by
  classical
  cases hR' : R with
  | zero =>
    show (2 : ℕ) • (0 : BSD_E143Points BSD_KbarQ) = 0
    simp
  | some x y hns =>
    have ht : Polynomial.aeval (4 * x) BSD_SchaeferCubic_Q
        = 0 := by
      have h2 := (Polynomial.mem_rootSet.mp hR).2
      rwa [hR', BSD_pointX_some_Q] at h2
    set S : BSD_E2_Q := BSD_pointOfRoot_Q (4 * x) ht with hS
    have hSx : BSD_pointX_Q S.1 = x := by
      have h := BSD_pointOfRoot_four_mul_pointX_Q (4 * x) ht
      have h4 : (4 : BSD_KbarQ) ≠ 0 := by norm_num
      exact mul_left_cancel₀ h4 h
    have hS2 : 2 • S.1 = 0 := BSD_mem_E2_Q.mp S.2
    have hSne : S.1 ≠ 0 := by
      intro hh
      exact BSD_pointOfRoot_ne_zero_Q _ _ (Subtype.ext hh)
    cases hSc : S.1 with
    | zero => exact absurd hSc hSne
    | some x₂ y₂ h₂ =>
      rw [hSc, BSD_pointX_some_Q] at hSx
      -- `hSx : x₂ = x`; the fiber of the x-coordinate
      rcases (WeierstrassCurve.Affine.Point.X_eq_iff
          (x₁ := x) (y₁ := y) (x₂ := x₂) (y₂ := y₂)
          (h₁ := hns) (h₂ := h₂)).mp
          hSx.symm with h1 | h1
      · rw [h1, ← hSc]
        exact hS2
      · rw [h1, ← hSc, two_nsmul, ← neg_add,
          ← two_nsmul, hS2, neg_zero]

/-! ## Restriction of E[2]-cocycles along an inclusion -/

/-- Restriction of a local E[2]-cocycle along a
    subgroup inclusion `H ≤ K`: precompose with the
    coercion `↥H → ↥K`. (Step2a's
    `BSD_restrictCocycleE2_Q` restricts from the
    global group only; this is the relative form the
    (T1)-shadow needs.) A plain function, in the
    model's style. -/
noncomputable def BSD_restrictCocycleOfE2Res_Q
    {H K : Subgroup BSD_galoisGroup_Q} (h : H ≤ K)
    (c : BSD_cocycleSubgroupOfE2_Q K) :
    BSD_cocycleSubgroupOfE2_Q H :=
  ⟨fun σ => c.1 ⟨σ.1, h σ.2⟩, by
    intro σ τ
    exact c.2 ⟨σ.1, h σ.2⟩ ⟨τ.1, h τ.2⟩⟩

theorem BSD_restrictCocycleOfE2Res_apply_Q
    {H K : Subgroup BSD_galoisGroup_Q} (h : H ≤ K)
    (c : BSD_cocycleSubgroupOfE2_Q K) (σ : H) :
    (BSD_restrictCocycleOfE2Res_Q h c).1 σ
      = c.1 ⟨σ.1, h σ.2⟩ :=
  rfl

/-- Restriction takes coboundaries to coboundaries,
    at the same 2-torsion point. -/
theorem BSD_restrictCocycleOfE2Res_coboundary_Q
    {H K : Subgroup BSD_galoisGroup_Q} (h : H ≤ K)
    (T : BSD_E2_Q) :
    BSD_restrictCocycleOfE2Res_Q h (BSD_coboundaryOfE2_Q K T)
      = BSD_coboundaryOfE2_Q H T := by
  ext σ
  rfl

/-! ## The (T1)-shadow -/

/-- The (T1)-shadow cocycle at a place `𝔮`:
    restrict an E[2]-cocycle over the decomposition
    group to `Fix ⊓ D`, then apply `BSD_T1Of_Q`. -/
noncomputable def BSD_T1ShadowCocycle_Q (𝔮 : BSD_PlaceQ)
    (g : BSD_cocycleSubgroupOfE2_Q (BSD_decompGroup_Q 𝔮.1)) :
    BSD_cocycleSubgroupMu2Of_Q
      (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1) :=
  BSD_T1Of_Q _
    (BSD_restrictCocycleOfE2Res_Q
      (inf_le_right :
        BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1
          ≤ BSD_decompGroup_Q 𝔮.1) g)

theorem BSD_T1ShadowCocycle_apply_Q (𝔮 : BSD_PlaceQ)
    (g : BSD_cocycleSubgroupOfE2_Q (BSD_decompGroup_Q 𝔮.1))
    (σ : ↥(BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1)) :
    (BSD_T1ShadowCocycle_Q 𝔮 g).1 σ
      = BSD_signMu2_Q (g.1 ⟨σ.1, (Subgroup.mem_inf.mp σ.2).2⟩) :=
  rfl

/-- The shadow of a coboundary is `1`: at
    `σ ∈ Fix ⊓ D ≤ Fix`, the coboundary value
    `σT - T` is `0`, and `BSD_signMu2_Q 0 = 1`. -/
theorem BSD_T1ShadowCocycle_coboundary_Q (𝔮 : BSD_PlaceQ)
    (T : BSD_E2_Q) :
    BSD_T1ShadowCocycle_Q 𝔮 (BSD_coboundaryOfE2_Q _ T)
      = 1 := by
  ext σ
  show ((BSD_signMu2_Q (BSD_galoisActionE2_Q σ.1 T - T)).1
      : BSD_SchaeferTensor_Q) = 1
  have hfix : BSD_FixE2_Q σ.1 :=
    (Subgroup.mem_inf.mp σ.2).1
  rw [hfix T, sub_self]
  exact congrArg (fun u : BSD_mu2Tensor_Q =>
    ((u.1 : BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q))
    BSD_signMu2_one_Q

/-- The shadow cocycle map is additive (into the
    multiplicative μ₂-cocycles). -/
theorem BSD_T1ShadowCocycle_add_Q (𝔮 : BSD_PlaceQ)
    (g₁ g₂ : BSD_cocycleSubgroupOfE2_Q
      (BSD_decompGroup_Q 𝔮.1)) :
    BSD_T1ShadowCocycle_Q 𝔮 (g₁ + g₂)
      = BSD_T1ShadowCocycle_Q 𝔮 g₁
        * BSD_T1ShadowCocycle_Q 𝔮 g₂ := by
  ext σ
  show ((BSD_signMu2_Q ((g₁ + g₂).1
        ⟨σ.1, (Subgroup.mem_inf.mp σ.2).2⟩)).1
      : BSD_SchaeferTensor_Q)
    = ((BSD_signMu2_Q (g₁.1 ⟨σ.1, (Subgroup.mem_inf.mp σ.2).2⟩)).1
        : BSD_SchaeferTensor_Q)
      * ((BSD_signMu2_Q (g₂.1 ⟨σ.1, (Subgroup.mem_inf.mp σ.2).2⟩)).1
        : BSD_SchaeferTensor_Q)
  rw [AddSubgroup.coe_add, Pi.add_apply, BSD_signMu2_mul_Q,
    Subgroup.coe_mul, Units.val_mul]

/-- **The (T1)-shadow on H¹**: the induced map
    `H¹(D, E[2]) → H¹(Fix ⊓ D, μ₂(TA))`, defined by
    choice of representative (the model's H¹ types
    are quotients of opposite variance, so the
    shadow is carried as a function with proved
    laws, like `BSD_kummerClass_Q`). -/
noncomputable def BSD_T1Shadow_Q (𝔮 : BSD_PlaceQ) :
    BSD_H1_localE2_Q (BSD_decompGroup_Q 𝔮.1) →
      BSD_H1Mu2Of_Q
        (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1) :=
  fun c => BSD_H1Mu2Of_mk'_Q _
    (BSD_T1ShadowCocycle_Q 𝔮
      (Classical.choose
        (QuotientAddGroup.mk'_surjective
          (AddMonoidHom.range
            (BSD_coboundaryOfE2_Q (BSD_decompGroup_Q 𝔮.1))) c)))

/-- The shadow class does not depend on the
    representative: two cocycles with the same class
    differ by a coboundary, whose shadow is `1`. -/
theorem BSD_T1ShadowCocycle_class_indep_Q (𝔮 : BSD_PlaceQ)
    {g₁ g₂ : BSD_cocycleSubgroupOfE2_Q
      (BSD_decompGroup_Q 𝔮.1)}
    (h : QuotientAddGroup.mk'
        (AddMonoidHom.range
          (BSD_coboundaryOfE2_Q (BSD_decompGroup_Q 𝔮.1))) g₁
      = QuotientAddGroup.mk'
        (AddMonoidHom.range
          (BSD_coboundaryOfE2_Q (BSD_decompGroup_Q 𝔮.1))) g₂) :
    BSD_H1Mu2Of_mk'_Q _ (BSD_T1ShadowCocycle_Q 𝔮 g₁)
      = BSD_H1Mu2Of_mk'_Q _ (BSD_T1ShadowCocycle_Q 𝔮 g₂) := by
  classical
  simp only [QuotientAddGroup.mk'_apply] at h
  rw [QuotientAddGroup.eq_iff_sub_mem,
    AddMonoidHom.mem_range] at h
  obtain ⟨T, hT⟩ := h
  have hdecomp : g₁ = g₂ + (g₁ - g₂) :=
    (add_sub_cancel g₂ g₁).symm
  rw [hdecomp, BSD_T1ShadowCocycle_add_Q, ← hT,
    BSD_T1ShadowCocycle_coboundary_Q, mul_one]

/-- The shadow on a quotient representative is the
    class of the shadow cocycle. -/
theorem BSD_T1Shadow_mk'_Q (𝔮 : BSD_PlaceQ)
    (g : BSD_cocycleSubgroupOfE2_Q (BSD_decompGroup_Q 𝔮.1)) :
    BSD_T1Shadow_Q 𝔮 (QuotientAddGroup.mk' _ g)
      = BSD_H1Mu2Of_mk'_Q _ (BSD_T1ShadowCocycle_Q 𝔮 g) := by
  classical
  show BSD_H1Mu2Of_mk'_Q _ (BSD_T1ShadowCocycle_Q 𝔮
      (Classical.choose
        (QuotientAddGroup.mk'_surjective
          (AddMonoidHom.range
            (BSD_coboundaryOfE2_Q (BSD_decompGroup_Q 𝔮.1)))
          (QuotientAddGroup.mk' _ g))))
    = BSD_H1Mu2Of_mk'_Q _ (BSD_T1ShadowCocycle_Q 𝔮 g)
  exact BSD_T1ShadowCocycle_class_indep_Q 𝔮
    (Classical.choose_spec
      (QuotientAddGroup.mk'_surjective
        (AddMonoidHom.range
          (BSD_coboundaryOfE2_Q (BSD_decompGroup_Q 𝔮.1)))
        (QuotientAddGroup.mk' _ g)))

theorem BSD_T1Shadow_zero_Q (𝔮 : BSD_PlaceQ) :
    BSD_T1Shadow_Q 𝔮 0 = 1 := by
  have h0 : (0 : BSD_H1_localE2_Q (BSD_decompGroup_Q 𝔮.1))
      = QuotientAddGroup.mk' _
        (0 : BSD_cocycleSubgroupOfE2_Q
          (BSD_decompGroup_Q 𝔮.1)) :=
    (map_zero (QuotientAddGroup.mk' _)).symm
  rw [h0, BSD_T1Shadow_mk'_Q]
  have hcoc : BSD_T1ShadowCocycle_Q 𝔮 0 = 1 := by
    ext σ
    show ((BSD_signMu2_Q
        ((0 : BSD_cocycleSubgroupOfE2_Q
          (BSD_decompGroup_Q 𝔮.1)).1
          ⟨σ.1, (Subgroup.mem_inf.mp σ.2).2⟩)).1
        : BSD_SchaeferTensor_Q) = 1
    rw [AddSubgroup.coe_zero, Pi.zero_apply]
    exact congrArg (fun u : BSD_mu2Tensor_Q =>
      ((u.1 : BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q))
      BSD_signMu2_one_Q
  rw [hcoc, map_one]

theorem BSD_T1Shadow_add_Q (𝔮 : BSD_PlaceQ)
    (c₁ c₂ : BSD_H1_localE2_Q (BSD_decompGroup_Q 𝔮.1)) :
    BSD_T1Shadow_Q 𝔮 (c₁ + c₂)
      = BSD_T1Shadow_Q 𝔮 c₁ * BSD_T1Shadow_Q 𝔮 c₂ := by
  classical
  obtain ⟨g₁, hg₁⟩ :=
    QuotientAddGroup.mk'_surjective
      (AddMonoidHom.range
        (BSD_coboundaryOfE2_Q (BSD_decompGroup_Q 𝔮.1))) c₁
  obtain ⟨g₂, hg₂⟩ :=
    QuotientAddGroup.mk'_surjective
      (AddMonoidHom.range
        (BSD_coboundaryOfE2_Q (BSD_decompGroup_Q 𝔮.1))) c₂
  have hadd : c₁ + c₂
      = QuotientAddGroup.mk' _ (g₁ + g₂) := by
    rw [← hg₁, ← hg₂]
    exact (map_add _ _ _).symm
  rw [hadd, BSD_T1Shadow_mk'_Q, ← hg₁, BSD_T1Shadow_mk'_Q,
    ← hg₂, BSD_T1Shadow_mk'_Q, BSD_T1ShadowCocycle_add_Q,
    map_mul]


/-! ## Roots and halvings, local forms -/

theorem BSD_rootAct_symm_rootAct_Q
    (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)
    (r : BSD_SchaeferRootSet_Q) :
    BSD_rootAct_Q σ.symm (BSD_rootAct_Q σ r) = r := by
  apply Subtype.ext
  rw [BSD_rootAct_val_Q, BSD_rootAct_val_Q,
    AlgEquiv.symm_apply_apply]

theorem BSD_rootAct_rootAct_symm_Q
    (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)
    (r : BSD_SchaeferRootSet_Q) :
    BSD_rootAct_Q σ (BSD_rootAct_Q σ.symm r) = r := by
  apply Subtype.ext
  rw [BSD_rootAct_val_Q, BSD_rootAct_val_Q,
    AlgEquiv.apply_symm_apply]

/-- The root at `4x(T)` for a nonzero 2-torsion
    point `T`. -/
noncomputable def BSD_rootAt_Q (T : BSD_E2_Q) (hT : T ≠ 0) :
    BSD_SchaeferRootSet_Q :=
  ⟨4 * BSD_pointX_Q T.1, Polynomial.mem_rootSet.mpr
    ⟨BSD_SchaeferCubic_monic_Q.ne_zero,
      (BSD_pointX_mem_E2_iff_Q T).mp hT⟩⟩

theorem BSD_rootAt_val_Q (T : BSD_E2_Q) (hT : T ≠ 0) :
    (BSD_rootAt_Q T hT).1 = 4 * BSD_pointX_Q T.1 :=
  rfl

/-- The chosen halving of a nonzero local
    Kummer-domain point is nonzero. -/
theorem BSD_kummerHalving_ne_zero_local_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (P : BSD_kummerDomain_Q D) (hP : P ≠ 0) :
    BSD_kummerHalving_Q D P ≠ 0 := by
  intro hQ
  have h := BSD_two_smul_kummerHalving_Q D P
  rw [hQ] at h
  simp only [two_nsmul] at h
  exact hP (Subtype.ext h.symm)

open Classical in
/-- The readout components at a non-2-torsion
    point are nonzero: `4x(P)` is not a root. -/
theorem BSD_readoutFun_ne_zero_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (P : BSD_kummerDomain_Q D) (hP2 : 2 • P.1 ≠ 0)
    (r : BSD_SchaeferRootSet_Q) :
    (4 * BSD_pointX_Q P.1 - r.1) ≠ 0 := by
  intro hr
  apply hP2
  apply BSD_two_smul_eq_zero_of_four_mul_pointX_mem_rootSet_Q
    P.1
  have h1 : (4 * BSD_pointX_Q P.1) = r.1 :=
    sub_eq_zero.mp hr
  rw [h1]
  exact r.2

/-- The hfun values at a local halving are nonzero
    wherever the readout component is. -/
theorem BSD_hfun_ne_zero_local_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (P : BSD_kummerDomain_Q D) (hP : P ≠ 0)
    (r : BSD_SchaeferRootSet_Q)
    (hr : (4 * BSD_pointX_Q P.1 - r.1) ≠ 0) :
    BSD_hfun_Q (BSD_kummerHalving_Q D P) r ≠ 0 := by
  intro h0
  apply hr
  rw [← BSD_hfun_sq_local_Q D P hP _
    (BSD_kummerHalving_ne_zero_local_Q D P hP)
    (BSD_two_smul_kummerHalving_Q D P) r, h0]
  simp

/-! ## Unit constructions -/

/-- A unit of the invariant subalgebra from a pair
    of inverse tensors, the first invariant; the
    second is then invariant by uniqueness of
    inverses in `TA`. -/
noncomputable def BSD_unitOfInvPair_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (A A' : BSD_SchaeferTensor_Q) (hAA' : A * A' = 1)
    (hA : ∀ σ : D, BSD_tensorAct_Q σ.1 A = A) :
    (↥(BSD_tensorInvSub_Q D))ˣ where
  val := ⟨A, hA⟩
  inv := ⟨A', by
    intro σ
    have h1 : BSD_tensorAct_Q σ.1 A
        * BSD_tensorAct_Q σ.1 A' = 1 := by
      rw [← map_mul, hAA', map_one]
    rw [hA σ] at h1
    have hunit : IsUnit A :=
      ⟨⟨A, A', hAA', by rw [mul_comm]; exact hAA'⟩, rfl⟩
    have h1' : BSD_tensorAct_Q σ.1 A' * A = 1 := by
      rw [mul_comm]; exact h1
    have hAA'' : A' * A = 1 := by
      rw [mul_comm]; exact hAA'
    exact (hunit.mul_left_inj).mp (h1'.trans hAA''.symm)⟩
  val_inv := by
    apply Subtype.ext
    show A * A' = 1
    exact hAA'
  inv_val := by
    apply Subtype.ext
    show A' * A = 1
    rw [mul_comm]
    exact hAA'

theorem BSD_unitOfInvPair_incl_val_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (A A' : BSD_SchaeferTensor_Q) (hAA' : A * A' = 1)
    (hA : ∀ σ : D, BSD_tensorAct_Q σ.1 A = A) :
    ((BSD_tensorInvIncl_Q D
        (BSD_unitOfInvPair_Q D A A' hAA' hA) :
      BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q) = A :=
  rfl

theorem BSD_unitOfInvPair_incl_inv_val_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (A A' : BSD_SchaeferTensor_Q) (hAA' : A * A' = 1)
    (hA : ∀ σ : D, BSD_tensorAct_Q σ.1 A = A) :
    (((BSD_tensorInvIncl_Q D
        (BSD_unitOfInvPair_Q D A A' hAA' hA))⁻¹ :
      BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q) = A' :=
  rfl

/-- A unit of `TA` from a nowhere-zero split
    function. -/
noncomputable def BSD_unitOfSplitFun_Q
    (f : BSD_SchaeferRootSet_Q → BSD_KbarQ)
    (hf : ∀ r, f r ≠ 0) : BSD_SchaeferTensor_Qˣ where
  val := BSD_tensorSplit_Q.symm f
  inv := BSD_tensorSplit_Q.symm (fun r => (f r)⁻¹)
  val_inv := by
    apply BSD_tensorSplit_Q.injective
    rw [map_mul, AlgEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply, map_one]
    funext r
    rw [Pi.mul_apply, Pi.one_apply, mul_inv_cancel₀ (hf r)]
  inv_val := by
    apply BSD_tensorSplit_Q.injective
    rw [map_mul, AlgEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply, map_one]
    funext r
    rw [Pi.mul_apply, Pi.one_apply, inv_mul_cancel₀ (hf r)]

theorem BSD_unitOfSplitFun_val_Q
    (f : BSD_SchaeferRootSet_Q → BSD_KbarQ)
    (hf : ∀ r, f r ≠ 0) :
    ((BSD_unitOfSplitFun_Q f hf : BSD_SchaeferTensor_Qˣ) :
      BSD_SchaeferTensor_Q) = BSD_tensorSplit_Q.symm f :=
  rfl

theorem BSD_unitOfSplitFun_inv_val_Q
    (f : BSD_SchaeferRootSet_Q → BSD_KbarQ)
    (hf : ∀ r, f r ≠ 0) :
    (((BSD_unitOfSplitFun_Q f hf)⁻¹ :
      BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
      = BSD_tensorSplit_Q.symm (fun r => (f r)⁻¹) :=
  rfl

/-! ## The readout units -/

open Classical in
/-- The generic readout unit: split form
    `r ↦ 4 * pointX P.1 - r.1`, a unit when `P` is
    not 2-torsion. -/
noncomputable def BSD_readoutInvUnitGen_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (P : BSD_kummerDomain_Q D)
    (_hP : P ≠ 0) (hP2 : 2 • P.1 ≠ 0) :
    (↥(BSD_tensorInvSub_Q D))ˣ :=
  BSD_unitOfInvPair_Q D
    (BSD_tensorSplit_Q.symm
      (fun r => 4 * BSD_pointX_Q P.1 - r.1))
    (BSD_tensorSplit_Q.symm
      (fun r => (4 * BSD_pointX_Q P.1 - r.1)⁻¹))
    (by
      apply BSD_tensorSplit_Q.injective
      rw [map_mul, AlgEquiv.apply_symm_apply,
        AlgEquiv.apply_symm_apply, map_one]
      funext r
      rw [Pi.mul_apply, Pi.one_apply,
        mul_inv_cancel₀ (BSD_readoutFun_ne_zero_Q D P hP2 r)])
    (by
      intro σ
      have hfix : BSD_galoisAction_Q σ.1 P.1 = P.1 :=
        (BSD_mem_fixedPoints_Q.mp
          (AddSubgroup.mem_inf.mp P.2).1) σ
      have hpx : σ.1 (BSD_pointX_Q P.1)
          = BSD_pointX_Q P.1 := by
        have h := BSD_pointX_galois_Q σ.1 P.1
        rw [hfix] at h
        exact h.symm
      have hsplitA : BSD_splitHom_Q
          (BSD_tensorSplit_Q.symm
            (fun r => 4 * BSD_pointX_Q P.1 - r.1))
          = (fun r => 4 * BSD_pointX_Q P.1 - r.1) := by
        rw [← BSD_tensorSplit_apply_Q]
        exact AlgEquiv.apply_symm_apply _ _
      have hsplitA' : BSD_tensorSplit_Q
          (BSD_tensorSplit_Q.symm
            (fun r => 4 * BSD_pointX_Q P.1 - r.1))
          = (fun r => 4 * BSD_pointX_Q P.1 - r.1) :=
        AlgEquiv.apply_symm_apply _ _
      apply BSD_tensorSplit_Q.injective
      rw [hsplitA', BSD_tensorSplit_apply_Q,
        BSD_split_intertwine_Q, hsplitA]
      funext r
      show σ.1 (4 * BSD_pointX_Q P.1
          - (BSD_rootAct_Q σ.1.symm r).1)
        = 4 * BSD_pointX_Q P.1 - r.1
      rw [BSD_rootAct_val_Q, map_sub,
        AlgEquiv.apply_symm_apply, map_mul, map_ofNat, hpx])

open Classical in
/-- The generic readout unit, included in `TA`. -/
theorem BSD_readoutInvUnitGen_incl_val_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (P : BSD_kummerDomain_Q D)
    (hP : P ≠ 0) (hP2 : 2 • P.1 ≠ 0) :
    ((BSD_tensorInvIncl_Q D
        (BSD_readoutInvUnitGen_Q D P hP hP2) :
      BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
      = BSD_tensorSplit_Q.symm
        (fun r => 4 * BSD_pointX_Q P.1 - r.1) :=
  rfl

open Classical in
/-- The generic readout unit's inverse, included
    in `TA`. -/
theorem BSD_readoutInvUnitGen_incl_inv_val_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (P : BSD_kummerDomain_Q D)
    (hP : P ≠ 0) (hP2 : 2 • P.1 ≠ 0) :
    (((BSD_tensorInvIncl_Q D
        (BSD_readoutInvUnitGen_Q D P hP hP2))⁻¹ :
      BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
      = BSD_tensorSplit_Q.symm
        (fun r => (4 * BSD_pointX_Q P.1 - r.1)⁻¹) :=
  rfl

open Classical in
/-- The generic readout unit, at the level of split
    components. -/
theorem BSD_tensorSplit_readoutInvUnitGen_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (P : BSD_kummerDomain_Q D)
    (hP : P ≠ 0) (hP2 : 2 • P.1 ≠ 0)
    (r : BSD_SchaeferRootSet_Q) :
    BSD_tensorSplit_Q
        ((BSD_tensorInvIncl_Q D
            (BSD_readoutInvUnitGen_Q D P hP hP2) :
          BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q) r
      = 4 * BSD_pointX_Q P.1 - r.1 := by
  rw [BSD_readoutInvUnitGen_incl_val_Q,
    AlgEquiv.apply_symm_apply]

open Classical in
/-- The generic readout unit's inverse, at the level
    of split components. -/
theorem BSD_tensorSplit_readoutInvUnitGen_inv_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (P : BSD_kummerDomain_Q D)
    (hP : P ≠ 0) (hP2 : 2 • P.1 ≠ 0)
    (r : BSD_SchaeferRootSet_Q) :
    BSD_tensorSplit_Q
        (((BSD_tensorInvIncl_Q D
            (BSD_readoutInvUnitGen_Q D P hP hP2))⁻¹ :
          BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q) r
      = (4 * BSD_pointX_Q P.1 - r.1)⁻¹ := by
  rw [BSD_readoutInvUnitGen_incl_inv_val_Q,
    AlgEquiv.apply_symm_apply]


/-! ## The E[2]-regularized readout -/

open Classical in
theorem BSD_E2_mk_ne_zero_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (P : BSD_kummerDomain_Q D)
    (hP : P ≠ 0) (hP2 : 2 • P.1 = 0) :
    (⟨P.1, BSD_mem_E2_Q.mpr hP2⟩ : BSD_E2_Q) ≠ 0 := by
  intro h
  apply hP
  apply Subtype.ext
  have h2 := congrArg Subtype.val h
  exact h2

open Classical in
/-- The root at `4x(P.1)` for a 2-torsion domain
    point `P`. -/
noncomputable def BSD_rootAtDomain_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (P : BSD_kummerDomain_Q D)
    (hP : P ≠ 0) (hP2 : 2 • P.1 = 0) :
    BSD_SchaeferRootSet_Q :=
  BSD_rootAt_Q ⟨P.1, BSD_mem_E2_Q.mpr hP2⟩
    (BSD_E2_mk_ne_zero_Q D P hP hP2)

open Classical in
theorem BSD_rootAtDomain_val_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (P : BSD_kummerDomain_Q D)
    (hP : P ≠ 0) (hP2 : 2 • P.1 = 0) :
    (BSD_rootAtDomain_Q D P hP hP2).1
      = 4 * BSD_pointX_Q P.1 :=
  BSD_rootAt_val_Q _ _

open Classical in
/-- The regularized readout function at a 2-torsion
    domain point: at the root `r_T` its value is the
    inverse of the product of the other components
    (the classical `f'`-form), so the product of all
    components is `1`. -/
noncomputable def BSD_readoutFunE2_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (P : BSD_kummerDomain_Q D)
    (hP : P ≠ 0) (hP2 : 2 • P.1 = 0) :
    BSD_SchaeferRootSet_Q → BSD_KbarQ :=
  fun r => if r = BSD_rootAtDomain_Q D P hP hP2
    then (∏ r' ∈ Finset.univ \ {BSD_rootAtDomain_Q D P hP hP2},
      (4 * BSD_pointX_Q P.1 - r'.1))⁻¹
    else 4 * BSD_pointX_Q P.1 - r.1

open Classical in
theorem BSD_readoutFunE2_apply_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (P : BSD_kummerDomain_Q D)
    (hP : P ≠ 0) (hP2 : 2 • P.1 = 0)
    (r : BSD_SchaeferRootSet_Q) :
    BSD_readoutFunE2_Q D P hP hP2 r
      = if r = BSD_rootAtDomain_Q D P hP hP2
        then (∏ r' ∈ Finset.univ
            \ {BSD_rootAtDomain_Q D P hP hP2},
          (4 * BSD_pointX_Q P.1 - r'.1))⁻¹
        else 4 * BSD_pointX_Q P.1 - r.1 :=
  rfl

open Classical in
theorem BSD_readoutFunE2_ne_zero_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (P : BSD_kummerDomain_Q D)
    (hP : P ≠ 0) (hP2 : 2 • P.1 = 0)
    (r : BSD_SchaeferRootSet_Q) :
    BSD_readoutFunE2_Q D P hP hP2 r ≠ 0 := by
  classical
  rw [BSD_readoutFunE2_apply_Q]
  by_cases hr : r = BSD_rootAtDomain_Q D P hP hP2
  · rw [if_pos hr]
    apply inv_ne_zero
    apply Finset.prod_ne_zero_iff.mpr
    intro r' hr'
    have hrT : r' ≠ BSD_rootAtDomain_Q D P hP hP2 := by
      have h2 := (Finset.mem_sdiff.mp hr').2
      simpa using h2
    apply sub_ne_zero.mpr
    intro hcon
    apply hrT
    apply Subtype.ext
    rw [BSD_rootAtDomain_val_Q]
    exact hcon.symm
  · rw [if_neg hr]
    apply sub_ne_zero.mpr
    intro hcon
    apply hr
    apply Subtype.ext
    rw [BSD_rootAtDomain_val_Q]
    exact hcon.symm

open Classical in
theorem BSD_readoutFunE2_galois_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (P : BSD_kummerDomain_Q D)
    (hP : P ≠ 0) (hP2 : 2 • P.1 = 0)
    (σ : ↥D) (r : BSD_SchaeferRootSet_Q) :
    σ.1 (BSD_readoutFunE2_Q D P hP hP2
        (BSD_rootAct_Q σ.1.symm r))
      = BSD_readoutFunE2_Q D P hP hP2 r := by
  classical
  have hfix : BSD_galoisAction_Q σ.1 P.1 = P.1 :=
    (BSD_mem_fixedPoints_Q.mp
      (AddSubgroup.mem_inf.mp P.2).1) σ
  have hpx : σ.1 (BSD_pointX_Q P.1)
      = BSD_pointX_Q P.1 := by
    have h := BSD_pointX_galois_Q σ.1 P.1
    rw [hfix] at h
    exact h.symm
  have hmem : σ.1.symm ∈ D := inv_mem σ.2
  have hfix' : BSD_galoisAction_Q σ.1.symm P.1 = P.1 :=
    (BSD_mem_fixedPoints_Q.mp
      (AddSubgroup.mem_inf.mp P.2).1) ⟨σ.1.symm, hmem⟩
  have hpx' : σ.1.symm (BSD_pointX_Q P.1)
      = BSD_pointX_Q P.1 := by
    have h := BSD_pointX_galois_Q σ.1.symm P.1
    rw [hfix'] at h
    exact h.symm
  have hrTfix : ∀ τ : BSD_galoisGroup_Q,
      τ (BSD_pointX_Q P.1) = BSD_pointX_Q P.1 →
      BSD_rootAct_Q τ (BSD_rootAtDomain_Q D P hP hP2)
        = BSD_rootAtDomain_Q D P hP hP2 := by
    intro τ hτ
    apply Subtype.ext
    rw [BSD_rootAct_val_Q, BSD_rootAtDomain_val_Q,
      map_mul, map_ofNat, hτ]
  have hσfix : BSD_rootAct_Q σ.1
      (BSD_rootAtDomain_Q D P hP hP2)
      = BSD_rootAtDomain_Q D P hP hP2 :=
    hrTfix σ.1 hpx
  have hσsfix : BSD_rootAct_Q σ.1.symm
      (BSD_rootAtDomain_Q D P hP hP2)
      = BSD_rootAtDomain_Q D P hP hP2 :=
    hrTfix σ.1.symm hpx'
  have hprod : σ.1 (∏ r' ∈ Finset.univ
        \ {BSD_rootAtDomain_Q D P hP hP2},
        (4 * BSD_pointX_Q P.1 - r'.1))
      = ∏ r' ∈ Finset.univ
        \ {BSD_rootAtDomain_Q D P hP hP2},
        (4 * BSD_pointX_Q P.1 - r'.1) := by
    rw [map_prod]
    apply Finset.prod_bij
      (fun r' _ => BSD_rootAct_Q σ.1 r')
    · intro r' hr'
      have hrT : r' ≠ BSD_rootAtDomain_Q D P hP hP2 := by
        have h2 := (Finset.mem_sdiff.mp hr').2
        simpa using h2
      refine Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, ?_⟩
      rw [Finset.mem_singleton]
      intro hcon
      apply hrT
      have h2 : BSD_rootAct_Q σ.1.symm
            (BSD_rootAct_Q σ.1 r')
          = BSD_rootAct_Q σ.1.symm
            (BSD_rootAtDomain_Q D P hP hP2) :=
        congrArg _ hcon
      rw [BSD_rootAct_symm_rootAct_Q, hσsfix] at h2
      exact h2
    · intro a _ b _ hab
      apply Subtype.ext
      have h2 : σ.1 a.1 = σ.1 b.1 := by
        have h3 := congrArg Subtype.val hab
        rwa [BSD_rootAct_val_Q, BSD_rootAct_val_Q] at h3
      exact σ.1.injective h2
    · intro b hb
      have hbT : b ≠ BSD_rootAtDomain_Q D P hP hP2 := by
        have h2 := (Finset.mem_sdiff.mp hb).2
        simpa using h2
      refine ⟨BSD_rootAct_Q σ.1.symm b, ?_,
        BSD_rootAct_rootAct_symm_Q σ.1 b⟩
      refine Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, ?_⟩
      rw [Finset.mem_singleton]
      intro hcon
      apply hbT
      have h2 : BSD_rootAct_Q σ.1
            (BSD_rootAct_Q σ.1.symm b)
          = BSD_rootAct_Q σ.1
            (BSD_rootAtDomain_Q D P hP hP2) :=
        congrArg _ hcon
      rw [BSD_rootAct_rootAct_symm_Q, hσfix] at h2
      exact h2
    · intro r' _
      rw [BSD_rootAct_val_Q, map_sub, map_mul, map_ofNat,
        hpx]
  by_cases hr : r = BSD_rootAtDomain_Q D P hP hP2
  · have hne : BSD_rootAct_Q σ.1.symm r
        = BSD_rootAtDomain_Q D P hP hP2 := by
      rw [hr]; exact hσsfix
    rw [BSD_readoutFunE2_apply_Q, if_pos hne, map_inv₀,
      hprod, BSD_readoutFunE2_apply_Q, if_pos hr]
  · have hne : BSD_rootAct_Q σ.1.symm r
        ≠ BSD_rootAtDomain_Q D P hP hP2 := by
      intro hcon
      apply hr
      have h2 := BSD_rootAct_rootAct_symm_Q σ.1 r
      rw [hcon, hσfix] at h2
      exact h2.symm
    rw [BSD_readoutFunE2_apply_Q, if_neg hne,
      BSD_readoutFunE2_apply_Q, if_neg hr,
      BSD_rootAct_val_Q, map_sub, AlgEquiv.apply_symm_apply,
      map_mul, map_ofNat, hpx]

open Classical in
/-- The E[2]-regularized readout unit. -/
noncomputable def BSD_readoutInvUnitE2_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (P : BSD_kummerDomain_Q D)
    (hP : P ≠ 0) (hP2 : 2 • P.1 = 0) :
    (↥(BSD_tensorInvSub_Q D))ˣ :=
  BSD_unitOfInvPair_Q D
    (BSD_tensorSplit_Q.symm (BSD_readoutFunE2_Q D P hP hP2))
    (BSD_tensorSplit_Q.symm
      (fun r => (BSD_readoutFunE2_Q D P hP hP2 r)⁻¹))
    (by
      apply BSD_tensorSplit_Q.injective
      rw [map_mul, AlgEquiv.apply_symm_apply,
        AlgEquiv.apply_symm_apply, map_one]
      funext r
      rw [Pi.mul_apply, Pi.one_apply,
        mul_inv_cancel₀
          (BSD_readoutFunE2_ne_zero_Q D P hP hP2 r)])
    (by
      intro σ
      have hsplitA : BSD_splitHom_Q
          (BSD_tensorSplit_Q.symm
            (BSD_readoutFunE2_Q D P hP hP2))
          = BSD_readoutFunE2_Q D P hP hP2 := by
        rw [← BSD_tensorSplit_apply_Q]
        exact AlgEquiv.apply_symm_apply _ _
      have hsplitA' : BSD_tensorSplit_Q
          (BSD_tensorSplit_Q.symm
            (BSD_readoutFunE2_Q D P hP hP2))
          = BSD_readoutFunE2_Q D P hP hP2 :=
        AlgEquiv.apply_symm_apply _ _
      apply BSD_tensorSplit_Q.injective
      rw [hsplitA', BSD_tensorSplit_apply_Q,
        BSD_split_intertwine_Q, hsplitA]
      funext r
      show σ.1 (BSD_readoutFunE2_Q D P hP hP2
          (BSD_rootAct_Q σ.1.symm r))
        = BSD_readoutFunE2_Q D P hP hP2 r
      exact BSD_readoutFunE2_galois_Q D P hP hP2 σ r)

open Classical in
theorem BSD_readoutInvUnitE2_incl_val_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (P : BSD_kummerDomain_Q D)
    (hP : P ≠ 0) (hP2 : 2 • P.1 = 0) :
    ((BSD_tensorInvIncl_Q D
        (BSD_readoutInvUnitE2_Q D P hP hP2) :
      BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
      = BSD_tensorSplit_Q.symm
        (BSD_readoutFunE2_Q D P hP hP2) :=
  rfl

open Classical in
theorem BSD_readoutInvUnitE2_incl_inv_val_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (P : BSD_kummerDomain_Q D)
    (hP : P ≠ 0) (hP2 : 2 • P.1 = 0) :
    (((BSD_tensorInvIncl_Q D
        (BSD_readoutInvUnitE2_Q D P hP hP2))⁻¹ :
      BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
      = BSD_tensorSplit_Q.symm
        (fun r => (BSD_readoutFunE2_Q D P hP hP2 r)⁻¹) :=
  rfl

open Classical in
theorem BSD_tensorSplit_readoutInvUnitE2_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (P : BSD_kummerDomain_Q D)
    (hP : P ≠ 0) (hP2 : 2 • P.1 = 0)
    (r : BSD_SchaeferRootSet_Q) :
    BSD_tensorSplit_Q
        ((BSD_tensorInvIncl_Q D
            (BSD_readoutInvUnitE2_Q D P hP hP2) :
          BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q) r
      = BSD_readoutFunE2_Q D P hP hP2 r := by
  rw [BSD_readoutInvUnitE2_incl_val_Q,
    AlgEquiv.apply_symm_apply]

open Classical in
theorem BSD_tensorSplit_readoutInvUnitE2_inv_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (P : BSD_kummerDomain_Q D)
    (hP : P ≠ 0) (hP2 : 2 • P.1 = 0)
    (r : BSD_SchaeferRootSet_Q) :
    BSD_tensorSplit_Q
        (((BSD_tensorInvIncl_Q D
            (BSD_readoutInvUnitE2_Q D P hP hP2))⁻¹ :
          BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q) r
      = (BSD_readoutFunE2_Q D P hP hP2 r)⁻¹ := by
  rw [BSD_readoutInvUnitE2_incl_inv_val_Q,
    AlgEquiv.apply_symm_apply]

/-! ## The unified readout unit -/

open Classical in
/-- **The readout unit at a place** `𝔮`: the unit of
    the invariant subalgebra at
    `D = BSD_decompGroup_Q 𝔮.1` whose split form is
    the readout `4 * pointX P.1 - r.1`, regularized at
    2-torsion points by the `f'`-form. It is `1` at
    the zero point. -/
noncomputable def BSD_readoutInvUnit_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1)) :
    (↥(BSD_tensorInvSub_Q (BSD_decompGroup_Q 𝔮.1)))ˣ :=
  if hP : P = 0 then 1
  else if h2 : 2 • P.1 = 0 then
    BSD_readoutInvUnitE2_Q _ P hP h2
  else BSD_readoutInvUnitGen_Q _ P hP h2

theorem BSD_readoutInvUnit_of_zero_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (h : P = 0) :
    BSD_readoutInvUnit_Q 𝔮 P = 1 := by
  rw [BSD_readoutInvUnit_Q, dif_pos h]

open Classical in
theorem BSD_readoutInvUnit_of_E2_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP : P ≠ 0) (h2 : 2 • P.1 = 0) :
    BSD_readoutInvUnit_Q 𝔮 P
      = BSD_readoutInvUnitE2_Q _ P hP h2 := by
  rw [BSD_readoutInvUnit_Q, dif_neg hP, dif_pos h2]

open Classical in
theorem BSD_readoutInvUnit_of_gen_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP : P ≠ 0) (h2 : 2 • P.1 ≠ 0) :
    BSD_readoutInvUnit_Q 𝔮 P
      = BSD_readoutInvUnitGen_Q _ P hP h2 := by
  rw [BSD_readoutInvUnit_Q, dif_neg hP, dif_neg h2]


/-! ## The β units and the component identity -/

/-- The hfun Galois transport, local form (the
    computation of `BSD_beta_component_Q`, at an
    arbitrary point and automorphism). -/
theorem BSD_hfun_galois_local_Q
    (Q : BSD_E143Points BSD_KbarQ)
    (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)
    (r : BSD_SchaeferRootSet_Q) :
    σ (BSD_hfun_Q Q (BSD_rootAct_Q σ.symm r))
      = BSD_hfun_Q (BSD_galoisAction_Q σ Q) r := by
  simp only [BSD_hfun_Q, BSD_rootAct_val_Q,
    AlgEquiv.apply_symm_apply, map_div₀, map_mul,
    map_add, map_sub, map_pow, map_one, map_neg,
    map_ofNat, ← BSD_pointX_galois_Q,
    ← BSD_pointY_galois_Q]

open Classical in
/-- The component identity: at a `Fix ⊓ D` element
    `σ`, the ratio of the hfun values at the
    transported halving is the sign vector of the
    Kummer cocycle. This is the multiplicative form
    of (MISSING-2), `BSD_hfun_ratio_local_Q`,
    composed at the component. -/
theorem BSD_hfun_ratio_component_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (P : BSD_kummerDomain_Q D) (hP : P ≠ 0)
    (σ : ↥(BSD_FixSubgroup_Q ⊓ D))
    (r : BSD_SchaeferRootSet_Q)
    (hbfun0 : BSD_hfun_Q (BSD_kummerHalving_Q D P) r
      ≠ 0) :
    BSD_hfun_Q (BSD_galoisAction_Q σ.1
        (BSD_kummerHalving_Q D P)) r
      * (BSD_hfun_Q (BSD_kummerHalving_Q D P) r)⁻¹
    = BSD_signVec_Q ((BSD_kummerCocycle_Q D P).1
        ⟨σ.1, (Subgroup.mem_inf.mp σ.2).2⟩) r := by
  have hfix : BSD_galoisAction_Q σ.1 P.1 = P.1 :=
    (BSD_mem_fixedPoints_Q.mp
      (AddSubgroup.mem_inf.mp P.2).1)
      ⟨σ.1, (Subgroup.mem_inf.mp σ.2).2⟩
  have hS2 : 2 • BSD_galoisAction_Q σ.1
        (BSD_kummerHalving_Q D P) = P.1 := by
    rw [← hfix, ← BSD_two_smul_kummerHalving_Q D P]
    exact (map_nsmul _ _ _).symm
  have hS0 : BSD_galoisAction_Q σ.1
        (BSD_kummerHalving_Q D P) ≠ 0 := by
    intro hS
    apply hP
    apply Subtype.ext
    have h4 : (2 : ℕ) • (0 : BSD_E143Points BSD_KbarQ)
        = 0 := by simp
    rw [hS, h4] at hS2
    exact hS2.symm
  have hr := BSD_hfun_ratio_local_Q D P hP
    (BSD_kummerHalving_Q D P)
    (BSD_galoisAction_Q σ.1 (BSD_kummerHalving_Q D P))
    (BSD_kummerHalving_ne_zero_local_Q D P hP) hS0
    (BSD_two_smul_kummerHalving_Q D P) hS2
    ((BSD_kummerCocycle_Q D P).1
      ⟨σ.1, (Subgroup.mem_inf.mp σ.2).2⟩)
    (BSD_kummerCocycle_Q_apply D P
      ⟨σ.1, (Subgroup.mem_inf.mp σ.2).2⟩) r hbfun0
  rw [div_eq_iff hbfun0] at hr
  rw [hr, mul_assoc, mul_inv_cancel₀ hbfun0, mul_one]

open Classical in
/-- The generic β unit: split form the hfun values
    at the chosen halving. -/
noncomputable def BSD_betaUnitGen_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (P : BSD_kummerDomain_Q D)
    (hP : P ≠ 0) (hP2 : 2 • P.1 ≠ 0) :
    BSD_SchaeferTensor_Qˣ :=
  BSD_unitOfSplitFun_Q
    (fun r => BSD_hfun_Q (BSD_kummerHalving_Q D P) r)
    (fun r => BSD_hfun_ne_zero_local_Q D P hP r
      (BSD_readoutFun_ne_zero_Q D P hP2 r))

open Classical in
/-- The generic β is a square root of the generic
    readout unit (through its inclusion in `TA`). -/
theorem BSD_betaUnitGen_sq_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (P : BSD_kummerDomain_Q D)
    (hP : P ≠ 0) (hP2 : 2 • P.1 ≠ 0) :
    (BSD_betaUnitGen_Q D P hP hP2) ^ 2
      = BSD_tensorInvIncl_Q D
        (BSD_readoutInvUnitGen_Q D P hP hP2) := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,
    BSD_readoutInvUnitGen_incl_val_Q]
  show (BSD_tensorSplit_Q.symm
      (fun r => BSD_hfun_Q
        (BSD_kummerHalving_Q D P) r)) ^ 2
    = BSD_tensorSplit_Q.symm
      (fun r => 4 * BSD_pointX_Q P.1 - r.1)
  apply BSD_tensorSplit_Q.injective
  rw [map_pow, AlgEquiv.apply_symm_apply,
    AlgEquiv.apply_symm_apply]
  funext r
  rw [Pi.pow_apply]
  exact BSD_hfun_sq_local_Q D P hP _
    (BSD_kummerHalving_ne_zero_local_Q D P hP)
    (BSD_two_smul_kummerHalving_Q D P) r

open Classical in
/-- **The generic component identity**: the coboundary
    of the generic β at a `Fix ⊓ D` element is the
    sign unit of the Kummer cocycle. -/
theorem BSD_beta_component_local_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (P : BSD_kummerDomain_Q D)
    (hP : P ≠ 0) (hP2 : 2 • P.1 ≠ 0)
    (σ : ↥(BSD_FixSubgroup_Q ⊓ D)) :
    BSD_tensorActUnits_Q σ.1
        (BSD_betaUnitGen_Q D P hP hP2)
      * (BSD_betaUnitGen_Q D P hP hP2)⁻¹
      = BSD_signUnit_Q ((BSD_kummerCocycle_Q D P).1
          ⟨σ.1, (Subgroup.mem_inf.mp σ.2).2⟩) := by
  have hsplitβ : BSD_splitHom_Q
      (BSD_tensorSplit_Q.symm
        (fun r => BSD_hfun_Q
          (BSD_kummerHalving_Q D P) r))
      = (fun r => BSD_hfun_Q
          (BSD_kummerHalving_Q D P) r) := by
    rw [← BSD_tensorSplit_apply_Q]
    exact AlgEquiv.apply_symm_apply _ _
  have hsplitβinv : BSD_splitHom_Q
      (BSD_tensorSplit_Q.symm
        (fun r => (BSD_hfun_Q
          (BSD_kummerHalving_Q D P) r)⁻¹))
      = (fun r => (BSD_hfun_Q
          (BSD_kummerHalving_Q D P) r)⁻¹) := by
    rw [← BSD_tensorSplit_apply_Q]
    exact AlgEquiv.apply_symm_apply _ _
  apply Units.ext
  show BSD_tensorAct_Q σ.1
      (BSD_tensorSplit_Q.symm
        (fun r => BSD_hfun_Q
          (BSD_kummerHalving_Q D P) r))
    * (BSD_tensorSplit_Q.symm
        (fun r => (BSD_hfun_Q
          (BSD_kummerHalving_Q D P) r)⁻¹))
    = BSD_signElem_Q ((BSD_kummerCocycle_Q D P).1
        ⟨σ.1, (Subgroup.mem_inf.mp σ.2).2⟩)
  apply BSD_tensorSplit_Q.injective
  rw [map_mul, BSD_tensorSplit_apply_Q,
    BSD_split_intertwine_Q, hsplitβ,
    BSD_tensorSplit_apply_Q, hsplitβinv,
    BSD_tensorSplit_signElem_Q]
  funext r
  rw [Pi.mul_apply, BSD_piAct_Q,
    BSD_hfun_galois_local_Q]
  exact BSD_hfun_ratio_component_Q D P hP σ r
    (BSD_hfun_ne_zero_local_Q D P hP r
      (BSD_readoutFun_ne_zero_Q D P hP2 r))

open Classical in
/-- The domain root at a 2-torsion point is fixed by
    any automorphism fixing `pointX P.1`. -/
theorem BSD_rootAtDomain_galois_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (P : BSD_kummerDomain_Q D)
    (hP : P ≠ 0) (hP2 : 2 • P.1 = 0)
    (τ : BSD_galoisGroup_Q)
    (hτ : τ (BSD_pointX_Q P.1) = BSD_pointX_Q P.1) :
    BSD_rootAct_Q τ (BSD_rootAtDomain_Q D P hP hP2)
      = BSD_rootAtDomain_Q D P hP hP2 := by
  apply Subtype.ext
  rw [BSD_rootAct_val_Q, BSD_rootAtDomain_val_Q,
    map_mul, map_ofNat, hτ]


open Classical in
/-- The E[2]-regularized β function: at the root
    `r_T` its value is the inverse of the product of
    the hfun values at the other roots. -/
noncomputable def BSD_betaFunE2_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (P : BSD_kummerDomain_Q D)
    (hP : P ≠ 0) (hP2 : 2 • P.1 = 0) :
    BSD_SchaeferRootSet_Q → BSD_KbarQ :=
  fun r => if r = BSD_rootAtDomain_Q D P hP hP2
    then (∏ r' ∈ Finset.univ \ {BSD_rootAtDomain_Q D P hP hP2},
      BSD_hfun_Q (BSD_kummerHalving_Q D P) r')⁻¹
    else BSD_hfun_Q (BSD_kummerHalving_Q D P) r

open Classical in
theorem BSD_betaFunE2_apply_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (P : BSD_kummerDomain_Q D)
    (hP : P ≠ 0) (hP2 : 2 • P.1 = 0)
    (r : BSD_SchaeferRootSet_Q) :
    BSD_betaFunE2_Q D P hP hP2 r
      = if r = BSD_rootAtDomain_Q D P hP hP2
        then (∏ r' ∈ Finset.univ
            \ {BSD_rootAtDomain_Q D P hP hP2},
          BSD_hfun_Q (BSD_kummerHalving_Q D P) r')⁻¹
        else BSD_hfun_Q (BSD_kummerHalving_Q D P) r :=
  rfl

open Classical in
theorem BSD_betaFunE2_ne_zero_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (P : BSD_kummerDomain_Q D)
    (hP : P ≠ 0) (hP2 : 2 • P.1 = 0)
    (r : BSD_SchaeferRootSet_Q) :
    BSD_betaFunE2_Q D P hP hP2 r ≠ 0 := by
  classical
  rw [BSD_betaFunE2_apply_Q]
  by_cases hr : r = BSD_rootAtDomain_Q D P hP hP2
  · rw [if_pos hr]
    apply inv_ne_zero
    apply Finset.prod_ne_zero_iff.mpr
    intro r' hr'
    have hrT : r' ≠ BSD_rootAtDomain_Q D P hP hP2 := by
      have h2 := (Finset.mem_sdiff.mp hr').2
      simpa using h2
    apply BSD_hfun_ne_zero_local_Q D P hP r'
    apply sub_ne_zero.mpr
    intro hcon
    apply hrT
    apply Subtype.ext
    rw [BSD_rootAtDomain_val_Q]
    exact hcon.symm
  · rw [if_neg hr]
    apply BSD_hfun_ne_zero_local_Q D P hP r
    apply sub_ne_zero.mpr
    intro hcon
    apply hr
    apply Subtype.ext
    rw [BSD_rootAtDomain_val_Q]
    exact hcon.symm

open Classical in
/-- The E[2]-regularized β unit. -/
noncomputable def BSD_betaUnitE2_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (P : BSD_kummerDomain_Q D)
    (hP : P ≠ 0) (hP2 : 2 • P.1 = 0) :
    BSD_SchaeferTensor_Qˣ :=
  BSD_unitOfSplitFun_Q (BSD_betaFunE2_Q D P hP hP2)
    (BSD_betaFunE2_ne_zero_Q D P hP hP2)

open Classical in
/-- The E[2] β is a square root of the regularized
    readout unit: at the root `r_T` both sides are
    the inverse product, by `BSD_signVec_prod_Q`'s
    finite shadow — here directly, since the hfun
    squares are the readout components. -/
theorem BSD_betaUnitE2_sq_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (P : BSD_kummerDomain_Q D)
    (hP : P ≠ 0) (hP2 : 2 • P.1 = 0) :
    (BSD_betaUnitE2_Q D P hP hP2) ^ 2
      = BSD_tensorInvIncl_Q D
        (BSD_readoutInvUnitE2_Q D P hP hP2) := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,
    BSD_readoutInvUnitE2_incl_val_Q]
  show (BSD_tensorSplit_Q.symm
      (BSD_betaFunE2_Q D P hP hP2)) ^ 2
    = BSD_tensorSplit_Q.symm
      (BSD_readoutFunE2_Q D P hP hP2)
  apply BSD_tensorSplit_Q.injective
  rw [map_pow, AlgEquiv.apply_symm_apply,
    AlgEquiv.apply_symm_apply]
  funext r
  rw [Pi.pow_apply, BSD_betaFunE2_apply_Q,
    BSD_readoutFunE2_apply_Q]
  by_cases hr : r = BSD_rootAtDomain_Q D P hP hP2
  · rw [if_pos hr, if_pos hr, inv_pow,
      ← Finset.prod_pow]
    congr 1
    apply Finset.prod_congr rfl
    intro r' _
    exact BSD_hfun_sq_local_Q D P hP _
      (BSD_kummerHalving_ne_zero_local_Q D P hP)
      (BSD_two_smul_kummerHalving_Q D P) r'
  · rw [if_neg hr, if_neg hr]
    exact BSD_hfun_sq_local_Q D P hP _
      (BSD_kummerHalving_ne_zero_local_Q D P hP)
      (BSD_two_smul_kummerHalving_Q D P) r

open Classical in
/-- **The E[2] component identity**: the coboundary
    of the regularized β at a `Fix ⊓ D` element is
    the sign unit of the Kummer cocycle. At the root
    `r_T` the identity is the product identity
    `BSD_signVec_prod_Q`: the sign vector has product
    `1`, so the missing component is forced. -/
theorem BSD_beta_component_local_E2_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (P : BSD_kummerDomain_Q D)
    (hP : P ≠ 0) (hP2 : 2 • P.1 = 0)
    (σ : ↥(BSD_FixSubgroup_Q ⊓ D)) :
    BSD_tensorActUnits_Q σ.1
        (BSD_betaUnitE2_Q D P hP hP2)
      * (BSD_betaUnitE2_Q D P hP hP2)⁻¹
      = BSD_signUnit_Q ((BSD_kummerCocycle_Q D P).1
          ⟨σ.1, (Subgroup.mem_inf.mp σ.2).2⟩) := by
  classical
  have hfixD : BSD_galoisAction_Q σ.1 P.1 = P.1 :=
    (BSD_mem_fixedPoints_Q.mp
      (AddSubgroup.mem_inf.mp P.2).1)
      ⟨σ.1, (Subgroup.mem_inf.mp σ.2).2⟩
  have hpx : σ.1 (BSD_pointX_Q P.1)
      = BSD_pointX_Q P.1 := by
    have h := BSD_pointX_galois_Q σ.1 P.1
    rw [hfixD] at h
    exact h.symm
  have hfixDs : BSD_galoisAction_Q σ.1.symm P.1
      = P.1 :=
    (BSD_mem_fixedPoints_Q.mp
      (AddSubgroup.mem_inf.mp P.2).1)
      ⟨σ.1.symm, inv_mem (Subgroup.mem_inf.mp σ.2).2⟩
  have hpxs : σ.1.symm (BSD_pointX_Q P.1)
      = BSD_pointX_Q P.1 := by
    have h := BSD_pointX_galois_Q σ.1.symm P.1
    rw [hfixDs] at h
    exact h.symm
  have hσfix : BSD_rootAct_Q σ.1
      (BSD_rootAtDomain_Q D P hP hP2)
      = BSD_rootAtDomain_Q D P hP hP2 :=
    BSD_rootAtDomain_galois_Q D P hP hP2 σ.1 hpx
  have hσsfix : BSD_rootAct_Q σ.1.symm
      (BSD_rootAtDomain_Q D P hP hP2)
      = BSD_rootAtDomain_Q D P hP hP2 :=
    BSD_rootAtDomain_galois_Q D P hP hP2 σ.1.symm hpxs
  have hsplitβ : BSD_splitHom_Q
      (BSD_tensorSplit_Q.symm
        (BSD_betaFunE2_Q D P hP hP2))
      = BSD_betaFunE2_Q D P hP hP2 := by
    rw [← BSD_tensorSplit_apply_Q]
    exact AlgEquiv.apply_symm_apply _ _
  have hsplitβinv : BSD_splitHom_Q
      (BSD_tensorSplit_Q.symm
        (fun r => (BSD_betaFunE2_Q D P hP hP2 r)⁻¹))
      = (fun r => (BSD_betaFunE2_Q D P hP hP2 r)⁻¹) := by
    rw [← BSD_tensorSplit_apply_Q]
    exact AlgEquiv.apply_symm_apply _ _
  apply Units.ext
  show BSD_tensorAct_Q σ.1
      (BSD_tensorSplit_Q.symm
        (BSD_betaFunE2_Q D P hP hP2))
    * (BSD_tensorSplit_Q.symm
        (fun r => (BSD_betaFunE2_Q D P hP hP2 r)⁻¹))
    = BSD_signElem_Q ((BSD_kummerCocycle_Q D P).1
        ⟨σ.1, (Subgroup.mem_inf.mp σ.2).2⟩)
  apply BSD_tensorSplit_Q.injective
  rw [map_mul, BSD_tensorSplit_apply_Q,
    BSD_split_intertwine_Q, hsplitβ,
    BSD_tensorSplit_apply_Q, hsplitβinv,
    BSD_tensorSplit_signElem_Q]
  funext r
  rw [Pi.mul_apply, BSD_piAct_Q]
  simp only [BSD_betaFunE2_apply_Q]
  by_cases hr : r = BSD_rootAtDomain_Q D P hP hP2
  · have hne : BSD_rootAct_Q σ.1.symm r
        = BSD_rootAtDomain_Q D P hP hP2 := by
      rw [hr]; exact hσsfix
    rw [if_pos hne, if_pos hr, map_inv₀, inv_inv]
    have hprodQ0 : (∏ r' ∈ Finset.univ
        \ {BSD_rootAtDomain_Q D P hP hP2},
        BSD_hfun_Q (BSD_kummerHalving_Q D P) r') ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro r' hr'
      have hrT : r' ≠ BSD_rootAtDomain_Q D P hP hP2 := by
        have h2 := (Finset.mem_sdiff.mp hr').2
        simpa using h2
      apply BSD_hfun_ne_zero_local_Q D P hP r'
      apply sub_ne_zero.mpr
      intro hcon
      apply hrT
      apply Subtype.ext
      rw [BSD_rootAtDomain_val_Q]
      exact hcon.symm
    have hprod : σ.1 (∏ r' ∈ Finset.univ
          \ {BSD_rootAtDomain_Q D P hP hP2},
          BSD_hfun_Q (BSD_kummerHalving_Q D P) r')
        = ∏ r' ∈ Finset.univ
          \ {BSD_rootAtDomain_Q D P hP hP2},
          (BSD_hfun_Q (BSD_kummerHalving_Q D P) r'
            * BSD_signVec_Q ((BSD_kummerCocycle_Q D P).1
                ⟨σ.1, (Subgroup.mem_inf.mp σ.2).2⟩) r') := by
      rw [map_prod]
      apply Finset.prod_bij
        (fun r' _ => BSD_rootAct_Q σ.1 r')
      · intro r' hr'
        have hrT : r' ≠ BSD_rootAtDomain_Q D P hP hP2 := by
          have h2 := (Finset.mem_sdiff.mp hr').2
          simpa using h2
        refine Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, ?_⟩
        rw [Finset.mem_singleton]
        intro hcon
        apply hrT
        have h2 : BSD_rootAct_Q σ.1.symm
              (BSD_rootAct_Q σ.1 r')
            = BSD_rootAct_Q σ.1.symm
              (BSD_rootAtDomain_Q D P hP hP2) :=
          congrArg _ hcon
        rw [BSD_rootAct_symm_rootAct_Q, hσsfix] at h2
        exact h2
      · intro a _ b _ hab
        apply Subtype.ext
        have h2 : σ.1 a.1 = σ.1 b.1 := by
          have h3 := congrArg Subtype.val hab
          rwa [BSD_rootAct_val_Q, BSD_rootAct_val_Q]
            at h3
        exact σ.1.injective h2
      · intro b hb
        have hbT : b ≠ BSD_rootAtDomain_Q D P hP hP2 := by
          have h2 := (Finset.mem_sdiff.mp hb).2
          simpa using h2
        refine ⟨BSD_rootAct_Q σ.1.symm b, ?_,
          BSD_rootAct_rootAct_symm_Q σ.1 b⟩
        refine Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, ?_⟩
        rw [Finset.mem_singleton]
        intro hcon
        apply hbT
        have h2 : BSD_rootAct_Q σ.1
              (BSD_rootAct_Q σ.1.symm b)
            = BSD_rootAct_Q σ.1
              (BSD_rootAtDomain_Q D P hP hP2) :=
          congrArg _ hcon
        rw [BSD_rootAct_rootAct_symm_Q, hσfix] at h2
        exact h2
      · intro r' hr'
        have hrT : BSD_rootAct_Q σ.1 r'
            ≠ BSD_rootAtDomain_Q D P hP hP2 := by
          have hrT' : r' ≠ BSD_rootAtDomain_Q D P hP hP2 := by
            have h2 := (Finset.mem_sdiff.mp hr').2
            simpa using h2
          intro hcon
          apply hrT'
          have h2 : BSD_rootAct_Q σ.1.symm
                (BSD_rootAct_Q σ.1 r')
              = BSD_rootAct_Q σ.1.symm
                (BSD_rootAtDomain_Q D P hP hP2) :=
            congrArg _ hcon
          rw [BSD_rootAct_symm_rootAct_Q, hσsfix] at h2
          exact h2
        have hr'0 : BSD_hfun_Q (BSD_kummerHalving_Q D P)
            (BSD_rootAct_Q σ.1 r') ≠ 0 := by
          apply BSD_hfun_ne_zero_local_Q D P hP
          rw [BSD_rootAct_val_Q]
          apply sub_ne_zero.mpr
          intro hcon
          apply hrT
          apply Subtype.ext
          rw [BSD_rootAtDomain_val_Q, BSD_rootAct_val_Q]
          exact hcon.symm
        have h1 : σ.1 (BSD_hfun_Q
              (BSD_kummerHalving_Q D P) r')
            = BSD_hfun_Q (BSD_galoisAction_Q σ.1
                (BSD_kummerHalving_Q D P))
              (BSD_rootAct_Q σ.1 r') := by
          have h := BSD_hfun_galois_local_Q
            (BSD_kummerHalving_Q D P) σ.1
            (BSD_rootAct_Q σ.1 r')
          rwa [BSD_rootAct_symm_rootAct_Q] at h
        have h2 : BSD_hfun_Q (BSD_galoisAction_Q σ.1
                (BSD_kummerHalving_Q D P))
              (BSD_rootAct_Q σ.1 r')
            = BSD_hfun_Q (BSD_kummerHalving_Q D P)
                (BSD_rootAct_Q σ.1 r')
              * BSD_signVec_Q
                ((BSD_kummerCocycle_Q D P).1
                  ⟨σ.1, (Subgroup.mem_inf.mp σ.2).2⟩)
                (BSD_rootAct_Q σ.1 r') := by
          have hrc := BSD_hfun_ratio_component_Q D P hP
            σ (BSD_rootAct_Q σ.1 r') hr'0
          rw [← hrc, mul_comm
            (BSD_hfun_Q (BSD_kummerHalving_Q D P)
              (BSD_rootAct_Q σ.1 r'))
            (BSD_hfun_Q (BSD_galoisAction_Q σ.1
                (BSD_kummerHalving_Q D P))
              (BSD_rootAct_Q σ.1 r')
              * (BSD_hfun_Q (BSD_kummerHalving_Q D P)
                  (BSD_rootAct_Q σ.1 r'))⁻¹),
            mul_assoc, inv_mul_cancel₀ hr'0, mul_one]
        rw [h1, h2]
    rw [hprod, Finset.prod_mul_distrib, mul_inv_rev,
      mul_assoc, inv_mul_cancel₀ hprodQ0, mul_one]
    have hsplit : BSD_signVec_Q
          ((BSD_kummerCocycle_Q D P).1
            ⟨σ.1, (Subgroup.mem_inf.mp σ.2).2⟩)
          (BSD_rootAtDomain_Q D P hP hP2)
        * ∏ r' ∈ Finset.univ \ {BSD_rootAtDomain_Q D P hP hP2},
          BSD_signVec_Q ((BSD_kummerCocycle_Q D P).1
            ⟨σ.1, (Subgroup.mem_inf.mp σ.2).2⟩) r' = 1 := by
      rw [Finset.sdiff_singleton_eq_erase,
        Finset.mul_prod_erase Finset.univ _
          (Finset.mem_univ (BSD_rootAtDomain_Q D P hP hP2))]
      exact BSD_signVec_prod_Q _
    rw [eq_inv_of_mul_eq_one_right hsplit, inv_inv, ← hr]
  · have hne : BSD_rootAct_Q σ.1.symm r
        ≠ BSD_rootAtDomain_Q D P hP hP2 := by
      intro hcon
      apply hr
      have h2 := BSD_rootAct_rootAct_symm_Q σ.1 r
      rw [hcon, hσfix] at h2
      exact h2.symm
    rw [if_neg hne, if_neg hr, BSD_hfun_galois_local_Q]
    apply BSD_hfun_ratio_component_Q D P hP σ r
    apply BSD_hfun_ne_zero_local_Q D P hP r
    apply sub_ne_zero.mpr
    intro hcon
    apply hr
    apply Subtype.ext
    rw [BSD_rootAtDomain_val_Q]
    exact hcon.symm

/-! ## The compatibility theorem -/

/-- **(D6) T1-compatibility for local points** — the
    compositum-δ brick's headline. For a place `𝔮` and
    a local Kummer-domain point `P` at
    `D = BSD_decompGroup_Q 𝔮.1`, the invariant-subalgebra
    Kummer class of the readout unit at `P` (Brick 1's
    `BSD_kummerDeltaInv_Q` at `Fix ⊓ D ≤ D`) is the
    T1-shadow of the Kummer class of `P`: the sign
    cocycle of the transported halving, read at
    `Fix ⊓ D`. This is the exact identity S-G4's
    (MISSING-3) and S-G5's link 2 consume, in the
    model's types. -/
theorem BSD_kummerDeltaInv_T1Shadow_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1)) :
    BSD_kummerDeltaInv_Q (inf_le_right :
        BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1
          ≤ BSD_decompGroup_Q 𝔮.1)
        (BSD_classOfInv_Q _ (BSD_readoutInvUnit_Q 𝔮 P))
      = BSD_T1Shadow_Q 𝔮 (BSD_kummerClass_Q _ P) := by
  classical
  by_cases hP : P = 0
  · subst hP
    rw [BSD_readoutInvUnit_of_zero_Q 𝔮 _ rfl,
      BSD_kummerDeltaInv_apply_Q, map_one,
      BSD_kummerClass_Q_zero, BSD_T1Shadow_zero_Q]
  · by_cases h2 : 2 • P.1 = 0
    · rw [BSD_readoutInvUnit_of_E2_Q 𝔮 P hP h2]
      have hk : BSD_kummerClass_Q (BSD_decompGroup_Q 𝔮.1) P
          = QuotientAddGroup.mk' _
            (BSD_kummerCocycle_Q _ P) := rfl
      rw [hk, BSD_kummerDeltaInv_of_root_Q
        (inf_le_right :
          BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1
            ≤ BSD_decompGroup_Q 𝔮.1) _
        (BSD_betaUnitE2_Q _ P hP h2)
        (BSD_betaUnitE2_sq_Q _ P hP h2),
        BSD_T1Shadow_mk'_Q]
      have hcoc : BSD_tensorKummerCocycleInvOf_Q
            (inf_le_right :
              BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1
                ≤ BSD_decompGroup_Q 𝔮.1)
            (BSD_readoutInvUnitE2_Q _ P hP h2)
            (BSD_betaUnitE2_Q _ P hP h2)
            (BSD_betaUnitE2_sq_Q _ P hP h2)
          = BSD_T1ShadowCocycle_Q 𝔮
            (BSD_kummerCocycle_Q _ P) := by
        ext σ
        show ((BSD_tensorActUnits_Q σ.1
              (BSD_betaUnitE2_Q _ P hP h2)
            * (BSD_betaUnitE2_Q _ P hP h2)⁻¹ :
            BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
          = ((BSD_signUnit_Q ((BSD_kummerCocycle_Q _ P).1
              ⟨σ.1, (Subgroup.mem_inf.mp σ.2).2⟩) :
            BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
        rw [BSD_beta_component_local_E2_Q]
      rw [hcoc]
    · rw [BSD_readoutInvUnit_of_gen_Q 𝔮 P hP h2]
      have hk : BSD_kummerClass_Q (BSD_decompGroup_Q 𝔮.1) P
          = QuotientAddGroup.mk' _
            (BSD_kummerCocycle_Q _ P) := rfl
      rw [hk, BSD_kummerDeltaInv_of_root_Q
        (inf_le_right :
          BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1
            ≤ BSD_decompGroup_Q 𝔮.1) _
        (BSD_betaUnitGen_Q _ P hP h2)
        (BSD_betaUnitGen_sq_Q _ P hP h2),
        BSD_T1Shadow_mk'_Q]
      have hcoc : BSD_tensorKummerCocycleInvOf_Q
            (inf_le_right :
              BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1
                ≤ BSD_decompGroup_Q 𝔮.1)
            (BSD_readoutInvUnitGen_Q _ P hP h2)
            (BSD_betaUnitGen_Q _ P hP h2)
            (BSD_betaUnitGen_sq_Q _ P hP h2)
          = BSD_T1ShadowCocycle_Q 𝔮
            (BSD_kummerCocycle_Q _ P) := by
        ext σ
        show ((BSD_tensorActUnits_Q σ.1
              (BSD_betaUnitGen_Q _ P hP h2)
            * (BSD_betaUnitGen_Q _ P hP h2)⁻¹ :
            BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
          = ((BSD_signUnit_Q ((BSD_kummerCocycle_Q _ P).1
              ⟨σ.1, (Subgroup.mem_inf.mp σ.2).2⟩) :
            BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
        rw [BSD_beta_component_local_Q]
      rw [hcoc]

end Towers.BSD
