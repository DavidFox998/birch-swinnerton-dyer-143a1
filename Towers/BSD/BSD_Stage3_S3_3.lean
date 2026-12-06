import Towers.BSD.BSD_Stage3_S3_2

open WeierstrassCurve CategoryTheory Limits
open scoped Pointwise Topology

namespace Towers.BSD

noncomputable section

noncomputable def iotaEK : E143KPoints →+ E143KbarPoints :=
  WeierstrassCurve.Affine.Point.baseChange (W' := E143K) K43 Kbar

theorem iotaEK_injective : Function.Injective iotaEK :=
  WeierstrassCurve.Affine.Point.map_injective (W' := E143K) (Algebra.ofId K43 Kbar)

theorem galAct_iotaEK (σ : Field.absoluteGaloisGroup K43) (P : E143KPoints) :
    galAct σ (iotaEK P) = iotaEK P := by
  cases P with
  | zero =>
    rw [← WeierstrassCurve.Affine.Point.zero_def, map_zero, map_zero]
  | some x y h =>
    obtain ⟨pf, h1⟩ : ∃ pf : E143KbarCurve.Nonsingular (algebraMap K43 Kbar x)
        (algebraMap K43 Kbar y),
        iotaEK (WeierstrassCurve.Affine.Point.some x y h) =
          WeierstrassCurve.Affine.Point.some (algebraMap K43 Kbar x)
            (algebraMap K43 Kbar y) pf := ⟨_, rfl⟩
    have hx : (AlgEquiv.toAlgHom σ) (algebraMap K43 Kbar x) = algebraMap K43 Kbar x :=
      AlgEquiv.commutes σ x
    have hy : (AlgEquiv.toAlgHom σ) (algebraMap K43 Kbar y) = algebraMap K43 Kbar y :=
      AlgEquiv.commutes σ y
    rw [h1, galAct_apply, WeierstrassCurve.Affine.Point.map_some,
      WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hx, hy⟩

theorem exists_iotaEK_of_forall_galAct_eq (Q : E143KbarPoints)
    (hQ : ∀ σ : Field.absoluteGaloisGroup K43, galAct σ Q = Q) :
    ∃ P : E143KPoints, iotaEK P = Q := by
  cases Q with
  | zero => exact ⟨0, map_zero iotaEK⟩
  | some x y h =>
    have key : ∀ σ : Field.absoluteGaloisGroup K43,
        (AlgEquiv.toAlgHom σ) x = x ∧ (AlgEquiv.toAlgHom σ) y = y := by
      intro σ
      have hσ := hQ σ
      rw [galAct_apply, WeierstrassCurve.Affine.Point.map_some,
        WeierstrassCurve.Affine.Point.some.injEq] at hσ
      exact hσ
    obtain ⟨x₀, hx₀⟩ : x ∈ Set.range (algebraMap K43 Kbar) := by
      rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
      intro σ
      exact (key σ).1
    obtain ⟨y₀, hy₀⟩ : y ∈ Set.range (algebraMap K43 Kbar) := by
      rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
      intro σ
      exact (key σ).2
    have h₀ : WeierstrassCurve.Affine.Nonsingular E143K x₀ y₀ := by
      rw [← hx₀, ← hy₀] at h
      exact (WeierstrassCurve.Affine.baseChange_nonsingular E143K
        (Algebra.ofId K43 Kbar).injective x₀ y₀).mp h
    refine ⟨WeierstrassCurve.Affine.Point.some x₀ y₀ h₀, ?_⟩
    obtain ⟨pf, h2⟩ : ∃ pf : E143KbarCurve.Nonsingular (algebraMap K43 Kbar x₀)
        (algebraMap K43 Kbar y₀),
        iotaEK (WeierstrassCurve.Affine.Point.some x₀ y₀ h₀) =
          WeierstrassCurve.Affine.Point.some (algebraMap K43 Kbar x₀)
            (algebraMap K43 Kbar y₀) pf := ⟨_, rfl⟩
    rw [h2, WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hx₀, hy₀⟩

noncomputable def kummerData (S : ShortComplex (TopModuleCat ℤ)) :
    S.LeftHomologyData where
  K := TopModuleCat.ker S.g
  H := TopModuleCat.coker
    ((TopModuleCat.isLimitKer S.g).lift (KernelFork.ofι S.f S.zero))
  i := TopModuleCat.kerι S.g
  π := TopModuleCat.cokerπ _
  wi := TopModuleCat.kerι_comp S.g
  hi := TopModuleCat.isLimitKer S.g
  wπ := TopModuleCat.comp_cokerπ _
  hπ := TopModuleCat.isColimitCoker _

theorem cokerπ_apply_eq_zero_iff (S : ShortComplex (TopModuleCat ℤ))
    (φ : S.X₁ ⟶ TopModuleCat.ker S.g) (w : ↥(TopModuleCat.ker S.g)) :
    (TopModuleCat.cokerπ φ) w = 0 ↔ ∃ y : ↥S.X₁, φ y = w := by
  constructor
  · intro h
    have hF : (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map (TopModuleCat.cokerπ φ) w
        = 0 := h
    have hmor : (cokernel.π ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map φ)) ≫
        (ModuleCat.cokernelIsoRangeQuotient _).hom =
        (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map (TopModuleCat.cokerπ φ) := by
      rw [ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom]
      rfl
    have e := CategoryTheory.ConcreteCategory.congr_hom hmor w
    rw [CategoryTheory.ConcreteCategory.comp_apply] at e
    have e2 := ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom_apply
      ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map φ) w
    rw [e] at e2
    rw [hF] at e2
    have hmem := (Submodule.Quotient.mk_eq_zero _).mp e2.symm
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hmem
    exact ⟨y, hy⟩
  · rintro ⟨y, rfl⟩
    have h0 := CategoryTheory.ConcreteCategory.congr_hom (TopModuleCat.comp_cokerπ φ) y
    rwa [CategoryTheory.ConcreteCategory.comp_apply] at h0

theorem homologyπ_eq_zero_iff (S : ShortComplex (TopModuleCat ℤ)) (z : ↥S.cycles) :
    S.homologyπ z = 0 ↔ ∃ y : ↥S.X₁, S.f y = S.iCycles z := by
  classical
  have stepA : S.homologyπ z = 0 ↔ S.leftHomologyπ z = 0 := by
    constructor
    · intro hz
      have e := CategoryTheory.ConcreteCategory.congr_hom
        (ShortComplex.homologyπ_comp_leftHomologyIso_inv S) z
      rw [CategoryTheory.ConcreteCategory.comp_apply, hz, map_zero] at e
      exact e.symm
    · intro hz
      have e : S.homologyπ z = S.leftHomologyIso.hom (S.leftHomologyπ z) := by
        show (S.leftHomologyπ ≫ S.leftHomologyIso.hom) z = _
        rw [CategoryTheory.ConcreteCategory.comp_apply]
      rw [e, hz, map_zero]
  have stepB : S.leftHomologyπ z = 0 ↔
      (kummerData S).π ((kummerData S).cyclesIso.hom z) = 0 := by
    have e := CategoryTheory.ConcreteCategory.congr_hom
      (kummerData S).leftHomologyπ_comp_leftHomologyIso_hom z
    rw [CategoryTheory.ConcreteCategory.comp_apply,
      CategoryTheory.ConcreteCategory.comp_apply] at e
    constructor
    · intro hz
      rw [← e, hz, map_zero]
    · intro hz
      have e2 : S.leftHomologyπ z =
          (kummerData S).leftHomologyIso.inv
            ((kummerData S).π ((kummerData S).cyclesIso.hom z)) := by
        rw [← e, ← CategoryTheory.ConcreteCategory.comp_apply,
          CategoryTheory.Iso.hom_inv_id]
        rfl
      rw [e2, hz, map_zero]
  have stepC : ∀ w : ↥(kummerData S).K, (kummerData S).π w = 0 ↔
      ∃ y : ↥S.X₁, (kummerData S).f' y = w := by
    intro w
    have conv : (kummerData S).π w =
        (TopModuleCat.cokerπ (kummerData S).f') w := rfl
    rw [conv]
    exact cokerπ_apply_eq_zero_iff S (kummerData S).f' w
  have stepD : ∀ y : ↥S.X₁, (kummerData S).f' y = (kummerData S).cyclesIso.hom z ↔
      S.f y = S.iCycles z := by
    intro y
    have e1 := CategoryTheory.ConcreteCategory.congr_hom (kummerData S).f'_i y
    have e2 := CategoryTheory.ConcreteCategory.congr_hom
      (kummerData S).cyclesIso_hom_comp_i z
    rw [CategoryTheory.ConcreteCategory.comp_apply] at e1 e2
    constructor
    · intro h
      rw [← e1, ← e2, h]
    · intro h
      apply Subtype.ext
      show (kummerData S).i ((kummerData S).f' y) =
        (kummerData S).i ((kummerData S).cyclesIso.hom z)
      rw [e1, e2, h]
  rw [stepA, stepB]
  exact (stepC _).trans (exists_congr fun y => stepD y)


theorem kummerValue_mem (P : E143KPoints) (Q : E143KbarPoints)
    (hQ : 3 • Q = iotaEK P) (σ₀ σ₁ : Field.absoluteGaloisGroup K43) :
    σ₁ • Q - σ₀ • Q ∈ E3 := by
  rw [mem_E3]
  have hsub : 3 • (σ₁ • Q - σ₀ • Q) = 3 • (σ₁ • Q) - 3 • (σ₀ • Q) := by
    show seqMul3 (σ₁ • Q - σ₀ • Q) = seqMul3 (σ₁ • Q) - seqMul3 (σ₀ • Q)
    exact map_sub seqMul3 _ _
  have e1 : ∀ σ : Field.absoluteGaloisGroup K43, 3 • (σ • Q) = σ • (3 • Q) := by
    intro σ
    show 3 • (galBarCLM σ) Q = (galBarCLM σ) (3 • Q)
    exact (map_smul (galBarCLM σ) (3 : ℤ) Q).symm
  rw [hsub, e1 σ₁, e1 σ₀, hQ, galAct_smul, galAct_smul, galAct_iotaEK, galAct_iotaEK,
    sub_self]

theorem orbit_fiber_isOpen (Q : E143KbarPoints) (R : E143KbarPoints) :
    IsOpen {σ : Field.absoluteGaloisGroup K43 | σ • Q = R} := by
  have hcont : Continuous fun σ : Field.absoluteGaloisGroup K43 => σ • Q :=
    continuous_id.smul continuous_const
  have hset : {σ : Field.absoluteGaloisGroup K43 | σ • Q = R} =
      (fun σ : Field.absoluteGaloisGroup K43 => σ • Q) ⁻¹' {R} := by
    ext σ
    simp
  rw [hset]
  exact hcont.isOpen_preimage _ (isOpen_discrete _)

noncomputable def kummerCochainInnerFun (Q : E143KbarPoints) (P : E143KPoints)
    (hQ : 3 • Q = iotaEK P) (σ₀ σ₁ : Field.absoluteGaloisGroup K43) : ↥E3 :=
  ⟨σ₁ • Q - σ₀ • Q, kummerValue_mem P Q hQ σ₀ σ₁⟩

theorem kummerCochainInnerFun_apply (Q : E143KbarPoints) (P : E143KPoints)
    (hQ : 3 • Q = iotaEK P) (σ₀ σ₁ : Field.absoluteGaloisGroup K43) :
    (kummerCochainInnerFun Q P hQ σ₀ σ₁ : E143KbarPoints) = σ₁ • Q - σ₀ • Q := rfl

noncomputable def kummerCochainInner (Q : E143KbarPoints) (P : E143KPoints)
    (hQ : 3 • Q = iotaEK P) (σ₀ : Field.absoluteGaloisGroup K43) :
    C(Field.absoluteGaloisGroup K43, ↥E3) where
  toFun := kummerCochainInnerFun Q P hQ σ₀
  continuous_toFun := by
    apply IsLocallyConstant.continuous
    rw [IsLocallyConstant.iff_isOpen_fiber_apply]
    intro σ₁
    have hset : (kummerCochainInnerFun Q P hQ σ₀) ⁻¹'
        {kummerCochainInnerFun Q P hQ σ₀ σ₁} =
        {σ₁' : Field.absoluteGaloisGroup K43 | σ₁' • Q = σ₁ • Q} := by
      ext σ₁'
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · intro h
        have h4 : σ₁' • Q - σ₀ • Q = σ₁ • Q - σ₀ • Q :=
          congrArg Subtype.val h
        have h5 := (sub_eq_sub_iff_add_eq_add).mp h4
        exact add_right_cancel h5
      · intro h
        apply Subtype.ext
        show σ₁' • Q - σ₀ • Q = σ₁ • Q - σ₀ • Q
        rw [h]
    rw [hset]
    exact orbit_fiber_isOpen Q (σ₁ • Q)

theorem kummerCochainInner_apply (Q : E143KbarPoints) (P : E143KPoints)
    (hQ : 3 • Q = iotaEK P) (σ₀ σ₁ : Field.absoluteGaloisGroup K43) :
    (kummerCochainInner Q P hQ σ₀ σ₁ : E143KbarPoints) = σ₁ • Q - σ₀ • Q := rfl

theorem kummerCochainInner_eq_of (Q : E143KbarPoints) (P : E143KPoints)
    (hQ : 3 • Q = iotaEK P) {σ₀ σ₀' : Field.absoluteGaloisGroup K43}
    (h : σ₀' • Q = σ₀ • Q) :
    kummerCochainInner Q P hQ σ₀' = kummerCochainInner Q P hQ σ₀ := by
  apply ContinuousMap.ext
  intro σ₁
  apply Subtype.ext
  show σ₁ • Q - σ₀' • Q = σ₁ • Q - σ₀ • Q
  rw [h]

theorem kummerCochainInner_inj (Q : E143KbarPoints) (P : E143KPoints)
    (hQ : 3 • Q = iotaEK P) {σ₀ σ₀' : Field.absoluteGaloisGroup K43}
    (h : kummerCochainInner Q P hQ σ₀' = kummerCochainInner Q P hQ σ₀) :
    σ₀' • Q = σ₀ • Q := by
  have h2 := ContinuousMap.congr_fun h 1
  have h4 : (1 : Field.absoluteGaloisGroup K43) • Q - σ₀' • Q =
      (1 : Field.absoluteGaloisGroup K43) • Q - σ₀ • Q :=
    congrArg Subtype.val h2
  rw [one_smul] at h4
  have h5 := (sub_eq_sub_iff_add_eq_add).mp h4
  exact (add_left_cancel h5).symm

noncomputable def kummerCochainFun (P : E143KPoints) (Q : E143KbarPoints)
    (hQ : 3 • Q = iotaEK P) :
    C(Field.absoluteGaloisGroup K43, C(Field.absoluteGaloisGroup K43, ↥E3)) where
  toFun σ₀ := kummerCochainInner Q P hQ σ₀
  continuous_toFun := by
    apply IsLocallyConstant.continuous
    rw [IsLocallyConstant.iff_isOpen_fiber_apply]
    intro σ₀
    have hset : (fun σ₀' => kummerCochainInner Q P hQ σ₀') ⁻¹'
        {kummerCochainInner Q P hQ σ₀} =
        {σ₀' : Field.absoluteGaloisGroup K43 | σ₀' • Q = σ₀ • Q} := by
      ext σ₀'
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · intro h
        exact kummerCochainInner_inj Q P hQ h
      · intro h
        exact kummerCochainInner_eq_of Q P hQ h
    rw [hset]
    exact orbit_fiber_isOpen Q (σ₀ • Q)

theorem kummerCochainFun_apply (P : E143KPoints) (Q : E143KbarPoints)
    (hQ : 3 • Q = iotaEK P) (σ₀ σ₁ : Field.absoluteGaloisGroup K43) :
    (kummerCochainFun P Q hQ σ₀ σ₁ : E143KbarPoints) = σ₁ • Q - σ₀ • Q := rfl

theorem kummerCochainFun_invariant (P : E143KPoints) (Q : E143KbarPoints)
    (hQ : 3 • Q = iotaEK P) (g : Field.absoluteGaloisGroup K43) :
    (TopRep.resolutionX E3TopRep 2).ρ g (kummerCochainFun P Q hQ) =
      kummerCochainFun P Q hQ := by
  ext x y
  apply Subtype.ext
  show (galAct g) ((kummerCochainFun P Q hQ) (g⁻¹ * x) (g⁻¹ * y) : E143KbarPoints) =
    (kummerCochainFun P Q hQ) x y
  rw [kummerCochainFun_apply, kummerCochainFun_apply]
  show (galBarCLM g) ((g⁻¹ * y) • Q - (g⁻¹ * x) • Q) = y • Q - x • Q
  rw [map_sub]
  have e1 : ∀ τ : Field.absoluteGaloisGroup K43, (galBarCLM g) (τ • Q) = (g * τ) • Q := by
    intro τ
    show g • (τ • Q) = (g * τ) • Q
    exact (mul_smul g τ Q).symm
  rw [e1, e1, mul_inv_cancel_left, mul_inv_cancel_left]


noncomputable def kummerCochain (P : E143KPoints) (Q : E143KbarPoints)
    (hQ : 3 • Q = iotaEK P) : ↥((TopRep.homogeneousCochains E3TopRep).X 1) :=
  ⟨kummerCochainFun P Q hQ, kummerCochainFun_invariant P Q hQ⟩

theorem kummerCochain_d (P : E143KPoints) (Q : E143KbarPoints)
    (hQ : 3 • Q = iotaEK P) :
    ((TopRep.homogeneousCochains E3TopRep).d 1 2).hom (kummerCochain P Q hQ) = 0 := by
  rw [TopRep.homogeneousCochains.d_eq]
  apply Subtype.ext
  show (TopRep.d E3TopRep 2).hom (kummerCochain P Q hQ).1 = 0
  ext x y z
  simp only [TopRep.hom_d_succ, TopRep.d_zero, TopRep.hom_ofHom,
    ContIntertwiningMap.sub_apply, ContRepresentation.coind₁ι_toFun,
    ContRepresentation.coind₁Map_toFun, ContinuousMap.const_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_zero, Pi.zero_apply, ContinuousMap.sub_apply]
  show kummerCochainFun P Q hQ y z -
      (kummerCochainFun P Q hQ x z - kummerCochainFun P Q hQ x y) = 0
  apply Subtype.ext
  show (kummerCochainFun P Q hQ y z : E143KbarPoints) -
      ((kummerCochainFun P Q hQ x z : E143KbarPoints) -
        (kummerCochainFun P Q hQ x y : E143KbarPoints)) = 0
  rw [kummerCochainFun_apply, kummerCochainFun_apply, kummerCochainFun_apply]
  abel

noncomputable def kummerPreimage (P : E143KPoints) : E143KbarPoints :=
  Classical.choose (seqMul3_surjective (iotaEK P))

theorem kummerPreimage_spec (P : E143KPoints) :
    3 • kummerPreimage P = iotaEK P := by
  have h := Classical.choose_spec (seqMul3_surjective (iotaEK P))
  rwa [seqMul3_apply] at h

noncomputable def kummerKerElem' (P : E143KPoints) (Q : E143KbarPoints)
    (hQ : 3 • Q = iotaEK P) :
    ↥(TopModuleCat.ker ((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).g) :=
  ⟨kummerCochain P Q hQ, by
    rw [LinearMap.mem_ker]
    have hg := HomologicalComplex.shortComplexFunctor'_obj_g (TopModuleCat ℤ)
      (ComplexShape.up ℕ) 0 1 2 (TopRep.homogeneousCochains E3TopRep)
    rw [hg]
    simp only [ContinuousLinearMap.coe_coe]
    exact kummerCochain_d P Q hQ⟩

noncomputable def kummerCycle' (P : E143KPoints) (Q : E143KbarPoints)
    (hQ : 3 • Q = iotaEK P) : ↥(((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).cycles) :=
  (kummerData ((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2)).cyclesIso.inv
    (kummerKerElem' P Q hQ)

theorem kummerCycle'_iCycles (P : E143KPoints) (Q : E143KbarPoints)
    (hQ : 3 • Q = iotaEK P) :
    ((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).iCycles (kummerCycle' P Q hQ) =
      kummerCochain P Q hQ := by
  have happ0 := ConcreteCategory.congr_hom
    (kummerData ((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2)).cyclesIso_inv_comp_iCycles
    (kummerKerElem' P Q hQ)
  have happ : ((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).iCycles
        (kummerCycle' P Q hQ) =
      (kummerData ((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2)).i
        (kummerKerElem' P Q hQ) := happ0
  have hval : (kummerData ((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2)).i
      (kummerKerElem' P Q hQ) = kummerCochain P Q hQ := rfl
  exact happ.trans hval

noncomputable def kummerCoboundaryFun (T : ↥E3) :
    C(Field.absoluteGaloisGroup K43, ↥E3) where
  toFun σ := σ • T
  continuous_toFun := by
    apply IsLocallyConstant.continuous
    rw [IsLocallyConstant.iff_isOpen_fiber_apply]
    intro σ
    show IsOpen ((fun σ' : Field.absoluteGaloisGroup K43 => σ' • T) ⁻¹' {σ • T})
    have hcont : Continuous fun σ' : Field.absoluteGaloisGroup K43 => σ' • T :=
      continuous_id.smul continuous_const
    exact hcont.isOpen_preimage _ (isOpen_discrete _)

theorem kummerCoboundaryFun_apply (T : ↥E3) (σ : Field.absoluteGaloisGroup K43) :
    (kummerCoboundaryFun T σ : E143KbarPoints) = σ • (T : E143KbarPoints) := rfl

theorem kummerCoboundaryFun_invariant (T : ↥E3) (g : Field.absoluteGaloisGroup K43) :
    (TopRep.resolutionX E3TopRep 1).ρ g (kummerCoboundaryFun T) =
      kummerCoboundaryFun T := by
  ext σ
  have happ : ((TopRep.resolutionX E3TopRep 1).ρ g (kummerCoboundaryFun T)) σ =
      E3TopRep.ρ g (kummerCoboundaryFun T (g⁻¹ * σ)) :=
    ContRepresentation.coind₁_apply_apply _ _ _ _
  rw [happ]
  show g • ((g⁻¹ * σ) • T) = σ • T
  rw [← mul_smul, mul_inv_cancel_left]

noncomputable def kummerCoboundary (T : ↥E3) :
    ↥((TopRep.homogeneousCochains E3TopRep).X 0) :=
  ⟨kummerCoboundaryFun T, kummerCoboundaryFun_invariant T⟩

theorem d1_apply (b : ↥(TopRep.resolutionX E3TopRep 1))
    (x y : Field.absoluteGaloisGroup K43) :
    ((TopRep.d E3TopRep 1).hom b) x y = b y - b x := by
  rw [TopRep.hom_d_succ]
  simp only [TopRep.d_zero, TopRep.hom_ofHom, ContIntertwiningMap.sub_apply,
    ContRepresentation.coind₁ι_toFun, ContRepresentation.coind₁Map_toFun,
    ContinuousMap.const_apply, ContinuousMap.comp_apply, ContinuousMap.sub_apply]
  rfl


noncomputable def kummerDiff (Q Qc : E143KbarPoints) (h : 3 • Q = 3 • Qc) : ↥E3 :=
  ⟨Q - Qc, by
    rw [mem_E3]
    have hsub : 3 • (Q - Qc) = 3 • Q - 3 • Qc := by
      show seqMul3 (Q - Qc) = seqMul3 Q - seqMul3 Qc
      exact map_sub seqMul3 _ _
    rw [hsub, h, sub_self]⟩

theorem kummerCoboundary_f (P : E143KPoints) (Q Qc : E143KbarPoints)
    (hQ : 3 • Q = iotaEK P) (hQc : 3 • Qc = iotaEK P) :
    ((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).f
        (kummerCoboundary (kummerDiff Q Qc (hQ.trans hQc.symm))) =
      kummerCochain P Q hQ - kummerCochain P Qc hQc := by
  show ((TopRep.homogeneousCochains E3TopRep).d 0 1).hom
      (kummerCoboundary (kummerDiff Q Qc (hQ.trans hQc.symm))) =
    kummerCochain P Q hQ - kummerCochain P Qc hQc
  rw [TopRep.homogeneousCochains.d_eq]
  apply Subtype.ext
  show (TopRep.d E3TopRep 1).hom (kummerCoboundary (kummerDiff Q Qc (hQ.trans hQc.symm))).1 =
    kummerCochainFun P Q hQ - kummerCochainFun P Qc hQc
  ext x y
  rw [d1_apply]
  apply Subtype.ext
  show (kummerCoboundaryFun (kummerDiff Q Qc (hQ.trans hQc.symm)) y : E143KbarPoints) -
      (kummerCoboundaryFun (kummerDiff Q Qc (hQ.trans hQc.symm)) x : E143KbarPoints) =
    (kummerCochainFun P Q hQ x y : E143KbarPoints) -
      (kummerCochainFun P Qc hQc x y : E143KbarPoints)
  rw [kummerCoboundaryFun_apply, kummerCoboundaryFun_apply, kummerCochainFun_apply,
    kummerCochainFun_apply]
  show y • (Q - Qc) - x • (Q - Qc) = (y • Q - x • Q) - (y • Qc - x • Qc)
  have e1 : ∀ σ : Field.absoluteGaloisGroup K43, σ • (Q - Qc) = σ • Q - σ • Qc := by
    intro σ
    show (galBarCLM σ) (Q - Qc) = (galBarCLM σ) Q - (galBarCLM σ) Qc
    exact map_sub (galBarCLM σ) _ _
  rw [e1, e1]
  abel

theorem kummerDelta'_eq (P : E143KPoints) (Q : E143KbarPoints) (hQ : 3 • Q = iotaEK P) :
    ((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).homologyπ (kummerCycle' P Q hQ) =
    ((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).homologyπ
      (kummerCycle' P (kummerPreimage P) (kummerPreimage_spec P)) := by
  have h0 : ((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).homologyπ
      (kummerCycle' P Q hQ - kummerCycle' P (kummerPreimage P) (kummerPreimage_spec P)) = 0 := by
    rw [homologyπ_eq_zero_iff]
    refine ⟨kummerCoboundary (kummerDiff Q (kummerPreimage P)
      (hQ.trans (kummerPreimage_spec P).symm)), ?_⟩
    have hsub : ((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).iCycles
          (kummerCycle' P Q hQ - kummerCycle' P (kummerPreimage P) (kummerPreimage_spec P)) =
        ((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).iCycles (kummerCycle' P Q hQ) -
        ((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).iCycles
          (kummerCycle' P (kummerPreimage P) (kummerPreimage_spec P)) :=
      map_sub _ _ _
    rw [hsub, kummerCycle'_iCycles, kummerCycle'_iCycles]
    exact kummerCoboundary_f P Q (kummerPreimage P) hQ (kummerPreimage_spec P)
  have hsub : ((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).homologyπ
        (kummerCycle' P Q hQ - kummerCycle' P (kummerPreimage P) (kummerPreimage_spec P)) =
      ((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).homologyπ (kummerCycle' P Q hQ) -
      ((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).homologyπ
        (kummerCycle' P (kummerPreimage P) (kummerPreimage_spec P)) :=
    map_sub _ _ _
  rw [hsub] at h0
  exact sub_eq_zero.mp h0


theorem kummerCochain_add (P₁ P₂ : E143KPoints) (Q₁ Q₂ : E143KbarPoints)
    (hQ₁ : 3 • Q₁ = iotaEK P₁) (hQ₂ : 3 • Q₂ = iotaEK P₂)
    (hsum : 3 • (Q₁ + Q₂) = iotaEK (P₁ + P₂)) :
    kummerCochain (P₁ + P₂) (Q₁ + Q₂) hsum =
      kummerCochain P₁ Q₁ hQ₁ + kummerCochain P₂ Q₂ hQ₂ := by
  apply Subtype.ext
  ext x y
  apply Subtype.ext
  show (kummerCochainFun (P₁ + P₂) (Q₁ + Q₂) hsum x y : E143KbarPoints) =
    (kummerCochainFun P₁ Q₁ hQ₁ x y : E143KbarPoints) +
      (kummerCochainFun P₂ Q₂ hQ₂ x y : E143KbarPoints)
  rw [kummerCochainFun_apply, kummerCochainFun_apply, kummerCochainFun_apply]
  have e1 : ∀ σ : Field.absoluteGaloisGroup K43, σ • (Q₁ + Q₂) = σ • Q₁ + σ • Q₂ := by
    intro σ
    show (galBarCLM σ) (Q₁ + Q₂) = (galBarCLM σ) Q₁ + (galBarCLM σ) Q₂
    exact map_add (galBarCLM σ) _ _
  rw [e1, e1]
  abel

theorem kummerKerElem'_add (P₁ P₂ : E143KPoints) (Q₁ Q₂ : E143KbarPoints)
    (hQ₁ : 3 • Q₁ = iotaEK P₁) (hQ₂ : 3 • Q₂ = iotaEK P₂)
    (hsum : 3 • (Q₁ + Q₂) = iotaEK (P₁ + P₂)) :
    kummerKerElem' (P₁ + P₂) (Q₁ + Q₂) hsum =
      kummerKerElem' P₁ Q₁ hQ₁ + kummerKerElem' P₂ Q₂ hQ₂ := by
  apply Subtype.ext
  show kummerCochain (P₁ + P₂) (Q₁ + Q₂) hsum =
    (kummerKerElem' P₁ Q₁ hQ₁ + kummerKerElem' P₂ Q₂ hQ₂).1
  rw [kummerCochain_add P₁ P₂ Q₁ Q₂ hQ₁ hQ₂ hsum]
  rfl

theorem kummerCycle'_add (P₁ P₂ : E143KPoints) (Q₁ Q₂ : E143KbarPoints)
    (hQ₁ : 3 • Q₁ = iotaEK P₁) (hQ₂ : 3 • Q₂ = iotaEK P₂)
    (hsum : 3 • (Q₁ + Q₂) = iotaEK (P₁ + P₂)) :
    kummerCycle' (P₁ + P₂) (Q₁ + Q₂) hsum =
      kummerCycle' P₁ Q₁ hQ₁ + kummerCycle' P₂ Q₂ hQ₂ := by
  show (kummerData ((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2)).cyclesIso.inv
        (kummerKerElem' (P₁ + P₂) (Q₁ + Q₂) hsum) =
      (kummerData ((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2)).cyclesIso.inv
          (kummerKerElem' P₁ Q₁ hQ₁) +
        (kummerData ((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2)).cyclesIso.inv
          (kummerKerElem' P₂ Q₂ hQ₂)
  rw [kummerKerElem'_add P₁ P₂ Q₁ Q₂ hQ₁ hQ₂ hsum]
  exact map_add _ _ _

noncomputable def kummerDelta' (P : E143KPoints) :
    ↥(((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).homology) :=
  ((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).homologyπ
    (kummerCycle' P (kummerPreimage P) (kummerPreimage_spec P))

theorem kummerDelta'_add (P₁ P₂ : E143KPoints) :
    kummerDelta' (P₁ + P₂) = kummerDelta' P₁ + kummerDelta' P₂ := by
  have hsum : 3 • (kummerPreimage P₁ + kummerPreimage P₂) = iotaEK (P₁ + P₂) := by
    have e : seqMul3 (kummerPreimage P₁ + kummerPreimage P₂) = iotaEK (P₁ + P₂) := by
      rw [map_add, seqMul3_apply, seqMul3_apply, kummerPreimage_spec, kummerPreimage_spec,
        ← map_add]
    rwa [seqMul3_apply] at e
  show ((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).homologyπ
      (kummerCycle' (P₁ + P₂) (kummerPreimage (P₁ + P₂)) (kummerPreimage_spec (P₁ + P₂))) =
    kummerDelta' P₁ + kummerDelta' P₂
  rw [← kummerDelta'_eq (P₁ + P₂) (kummerPreimage P₁ + kummerPreimage P₂) hsum,
    kummerCycle'_add P₁ P₂ _ _ (kummerPreimage_spec P₁) (kummerPreimage_spec P₂) hsum]
  show ((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).homologyπ
      (kummerCycle' P₁ (kummerPreimage P₁) (kummerPreimage_spec P₁) +
        kummerCycle' P₂ (kummerPreimage P₂) (kummerPreimage_spec P₂)) =
    ((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).homologyπ
      (kummerCycle' P₁ (kummerPreimage P₁) (kummerPreimage_spec P₁)) +
    ((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).homologyπ
      (kummerCycle' P₂ (kummerPreimage P₂) (kummerPreimage_spec P₂))
  exact map_add _ _ _

theorem kummerDelta'_zero : kummerDelta' 0 = 0 := by
  have hQ : 3 • (0 : E143KbarPoints) = iotaEK 0 := by
    show seqMul3 0 = iotaEK 0
    rw [map_zero, map_zero]
  show ((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).homologyπ
      (kummerCycle' 0 (kummerPreimage 0) (kummerPreimage_spec 0)) = 0
  rw [← kummerDelta'_eq 0 0 hQ]
  have hc0 : kummerCochain 0 0 hQ = 0 := by
    apply Subtype.ext
    ext x y
    apply Subtype.ext
    show (kummerCochainFun 0 0 hQ x y : E143KbarPoints) = 0
    rw [kummerCochainFun_apply]
    have e0 : ∀ σ : Field.absoluteGaloisGroup K43, σ • (0 : E143KbarPoints) = 0 := by
      intro σ
      rw [galAct_smul]
      exact map_zero _
    rw [e0, e0, sub_zero]
  have hk0 : kummerKerElem' 0 0 hQ = 0 := Subtype.ext hc0
  have hcy0 : kummerCycle' 0 0 hQ = 0 := by
    show (kummerData ((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2)).cyclesIso.inv
        (kummerKerElem' 0 0 hQ) = 0
    rw [hk0]
    exact map_zero _
  rw [hcy0]
  exact map_zero _

noncomputable def kummerIsoSc' :
    ((TopRep.homogeneousCochains E3TopRep).sc 1) ≅
      ((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2) :=
  (TopRep.homogeneousCochains E3TopRep).isoSc' 0 1 2
    (ComplexShape.prev_eq' (ComplexShape.up ℕ) (ComplexShape.up_mk 0 1 rfl))
    (ComplexShape.next_eq' (ComplexShape.up ℕ) (ComplexShape.up_mk 1 2 rfl))

noncomputable def kummerTransport :
    ↥(((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).homology) →+
      ↥(continuousCohomology 1 E3TopRep) where
  toFun := (ShortComplex.homologyMap kummerIsoSc'.inv)
  map_zero' := map_zero _
  map_add' := fun x y => map_add _ x y

noncomputable def kummerTransportInv :
    ↥(continuousCohomology 1 E3TopRep) →+
      ↥(((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).homology) where
  toFun := (ShortComplex.homologyMap kummerIsoSc'.hom)
  map_zero' := map_zero _
  map_add' := fun x y => map_add _ x y

theorem kummerTransportInv_kummerTransport
    (x : ↥(((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).homology)) :
    kummerTransportInv (kummerTransport x) = x := by
  have hcomp : (ShortComplex.homologyMap kummerIsoSc'.inv) ≫
        (ShortComplex.homologyMap kummerIsoSc'.hom) = 𝟙 _ := by
    rw [← ShortComplex.homologyMap_comp, Iso.inv_hom_id, ShortComplex.homologyMap_id]
  have happ := ConcreteCategory.congr_hom hcomp x
  exact happ

theorem kummerTransport_kummerTransportInv
    (x : ↥(continuousCohomology 1 E3TopRep)) :
    kummerTransport (kummerTransportInv x) = x := by
  have hcomp : (ShortComplex.homologyMap kummerIsoSc'.hom) ≫
        (ShortComplex.homologyMap kummerIsoSc'.inv) = 𝟙 _ := by
    rw [← ShortComplex.homologyMap_comp, Iso.hom_inv_id, ShortComplex.homologyMap_id]
  have happ := ConcreteCategory.congr_hom hcomp x
  exact happ

theorem kummerTransport_eq_zero_iff
    (x : ↥(((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).homology)) :
    kummerTransport x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h2 := congrArg kummerTransportInv h
    rw [map_zero, kummerTransportInv_kummerTransport] at h2
    exact h2
  · intro h
    rw [h]
    exact map_zero _

noncomputable def kummerDelta : E143KPoints →+ ↥(continuousCohomology 1 E3TopRep) where
  toFun P := kummerTransport (kummerDelta' P)
  map_zero' := by rw [kummerDelta'_zero]; exact map_zero _
  map_add' := fun P₁ P₂ => by rw [kummerDelta'_add]; exact map_add _ _ _

theorem kummerDelta_eq (P : E143KPoints) (Q : E143KbarPoints) (hQ : 3 • Q = iotaEK P) :
    kummerDelta P = kummerTransport
      (((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).homologyπ (kummerCycle' P Q hQ)) := by
  have e : kummerDelta' P =
      ((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).homologyπ (kummerCycle' P Q hQ) :=
    (kummerDelta'_eq P Q hQ).symm
  show kummerTransport (kummerDelta' P) = kummerTransport
    (((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).homologyπ (kummerCycle' P Q hQ))
  rw [e]


theorem kummerDelta_eq_zero_iff (P : E143KPoints) :
    kummerDelta P = 0 ↔ ∃ R : E143KPoints, 3 • R = P := by
  rw [show kummerDelta P = kummerTransport (kummerDelta' P) from rfl,
    kummerTransport_eq_zero_iff]
  constructor
  · intro h
    have h' : ((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).homologyπ
        (kummerCycle' P (kummerPreimage P) (kummerPreimage_spec P)) = 0 := h
    rw [homologyπ_eq_zero_iff] at h'
    obtain ⟨y, hy⟩ := h'
    have e1 : ((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).iCycles
        (kummerCycle' P (kummerPreimage P) (kummerPreimage_spec P)) =
      kummerCochain P (kummerPreimage P) (kummerPreimage_spec P) :=
      kummerCycle'_iCycles _ _ _
    rw [e1] at hy
    have hb : ((TopRep.homogeneousCochains E3TopRep).d 0 1).hom y =
        kummerCochain P (kummerPreimage P) (kummerPreimage_spec P) := hy
    rw [TopRep.homogeneousCochains.d_eq] at hb
    have hb1 : (TopRep.d E3TopRep 1).hom y.1 =
        kummerCochainFun P (kummerPreimage P) (kummerPreimage_spec P) :=
      congrArg Subtype.val hb
    have hpt : ∀ σ : Field.absoluteGaloisGroup K43,
        y.1 σ - y.1 1 =
          kummerCochainFun P (kummerPreimage P) (kummerPreimage_spec P) 1 σ := by
      intro σ
      have e : ((TopRep.d E3TopRep 1).hom y.1) 1 σ =
          kummerCochainFun P (kummerPreimage P) (kummerPreimage_spec P) 1 σ :=
        DFunLike.congr_fun (DFunLike.congr_fun hb1 1) σ
      rwa [d1_apply] at e
    have hinv : ∀ g : Field.absoluteGaloisGroup K43,
        (TopRep.resolutionX E3TopRep 1).ρ g y.1 = y.1 :=
      (ContRepresentation.mem_invariants y.1).mp y.2
    have hfix : ∀ σ : Field.absoluteGaloisGroup K43,
        galAct σ (kummerPreimage P - seqIncl (y.1 1)) =
          kummerPreimage P - seqIncl (y.1 1) := by
      intro σ
      have e : ((TopRep.resolutionX E3TopRep 1).ρ σ y.1) σ = y.1 σ := by
        rw [hinv σ]
      have happ : ((TopRep.resolutionX E3TopRep 1).ρ σ y.1) σ =
          E3TopRep.ρ σ (y.1 (σ⁻¹ * σ)) :=
        ContRepresentation.coind₁_apply_apply _ _ _ _
      rw [happ, inv_mul_cancel] at e
      have hA : σ • seqIncl (y.1 1) = seqIncl (y.1 σ) :=
        congrArg (fun S : ↥E3 => (S : E143KbarPoints)) e
      have hB : seqIncl (y.1 σ) - seqIncl (y.1 1) =
          σ • kummerPreimage P - kummerPreimage P := by
        have e2 : seqIncl (y.1 σ) - seqIncl (y.1 1) =
            (kummerCochainFun P (kummerPreimage P) (kummerPreimage_spec P) 1 σ :
              E143KbarPoints) :=
          congrArg (fun S : ↥E3 => (S : E143KbarPoints)) (hpt σ)
        rw [kummerCochainFun_apply, one_smul] at e2
        exact e2
      rw [← galAct_smul]
      have esub : σ • (kummerPreimage P - seqIncl (y.1 1)) =
          σ • kummerPreimage P - σ • seqIncl (y.1 1) := by
        show (galBarCLM σ) (kummerPreimage P - seqIncl (y.1 1)) =
          (galBarCLM σ) (kummerPreimage P) - (galBarCLM σ) (seqIncl (y.1 1))
        exact map_sub _ _ _
      rw [esub, hA, sub_eq_sub_iff_add_eq_add,
        add_comm (kummerPreimage P) (seqIncl (y.1 σ))]
      exact ((sub_eq_sub_iff_add_eq_add).mp hB).symm
    obtain ⟨R, hR⟩ := exists_iotaEK_of_forall_galAct_eq
      (kummerPreimage P - seqIncl (y.1 1)) hfix
    refine ⟨R, ?_⟩
    apply iotaEK_injective
    have e : iotaEK (3 • R) = 3 • iotaEK R := map_zsmul iotaEK 3 R
    rw [e, hR]
    have eT : 3 • seqIncl (y.1 1) = 0 := mem_E3.mp (y.1 1).2
    show seqMul3 (kummerPreimage P - seqIncl (y.1 1)) = iotaEK P
    rw [map_sub, seqMul3_apply, seqMul3_apply, kummerPreimage_spec, eT, sub_zero]
  · rintro ⟨R, hR⟩
    have hQ : 3 • iotaEK R = iotaEK P := by
      have e : iotaEK (3 • R) = 3 • iotaEK R := map_zsmul iotaEK 3 R
      rw [hR] at e
      exact e.symm
    have hc0 : kummerCochain P (iotaEK R) hQ = 0 := by
      apply Subtype.ext
      ext x y
      apply Subtype.ext
      show (kummerCochainFun P (iotaEK R) hQ x y : E143KbarPoints) = 0
      rw [kummerCochainFun_apply]
      have e0 : ∀ σ : Field.absoluteGaloisGroup K43, σ • iotaEK R = iotaEK R := by
        intro σ
        rw [galAct_smul]
        exact galAct_iotaEK σ R
      rw [e0, e0, sub_self]
    have hk0 : kummerKerElem' P (iotaEK R) hQ = 0 := Subtype.ext hc0
    have hcy0 : kummerCycle' P (iotaEK R) hQ = 0 := by
      show (kummerData ((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2)).cyclesIso.inv
          (kummerKerElem' P (iotaEK R) hQ) = 0
      rw [hk0]
      exact map_zero _
    have hδ' : kummerDelta' P = 0 := by
      have e := kummerDelta'_eq P (iotaEK R) hQ
      rw [hcy0] at e
      have e2 : ((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).homologyπ
          (0 : ↥(((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).cycles)) = 0 := map_zero _
      rw [e2] at e
      exact e.symm
    exact hδ'


def D3 : AddSubgroup E143KPoints :=
  (LinearMap.range ((3 : ℤ) • LinearMap.id : E143KPoints →ₗ[ℤ] E143KPoints)).toAddSubgroup

theorem mem_D3 {P : E143KPoints} : P ∈ D3 ↔ ∃ R : E143KPoints, 3 • R = P := by
  constructor
  · intro h
    obtain ⟨R, hR⟩ := LinearMap.mem_range.mp h
    have e : ((3 : ℤ) • LinearMap.id : E143KPoints →ₗ[ℤ] E143KPoints) R = 3 • R := rfl
    exact ⟨R, e.symm.trans hR⟩
  · rintro ⟨R, hR⟩
    have e : ((3 : ℤ) • LinearMap.id : E143KPoints →ₗ[ℤ] E143KPoints) R = 3 • R := rfl
    exact LinearMap.mem_range.mpr ⟨R, e.trans hR⟩

instance : D3.Normal :=
  ⟨fun n hn g => by
    have e : g + n + -g = n := by abel
    rwa [e]⟩

theorem D3_le_ker_kummerDelta : D3 ≤ AddMonoidHom.ker kummerDelta := by
  intro P hP
  rw [AddMonoidHom.mem_ker, kummerDelta_eq_zero_iff]
  exact mem_D3.mp hP

noncomputable def kummerDeltaQuotient :
    E143KPoints ⧸ D3 →+ ↥(continuousCohomology 1 E3TopRep) :=
  QuotientAddGroup.lift D3 kummerDelta D3_le_ker_kummerDelta

theorem kummerDeltaQuotient_mk (P : E143KPoints) :
    kummerDeltaQuotient (QuotientAddGroup.mk P) = kummerDelta P :=
  QuotientAddGroup.lift_mk' D3 D3_le_ker_kummerDelta P

theorem kummerDeltaQuotient_injective : Function.Injective kummerDeltaQuotient := by
  intro x y h
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [kummerDeltaQuotient_mk, kummerDeltaQuotient_mk] at h
  have h0 : kummerDelta (a - b) = 0 := by
    rw [map_sub, h, sub_self]
  rw [kummerDelta_eq_zero_iff] at h0
  obtain ⟨R, hR⟩ := h0
  have hmem : -a + b ∈ D3 := by
    have h1 : a - b ∈ D3 := mem_D3.mpr ⟨R, hR⟩
    have h2 : -(a - b) ∈ D3 := neg_mem h1
    rwa [show -(a - b) = -a + b by abel] at h2
  exact QuotientAddGroup.eq.mpr hmem

end

end Towers.BSD
