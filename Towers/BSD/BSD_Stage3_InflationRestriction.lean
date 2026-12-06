import Towers.BSD.BSD_Stage3_S3_8

/-!
# Pipe part: inflation–restriction transport for `E[3]` (the Lean half of W-S3-8-2)

The wall **W-S3-8-2** of the S3-8 balance sheet is the statement
`InflationVanishingE3Field`: a class in `H¹(G_K, E[3])` that restricts
to zero on the decomposition subgroup `Gal(Kbar/E3Field)` is zero.  By
inflation–restriction this is the conjunction of

* exactness at the middle of the 5-term inflation–restriction segment
  `H¹(G_K ⧸ N, E[3]) → H¹(G_K, E[3]) → H¹(Gal(Kbar/E3Field), E[3])`
  for `N = E3ActionKernel` (the kernel of the `G_K`-action on `E[3]`,
  equal to `galSubgroup E3Field` by S3-8), and

* the vanishing of `H¹(G_K ⧸ N, E[3])`.

This module builds the segment at the pin's continuous-cohomology API
(hand-rolled on S3-3's cocycle machine, as the pin has no LES):

* `inflationE3` — the inflation map along the quotient projection;
* `resSub_inflationE3` — the composite `res ∘ inflation` is zero;
* `ker_resSub_le_range_inflationE3` — a class killed by restriction to
  the `E3Field` subgroup is inflated from the finite quotient
  (descent of the cocycle, using that the subgroup acts trivially).

For the vanishing, the quotient `G_K ⧸ N` acts faithfully on `E[3]`,
and the banked computation (pipe/w-s3-8-2-computation) shows the image
is the full `GL₂(𝔽₃)`, whose centre contains `-I`; the centre trick
then kills `H¹`.  In Lean the one arithmetic input that resists is the
existence of a Galois element acting as `-id` on `E[3]` — named here
as the hypothesis `NegElementE3`.  The vanishing is proved from it:
`h1_quotient_vanishing_of_negElement`, and hence
`inflationVanishing_of_negElement : NegElementE3 →
InflationVanishingE3Field`, which discharges W-S3-8-2 modulo exactly
that one element.  Composing with S3-8's capstone, the Sha
identification `locTrivPlacesQuotientMap` is injective modulo
W-S3-8-1 (Chebotarev) and `NegElementE3`.
-/

open WeierstrassCurve CategoryTheory Limits
open scoped Pointwise Topology ContRepresentation

namespace Towers.BSD

noncomputable section

/-! ## §0. General cocycle formulas and cycle representatives -/

/-- The degree-1 differential of the pin's resolution, pointwise, for
an arbitrary topological representation: `(d b)(x, y) = b y - b x`.
(S3-3's `d1_apply` is the `E3TopRep` instance.) -/
theorem d1_apply_gen {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (X : TopRep ℤ Γ) (b : ↥(TopRep.resolutionX X 1)) (x y : Γ) :
    ((TopRep.d X 1).hom b) x y = b y - b x := by
  rw [TopRep.hom_d_succ]
  simp only [TopRep.d_zero, TopRep.hom_ofHom, ContIntertwiningMap.sub_apply,
    ContRepresentation.coind₁ι_toFun, ContRepresentation.coind₁Map_toFun,
    ContinuousMap.const_apply, ContinuousMap.comp_apply, ContinuousMap.sub_apply]
  rfl

/-- The degree-2 differential of the pin's resolution, pointwise, for
an arbitrary topological representation:
`(d F)(x, y, z) = F y z - (F x z - F x y)`. -/
theorem d2_apply_gen {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (X : TopRep ℤ Γ) (F : ↥(TopRep.resolutionX X 2)) (x y z : Γ) :
    ((TopRep.d X 2).hom F) x y z = F y z - (F x z - F x y) := by
  simp only [TopRep.hom_d_succ, TopRep.d_zero, TopRep.hom_ofHom,
    ContIntertwiningMap.sub_apply, ContRepresentation.coind₁ι_toFun,
    ContRepresentation.coind₁Map_toFun, ContinuousMap.const_apply,
    ContinuousMap.comp_apply, ContinuousMap.sub_apply]
  rfl

/-- Every homology class of a short complex in `TopModuleCat ℤ` has a
cycle representative: the cokernel projection in S3-3's `kummerData`
is surjective (`TopModuleCat.cokerπ_surjective`). -/
theorem exists_homologyπ_eq (S : ShortComplex (TopModuleCat ℤ))
    (h : ↥S.homology) : ∃ z : ↥S.cycles, S.homologyπ z = h := by
  obtain ⟨w, hw⟩ := TopModuleCat.cokerπ_surjective (kummerData S).f'
    ((kummerData S).leftHomologyIso.hom (S.leftHomologyIso.inv h))
  refine ⟨(kummerData S).cyclesIso.inv w, ?_⟩
  have eA : S.homologyπ ((kummerData S).cyclesIso.inv w) =
      S.leftHomologyIso.hom (S.leftHomologyπ ((kummerData S).cyclesIso.inv w)) := by
    show (S.leftHomologyπ ≫ S.leftHomologyIso.hom) ((kummerData S).cyclesIso.inv w) = _
    rw [CategoryTheory.ConcreteCategory.comp_apply]
  have eB : S.leftHomologyπ ((kummerData S).cyclesIso.inv w) =
      (kummerData S).leftHomologyIso.inv
        ((kummerData S).π ((kummerData S).cyclesIso.hom
          ((kummerData S).cyclesIso.inv w))) := by
    have e := CategoryTheory.ConcreteCategory.congr_hom
      (kummerData S).leftHomologyπ_comp_leftHomologyIso_hom
        ((kummerData S).cyclesIso.inv w)
    rw [CategoryTheory.ConcreteCategory.comp_apply,
      CategoryTheory.ConcreteCategory.comp_apply] at e
    have e2 := congrArg (kummerData S).leftHomologyIso.inv e
    have e3 := CategoryTheory.ConcreteCategory.congr_hom
      (kummerData S).leftHomologyIso.hom_inv_id
        (S.leftHomologyπ ((kummerData S).cyclesIso.inv w))
    rw [CategoryTheory.ConcreteCategory.comp_apply,
      CategoryTheory.ConcreteCategory.id_apply] at e3
    rw [e3] at e2
    exact e2
  have eC : (kummerData S).cyclesIso.hom ((kummerData S).cyclesIso.inv w) = w := by
    have e := CategoryTheory.ConcreteCategory.congr_hom
      (kummerData S).cyclesIso.inv_hom_id w
    rwa [CategoryTheory.ConcreteCategory.comp_apply,
      CategoryTheory.ConcreteCategory.id_apply] at e
  have eD : (kummerData S).π w =
      (TopModuleCat.cokerπ (kummerData S).f') w := rfl
  rw [← eD] at hw
  rw [eA, eB, eC, hw]
  have e2 := CategoryTheory.ConcreteCategory.congr_hom
    (kummerData S).leftHomologyIso.hom_inv_id (S.leftHomologyIso.inv h)
  rw [CategoryTheory.ConcreteCategory.comp_apply,
    CategoryTheory.ConcreteCategory.id_apply] at e2
  rw [e2]
  have e3 := CategoryTheory.ConcreteCategory.congr_hom S.leftHomologyIso.inv_hom_id h
  rwa [CategoryTheory.ConcreteCategory.comp_apply,
    CategoryTheory.ConcreteCategory.id_apply] at e3

/-- `E[3]` is `3`-torsion as a `ℤ`-module. -/
theorem three_zsmul_E3 (T : ↥E3) : (3 : ℤ) • T = 0 := by
  apply Subtype.ext
  show (3 : ℤ) • T.1 = 0
  exact mem_E3.mp T.2

/-- Hence `2 • T = -T` on `E[3]`: the arithmetic input of the centre
trick (`-2 = 1` in characteristic `3`). -/
theorem two_zsmul_E3 (T : ↥E3) : (2 : ℤ) • T = -T := by
  have h3 : (3 : ℤ) • T = (2 : ℤ) • T + T := by
    rw [show (3 : ℤ) = 2 + 1 by norm_num, add_smul, one_smul]
  rw [three_zsmul_E3 T] at h3
  exact eq_neg_of_add_eq_zero_left h3.symm

/-! ## §1. The finite quotient `G_K ⧸ E3ActionKernel` and its action -/

/-- The action kernel is a normal subgroup: conjugation acts by
conjugation on `E[3]`, and the identity action is fixed by it. -/
instance : E3ActionKernel.Normal :=
  ⟨fun σ hσ g => by
    rw [mem_E3ActionKernel] at hσ ⊢
    intro T
    have e : galActE3 (g * σ * g⁻¹) T =
        galActE3 g (galActE3 σ (galActE3 g⁻¹ T)) := by
      rw [galActE3_mul, galActE3_mul]
    rw [e, hσ, ← galActE3_mul, mul_inv_cancel, galActE3_one]⟩

/-- The finite quotient Galois group `Gal(E3Field/K43)` in its
quotient-group form `G_K ⧸ E3ActionKernel` (the subgroup is
`galSubgroup E3Field` by S3-8's `galSubgroup_E3Field_eq`). -/
abbrev Q43 : Type := Field.absoluteGaloisGroup K43 ⧸ E3ActionKernel

/-- The action kernel is open: it is the finite intersection, over the
finitely many points of `E[3]`, of the open orbit fibres.  Hence the
quotient `Q43` is discrete — the topological shadow of the quotient
being a finite group. -/
theorem E3ActionKernel_isOpen :
    IsOpen (E3ActionKernel : Set (Field.absoluteGaloisGroup K43)) := by
  have hset : (E3ActionKernel : Set (Field.absoluteGaloisGroup K43)) =
      ⋂ T : ↥E3, {σ | galActE3 σ T = T} := by
    ext σ
    simp only [SetLike.mem_coe, mem_E3ActionKernel, Set.mem_iInter,
      Set.mem_ofPred_eq]
  rw [hset]
  apply isOpen_iInter_of_finite
  intro T
  have hfib : {σ : Field.absoluteGaloisGroup K43 | galActE3 σ T = T} =
      {σ | σ • T.1 = T.1} := by
    ext σ
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      have h1 : (galActE3 σ T).1 = T.1 := congrArg Subtype.val h
      show σ • T.1 = T.1
      rw [galAct_smul]
      exact h1
    · intro h
      apply Subtype.ext
      show galAct σ T.1 = T.1
      rw [← galAct_smul]
      exact h
  rw [hfib]
  exact orbit_fiber_isOpen T.1 T.1

instance : DiscreteTopology Q43 :=
  QuotientGroup.discreteTopology E3ActionKernel_isOpen

/-- The projection `G_K → Q43` as a continuous monoid homomorphism. -/
noncomputable def quotProj : Field.absoluteGaloisGroup K43 →ₜ* Q43 where
  toMonoidHom := QuotientGroup.mk' E3ActionKernel
  continuous_toFun := QuotientGroup.isOpenQuotientMap_mk.continuous

theorem quotProj_apply (σ : Field.absoluteGaloisGroup K43) :
    quotProj σ = QuotientGroup.mk σ :=
  QuotientGroup.mk'_apply E3ActionKernel σ

/-- The `G_K`-action on `E[3]`, bundled as a monoid homomorphism into
the `ℤ`-linear automorphisms of `E[3]` (the pin has no group instance
on `M ≃+ M`; the linear-equivalence group is the available target). -/
noncomputable def galActE3LinHom :
    Field.absoluteGaloisGroup K43 →* (↥E3 ≃ₗ[ℤ] ↥E3) where
  toFun σ := (galActE3 σ).toIntLinearEquiv
  map_one' := by
    apply LinearEquiv.ext
    intro T
    show galActE3 1 T = T
    exact galActE3_one T
  map_mul' := by
    intro σ τ
    apply LinearEquiv.ext
    intro T
    show galActE3 (σ * τ) T = galActE3 σ (galActE3 τ T)
    exact galActE3_mul σ τ T

/-- The descended action of the finite quotient `Q43` on `E[3]`
(faithful by construction: `Q43` is the Galois group modulo the
action kernel). -/
noncomputable def quotAct : Q43 →* (↥E3 ≃ₗ[ℤ] ↥E3) :=
  QuotientGroup.lift E3ActionKernel galActE3LinHom (by
    intro σ hσ
    rw [MonoidHom.mem_ker]
    apply LinearEquiv.ext
    intro T
    show galActE3 σ T = T
    rw [mem_E3ActionKernel] at hσ
    exact hσ T)

theorem quotAct_mk (σ : Field.absoluteGaloisGroup K43) :
    quotAct (QuotientGroup.mk σ) = (galActE3 σ).toIntLinearEquiv :=
  QuotientGroup.lift_mk E3ActionKernel _ σ

theorem quotAct_apply_mk (σ : Field.absoluteGaloisGroup K43) (T : ↥E3) :
    quotAct (QuotientGroup.mk σ) T = galActE3 σ T := by
  rw [quotAct_mk]
  rfl

/-- The quotient action as a `MulAction` (for `smul` manipulations). -/
instance : MulAction Q43 ↥E3 where
  smul := fun q T => quotAct q T
  one_smul := fun T => by
    show quotAct 1 T = T
    rw [map_one]
    rfl
  mul_smul := fun q₁ q₂ T => by
    show quotAct (q₁ * q₂) T = quotAct q₁ (quotAct q₂ T)
    rw [map_mul]
    rfl

theorem smul_quotAct (q : Q43) (T : ↥E3) : q • T = quotAct q T := rfl

/-- The quotient action on `E[3]` as a continuous `ℤ`-linear map
(continuity is automatic: both groups are discrete). -/
noncomputable def quotCLM (q : Q43) : ↥E3 →L[ℤ] ↥E3 where
  toLinearMap := (quotAct q).toLinearMap
  cont := continuous_of_discreteTopology

theorem quotCLM_apply (q : Q43) (T : ↥E3) : quotCLM q T = quotAct q T :=
  rfl

theorem quotCLM_one : quotCLM 1 = ContinuousLinearMap.id ℤ ↥E3 := by
  apply ContinuousLinearMap.ext
  intro T
  show quotAct 1 T = T
  rw [map_one]
  rfl

theorem quotCLM_mul (q₁ q₂ : Q43) :
    quotCLM (q₁ * q₂) = (quotCLM q₁).comp (quotCLM q₂) := by
  apply ContinuousLinearMap.ext
  intro T
  show quotAct (q₁ * q₂) T = quotAct q₁ (quotAct q₂ T)
  rw [map_mul]
  rfl

/-- The continuous representation of the finite quotient `Q43` on
`E[3]`. -/
noncomputable def quotContRep : ContRepresentation ℤ Q43 ↥E3 where
  toMonoidHom :=
    { toFun := quotCLM
      map_one' := quotCLM_one
      map_mul' := quotCLM_mul }

/-- `E[3]` as a discrete representation of the finite quotient
`Gal(E3Field/K43)`. -/
noncomputable def E3TopRepQuot : TopRep ℤ Q43 :=
  TopRep.of quotContRep

/-! ## §2. The inflation map and the first segment -/

/-- The intertwining map identifying the restriction of
`E3TopRepQuot` along the projection with `E3TopRep`: both actions are
`σ ↦ galActE3 σ`. -/
noncomputable def thetaQuotIntertwining :
    (TopRep.res (quotProj : Field.absoluteGaloisGroup K43 →* Q43)
      E3TopRepQuot).ρ →ⁱL E3TopRep.ρ where
  toContinuousLinearMap := ContinuousLinearMap.id ℤ ↥E3
  isIntertwining' := fun σ => by
    apply ContinuousLinearMap.ext
    intro T
    show quotAct (quotProj σ) T = galActE3 σ T
    exact quotAct_apply_mk σ T

noncomputable def thetaQuot :
    TopRep.res (quotProj : Field.absoluteGaloisGroup K43 →* Q43)
        E3TopRepQuot ⟶ E3TopRep :=
  TopRep.ofHom thetaQuotIntertwining

/-- **Inflation** `H¹(Q43, E[3]) → H¹(G_K, E[3])` along the quotient
projection, by the pin's continuous-cohomology functoriality. -/
noncomputable def inflationE3 :
    ↥(continuousCohomology 1 E3TopRepQuot) →+
      ↥(continuousCohomology 1 E3TopRep) :=
  (ContinuousCohomology.map quotProj thetaQuot 1).hom.toAddMonoidHom

/-- The `sc`-to-`sc'` transport for the quotient representation
(S3-3's `kummerIsoSc'`, generic in the representation). -/
noncomputable def kummerIsoSc_quot' :
    ((TopRep.homogeneousCochains E3TopRepQuot).sc 1) ≅
      ((TopRep.homogeneousCochains E3TopRepQuot).sc' 0 1 2) :=
  (TopRep.homogeneousCochains E3TopRepQuot).isoSc' 0 1 2
    (ComplexShape.prev_eq' (ComplexShape.up ℕ) (ComplexShape.up_mk 0 1 rfl))
    (ComplexShape.next_eq' (ComplexShape.up ℕ) (ComplexShape.up_mk 1 2 rfl))

noncomputable def kummerTransportQuot :
    ↥(((TopRep.homogeneousCochains E3TopRepQuot).sc' 0 1 2).homology) →+
      ↥(continuousCohomology 1 E3TopRepQuot) where
  toFun := (ShortComplex.homologyMap kummerIsoSc_quot'.inv)
  map_zero' := map_zero _
  map_add' := fun x y => map_add _ x y

noncomputable def kummerTransportQuotInv :
    ↥(continuousCohomology 1 E3TopRepQuot) →+
      ↥(((TopRep.homogeneousCochains E3TopRepQuot).sc' 0 1 2).homology) where
  toFun := (ShortComplex.homologyMap kummerIsoSc_quot'.hom)
  map_zero' := map_zero _
  map_add' := fun x y => map_add _ x y

theorem kummerTransportQuotInv_kummerTransportQuot
    (x : ↥(((TopRep.homogeneousCochains E3TopRepQuot).sc' 0 1 2).homology)) :
    kummerTransportQuotInv (kummerTransportQuot x) = x := by
  have hcomp : (ShortComplex.homologyMap kummerIsoSc_quot'.inv) ≫
        (ShortComplex.homologyMap kummerIsoSc_quot'.hom) = 𝟙 _ := by
    rw [← ShortComplex.homologyMap_comp, Iso.inv_hom_id,
      ShortComplex.homologyMap_id]
  have happ := ConcreteCategory.congr_hom hcomp x
  exact happ

theorem kummerTransportQuot_kummerTransportQuotInv
    (x : ↥(continuousCohomology 1 E3TopRepQuot)) :
    kummerTransportQuot (kummerTransportQuotInv x) = x := by
  have hcomp : (ShortComplex.homologyMap kummerIsoSc_quot'.hom) ≫
        (ShortComplex.homologyMap kummerIsoSc_quot'.inv) = 𝟙 _ := by
    rw [← ShortComplex.homologyMap_comp, Iso.hom_inv_id,
      ShortComplex.homologyMap_id]
  have happ := ConcreteCategory.congr_hom hcomp x
  exact happ

theorem kummerTransportQuot_eq_zero_iff
    (x : ↥(((TopRep.homogeneousCochains E3TopRepQuot).sc' 0 1 2).homology)) :
    kummerTransportQuot x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h2 := congrArg kummerTransportQuotInv h
    rw [map_zero, kummerTransportQuotInv_kummerTransportQuot] at h2
    exact h2
  · intro h
    rw [h]
    exact map_zero _

/-- The `sc' 0 1 2` morphism induced by inflation along `quotProj`
(continuous-cohomology functoriality at the short-complex level). -/
noncomputable def psiQ :
    ((TopRep.homogeneousCochains E3TopRepQuot).sc' 0 1 2) ⟶
      ((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2) :=
  (HomologicalComplex.shortComplexFunctor' (TopModuleCat ℤ)
    (ComplexShape.up ℕ) 0 1 2).map
    (ContinuousCohomology.cochainsMap quotProj thetaQuot)

/-- The `sc 1` morphism induced by inflation along `quotProj`
(the morphism whose `homologyMap` is `inflationE3`). -/
noncomputable def thetaQ :
    ((TopRep.homogeneousCochains E3TopRepQuot).sc 1) ⟶
      ((TopRep.homogeneousCochains E3TopRep).sc 1) :=
  (HomologicalComplex.shortComplexFunctor (TopModuleCat ℤ)
    (ComplexShape.up ℕ) 1).map
    (ContinuousCohomology.cochainsMap quotProj thetaQuot)

/-- Inflation commutes with the `sc`/`sc'` transports (naturality of
the pin's `natIsoSc'` at the inflation cochain map). -/
theorem inflationE3_kummerTransportQuot
    (x : ↥(((TopRep.homogeneousCochains E3TopRepQuot).sc' 0 1 2).homology)) :
    inflationE3 (kummerTransportQuot x) =
      kummerTransport (ShortComplex.homologyMap psiQ x) := by
  have hnat : thetaQ ≫ kummerIsoSc'.hom =
      kummerIsoSc_quot'.hom ≫ psiQ :=
    (HomologicalComplex.natIsoSc' (TopModuleCat ℤ) (ComplexShape.up ℕ) 0 1 2
      (ComplexShape.prev_eq' (ComplexShape.up ℕ) (ComplexShape.up_mk 0 1 rfl))
      (ComplexShape.next_eq' (ComplexShape.up ℕ) (ComplexShape.up_mk 1 2 rfl))).hom.naturality
        (ContinuousCohomology.cochainsMap quotProj thetaQuot)
  have key : kummerIsoSc_quot'.inv ≫ thetaQ = psiQ ≫ kummerIsoSc'.inv := by
    rw [Iso.inv_comp_eq, ← CategoryTheory.Category.assoc, ← hnat,
      CategoryTheory.Category.assoc, Iso.hom_inv_id,
      CategoryTheory.Category.comp_id]
  have e1 := CategoryTheory.ConcreteCategory.congr_hom
    (ShortComplex.homologyMap_comp kummerIsoSc_quot'.inv thetaQ) x
  have e2 := CategoryTheory.ConcreteCategory.congr_hom
    (ShortComplex.homologyMap_comp psiQ kummerIsoSc'.inv) x
  rw [key] at e1
  rw [CategoryTheory.ConcreteCategory.comp_apply] at e1 e2
  show (ShortComplex.homologyMap thetaQ)
      ((ShortComplex.homologyMap kummerIsoSc_quot'.inv) x) =
    (ShortComplex.homologyMap kummerIsoSc'.inv)
      ((ShortComplex.homologyMap psiQ) x)
  exact e1.symm.trans e2
/-- The `τ₂`-component of the restriction morphism: a restricted
cocycle evaluates at the underlying arguments.  Definitional, like
S3-5's `psiM_tau₂_kummerCochain_apply` (which is stated only for the
Kummer cocycle). -/
theorem psiM_tau₂_apply (M : IntermediateField K43 Kbar)
    (F : ↥((TopRep.homogeneousCochains E3TopRep).X 1))
    (x y : ↥(galSubgroup M)) :
    (((psiM M).τ₂ F).1 x y : ↥E3) = (F.1 x.1 y.1 : ↥E3) := rfl

/-- The `τ₂`-component of the inflation morphism: a quotient cocycle
evaluates at the projected arguments.  Definitional, in the `quotProj`
form of the projection. -/
theorem psiQ_tau₂_apply
    (F : ↥((TopRep.homogeneousCochains E3TopRepQuot).X 1))
    (x y : Field.absoluteGaloisGroup K43) :
    (((psiQ).τ₂ F).1 x y : ↥E3) =
      (F.1 (quotProj x) (quotProj y) : ↥E3) := rfl

/-! ## §3. Pointwise cocycle calculus

The descent and the vanishing argument are computations with
inhomogeneous cocycles.  The values `F.1 x y` of a homogeneous
cochain live in the resolution carrier `↥(X.resolutionX 0)`; for the
two representations of interest that carrier is, by the definition
of the resolution, the type `↥E3` itself, and the transport is
recorded once and for all in `cochainVal` / `cochainValQuot`, so
that all subsequent algebra is in genuine `↥E3` terms. -/

/-- The inhomogeneous values of a `G_K`-cocycle, as genuine `↥E3`
terms. -/
def cochainVal
    (F : ↥((TopRep.homogeneousCochains E3TopRep).X 1))
    (x y : Field.absoluteGaloisGroup K43) : ↥E3 :=
  F.1 x y

/-- The inhomogeneous values of a `Q43`-cocycle, as genuine `↥E3`
terms. -/
def cochainValQuot
    (Fq : ↥((TopRep.homogeneousCochains E3TopRepQuot).X 1))
    (x y : Q43) : ↥E3 :=
  Fq.1 x y

/-- Invariance of a homogeneous `1`-cochain over `G_K`, in
inhomogeneous form: `F a b = x · F (x⁻¹a) (x⁻¹b)` read backwards. -/
theorem cochain_smul_formula_E3
    (F : ↥((TopRep.homogeneousCochains E3TopRep).X 1))
    (x a b : Field.absoluteGaloisGroup K43) :
    E3TopRep.ρ x (F.1 (x⁻¹ * a) (x⁻¹ * b)) = F.1 a b := by
  have hinv : ∀ g : Field.absoluteGaloisGroup K43,
      (TopRep.resolutionX E3TopRep 2).ρ g F.1 = F.1 :=
    (ContRepresentation.mem_invariants F.1).mp F.2
  have e := DFunLike.congr_fun (DFunLike.congr_fun (hinv x) a) b
  have happ1 : ((TopRep.resolutionX E3TopRep 2).ρ x F.1) a =
      (TopRep.resolutionX E3TopRep 1).ρ x (F.1 (x⁻¹ * a)) :=
    ContRepresentation.coind₁_apply_apply _ _ _ _
  have happ2 : ((TopRep.resolutionX E3TopRep 1).ρ x (F.1 (x⁻¹ * a))) b =
      E3TopRep.ρ x (F.1 (x⁻¹ * a) (x⁻¹ * b)) :=
    ContRepresentation.coind₁_apply_apply _ _ _ _
  rwa [happ1, happ2] at e

/-- Invariance of a homogeneous `1`-cochain over `Q43`, in
inhomogeneous form. -/
theorem cochain_smul_formula_Quot
    (Fq : ↥((TopRep.homogeneousCochains E3TopRepQuot).X 1))
    (x a b : Q43) :
    E3TopRepQuot.ρ x (Fq.1 (x⁻¹ * a) (x⁻¹ * b)) = Fq.1 a b := by
  have hinv : ∀ g : Q43,
      (TopRep.resolutionX E3TopRepQuot 2).ρ g Fq.1 = Fq.1 :=
    (ContRepresentation.mem_invariants Fq.1).mp Fq.2
  have e := DFunLike.congr_fun (DFunLike.congr_fun (hinv x) a) b
  have happ1 : ((TopRep.resolutionX E3TopRepQuot 2).ρ x Fq.1) a =
      (TopRep.resolutionX E3TopRepQuot 1).ρ x (Fq.1 (x⁻¹ * a)) :=
    ContRepresentation.coind₁_apply_apply _ _ _ _
  have happ2 : ((TopRep.resolutionX E3TopRepQuot 1).ρ x
        (Fq.1 (x⁻¹ * a))) b =
      E3TopRepQuot.ρ x (Fq.1 (x⁻¹ * a) (x⁻¹ * b)) :=
    ContRepresentation.coind₁_apply_apply _ _ _ _
  rwa [happ1, happ2] at e

/-- The cocycle identity of a homogeneous `1`-cocycle, pointwise:
`F y z - (F x z - F x y) = 0` (the `d₂` formula of `d2_apply_gen`). -/
theorem cochain_cocycle_id {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] (X : TopRep ℤ Γ)
    (F : ↥((TopRep.homogeneousCochains X).X 1))
    (hF : ((TopRep.homogeneousCochains X).d 1 2).hom F = 0)
    (x y z : Γ) :
    F.1 y z - (F.1 x z - F.1 x y) = 0 := by
  have h1 : (TopRep.d X 2).hom F.1 = 0 := by
    have e := hF
    rw [TopRep.homogeneousCochains.d_eq] at e
    exact congrArg Subtype.val e
  have e := DFunLike.congr_fun (DFunLike.congr_fun
    (DFunLike.congr_fun h1 x) y) z
  rw [d2_apply_gen X F.1 x y z] at e
  simpa using e

/-- The inhomogeneous cocycle identity for a `G_K`-cocycle:
`φ (s * t) = φ s + s · φ t` for `φ(t) = F 1 t`. -/
theorem phi_cocycle_E3
    (F : ↥((TopRep.homogeneousCochains E3TopRep).X 1))
    (hF : ((TopRep.homogeneousCochains E3TopRep).d 1 2).hom F = 0)
    (s t : Field.absoluteGaloisGroup K43) :
    cochainVal F 1 (s * t) =
      cochainVal F 1 s + galActE3 s (cochainVal F 1 t) := by
  have h := cochain_cocycle_id E3TopRep F hF 1 s (s * t)
  have e : F.1 s (s * t) = E3TopRep.ρ s (F.1 1 t) := by
    have h2 := cochain_smul_formula_E3 F s s (s * t)
    rw [inv_mul_cancel, inv_mul_cancel_left] at h2
    exact h2.symm
  rw [e] at h
  have h4 : cochainVal F 1 (s * t) =
      galActE3 s (cochainVal F 1 t) + cochainVal F 1 s :=
    sub_eq_iff_eq_add.mp (sub_eq_zero.mp h).symm
  exact h4.trans (add_comm _ _)

/-- The inhomogeneous cocycle identity for a `Q43`-cocycle, with the
quotient action in its `quotAct` form. -/
theorem phi_cocycle_Quot
    (Fq : ↥((TopRep.homogeneousCochains E3TopRepQuot).X 1))
    (hFq : ((TopRep.homogeneousCochains E3TopRepQuot).d 1 2).hom Fq = 0)
    (s t : Q43) :
    cochainValQuot Fq 1 (s * t) =
      cochainValQuot Fq 1 s + quotAct s (cochainValQuot Fq 1 t) := by
  have h := cochain_cocycle_id E3TopRepQuot Fq hFq 1 s (s * t)
  have e : Fq.1 s (s * t) = E3TopRepQuot.ρ s (Fq.1 1 t) := by
    have h2 := cochain_smul_formula_Quot Fq s s (s * t)
    rw [inv_mul_cancel, inv_mul_cancel_left] at h2
    exact h2.symm
  rw [e] at h
  have h4 : cochainValQuot Fq 1 (s * t) =
      quotAct s (cochainValQuot Fq 1 t) + cochainValQuot Fq 1 s :=
    sub_eq_iff_eq_add.mp (sub_eq_zero.mp h).symm
  exact h4.trans (add_comm _ _)

/-- The smul formula for a `Q43`-cocycle, with the quotient action in
its `quotAct` form and values in `cochainValQuot` form. -/
theorem smul_formula_Quot
    (Fq : ↥((TopRep.homogeneousCochains E3TopRepQuot).X 1))
    (x a b : Q43) :
    quotAct x (cochainValQuot Fq (x⁻¹ * a) (x⁻¹ * b)) =
      cochainValQuot Fq a b :=
  cochain_smul_formula_Quot Fq x a b

/-- A `1`-cocycle vanishes at `(1, 1)`. -/
theorem cochain_one_one {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] (X : TopRep ℤ Γ)
    (F : ↥((TopRep.homogeneousCochains X).X 1))
    (hF : ((TopRep.homogeneousCochains X).d 1 2).hom F = 0) :
    F.1 1 1 = 0 := by
  have h := cochain_cocycle_id X F hF 1 1 1
  rwa [sub_self, sub_zero] at h

/-- A `Q43`-cocycle vanishes at `(1, 1)`, in `cochainValQuot` form. -/
theorem cochain_one_one_Quot
    (Fq : ↥((TopRep.homogeneousCochains E3TopRepQuot).X 1))
    (hFq : ((TopRep.homogeneousCochains E3TopRepQuot).d 1 2).hom Fq = 0) :
    cochainValQuot Fq 1 1 = 0 :=
  cochain_one_one E3TopRepQuot Fq hFq

/-- The cycle condition of a `sc'`-cycle, as a vanishing differential
on its `iCycles` representative. -/
theorem cycle_condition {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] (X : TopRep ℤ Γ)
    (z : ↥(((TopRep.homogeneousCochains X).sc' 0 1 2).cycles)) :
    ((TopRep.homogeneousCochains X).d 1 2).hom
      (((TopRep.homogeneousCochains X).sc' 0 1 2).iCycles z) = 0 := by
  have h := CategoryTheory.ConcreteCategory.congr_hom
    (ShortComplex.iCycles_g ((TopRep.homogeneousCochains X).sc' 0 1 2)) z
  rw [CategoryTheory.ConcreteCategory.comp_apply] at h
  have hg := HomologicalComplex.shortComplexFunctor'_obj_g
    (TopModuleCat ℤ) (ComplexShape.up ℕ) 0 1 2
    (TopRep.homogeneousCochains X)
  rw [hg] at h
  exact h

/-! ## §4. Descent: exactness at the middle spot

A class in `H¹(G_K, E[3])` restricting to `0` on the subgroup
`Gal(Kbar/E3Field)` is inflated from the finite quotient
`Q43 = G_K ⧸ E3ActionKernel`.  The descent is at the level of
cocycles: the bounding `0`-cochain on the subgroup is constant
(invariance plus triviality of the subgroup's action), so the
inhomogeneous form vanishes on the action kernel, and the cocycle
descends along the choice of lifts `secQ`. -/

/-- Membership transport across S3-8's identification of the fixing
subgroup of the division field with the action kernel. -/
theorem mem_E3ActionKernel_of_mem_galSubgroup
    {σ : Field.absoluteGaloisGroup K43} (hσ : σ ∈ galSubgroup E3Field) :
    σ ∈ E3ActionKernel := by
  rwa [galSubgroup_E3Field_eq] at hσ

/-- Membership transport across S3-8's identification, backwards. -/
theorem mem_galSubgroup_of_mem_E3ActionKernel
    {σ : Field.absoluteGaloisGroup K43} (hσ : σ ∈ E3ActionKernel) :
    σ ∈ galSubgroup E3Field := by
  rwa [← galSubgroup_E3Field_eq] at hσ

/-- **Vanishing on the subgroup.**  If the restriction of the class of
a cycle `z` to the `E3Field` subgroup vanishes, then the inhomogeneous
form `φ(t) = F 1 t` of its cocycle representative vanishes on the
subgroup. -/
theorem phi_vanishes_of_resSub
    (z : ↥(((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).cycles))
    (hres : ((TopRep.homogeneousCochains (E3TopRepSub E3Field)).sc' 0 1 2).homologyπ
      (ShortComplex.cyclesMap (psiM E3Field) z) = 0) :
    ∀ y : ↥(galSubgroup E3Field),
      cochainVal
        (((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).iCycles z)
        1 y.1 = 0 := by
  obtain ⟨b₀, hb₀⟩ := (homologyπ_eq_zero_iff _ _).mp hres
  have hb1 : (TopRep.d (E3TopRepSub E3Field) 1).hom b₀.1 =
      ((psiM E3Field).τ₂
        (((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).iCycles z)).1 := by
    have e1 : ((TopRep.homogeneousCochains (E3TopRepSub E3Field)).d 0 1).hom b₀ =
        ((TopRep.homogeneousCochains (E3TopRepSub E3Field)).sc' 0 1 2).iCycles
          (ShortComplex.cyclesMap (psiM E3Field) z) := hb₀
    rw [TopRep.homogeneousCochains.d_eq] at e1
    have e2 := congrArg Subtype.val e1
    have e3 := CategoryTheory.ConcreteCategory.congr_hom
      (ShortComplex.cyclesMap_i (psiM E3Field)) z
    rw [CategoryTheory.ConcreteCategory.comp_apply,
      CategoryTheory.ConcreteCategory.comp_apply] at e3
    exact e2.trans (congrArg Subtype.val e3)
  have hF : ∀ x y : ↥(galSubgroup E3Field), b₀.1 y - b₀.1 x =
      (((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).iCycles z).1 x.1
        y.1 := by
    intro x y
    have e := DFunLike.congr_fun (DFunLike.congr_fun hb1 x) y
    rw [d1_apply_gen] at e
    rw [e, psiM_tau₂_apply]
  have hconst : ∀ x : ↥(galSubgroup E3Field), b₀.1 x = b₀.1 1 := by
    intro x
    have hinv : ∀ g : ↥(galSubgroup E3Field),
        (TopRep.resolutionX (E3TopRepSub E3Field) 1).ρ g b₀.1 = b₀.1 :=
      (ContRepresentation.mem_invariants b₀.1).mp b₀.2
    have e : ((TopRep.resolutionX (E3TopRepSub E3Field) 1).ρ x b₀.1) x =
        b₀.1 x := by rw [hinv x]
    have happ : ((TopRep.resolutionX (E3TopRepSub E3Field) 1).ρ x b₀.1) x =
        (E3TopRepSub E3Field).ρ x (b₀.1 (x⁻¹ * x)) :=
      ContRepresentation.coind₁_apply_apply _ _ _ _
    rw [happ, inv_mul_cancel] at e
    have hx : x.1 ∈ E3ActionKernel :=
      mem_E3ActionKernel_of_mem_galSubgroup x.2
    have eT : (E3TopRepSub E3Field).ρ x (b₀.1 1) = b₀.1 1 :=
      mem_E3ActionKernel.mp hx (b₀.1 1)
    rw [eT] at e
    exact e.symm
  intro y
  have h := hF 1 y
  rw [hconst y, sub_self] at h
  exact h.symm

/-- The inhomogeneous form of a `G_K`-cocycle, at a general pair:
`F x y = x · φ(x⁻¹y)`. -/
theorem phi_apply_E3
    (F : ↥((TopRep.homogeneousCochains E3TopRep).X 1))
    (x y : Field.absoluteGaloisGroup K43) :
    cochainVal F x y = galActE3 x (cochainVal F 1 (x⁻¹ * y)) := by
  have h := cochain_smul_formula_E3 F x x y
  rw [inv_mul_cancel] at h
  exact h.symm

/-- **Descent identity.**  A cocycle whose inhomogeneous form
vanishes on the action kernel is invariant under right translation
of its arguments by kernel elements. -/
theorem cochain_descent_eq
    (F : ↥((TopRep.homogeneousCochains E3TopRep).X 1))
    (hF : ((TopRep.homogeneousCochains E3TopRep).d 1 2).hom F = 0)
    (hvan : ∀ t : Field.absoluteGaloisGroup K43, t ∈ E3ActionKernel →
      cochainVal F 1 t = 0)
    (x y : Field.absoluteGaloisGroup K43)
    {n m : Field.absoluteGaloisGroup K43} (hn : n ∈ E3ActionKernel)
    (hm : m ∈ E3ActionKernel) :
    cochainVal F (x * n) (y * m) = cochainVal F x y := by
  have e3 : cochainVal F 1 (n⁻¹ * ((x⁻¹ * y) * m)) =
      galActE3 n⁻¹ (cochainVal F 1 (x⁻¹ * y)) := by
    have s1 : cochainVal F 1 (n⁻¹ * ((x⁻¹ * y) * m)) =
        cochainVal F 1 n⁻¹ + galActE3 n⁻¹ (cochainVal F 1 ((x⁻¹ * y) * m)) :=
      phi_cocycle_E3 F hF n⁻¹ ((x⁻¹ * y) * m)
    have s2 : cochainVal F 1 ((x⁻¹ * y) * m) =
        cochainVal F 1 (x⁻¹ * y) + galActE3 (x⁻¹ * y) (cochainVal F 1 m) :=
      phi_cocycle_E3 F hF (x⁻¹ * y) m
    have s3 : cochainVal F 1 m = 0 := hvan m hm
    have s4 : cochainVal F 1 n⁻¹ = 0 := hvan n⁻¹ (inv_mem hn)
    calc cochainVal F 1 (n⁻¹ * ((x⁻¹ * y) * m))
        = cochainVal F 1 n⁻¹ +
            galActE3 n⁻¹ (cochainVal F 1 ((x⁻¹ * y) * m)) := s1
      _ = cochainVal F 1 n⁻¹ + galActE3 n⁻¹
            (cochainVal F 1 (x⁻¹ * y) +
              galActE3 (x⁻¹ * y) (cochainVal F 1 m)) := by rw [s2]
      _ = cochainVal F 1 n⁻¹ + galActE3 n⁻¹
            (cochainVal F 1 (x⁻¹ * y) + galActE3 (x⁻¹ * y) 0) := by
          rw [s3]
      _ = galActE3 n⁻¹ (cochainVal F 1 (x⁻¹ * y)) := by
          rw [map_zero, add_zero, s4, zero_add]
  rw [phi_apply_E3 F (x * n) (y * m)]
  have e2 : (x * n)⁻¹ * (y * m) = n⁻¹ * ((x⁻¹ * y) * m) := by group
  rw [e2, e3]
  have e4 : galActE3 (x * n) (galActE3 n⁻¹ (cochainVal F 1 (x⁻¹ * y))) =
      galActE3 x (cochainVal F 1 (x⁻¹ * y)) :=
    (galActE3_mul (x * n) n⁻¹ (cochainVal F 1 (x⁻¹ * y))).symm.trans
      (by rw [mul_assoc, mul_inv_cancel, mul_one])
  rw [e4]
  exact (phi_apply_E3 F x y).symm

/-- A choice of lift of each quotient element to `G_K`. -/
noncomputable def secQ (u : Q43) : Field.absoluteGaloisGroup K43 :=
  Classical.choose (QuotientGroup.mk_surjective u)

theorem secQ_spec (u : Q43) : QuotientGroup.mk (secQ u) = u :=
  Classical.choose_spec (QuotientGroup.mk_surjective u)

/-- The descended values do not depend on the lifts: `F` at the
chosen lifts of `u, v` equals `F` at any other lifts. -/
theorem cochain_descend_apply
    (F : ↥((TopRep.homogeneousCochains E3TopRep).X 1))
    (hF : ((TopRep.homogeneousCochains E3TopRep).d 1 2).hom F = 0)
    (hvan : ∀ t : Field.absoluteGaloisGroup K43, t ∈ E3ActionKernel →
      cochainVal F 1 t = 0)
    (u v : Q43) (x y : Field.absoluteGaloisGroup K43)
    (hx : QuotientGroup.mk x = u) (hy : QuotientGroup.mk y = v) :
    cochainVal F (secQ u) (secQ v) = cochainVal F x y := by
  have ha : secQ u = x * (x⁻¹ * secQ u) := by rw [mul_inv_cancel_left]
  have hb : secQ v = y * (y⁻¹ * secQ v) := by rw [mul_inv_cancel_left]
  have hn : x⁻¹ * secQ u ∈ E3ActionKernel :=
    (QuotientGroup.eq).mp (hx.trans (secQ_spec u).symm)
  have hm : y⁻¹ * secQ v ∈ E3ActionKernel :=
    (QuotientGroup.eq).mp (hy.trans (secQ_spec v).symm)
  rw [ha, hb]
  exact cochain_descent_eq F hF hvan x y hn hm

/-- The descended `2`-cochain of the resolution over `Q43`
(continuity is free: `Q43` is discrete). -/
noncomputable def descendedCochainFun
    (F : ↥((TopRep.homogeneousCochains E3TopRep).X 1)) :
    ↥(TopRep.resolutionX E3TopRepQuot 2) :=
  ⟨fun u => ⟨fun v => cochainVal F (secQ u) (secQ v),
    continuous_of_discreteTopology⟩, continuous_of_discreteTopology⟩

theorem descendedCochainFun_invariant
    (F : ↥((TopRep.homogeneousCochains E3TopRep).X 1))
    (hF : ((TopRep.homogeneousCochains E3TopRep).d 1 2).hom F = 0)
    (hvan : ∀ t : Field.absoluteGaloisGroup K43, t ∈ E3ActionKernel →
      cochainVal F 1 t = 0) (q : Q43) :
    (TopRep.resolutionX E3TopRepQuot 2).ρ q (descendedCochainFun F) =
      descendedCochainFun F := by
  ext u v
  have happ1 : ((TopRep.resolutionX E3TopRepQuot 2).ρ q
        (descendedCochainFun F)) u =
      (TopRep.resolutionX E3TopRepQuot 1).ρ q
        (descendedCochainFun F (q⁻¹ * u)) :=
    ContRepresentation.coind₁_apply_apply _ _ _ _
  have happ2 : ((TopRep.resolutionX E3TopRepQuot 1).ρ q
        (descendedCochainFun F (q⁻¹ * u))) v =
      E3TopRepQuot.ρ q (descendedCochainFun F (q⁻¹ * u) (q⁻¹ * v)) :=
    ContRepresentation.coind₁_apply_apply _ _ _ _
  rw [happ1, happ2]
  have e1 : descendedCochainFun F (q⁻¹ * u) (q⁻¹ * v) =
      cochainVal F ((secQ q)⁻¹ * secQ u) ((secQ q)⁻¹ * secQ v) := by
    show cochainVal F (secQ (q⁻¹ * u)) (secQ (q⁻¹ * v)) =
      cochainVal F ((secQ q)⁻¹ * secQ u) ((secQ q)⁻¹ * secQ v)
    refine cochain_descend_apply F hF hvan (q⁻¹ * u) (q⁻¹ * v)
      ((secQ q)⁻¹ * secQ u) ((secQ q)⁻¹ * secQ v) ?_ ?_
    · have e : QuotientGroup.mk ((secQ q)⁻¹ * secQ u) =
          quotProj ((secQ q)⁻¹ * secQ u) := (quotProj_apply _).symm
      rw [e, map_mul, map_inv, quotProj_apply, quotProj_apply,
        secQ_spec, secQ_spec]
    · have e : QuotientGroup.mk ((secQ q)⁻¹ * secQ v) =
          quotProj ((secQ q)⁻¹ * secQ v) := (quotProj_apply _).symm
      rw [e, map_mul, map_inv, quotProj_apply, quotProj_apply,
        secQ_spec, secQ_spec]
  rw [e1]
  have hact : ∀ T : ↥E3, E3TopRepQuot.ρ q T = galActE3 (secQ q) T := by
    intro T
    show quotAct q T = galActE3 (secQ q) T
    exact (congrArg (fun w => quotAct w T) (secQ_spec q).symm).trans
      (quotAct_apply_mk (secQ q) T)
  have e2 : E3TopRepQuot.ρ q
        (cochainVal F ((secQ q)⁻¹ * secQ u) ((secQ q)⁻¹ * secQ v)) =
      galActE3 (secQ q)
        (cochainVal F ((secQ q)⁻¹ * secQ u) ((secQ q)⁻¹ * secQ v)) :=
    hact _
  exact e2.trans (cochain_smul_formula_E3 F (secQ q) (secQ u) (secQ v))

/-- The descended homogeneous `1`-cochain over `Q43`. -/
noncomputable def descendedCochain
    (F : ↥((TopRep.homogeneousCochains E3TopRep).X 1))
    (hF : ((TopRep.homogeneousCochains E3TopRep).d 1 2).hom F = 0)
    (hvan : ∀ t : Field.absoluteGaloisGroup K43, t ∈ E3ActionKernel →
      cochainVal F 1 t = 0) :
    ↥((TopRep.homogeneousCochains E3TopRepQuot).X 1) :=
  ⟨descendedCochainFun F, descendedCochainFun_invariant F hF hvan⟩

theorem descendedCochain_d
    (F : ↥((TopRep.homogeneousCochains E3TopRep).X 1))
    (hF : ((TopRep.homogeneousCochains E3TopRep).d 1 2).hom F = 0)
    (hvan : ∀ t : Field.absoluteGaloisGroup K43, t ∈ E3ActionKernel →
      cochainVal F 1 t = 0) :
    ((TopRep.homogeneousCochains E3TopRepQuot).d 1 2).hom
      (descendedCochain F hF hvan) = 0 := by
  rw [TopRep.homogeneousCochains.d_eq]
  apply Subtype.ext
  show (TopRep.d E3TopRepQuot 2).hom (descendedCochain F hF hvan).1 = 0
  ext u v w
  rw [d2_apply_gen]
  show F.1 (secQ v) (secQ w) -
      (F.1 (secQ u) (secQ w) - F.1 (secQ u) (secQ v)) = 0
  exact cochain_cocycle_id E3TopRep F hF (secQ u) (secQ v) (secQ w)

/-- The descended cochain as an element of the left-homology kernel
object over `Q43` (S3-3's `kummerKerElem'` pattern). -/
noncomputable def descendedKerElem
    (F : ↥((TopRep.homogeneousCochains E3TopRep).X 1))
    (hF : ((TopRep.homogeneousCochains E3TopRep).d 1 2).hom F = 0)
    (hvan : ∀ t : Field.absoluteGaloisGroup K43, t ∈ E3ActionKernel →
      cochainVal F 1 t = 0) :
    ↥(TopModuleCat.ker
      (((TopRep.homogeneousCochains E3TopRepQuot).sc' 0 1 2).g)) :=
  ⟨descendedCochain F hF hvan, by
    rw [LinearMap.mem_ker]
    have hg := HomologicalComplex.shortComplexFunctor'_obj_g
      (TopModuleCat ℤ) (ComplexShape.up ℕ) 0 1 2
      (TopRep.homogeneousCochains E3TopRepQuot)
    rw [hg]
    simp only [ContinuousLinearMap.coe_coe]
    exact descendedCochain_d F hF hvan⟩

/-- The descended cycle over `Q43`. -/
noncomputable def descendedCycle
    (F : ↥((TopRep.homogeneousCochains E3TopRep).X 1))
    (hF : ((TopRep.homogeneousCochains E3TopRep).d 1 2).hom F = 0)
    (hvan : ∀ t : Field.absoluteGaloisGroup K43, t ∈ E3ActionKernel →
      cochainVal F 1 t = 0) :
    ↥(((TopRep.homogeneousCochains E3TopRepQuot).sc' 0 1 2).cycles) :=
  (kummerData ((TopRep.homogeneousCochains E3TopRepQuot).sc' 0 1 2)).cyclesIso.inv
    (descendedKerElem F hF hvan)

theorem descendedCycle_iCycles
    (F : ↥((TopRep.homogeneousCochains E3TopRep).X 1))
    (hF : ((TopRep.homogeneousCochains E3TopRep).d 1 2).hom F = 0)
    (hvan : ∀ t : Field.absoluteGaloisGroup K43, t ∈ E3ActionKernel →
      cochainVal F 1 t = 0) :
    ((TopRep.homogeneousCochains E3TopRepQuot).sc' 0 1 2).iCycles
        (descendedCycle F hF hvan) =
      descendedCochain F hF hvan := by
  have happ0 := CategoryTheory.ConcreteCategory.congr_hom
    (kummerData ((TopRep.homogeneousCochains E3TopRepQuot).sc' 0 1 2)).cyclesIso_inv_comp_iCycles
    (descendedKerElem F hF hvan)
  have happ : ((TopRep.homogeneousCochains E3TopRepQuot).sc' 0 1 2).iCycles
        (descendedCycle F hF hvan) =
      (kummerData ((TopRep.homogeneousCochains E3TopRepQuot).sc' 0 1 2)).i
        (descendedKerElem F hF hvan) := happ0
  have hval : (kummerData ((TopRep.homogeneousCochains E3TopRepQuot).sc' 0 1 2)).i
        (descendedKerElem F hF hvan) =
      descendedCochain F hF hvan := rfl
  exact happ.trans hval

/-- Inflation of the descended class is the original class. -/
theorem inflationE3_descendedClass
    (F : ↥((TopRep.homogeneousCochains E3TopRep).X 1))
    (hF : ((TopRep.homogeneousCochains E3TopRep).d 1 2).hom F = 0)
    (hvan : ∀ t : Field.absoluteGaloisGroup K43, t ∈ E3ActionKernel →
      cochainVal F 1 t = 0)
    (z : ↥(((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).cycles))
    (hFz : ((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).iCycles z
      = F) :
    inflationE3 (kummerTransportQuot
        (((TopRep.homogeneousCochains E3TopRepQuot).sc' 0 1 2).homologyπ
          (descendedCycle F hF hvan))) =
      kummerTransport
        (((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).homologyπ
          z) := by
  rw [inflationE3_kummerTransportQuot]
  have hn := CategoryTheory.ConcreteCategory.congr_hom
    (ShortComplex.homologyπ_naturality psiQ) (descendedCycle F hF hvan)
  rw [CategoryTheory.ConcreteCategory.comp_apply,
    CategoryTheory.ConcreteCategory.comp_apply] at hn
  rw [hn]
  have hcy : ShortComplex.cyclesMap psiQ (descendedCycle F hF hvan)
      = z := by
    apply cycles_ext
    have e1 := CategoryTheory.ConcreteCategory.congr_hom
      (ShortComplex.cyclesMap_i psiQ) (descendedCycle F hF hvan)
    rw [CategoryTheory.ConcreteCategory.comp_apply,
      CategoryTheory.ConcreteCategory.comp_apply] at e1
    rw [e1, descendedCycle_iCycles, hFz]
    apply Subtype.ext
    ext x y
    show ((psiQ.τ₂ (descendedCochain F hF hvan)).1 x y : ↥E3) =
      (F.1 x y : ↥E3)
    rw [psiQ_tau₂_apply]
    exact cochain_descend_apply F hF hvan (quotProj x) (quotProj y) x y
      (quotProj_apply x).symm (quotProj_apply y).symm
  rw [hcy]

/-- **Exactness at the middle spot** of the inflation–restriction
segment for `N = Gal(Kbar/E3Field)`: every class in
`H¹(G_K, E[3])` restricting to `0` on the subgroup is inflated from
the finite quotient `Q43`. -/
theorem ker_resSub_le_range_inflationE3
    (c : ↥(continuousCohomology 1 E3TopRep))
    (hc : resSub E3Field c = 0) :
    ∃ cq : ↥(continuousCohomology 1 E3TopRepQuot),
      inflationE3 cq = c := by
  obtain ⟨z, hz⟩ := exists_homologyπ_eq _ (kummerTransportInv c)
  have hcyc : kummerTransport
      (((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).homologyπ z)
      = c := by
    rw [hz]
    exact kummerTransport_kummerTransportInv c
  have hres : ((TopRep.homogeneousCochains (E3TopRepSub E3Field)).sc' 0 1 2).homologyπ
      (ShortComplex.cyclesMap (psiM E3Field) z) = 0 := by
    have e1 : kummerTransportSub E3Field
        (ShortComplex.homologyMap (psiM E3Field)
          (((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).homologyπ
            z)) = 0 := by
      rw [← resSub_kummerTransport, hcyc]
      exact hc
    have e2 : ShortComplex.homologyMap (psiM E3Field)
        (((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).homologyπ z)
        = 0 :=
      (kummerTransportSub_eq_zero_iff E3Field _).mp e1
    have hn := CategoryTheory.ConcreteCategory.congr_hom
      (ShortComplex.homologyπ_naturality (psiM E3Field)) z
    rw [CategoryTheory.ConcreteCategory.comp_apply,
      CategoryTheory.ConcreteCategory.comp_apply] at hn
    rwa [hn] at e2
  have hvan : ∀ t : Field.absoluteGaloisGroup K43, t ∈ E3ActionKernel →
      cochainVal
        (((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).iCycles z)
        1 t = 0 := by
    intro t ht
    exact phi_vanishes_of_resSub z hres
      ⟨t, mem_galSubgroup_of_mem_E3ActionKernel ht⟩
  have hF : ((TopRep.homogeneousCochains E3TopRep).d 1 2).hom
      (((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).iCycles z)
      = 0 :=
    cycle_condition E3TopRep z
  refine ⟨kummerTransportQuot
    (((TopRep.homogeneousCochains E3TopRepQuot).sc' 0 1 2).homologyπ
      (descendedCycle
        (((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).iCycles z)
        hF hvan)), ?_⟩
  rw [inflationE3_descendedClass _ hF hvan z rfl, hcyc]

/-- The other composite of the segment: inflation followed by
restriction is zero (subgroup elements project to `1` in `Q43`, and a
cocycle vanishes at `(1, 1)`). -/
theorem resSub_inflationE3
    (cq : ↥(continuousCohomology 1 E3TopRepQuot)) :
    resSub E3Field (inflationE3 cq) = 0 := by
  obtain ⟨zq, hzq⟩ := exists_homologyπ_eq _ (kummerTransportQuotInv cq)
  have hcq : kummerTransportQuot
      (((TopRep.homogeneousCochains E3TopRepQuot).sc' 0 1 2).homologyπ zq)
      = cq := by
    rw [hzq]
    exact kummerTransportQuot_kummerTransportQuotInv cq
  have e1 : inflationE3 cq = kummerTransport
      (((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).homologyπ
        (ShortComplex.cyclesMap psiQ zq)) := by
    rw [← hcq, inflationE3_kummerTransportQuot]
    have hn := CategoryTheory.ConcreteCategory.congr_hom
      (ShortComplex.homologyπ_naturality psiQ) zq
    rw [CategoryTheory.ConcreteCategory.comp_apply,
      CategoryTheory.ConcreteCategory.comp_apply] at hn
    rwa [hn]
  have e2 : resSub E3Field (inflationE3 cq) =
      kummerTransportSub E3Field
        (((TopRep.homogeneousCochains (E3TopRepSub E3Field)).sc' 0 1 2).homologyπ
          (ShortComplex.cyclesMap (psiM E3Field)
            (ShortComplex.cyclesMap psiQ zq))) := by
    rw [e1, resSub_kummerTransport]
    have hn := CategoryTheory.ConcreteCategory.congr_hom
      (ShortComplex.homologyπ_naturality (psiM E3Field))
      (ShortComplex.cyclesMap psiQ zq)
    rw [CategoryTheory.ConcreteCategory.comp_apply,
      CategoryTheory.ConcreteCategory.comp_apply] at hn
    rwa [hn]
  rw [e2]
  have hzero : ShortComplex.cyclesMap (psiM E3Field)
      (ShortComplex.cyclesMap psiQ zq) = 0 := by
    apply cycles_ext
    have e3 := CategoryTheory.ConcreteCategory.congr_hom
      (ShortComplex.cyclesMap_i (psiM E3Field))
      (ShortComplex.cyclesMap psiQ zq)
    rw [CategoryTheory.ConcreteCategory.comp_apply,
      CategoryTheory.ConcreteCategory.comp_apply] at e3
    have e4 := CategoryTheory.ConcreteCategory.congr_hom
      (ShortComplex.cyclesMap_i psiQ) zq
    rw [CategoryTheory.ConcreteCategory.comp_apply,
      CategoryTheory.ConcreteCategory.comp_apply] at e4
    have h0 : ((TopRep.homogeneousCochains (E3TopRepSub E3Field)).sc' 0 1 2).iCycles
        (0 : ↥(((TopRep.homogeneousCochains (E3TopRepSub E3Field)).sc' 0 1 2).cycles))
        = 0 := map_zero _
    rw [e3, e4, h0]
    apply Subtype.ext
    ext x y
    show ((psiM E3Field).τ₂ ((psiQ).τ₂
      (((TopRep.homogeneousCochains E3TopRepQuot).sc' 0 1 2).iCycles
        zq))).1 x y = 0
    rw [psiM_tau₂_apply, psiQ_tau₂_apply]
    have hx1 : quotProj x.1 = 1 := by
      rw [quotProj_apply, QuotientGroup.eq_one_iff]
      exact mem_E3ActionKernel_of_mem_galSubgroup x.2
    have hy1 : quotProj y.1 = 1 := by
      rw [quotProj_apply, QuotientGroup.eq_one_iff]
      exact mem_E3ActionKernel_of_mem_galSubgroup y.2
    rw [hx1, hy1]
    exact cochain_one_one_Quot _
      (cycle_condition E3TopRepQuot zq)
  rw [hzero, map_zero, map_zero]

/-! ## §5. The consumption: vanishing of `H¹(Q43, E[3])` modulo the
negative element

The quotient group `Q43` is (via S3-8 §1 and the banked computation)
`GL₂(𝔽₃)` acting naturally, and `H¹(GL₂(𝔽₃), 𝔽₃²) = 0`.  The Lean
proof of the vanishing is the classical centre trick: it consumes
exactly one arithmetic input — an element of `G_K` acting on `E[3]`
as `-1` (the matrix `-I ∈ GL₂(𝔽₃)`, whose existence in the image is
the content of the banked computation `im(ρ̄₃) = GL₂(𝔽₃)`).  Its
image in `Q43` is central (it commutes with every action) and acts
as `-id`; for a cocycle `φ`, comparing `φ(ζq)` and `φ(qζ)` gives a
`2φ(q) = -(φ(q))`-shaped identity, and `2 • v = -v` on `E[3]`
forces `φ` to be the coboundary of `φ(ζ)`. -/

/-- The single remaining arithmetic input for W-S3-8-2: an element
of `Gal(Kbar/K43)` acting on `E[3]` as `-1`.  Equivalent to
`-I ∈ im(ρ̄₃)`; the banked computation verifies `im(ρ̄₃) = GL₂(𝔽₃)`,
which contains `-I`, but no Lean construction of such a Galois
element from the division-field arithmetic exists at the pin. -/
def NegElementE3 : Prop :=
  ∃ ζ : Field.absoluteGaloisGroup K43, ∀ T : ↥E3, galActE3 ζ T = -T

theorem galActE3_inv_neg (ζ : Field.absoluteGaloisGroup K43)
    (hζ : ∀ T : ↥E3, galActE3 ζ T = -T) (U : ↥E3) :
    galActE3 ζ⁻¹ U = -U := by
  have e1 : galActE3 ζ (galActE3 ζ⁻¹ U) = U :=
    (galActE3_mul ζ ζ⁻¹ U).symm.trans
      (by rw [mul_inv_cancel, galActE3_one])
  rw [hζ] at e1
  exact neg_eq_iff_eq_neg.mp e1

theorem quotAct_quotProj_neg (ζ : Field.absoluteGaloisGroup K43)
    (hζ : ∀ T : ↥E3, galActE3 ζ T = -T) (T : ↥E3) :
    quotAct (quotProj ζ) T = -T := by
  rw [quotProj_apply, quotAct_apply_mk]
  exact hζ T

theorem quotAct_quotProj_inv_neg (ζ : Field.absoluteGaloisGroup K43)
    (hζ : ∀ T : ↥E3, galActE3 ζ T = -T) (T : ↥E3) :
    quotAct (quotProj ζ)⁻¹ T = -T := by
  rw [← map_inv, quotProj_apply, quotAct_apply_mk]
  exact galActE3_inv_neg ζ hζ T

/-- The projection of a negative element is central in `Q43`: the
commutator acts on `E[3]` through two sign changes, hence trivially. -/
theorem quotProj_central (ζ : Field.absoluteGaloisGroup K43)
    (hζ : ∀ T : ↥E3, galActE3 ζ T = -T) (q : Q43) :
    quotProj ζ * q = q * quotProj ζ := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Field.absoluteGaloisGroup K43,
      quotProj σ = q := by
    obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective q
    exact ⟨σ, by rw [quotProj_apply]; exact hσ⟩
  rw [← hσ, ← map_mul, ← map_mul, quotProj_apply, quotProj_apply]
  refine (QuotientGroup.eq).mpr ?_
  rw [mem_E3ActionKernel]
  intro T
  have hfin : galActE3 σ⁻¹ (galActE3 σ T) = T :=
    (galActE3_mul σ⁻¹ σ T).symm.trans
      (by rw [inv_mul_cancel, galActE3_one])
  have e : galActE3 ((ζ * σ)⁻¹ * (σ * ζ)) T =
      galActE3 σ⁻¹ (galActE3 ζ⁻¹ (galActE3 σ (galActE3 ζ T))) := by
    rw [mul_inv_rev]
    simp only [mul_assoc, galActE3_mul]
  rw [e, hζ, map_neg (galActE3 σ), galActE3_inv_neg ζ hζ, neg_neg]
  exact hfin

/-- The centre-trick identity: for a quotient cocycle `Fq`, the value
`φ(q) = Fq 1 q` (in `cochainValQuot` form) is the coboundary
expression `q · φ(ζ̄) - φ(ζ̄)` in the value `b = φ(ζ̄)`, where `ζ̄`
is the projection of a negative element. -/
theorem phiBar_eq_coboundary_value
    (ζ : Field.absoluteGaloisGroup K43)
    (hζ : ∀ T : ↥E3, galActE3 ζ T = -T)
    (Fq : ↥((TopRep.homogeneousCochains E3TopRepQuot).X 1))
    (hFq : ((TopRep.homogeneousCochains E3TopRepQuot).d 1 2).hom Fq = 0)
    (q : Q43) :
    cochainValQuot Fq 1 q =
      quotAct q (cochainValQuot Fq 1 (quotProj ζ)) -
        cochainValQuot Fq 1 (quotProj ζ) := by
  have e1 : cochainValQuot Fq 1 (quotProj ζ * q) =
      cochainValQuot Fq 1 (quotProj ζ) - cochainValQuot Fq 1 q := by
    rw [phi_cocycle_Quot Fq hFq (quotProj ζ) q,
      quotAct_quotProj_neg ζ hζ (cochainValQuot Fq 1 q), sub_eq_add_neg]
  have e2 : cochainValQuot Fq 1 (quotProj ζ * q) =
      cochainValQuot Fq 1 q +
        quotAct q (cochainValQuot Fq 1 (quotProj ζ)) := by
    rw [quotProj_central ζ hζ q]
    exact phi_cocycle_Quot Fq hFq q (quotProj ζ)
  have e4 : cochainValQuot Fq 1 (quotProj ζ) -
        quotAct q (cochainValQuot Fq 1 (quotProj ζ)) =
      cochainValQuot Fq 1 q + cochainValQuot Fq 1 q := by
    have h : cochainValQuot Fq 1 (quotProj ζ) - cochainValQuot Fq 1 q =
        cochainValQuot Fq 1 q +
          quotAct q (cochainValQuot Fq 1 (quotProj ζ)) :=
      e1.symm.trans e2
    calc cochainValQuot Fq 1 (quotProj ζ) -
          quotAct q (cochainValQuot Fq 1 (quotProj ζ))
        = (cochainValQuot Fq 1 (quotProj ζ) - cochainValQuot Fq 1 q) +
            (cochainValQuot Fq 1 q -
              quotAct q (cochainValQuot Fq 1 (quotProj ζ))) := by abel
      _ = (cochainValQuot Fq 1 q +
              quotAct q (cochainValQuot Fq 1 (quotProj ζ))) +
            (cochainValQuot Fq 1 q -
              quotAct q (cochainValQuot Fq 1 (quotProj ζ))) := by rw [h]
      _ = cochainValQuot Fq 1 q + cochainValQuot Fq 1 q := by abel
  have e5 : -(cochainValQuot Fq 1 q) =
      cochainValQuot Fq 1 (quotProj ζ) -
        quotAct q (cochainValQuot Fq 1 (quotProj ζ)) := by
    rw [← two_zsmul_E3 (cochainValQuot Fq 1 q), two_smul ℤ]
    exact e4.symm
  have e6 : cochainValQuot Fq 1 q =
      -(cochainValQuot Fq 1 (quotProj ζ) -
        quotAct q (cochainValQuot Fq 1 (quotProj ζ))) := by
    rw [← e5, neg_neg]
  rw [e6, neg_sub]

/-- The coboundary `0`-cochain over `Q43` attached to a value
`b : ↥E3`: `q ↦ q · b` (continuity is free, `Q43` discrete). -/
noncomputable def quotCoboundaryFun (b : ↥E3) :
    ↥(TopRep.resolutionX E3TopRepQuot 1) :=
  ⟨fun q => quotAct q b, continuous_of_discreteTopology⟩

theorem quotCoboundaryFun_invariant (b : ↥E3) (q₀ : Q43) :
    (TopRep.resolutionX E3TopRepQuot 1).ρ q₀ (quotCoboundaryFun b) =
      quotCoboundaryFun b := by
  ext q
  have happ : ((TopRep.resolutionX E3TopRepQuot 1).ρ q₀
        (quotCoboundaryFun b)) q =
      E3TopRepQuot.ρ q₀ (quotCoboundaryFun b (q₀⁻¹ * q)) :=
    ContRepresentation.coind₁_apply_apply _ _ _ _
  rw [happ]
  show q₀ • ((q₀⁻¹ * q) • b) = q • b
  rw [← mul_smul, mul_inv_cancel_left]

noncomputable def quotCoboundary (b : ↥E3) :
    ↥((TopRep.homogeneousCochains E3TopRepQuot).X 0) :=
  ⟨quotCoboundaryFun b, quotCoboundaryFun_invariant b⟩

/-- A quotient cocycle satisfying the centre-trick identity is the
coboundary of the `0`-cochain built from `φ(ζ̄)`. -/
theorem quotCoboundary_d (ζ : Field.absoluteGaloisGroup K43)
    (hζ : ∀ T : ↥E3, galActE3 ζ T = -T)
    (Fq : ↥((TopRep.homogeneousCochains E3TopRepQuot).X 1))
    (hFq : ((TopRep.homogeneousCochains E3TopRepQuot).d 1 2).hom Fq = 0) :
    ((TopRep.homogeneousCochains E3TopRepQuot).d 0 1).hom
        (quotCoboundary (cochainValQuot Fq 1 (quotProj ζ))) = Fq := by
  rw [TopRep.homogeneousCochains.d_eq]
  apply Subtype.ext
  show (TopRep.d E3TopRepQuot 1).hom
    (quotCoboundary (cochainValQuot Fq 1 (quotProj ζ))).1 = Fq.1
  ext u v
  rw [d1_apply_gen]
  show quotAct v (cochainValQuot Fq 1 (quotProj ζ)) -
      quotAct u (cochainValQuot Fq 1 (quotProj ζ)) =
    Fq.1 u v
  have e1 : Fq.1 u v = quotAct u (cochainValQuot Fq 1 (u⁻¹ * v)) := by
    have h := smul_formula_Quot Fq u u v
    rw [inv_mul_cancel] at h
    exact h.symm
  have e2 : quotAct u (quotAct (u⁻¹ * v) (cochainValQuot Fq 1 (quotProj ζ))) =
      quotAct v (cochainValQuot Fq 1 (quotProj ζ)) := by
    have h2 : quotAct (u * (u⁻¹ * v)) (cochainValQuot Fq 1 (quotProj ζ)) =
        quotAct v (cochainValQuot Fq 1 (quotProj ζ)) := by
      rw [mul_inv_cancel_left]
    have h3 : quotAct (u * (u⁻¹ * v)) = quotAct u * quotAct (u⁻¹ * v) :=
      map_mul quotAct u (u⁻¹ * v)
    rw [h3] at h2
    exact h2
  rw [e1, phiBar_eq_coboundary_value ζ hζ Fq hFq (u⁻¹ * v), map_sub, e2]

/-- **Vanishing of `H¹(Q43, E[3])` modulo the negative element.**
Every class in the finite quotient's `H¹` is zero, given an element
of `G_K` acting on `E[3]` as `-1`. -/
theorem h1_quotient_vanishing_of_negElement (hNEG : NegElementE3)
    (cq : ↥(continuousCohomology 1 E3TopRepQuot)) : cq = 0 := by
  obtain ⟨ζ, hζ⟩ := hNEG
  obtain ⟨zq, hzq⟩ := exists_homologyπ_eq _ (kummerTransportQuotInv cq)
  have hπ : ((TopRep.homogeneousCochains E3TopRepQuot).sc' 0 1 2).homologyπ
      zq = 0 := by
    rw [homologyπ_eq_zero_iff]
    refine ⟨quotCoboundary
      (cochainValQuot
        (((TopRep.homogeneousCochains E3TopRepQuot).sc' 0 1 2).iCycles
          zq) 1 (quotProj ζ)), ?_⟩
    show ((TopRep.homogeneousCochains E3TopRepQuot).d 0 1).hom
        (quotCoboundary
          (cochainValQuot
            (((TopRep.homogeneousCochains E3TopRepQuot).sc' 0 1 2).iCycles
              zq) 1 (quotProj ζ))) =
      ((TopRep.homogeneousCochains E3TopRepQuot).sc' 0 1 2).iCycles zq
    exact quotCoboundary_d ζ hζ
      (((TopRep.homogeneousCochains E3TopRepQuot).sc' 0 1 2).iCycles zq)
      (cycle_condition E3TopRepQuot zq)
  have hcq : cq = kummerTransportQuot
      (((TopRep.homogeneousCochains E3TopRepQuot).sc' 0 1 2).homologyπ
        zq) := by
    rw [hzq]
    exact (kummerTransportQuot_kummerTransportQuotInv cq).symm
  rw [hcq, hπ, map_zero]

/-- **W-S3-8-2 modulo the negative element.**  S3-8's hypothesis
`InflationVanishingE3Field` — the transported form of
`H¹(Gal(K43(E[3])/K43), E[3]) = 0` — is discharged from the exactness
of the inflation–restriction segment (§4) and the vanishing of the
quotient `H¹` (§5), consuming the single named arithmetic input
`NegElementE3`. -/
theorem inflationVanishing_of_negElement (hNEG : NegElementE3) :
    InflationVanishingE3Field := by
  intro c hc
  obtain ⟨cq, hcq⟩ := ker_resSub_le_range_inflationE3 c hc
  rw [← hcq, h1_quotient_vanishing_of_negElement hNEG cq, map_zero]

/-- The S3-8 capstone with W-S3-8-2 replaced by the negative-element
hypothesis: Chebotarev (W-S3-8-1) plus `NegElementE3` give the
injectivity of S3-6's `locTrivPlacesQuotientMap`. -/
theorem locTrivPlacesQuotientMap_injective_of_chebotarev_neg
    (hC : ChebotarevFrobeniusExistence) (hNEG : NegElementE3) :
    Function.Injective locTrivPlacesQuotientMap :=
  locTrivPlacesQuotientMap_injective_of_chebotarev_inflation hC
    (inflationVanishing_of_negElement hNEG)


end

end Towers.BSD
