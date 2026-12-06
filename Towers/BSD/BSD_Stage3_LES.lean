import Towers.BSD.BSD_Stage3_S3_3

open CategoryTheory Limits
open scoped Pointwise Topology

namespace Towers.BSD

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Local instance (priority-raised): the `Module ℤ` structure on a
`TopRep`'s carrier is its bundled one. At the pin, the default
synthesis sometimes picks `AddCommGroup.toIntModule` instead, which is
not definitionally equal to `A.hV2` and blocks `mem_invariants` /
`isIntertwining` applications for variable `TopRep`s. -/
local instance (priority := 2000) (A : TopRep ℤ G) : Module ℤ ↥A := A.hV2

/-! ### General cochain API -/

/-- The first differential of the homogeneous cochain complex, pointwise
(S3-3's `d1_apply`, generalized to an arbitrary coefficient `TopRep`). -/
theorem les_d1_apply {V : TopRep ℤ G} (b : ↥(TopRep.resolutionX V 1)) (x y : G) :
    ((TopRep.d V 1).hom b) x y = b y - b x := by
  rw [TopRep.hom_d_succ]
  simp only [TopRep.d_zero, TopRep.hom_ofHom, ContIntertwiningMap.sub_apply,
    ContRepresentation.coind₁ι_toFun, ContRepresentation.coind₁Map_toFun,
    ContinuousMap.const_apply, ContinuousMap.comp_apply, ContinuousMap.sub_apply]
  rfl

/-- The second differential of the homogeneous cochain complex, pointwise
(the cocycle identity shape). -/
theorem les_d2_apply {V : TopRep ℤ G} (F : ↥(TopRep.resolutionX V 2)) (x y z : G) :
    ((TopRep.d V 2).hom F) x y z = F y z - (F x z - F x y) := by
  rw [TopRep.hom_d_succ]
  simp only [TopRep.hom_d_succ, TopRep.d_zero, TopRep.hom_ofHom,
    ContIntertwiningMap.sub_apply, ContRepresentation.coind₁ι_toFun,
    ContRepresentation.coind₁Map_toFun, ContinuousMap.const_apply,
    ContinuousMap.comp_apply, ContinuousMap.sub_apply]
  rfl

/-- The group action composes: `σ • (τ • v) = (σ * τ) • v`, spelled with
`V.ρ` applications. -/
theorem les_rho_mul_apply {V : TopRep ℤ G} (σ τ : G) (v : ↥V) :
    V.ρ σ (V.ρ τ v) = V.ρ (σ * τ) v := by
  have h : V.ρ (σ * τ) = V.ρ σ * V.ρ τ := map_mul V.ρ σ τ
  rw [h]
  rfl

/-- The group action at `1` is the identity. -/
theorem les_rho_one_apply {V : TopRep ℤ G} (v : ↥V) : V.ρ (1 : G) v = v := by
  rw [map_one]
  rfl

/-- Two cycles with the same `iCycles` image are equal (the cycles object
is the kernel of `g`, via S3-3's `kummerData`). Copied from S3-5, where it
was proved for the same reason; it is reproved here so this module only
consumes S3-3. -/
theorem les_cycles_ext {S : ShortComplex (TopModuleCat ℤ)} {z₁ z₂ : ↥S.cycles}
    (h : S.iCycles z₁ = S.iCycles z₂) : z₁ = z₂ := by
  have h1 : (kummerData S).cyclesIso.hom z₁ = (kummerData S).cyclesIso.hom z₂ := by
    apply Subtype.ext
    show (kummerData S).i ((kummerData S).cyclesIso.hom z₁) =
      (kummerData S).i ((kummerData S).cyclesIso.hom z₂)
    have e1 := CategoryTheory.ConcreteCategory.congr_hom
      (kummerData S).cyclesIso_hom_comp_i z₁
    have e2 := CategoryTheory.ConcreteCategory.congr_hom
      (kummerData S).cyclesIso_hom_comp_i z₂
    rw [CategoryTheory.ConcreteCategory.comp_apply] at e1 e2
    rw [e1, e2, h]
  have e1 := CategoryTheory.ConcreteCategory.congr_hom
    (kummerData S).cyclesIso.hom_inv_id z₁
  have e2 := CategoryTheory.ConcreteCategory.congr_hom
    (kummerData S).cyclesIso.hom_inv_id z₂
  rw [CategoryTheory.ConcreteCategory.comp_apply,
    CategoryTheory.ConcreteCategory.id_apply] at e1 e2
  rw [← e1, ← e2, h1]

/-- `homologyπ` is surjective on points, for a short complex of
`TopModuleCat ℤ` (via S3-3's `kummerData`: its `π` is a `TopModuleCat`
cokernel projection, which is surjective on points). -/
theorem les_homologyπ_surjective (S : ShortComplex (TopModuleCat ℤ)) [S.HasHomology]
    (w : ↥S.homology) : ∃ z : ↥S.cycles, S.homologyπ z = w := by
  obtain ⟨u, hu⟩ := TopModuleCat.cokerπ_surjective _ ((kummerData S).homologyIso.hom w)
  have hu' : (kummerData S).π u = (kummerData S).homologyIso.hom w := hu
  refine ⟨(kummerData S).cyclesIso.inv u, ?_⟩
  have e : (kummerData S).homologyIso.inv ((kummerData S).π u) =
      S.homologyπ ((kummerData S).cyclesIso.inv u) :=
    CategoryTheory.ConcreteCategory.congr_hom (kummerData S).π_comp_homologyIso_inv u
  rw [← e, hu']
  have e2 := CategoryTheory.ConcreteCategory.congr_hom
    (kummerData S).homologyIso.hom_inv_id w
  rwa [CategoryTheory.ConcreteCategory.comp_apply,
    CategoryTheory.ConcreteCategory.id_apply] at e2

/-! ### Transports between `sc 1` homology and continuous cohomology -/

/-- The `sc 1`/`sc' 0 1 2` comparison iso for a general coefficient rep
(S3-3's `kummerIsoSc'`, generalized). -/
noncomputable def lesIsoSc' (V : TopRep ℤ G) :
    ((TopRep.homogeneousCochains V).sc 1) ≅
      ((TopRep.homogeneousCochains V).sc' 0 1 2) :=
  (TopRep.homogeneousCochains V).isoSc' 0 1 2
    (ComplexShape.prev_eq' (ComplexShape.up ℕ) (ComplexShape.up_mk 0 1 rfl))
    (ComplexShape.next_eq' (ComplexShape.up ℕ) (ComplexShape.up_mk 1 2 rfl))

/-- Transport from `sc' 0 1 2` homology to `H¹` (S3-3's `kummerTransport`,
generalized). -/
noncomputable def lesTransport (V : TopRep ℤ G) :
    ↥(((TopRep.homogeneousCochains V).sc' 0 1 2).homology) →+
      ↥(continuousCohomology 1 V) where
  toFun := (ShortComplex.homologyMap (lesIsoSc' V).inv)
  map_zero' := map_zero _
  map_add' := fun x y => map_add _ x y

/-- The inverse transport. -/
noncomputable def lesTransportInv (V : TopRep ℤ G) :
    ↥(continuousCohomology 1 V) →+
      ↥(((TopRep.homogeneousCochains V).sc' 0 1 2).homology) where
  toFun := (ShortComplex.homologyMap (lesIsoSc' V).hom)
  map_zero' := map_zero _
  map_add' := fun x y => map_add _ x y

theorem lesTransportInv_apply (V : TopRep ℤ G)
    (x : ↥(((TopRep.homogeneousCochains V).sc' 0 1 2).homology)) :
    lesTransportInv V (lesTransport V x) = x := by
  have hcomp : (ShortComplex.homologyMap (lesIsoSc' V).inv) ≫
        (ShortComplex.homologyMap (lesIsoSc' V).hom) = 𝟙 _ := by
    rw [← ShortComplex.homologyMap_comp, Iso.inv_hom_id, ShortComplex.homologyMap_id]
  have happ := ConcreteCategory.congr_hom hcomp x
  exact happ

theorem lesTransport_apply (V : TopRep ℤ G)
    (x : ↥(continuousCohomology 1 V)) :
    lesTransport V (lesTransportInv V x) = x := by
  have hcomp : (ShortComplex.homologyMap (lesIsoSc' V).hom) ≫
        (ShortComplex.homologyMap (lesIsoSc' V).inv) = 𝟙 _ := by
    rw [← ShortComplex.homologyMap_comp, Iso.hom_inv_id, ShortComplex.homologyMap_id]
  have happ := ConcreteCategory.congr_hom hcomp x
  exact happ

theorem lesTransport_eq_zero_iff (V : TopRep ℤ G)
    (x : ↥(((TopRep.homogeneousCochains V).sc' 0 1 2).homology)) :
    lesTransport V x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h2 := congrArg (lesTransportInv V) h
    rw [map_zero, lesTransportInv_apply] at h2
    exact h2
  · intro h
    rw [h]
    exact map_zero _

/-! ### Functoriality: the maps on `H⁰` and `H¹` -/

/-- The `sc' 0 1 2` morphism induced by a coefficient morphism
(the pin's `ContinuousCohomology.cochainsMap` at the identity group hom). -/
noncomputable def psiOf {V W : TopRep ℤ G} (f : V ⟶ W) :
    ((TopRep.homogeneousCochains V).sc' 0 1 2) ⟶
      ((TopRep.homogeneousCochains W).sc' 0 1 2) :=
  (HomologicalComplex.shortComplexFunctor' (TopModuleCat ℤ) (ComplexShape.up ℕ) 0 1 2).map
    (ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G) f)

/-- The `sc 1` morphism induced by a coefficient morphism. -/
noncomputable def thetaOf {V W : TopRep ℤ G} (f : V ⟶ W) :
    ((TopRep.homogeneousCochains V).sc 1) ⟶
      ((TopRep.homogeneousCochains W).sc 1) :=
  (HomologicalComplex.shortComplexFunctor (TopModuleCat ℤ) (ComplexShape.up ℕ) 1).map
    (ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G) f)

/-- The induced map on `H¹` is the pin's `ContinuousCohomology.map` at the
identity group homomorphism. -/
noncomputable def lesH1Map {V W : TopRep ℤ G} (f : V ⟶ W) :
    ↥(continuousCohomology 1 V) →+ ↥(continuousCohomology 1 W) :=
  (ContinuousCohomology.map (ContinuousMonoidHom.id G) f 1).hom.toAddMonoidHom

/-- The induced map on invariants (`H⁰`), defined directly on the
invariant submodules. -/
noncomputable def lesH0Map {V W : TopRep ℤ G} (f : V ⟶ W) :
    ↥V.ρ.invariants →+ ↥W.ρ.invariants where
  toFun c := ⟨f c.1, by
    have hc : ∀ σ : G, V.ρ σ c.1 = c.1 :=
      (ContRepresentation.mem_invariants c.1).mp c.2
    rw [ContRepresentation.mem_invariants]
    intro σ
    rw [← f.hom.isIntertwining σ c.1, hc]⟩
  map_zero' := by
    apply Subtype.ext
    show f (0 : ↥V) = 0
    exact map_zero f.hom
  map_add' := by
    intro c₁ c₂
    apply Subtype.ext
    show f (c₁.1 + c₂.1) = f c₁.1 + f c₂.1
    exact map_add f.hom c₁.1 c₂.1

theorem lesH0Map_apply {V W : TopRep ℤ G} (f : V ⟶ W) (c : ↥V.ρ.invariants) :
    (lesH0Map f c).1 = f c.1 := rfl

/-- The `τ₁` (0-cochain) component of `psiOf f` applies `f` pointwise
(definitional at the pin). -/
theorem psiOf_tau₁_apply {V W : TopRep ℤ G} (f : V ⟶ W)
    (u : ↥((TopRep.homogeneousCochains V).X 0)) (x : G) :
    (((psiOf f).τ₁ u).1 x : ↥W) = f (u.1 x) := rfl

/-- The `τ₂` (1-cochain) component of `psiOf f` applies `f` pointwise
(definitional at the pin). -/
theorem psiOf_tau₂_apply {V W : TopRep ℤ G} (f : V ⟶ W)
    (F : ↥((TopRep.homogeneousCochains V).X 1)) (x y : G) :
    (((psiOf f).τ₂ F).1 x y : ↥W) = f (F.1 x y) := rfl

/-- `lesH1Map` commutes with the `sc'` transports (naturality of the
pin's `natIsoSc'` at the coefficient cochain map; S3-5's
`resSub_kummerTransport` argument, generalized). -/
theorem lesH1Map_apply_transport {V W : TopRep ℤ G} (f : V ⟶ W)
    (x : ↥(((TopRep.homogeneousCochains V).sc' 0 1 2).homology)) :
    lesH1Map f (lesTransport V x) =
      lesTransport W (ShortComplex.homologyMap (psiOf f) x) := by
  have hnat : (thetaOf f) ≫ (lesIsoSc' W).hom =
      (lesIsoSc' V).hom ≫ (psiOf f) :=
    (HomologicalComplex.natIsoSc' (TopModuleCat ℤ) (ComplexShape.up ℕ) 0 1 2
      (ComplexShape.prev_eq' (ComplexShape.up ℕ) (ComplexShape.up_mk 0 1 rfl))
      (ComplexShape.next_eq' (ComplexShape.up ℕ) (ComplexShape.up_mk 1 2 rfl))).hom.naturality
        (ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G) f)
  have key : (lesIsoSc' V).inv ≫ (thetaOf f) = (psiOf f) ≫ (lesIsoSc' W).inv := by
    rw [Iso.inv_comp_eq, ← CategoryTheory.Category.assoc, ← hnat,
      CategoryTheory.Category.assoc, Iso.hom_inv_id, CategoryTheory.Category.comp_id]
  have e1 := CategoryTheory.ConcreteCategory.congr_hom
    (ShortComplex.homologyMap_comp (lesIsoSc' V).inv (thetaOf f)) x
  have e2 := CategoryTheory.ConcreteCategory.congr_hom
    (ShortComplex.homologyMap_comp (psiOf f) (lesIsoSc' W).inv) x
  rw [key] at e1
  rw [CategoryTheory.ConcreteCategory.comp_apply] at e1 e2
  show (ShortComplex.homologyMap (thetaOf f))
      ((ShortComplex.homologyMap (lesIsoSc' V).inv) x) =
    (ShortComplex.homologyMap (lesIsoSc' W).inv)
      ((ShortComplex.homologyMap (psiOf f)) x)
  exact e1.symm.trans e2

/-- `lesH1Map` on a class represented by a cycle is the transport of
`homologyMap (psiOf f)` of the representing cycle's class. -/
theorem lesH1Map_homologyπ {V W : TopRep ℤ G} (f : V ⟶ W)
    (z : ↥(((TopRep.homogeneousCochains V).sc' 0 1 2).cycles)) :
    lesH1Map f (lesTransport V
        (((TopRep.homogeneousCochains V).sc' 0 1 2).homologyπ z)) =
      lesTransport W (((TopRep.homogeneousCochains W).sc' 0 1 2).homologyπ
        (ShortComplex.cyclesMap (psiOf f) z)) := by
  rw [lesH1Map_apply_transport]
  congr 1
  have e := CategoryTheory.ConcreteCategory.congr_hom
    (ShortComplex.homologyπ_naturality (psiOf f)) z
  rwa [CategoryTheory.ConcreteCategory.comp_apply,
    CategoryTheory.ConcreteCategory.comp_apply] at e

/-! ### The orbit 0-cochain -/

/-- The orbit function `σ ↦ σ • v` as a continuous map (continuity is the
smoothness hypothesis: the orbit map is locally constant). -/
noncomputable def lesOrbitFun (V : TopRep ℤ G)
    (hsmV : ∀ v : ↥V, IsLocallyConstant fun σ : G => V.ρ σ v) (v : ↥V) :
    C(G, ↥V) where
  toFun σ := V.ρ σ v
  continuous_toFun := (hsmV v).continuous

theorem lesOrbitFun_apply (V : TopRep ℤ G)
    (hsmV : ∀ v : ↥V, IsLocallyConstant fun σ : G => V.ρ σ v) (v : ↥V) (σ : G) :
    lesOrbitFun V hsmV v σ = V.ρ σ v := rfl

theorem lesOrbitFun_invariant (V : TopRep ℤ G)
    (hsmV : ∀ v : ↥V, IsLocallyConstant fun σ : G => V.ρ σ v) (v : ↥V) (g : G) :
    (TopRep.resolutionX V 1).ρ g (lesOrbitFun V hsmV v) = lesOrbitFun V hsmV v := by
  ext σ
  have happ : ((TopRep.resolutionX V 1).ρ g (lesOrbitFun V hsmV v)) σ =
      V.ρ g (lesOrbitFun V hsmV v (g⁻¹ * σ)) :=
    ContRepresentation.coind₁_apply_apply _ _ _ _
  rw [happ]
  show V.ρ g (V.ρ (g⁻¹ * σ) v) = V.ρ σ v
  rw [les_rho_mul_apply, mul_inv_cancel_left]

/-- The orbit 0-cochain of `v` (the coboundary generator:
`d` of this is `(σ, τ) ↦ τ • v - σ • v`). -/
noncomputable def lesOrbitCochain (V : TopRep ℤ G)
    (hsmV : ∀ v : ↥V, IsLocallyConstant fun σ : G => V.ρ σ v) (v : ↥V) :
    ↥((TopRep.homogeneousCochains V).X 0) :=
  ⟨lesOrbitFun V hsmV v, lesOrbitFun_invariant V hsmV v⟩

/-- Evaluation of a `0`-cochain at `σ` is the action of `σ` on its value
at `1` (the invariance of the `0`-cochain, pointwise). -/
theorem les_X0_apply {V : TopRep ℤ G} (y : ↥((TopRep.homogeneousCochains V).X 0))
    (σ : G) : y.1 σ = V.ρ σ (y.1 1) := by
  have hinv : ∀ g : G, (TopRep.resolutionX V 1).ρ g y.1 = y.1 := y.2
  have happ : ((TopRep.resolutionX V 1).ρ σ y.1) σ = y.1 σ := by rw [hinv σ]
  have happ2 : ((TopRep.resolutionX V 1).ρ σ y.1) σ = V.ρ σ (y.1 (σ⁻¹ * σ)) :=
    ContRepresentation.coind₁_apply_apply _ _ _ _
  rw [happ2, inv_mul_cancel] at happ
  exact happ.symm

/-- Package a `1`-cochain with vanishing differential as a cycle of the
`sc' 0 1 2` complex (via S3-3's `kummerData`). -/
noncomputable def lesKerElemOfCochain (V : TopRep ℤ G)
    (F : ↥((TopRep.homogeneousCochains V).X 1))
    (hF : ((TopRep.homogeneousCochains V).d 1 2).hom F = 0) :
    ↥(TopModuleCat.ker ((TopRep.homogeneousCochains V).sc' 0 1 2).g) :=
  ⟨F, by
    rw [LinearMap.mem_ker]
    have hg := HomologicalComplex.shortComplexFunctor'_obj_g (TopModuleCat ℤ)
      (ComplexShape.up ℕ) 0 1 2 (TopRep.homogeneousCochains V)
    rw [hg]
    simp only [ContinuousLinearMap.coe_coe]
    exact hF⟩

/-- The cycle of the `sc' 0 1 2` complex determined by a cocycle. -/
noncomputable def lesCycleOfCochain (V : TopRep ℤ G)
    (F : ↥((TopRep.homogeneousCochains V).X 1))
    (hF : ((TopRep.homogeneousCochains V).d 1 2).hom F = 0) :
    ↥(((TopRep.homogeneousCochains V).sc' 0 1 2).cycles) :=
  (kummerData ((TopRep.homogeneousCochains V).sc' 0 1 2)).cyclesIso.inv
    (lesKerElemOfCochain V F hF)

theorem lesCycleOfCochain_iCycles (V : TopRep ℤ G)
    (F : ↥((TopRep.homogeneousCochains V).X 1))
    (hF : ((TopRep.homogeneousCochains V).d 1 2).hom F = 0) :
    ((TopRep.homogeneousCochains V).sc' 0 1 2).iCycles
      (lesCycleOfCochain V F hF) = F := by
  have happ0 := ConcreteCategory.congr_hom
    (kummerData ((TopRep.homogeneousCochains V).sc' 0 1 2)).cyclesIso_inv_comp_iCycles
    (lesKerElemOfCochain V F hF)
  have happ : ((TopRep.homogeneousCochains V).sc' 0 1 2).iCycles
        (lesCycleOfCochain V F hF) =
      (kummerData ((TopRep.homogeneousCochains V).sc' 0 1 2)).i
        (lesKerElemOfCochain V F hF) := happ0
  have hval : (kummerData ((TopRep.homogeneousCochains V).sc' 0 1 2)).i
      (lesKerElemOfCochain V F hF) = F := rfl
  exact happ.trans hval

/-! ### The short exact sequence data and the lift -/

/-- The `sc' 0 1 2` complex's `f`, evaluated: it is the first cochain
differential (via `homogeneousCochains.d_eq`, as in S3-3's
`kummerCoboundary_f`). -/
theorem les_sc'_f_val {V : TopRep ℤ G} (u : ↥((TopRep.homogeneousCochains V).X 0)) :
    (((TopRep.homogeneousCochains V).sc' 0 1 2).f u).1 =
      (TopRep.d V 1).hom u.1 := by
  show (((TopRep.homogeneousCochains V).d 0 1).hom u).1 =
    (TopRep.d V 1).hom u.1
  rw [TopRep.homogeneousCochains.d_eq]
  rfl

/-- The `sc' 0 1 2` complex's `g`, evaluated: it is the second cochain
differential. -/
theorem les_sc'_g_val {V : TopRep ℤ G} (F : ↥((TopRep.homogeneousCochains V).X 1)) :
    (((TopRep.homogeneousCochains V).sc' 0 1 2).g F).1 =
      (TopRep.d V 2).hom F.1 := by
  show (((TopRep.homogeneousCochains V).d 1 2).hom F).1 =
    (TopRep.d V 2).hom F.1
  rw [TopRep.homogeneousCochains.d_eq]
  rfl

/-- Pointwise value of `(sc' 0 1 2).f` on a `0`-cochain. -/
theorem les_sc'_f_apply {V : TopRep ℤ G} (u : ↥((TopRep.homogeneousCochains V).X 0))
    (x y : G) :
    (((TopRep.homogeneousCochains V).sc' 0 1 2).f u).1 x y = u.1 y - u.1 x := by
  rw [les_sc'_f_val, les_d1_apply]

section SES

/-- The data of a short exact sequence of `TopRep`s `0 → A → B → C → 0`
with the discreteness and smoothness hypotheses the connecting
homomorphism construction consumes: exactness is in the pointwise sense
(injective `i`, surjective `p`, `p ∘ i = 0`, `ker p ⊆ range i`), the
coefficient carriers `A` and `B` are discrete, and the orbit maps of `A`
and `B` are locally constant (automatic for the pin's representations
with discrete carrier when the action is continuous in the sense of
S3-1/S3-2; stated as data since a general `ContRepresentation` at the
pin does not bundle continuity in the group variable). Bundled as a
structure so every construction below takes it as one explicit
argument. -/
structure LESData (A B C : TopRep ℤ G) where
  iAB : A ⟶ B
  pBC : B ⟶ C
  hiAB : Function.Injective iAB
  hpBC : Function.Surjective pBC
  hcompAB : ∀ a : ↥A, pBC (iAB a) = 0
  hkerAB : ∀ b : ↥B, pBC b = 0 → ∃ a : ↥A, iAB a = b
  hsmA : ∀ a : ↥A, IsLocallyConstant fun σ : G => A.ρ σ a
  hsmB : ∀ b : ↥B, IsLocallyConstant fun σ : G => B.ρ σ b
  discA : DiscreteTopology ↥A
  discB : DiscreteTopology ↥B

variable {A B C : TopRep ℤ G} (D : LESData A B C)

/-- Algebra of the coefficient morphisms, in the `⇑f` spelling
(the `⇑f.hom` forms are definitionally equal). -/
theorem les_iAB_zero : D.iAB (0 : ↥A) = 0 := map_zero D.iAB.hom

theorem les_iAB_add (a₁ a₂ : ↥A) : D.iAB (a₁ + a₂) = D.iAB a₁ + D.iAB a₂ :=
  map_add D.iAB.hom a₁ a₂

theorem les_iAB_sub (a₁ a₂ : ↥A) : D.iAB (a₁ - a₂) = D.iAB a₁ - D.iAB a₂ :=
  map_sub D.iAB.hom a₁ a₂

theorem les_pBC_zero : D.pBC (0 : ↥B) = 0 := map_zero D.pBC.hom

theorem les_pBC_add (b₁ b₂ : ↥B) : D.pBC (b₁ + b₂) = D.pBC b₁ + D.pBC b₂ :=
  map_add D.pBC.hom b₁ b₂

theorem les_pBC_sub (b₁ b₂ : ↥B) : D.pBC (b₁ - b₂) = D.pBC b₁ - D.pBC b₂ :=
  map_sub D.pBC.hom b₁ b₂

/-- The chosen lift of an element of `ker p` to `A` (exactness at `B`). -/
noncomputable def lesLift (b : ↥B) (hb : D.pBC b = 0) : ↥A :=
  Classical.choose (D.hkerAB b hb)

theorem lesLift_spec (b : ↥B) (hb : D.pBC b = 0) :
    D.iAB (lesLift D b hb) = b :=
  Classical.choose_spec (D.hkerAB b hb)

theorem lesLift_congr {b₁ b₂ : ↥B} (h : b₁ = b₂) (hb₁ : D.pBC b₁ = 0) (hb₂ : D.pBC b₂ = 0) :
    lesLift D b₁ hb₁ = lesLift D b₂ hb₂ := by
  subst h
  rfl

theorem lesLift_i (a : ↥A) :
    lesLift D (D.iAB a) (D.hcompAB a) = a :=
  D.hiAB (lesLift_spec D (D.iAB a) (D.hcompAB a))

theorem lesLift_zero (hb : D.pBC (0 : ↥B) = 0) :
    lesLift D (0 : ↥B) hb = 0 :=
  D.hiAB (by rw [lesLift_spec]; exact (les_iAB_zero D).symm)

theorem lesLift_add {b₁ b₂ : ↥B} (hb₁ : D.pBC b₁ = 0) (hb₂ : D.pBC b₂ = 0) :
    lesLift D (b₁ + b₂) (by rw [les_pBC_add, hb₁, hb₂, add_zero]) =
      lesLift D b₁ hb₁ + lesLift D b₂ hb₂ := by
  apply D.hiAB
  rw [lesLift_spec, les_iAB_add, lesLift_spec, lesLift_spec]

theorem lesLift_sub {b₁ b₂ : ↥B} (hb₁ : D.pBC b₁ = 0) (hb₂ : D.pBC b₂ = 0) :
    lesLift D (b₁ - b₂) (by rw [les_pBC_sub, hb₁, hb₂, sub_self]) =
      lesLift D b₁ hb₁ - lesLift D b₂ hb₂ := by
  apply D.hiAB
  rw [lesLift_spec, les_iAB_sub, lesLift_spec, lesLift_spec]

theorem lesLift_add_i {b : ↥B} (hb : D.pBC b = 0) (a : ↥A) :
    lesLift D (b + D.iAB a) (by rw [les_pBC_add, hb, D.hcompAB, add_zero]) =
      lesLift D b hb + a := by
  apply D.hiAB
  rw [lesLift_spec, les_iAB_add, lesLift_spec]

theorem lesLift_equivariant (σ : G) {b : ↥B} (hb : D.pBC b = 0) :
    A.ρ σ (lesLift D b hb) =
      lesLift D (B.ρ σ b) (by
        have e : D.pBC (B.ρ σ b) = C.ρ σ (D.pBC b) := D.pBC.hom.isIntertwining σ b
        rw [e, hb]
        exact map_zero (C.ρ σ)) := by
  apply D.hiAB
  have e1 : D.iAB (A.ρ σ (lesLift D b hb)) =
      B.ρ σ (D.iAB (lesLift D b hb)) :=
    D.iAB.hom.isIntertwining σ _
  rw [e1, lesLift_spec, lesLift_spec]

/-! ### The difference cochain in `B` -/

/-- The pointwise difference function `(σ₀, σ₁) ↦ σ₁ • b - σ₀ • b`. -/
noncomputable def lesDiffInnerFun (c : ↥C.ρ.invariants) (b : ↥B) (hb : D.pBC b = c.1)
    (σ₀ σ₁ : G) : ↥B :=
  B.ρ σ₁ b - B.ρ σ₀ b

theorem lesDiffInnerFun_apply (c : ↥C.ρ.invariants) (b : ↥B) (hb : D.pBC b = c.1)
    (σ₀ σ₁ : G) : lesDiffInnerFun D c b hb σ₀ σ₁ = B.ρ σ₁ b - B.ρ σ₀ b := rfl

/-- The inner difference function as a continuous map in the second
variable (continuity is the orbit-fiber argument: the fiber over a value
is an orbit fiber of `b`, open by smoothness of `B`). -/
noncomputable def lesDiffInner (c : ↥C.ρ.invariants) (b : ↥B) (hb : D.pBC b = c.1)
    (σ₀ : G) : C(G, ↥B) where
  toFun := lesDiffInnerFun D c b hb σ₀
  continuous_toFun := by
    apply IsLocallyConstant.continuous
    rw [IsLocallyConstant.iff_isOpen_fiber_apply]
    intro σ₁
    have hset : (lesDiffInnerFun D c b hb σ₀) ⁻¹' {lesDiffInnerFun D c b hb σ₀ σ₁} =
        {σ₁' : G | B.ρ σ₁' b = B.ρ σ₁ b} := by
      ext σ₁'
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · intro h
        have h4 : B.ρ σ₁' b - B.ρ σ₀ b = B.ρ σ₁ b - B.ρ σ₀ b := h
        have h5 := (sub_eq_sub_iff_add_eq_add).mp h4
        exact add_right_cancel h5
      · intro h
        show B.ρ σ₁' b - B.ρ σ₀ b = B.ρ σ₁ b - B.ρ σ₀ b
        rw [h]
    rw [hset]
    exact (D.hsmB b).isOpen_fiber (B.ρ σ₁ b)

theorem lesDiffInner_apply (c : ↥C.ρ.invariants) (b : ↥B) (hb : D.pBC b = c.1)
    (σ₀ σ₁ : G) : lesDiffInner D c b hb σ₀ σ₁ = B.ρ σ₁ b - B.ρ σ₀ b := rfl

theorem lesDiffInner_eq_of (c : ↥C.ρ.invariants) (b : ↥B) (hb : D.pBC b = c.1)
    {σ₀ σ₀' : G} (h : B.ρ σ₀' b = B.ρ σ₀ b) :
    lesDiffInner D c b hb σ₀' = lesDiffInner D c b hb σ₀ := by
  apply ContinuousMap.ext
  intro σ₁
  show B.ρ σ₁ b - B.ρ σ₀' b = B.ρ σ₁ b - B.ρ σ₀ b
  rw [h]

theorem lesDiffInner_inj (c : ↥C.ρ.invariants) (b : ↥B) (hb : D.pBC b = c.1)
    {σ₀ σ₀' : G} (h : lesDiffInner D c b hb σ₀' = lesDiffInner D c b hb σ₀) :
    B.ρ σ₀' b = B.ρ σ₀ b := by
  have h2 := ContinuousMap.congr_fun h 1
  have h4 : B.ρ 1 b - B.ρ σ₀' b = B.ρ 1 b - B.ρ σ₀ b := h2
  rw [les_rho_one_apply] at h4
  have h5 := (sub_eq_sub_iff_add_eq_add).mp h4
  exact (add_left_cancel h5).symm

/-- The difference cochain `(σ, τ) ↦ τ • b - σ • b` as a continuous map
in the outer variable (the fiber over a value is an orbit fiber of `b`,
via `lesDiffInner_eq_of`/`lesDiffInner_inj`). -/
noncomputable def lesDiffCochainFun (c : ↥C.ρ.invariants) (b : ↥B) (hb : D.pBC b = c.1) :
    C(G, C(G, ↥B)) where
  toFun σ₀ := lesDiffInner D c b hb σ₀
  continuous_toFun := by
    apply IsLocallyConstant.continuous
    rw [IsLocallyConstant.iff_isOpen_fiber_apply]
    intro σ₀
    have hset : (fun σ₀' => lesDiffInner D c b hb σ₀') ⁻¹' {lesDiffInner D c b hb σ₀} =
        {σ₀' : G | B.ρ σ₀' b = B.ρ σ₀ b} := by
      ext σ₀'
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · intro h
        exact lesDiffInner_inj D c b hb h
      · intro h
        exact lesDiffInner_eq_of D c b hb h
    rw [hset]
    exact (D.hsmB b).isOpen_fiber (B.ρ σ₀ b)

theorem lesDiffCochainFun_apply (c : ↥C.ρ.invariants) (b : ↥B) (hb : D.pBC b = c.1)
    (σ₀ σ₁ : G) : lesDiffCochainFun D c b hb σ₀ σ₁ = B.ρ σ₁ b - B.ρ σ₀ b := rfl

theorem lesDiffCochainFun_invariant (c : ↥C.ρ.invariants) (b : ↥B) (hb : D.pBC b = c.1)
    (g : G) :
    (TopRep.resolutionX B 2).ρ g (lesDiffCochainFun D c b hb) =
      lesDiffCochainFun D c b hb := by
  ext x y
  show B.ρ g (lesDiffCochainFun D c b hb (g⁻¹ * x) (g⁻¹ * y)) =
    lesDiffCochainFun D c b hb x y
  rw [lesDiffCochainFun_apply, lesDiffCochainFun_apply, map_sub, les_rho_mul_apply,
    les_rho_mul_apply, mul_inv_cancel_left, mul_inv_cancel_left]

/-- The difference cochain as a `1`-cochain of `B`. -/
noncomputable def lesDiffCochain (c : ↥C.ρ.invariants) (b : ↥B) (hb : D.pBC b = c.1) :
    ↥((TopRep.homogeneousCochains B).X 1) :=
  ⟨lesDiffCochainFun D c b hb, lesDiffCochainFun_invariant D c b hb⟩

theorem lesDiffCochain_apply (c : ↥C.ρ.invariants) (b : ↥B) (hb : D.pBC b = c.1)
    (x y : G) : (lesDiffCochain D c b hb).1 x y = B.ρ y b - B.ρ x b := rfl

/-- The difference cochain lands in `ker p` pointwise (the two terms have
the same `p`-image `c`, by invariance of `c`). -/
theorem lesDiffCochain_pBC (c : ↥C.ρ.invariants) (b : ↥B) (hb : D.pBC b = c.1)
    (x y : G) : D.pBC ((lesDiffCochain D c b hb).1 x y) = 0 := by
  rw [lesDiffCochain_apply, les_pBC_sub]
  have e1 : ∀ σ : G, D.pBC (B.ρ σ b) = c.1 := by
    intro σ
    have e : D.pBC (B.ρ σ b) = C.ρ σ (D.pBC b) := D.pBC.hom.isIntertwining σ b
    rw [e, hb]
    exact (ContRepresentation.mem_invariants c.1).mp c.2 σ
  rw [e1, e1, sub_self]

/-- The difference cochain satisfies the cocycle identity pointwise
(abel in `B`). -/
theorem lesDiffCochain_cocycle (c : ↥C.ρ.invariants) (b : ↥B) (hb : D.pBC b = c.1)
    (x y z : G) :
    (lesDiffCochain D c b hb).1 y z - ((lesDiffCochain D c b hb).1 x z -
      (lesDiffCochain D c b hb).1 x y) = 0 := by
  rw [lesDiffCochain_apply, lesDiffCochain_apply, lesDiffCochain_apply]
  abel

/-! ### The lifted cochain -/

/-- The inner function of the lifted cochain: at a fixed first variable,
`y ↦ lesLift (F' x y)`. Its continuity factors through the discrete
subtype `ker p`: the map `y ↦ ⟨F' x y, _⟩` into `ker p` is continuous,
and every function out of the discrete space `ker p` is continuous. -/
noncomputable def lesLiftInnerFun (F' : ↥((TopRep.homogeneousCochains B).X 1))
    (hF' : ∀ x y, D.pBC (F'.1 x y) = 0) (x : G) : C(G, ↥A) where
  toFun y := lesLift D (F'.1 x y) (hF' x y)
  continuous_toFun := by
    haveI := D.discB
    have hcont : Continuous fun y => (⟨F'.1 x y, hF' x y⟩ : {z : ↥B // D.pBC z = 0}) :=
      Continuous.subtype_mk (F'.1 x).continuous (fun y => hF' x y)
    have hL : Continuous fun z : {z : ↥B // D.pBC z = 0} => lesLift D z.1 z.2 :=
      continuous_of_discreteTopology
    exact hL.comp hcont

theorem lesLiftInnerFun_apply (F' : ↥((TopRep.homogeneousCochains B).X 1))
    (hF' : ∀ x y, D.pBC (F'.1 x y) = 0) (x y : G) :
    lesLiftInnerFun D F' hF' x y = lesLift D (F'.1 x y) (hF' x y) := rfl

/-- The inner lifted functions at `x'` and `x` agree when
`F' x' x = F' x x` (the cocycle identity for `F'` at `(x', x, y)`). -/
theorem lesLiftInner_eq_of (F' : ↥((TopRep.homogeneousCochains B).X 1))
    (hF' : ∀ x y, D.pBC (F'.1 x y) = 0)
    (hF'coc : ∀ x y z, F'.1 y z - (F'.1 x z - F'.1 x y) = 0)
    {x x' : G} (h : F'.1 x' x = F'.1 x x) :
    lesLiftInnerFun D F' hF' x' = lesLiftInnerFun D F' hF' x := by
  apply ContinuousMap.ext
  intro y
  show lesLift D (F'.1 x' y) (hF' x' y) = lesLift D (F'.1 x y) (hF' x y)
  apply lesLift_congr
  have hxx : F'.1 x x = 0 := by
    have h0 := hF'coc x x x
    rwa [sub_self, sub_zero] at h0
  have hc := hF'coc x' x y
  rw [h, hxx, sub_zero] at hc
  exact (sub_eq_zero.mp hc).symm

/-- The lifted cochain as a continuous map in the outer variable: the
fiber over a value contains the fiber `{x' | F' x' x = F' x x}`, which
is open since `B` is discrete and evaluation at `x` is continuous. -/
noncomputable def lesLiftCochainFun (F' : ↥((TopRep.homogeneousCochains B).X 1))
    (hF' : ∀ x y, D.pBC (F'.1 x y) = 0)
    (hF'coc : ∀ x y z, F'.1 y z - (F'.1 x z - F'.1 x y) = 0) :
    C(G, C(G, ↥A)) where
  toFun x := lesLiftInnerFun D F' hF' x
  continuous_toFun := by
    apply IsLocallyConstant.continuous
    rw [IsLocallyConstant.iff_isOpen_fiber_apply]
    intro x
    have hset : (fun x' => lesLiftInnerFun D F' hF' x') ⁻¹'
        {lesLiftInnerFun D F' hF' x} =
        (fun x' : G => F'.1 x' x) ⁻¹' {F'.1 x x} := by
      ext x'
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · intro h
        have h2 := ContinuousMap.congr_fun h x
        have h3 : lesLift D (F'.1 x' x) (hF' x' x) =
            lesLift D (F'.1 x x) (hF' x x) := h2
        have h4 := congrArg D.iAB h3
        rwa [lesLift_spec, lesLift_spec] at h4
      · intro h
        exact lesLiftInner_eq_of D F' hF' hF'coc h
    rw [hset]
    haveI := D.discB
    have hcont : Continuous fun x' : G => F'.1 x' x :=
      (continuous_eval_const x).comp (F'.1).continuous
    exact hcont.isOpen_preimage _ (isOpen_discrete _)

theorem lesLiftCochainFun_apply (F' : ↥((TopRep.homogeneousCochains B).X 1))
    (hF' : ∀ x y, D.pBC (F'.1 x y) = 0)
    (hF'coc : ∀ x y z, F'.1 y z - (F'.1 x z - F'.1 x y) = 0) (x y : G) :
    lesLiftCochainFun D F' hF' hF'coc x y = lesLift D (F'.1 x y) (hF' x y) := rfl

theorem lesLiftCochainFun_invariant (F' : ↥((TopRep.homogeneousCochains B).X 1))
    (hF' : ∀ x y, D.pBC (F'.1 x y) = 0)
    (hF'coc : ∀ x y z, F'.1 y z - (F'.1 x z - F'.1 x y) = 0) (g : G) :
    (TopRep.resolutionX A 2).ρ g (lesLiftCochainFun D F' hF' hF'coc) =
      lesLiftCochainFun D F' hF' hF'coc := by
  ext x y
  show A.ρ g (lesLift D (F'.1 (g⁻¹ * x) (g⁻¹ * y)) (hF' (g⁻¹ * x) (g⁻¹ * y))) =
    lesLift D (F'.1 x y) (hF' x y)
  rw [lesLift_equivariant]
  apply lesLift_congr
  have hinv : ∀ g : G, (TopRep.resolutionX B 2).ρ g F'.1 = F'.1 := F'.2
  have happ : ((TopRep.resolutionX B 2).ρ g F'.1) x y = F'.1 x y := by rw [hinv g]
  have happ2 : ((TopRep.resolutionX B 2).ρ g F'.1) x y =
      B.ρ g (F'.1 (g⁻¹ * x) (g⁻¹ * y)) :=
    ContRepresentation.coind₁_apply_apply _ _ _ _
  rwa [happ2] at happ

/-- The lift of a `B`-valued cocycle `F'` with values in `ker p` to an
`A`-valued `1`-cochain, pointwise the chosen lifts. -/
noncomputable def lesLiftCochain (F' : ↥((TopRep.homogeneousCochains B).X 1))
    (hF' : ∀ x y, D.pBC (F'.1 x y) = 0)
    (hF'coc : ∀ x y z, F'.1 y z - (F'.1 x z - F'.1 x y) = 0) :
    ↥((TopRep.homogeneousCochains A).X 1) :=
  ⟨lesLiftCochainFun D F' hF' hF'coc, lesLiftCochainFun_invariant D F' hF' hF'coc⟩

theorem lesLiftCochain_apply (F' : ↥((TopRep.homogeneousCochains B).X 1))
    (hF' : ∀ x y, D.pBC (F'.1 x y) = 0)
    (hF'coc : ∀ x y z, F'.1 y z - (F'.1 x z - F'.1 x y) = 0) (x y : G) :
    (lesLiftCochain D F' hF' hF'coc).1 x y = lesLift D (F'.1 x y) (hF' x y) := rfl

theorem lesLiftCochain_apply_i (F' : ↥((TopRep.homogeneousCochains B).X 1))
    (hF' : ∀ x y, D.pBC (F'.1 x y) = 0)
    (hF'coc : ∀ x y z, F'.1 y z - (F'.1 x z - F'.1 x y) = 0) (x y : G) :
    D.iAB ((lesLiftCochain D F' hF' hF'coc).1 x y) = F'.1 x y := by
  rw [lesLiftCochain_apply]
  exact lesLift_spec D _ _

/-- The lifted cochain is a cocycle: its differential vanishes by
injectivity of `i`, the pointwise cocycle identity for `F'`, and
`lesLift_spec`. -/
theorem lesLiftCochain_d (F' : ↥((TopRep.homogeneousCochains B).X 1))
    (hF' : ∀ x y, D.pBC (F'.1 x y) = 0)
    (hF'coc : ∀ x y z, F'.1 y z - (F'.1 x z - F'.1 x y) = 0) :
    ((TopRep.homogeneousCochains A).d 1 2).hom (lesLiftCochain D F' hF' hF'coc) = 0 := by
  rw [TopRep.homogeneousCochains.d_eq]
  apply Subtype.ext
  show (TopRep.d A 2).hom (lesLiftCochain D F' hF' hF'coc).1 = 0
  ext x y z
  rw [les_d2_apply]
  simp only [ContinuousMap.coe_zero, Pi.zero_apply]
  apply D.hiAB
  rw [les_iAB_sub, les_iAB_sub, lesLiftCochain_apply_i, lesLiftCochain_apply_i,
    lesLiftCochain_apply_i, les_iAB_zero]
  exact hF'coc x y z

/-! ### The connecting homomorphism -/

/-- The Kummer cochain of the pair `(c, b)`: the lift of the difference
cochain of a chosen preimage `b` of `c`. -/
noncomputable def lesDeltaCochain (c : ↥C.ρ.invariants) (b : ↥B) (hb : D.pBC b = c.1) :
    ↥((TopRep.homogeneousCochains A).X 1) :=
  lesLiftCochain D (lesDiffCochain D c b hb) (lesDiffCochain_pBC D c b hb)
    (lesDiffCochain_cocycle D c b hb)

theorem lesDeltaCochain_apply (c : ↥C.ρ.invariants) (b : ↥B) (hb : D.pBC b = c.1)
    (x y : G) :
    (lesDeltaCochain D c b hb).1 x y =
      lesLift D (B.ρ y b - B.ρ x b) (by
        have h := lesDiffCochain_pBC D c b hb x y
        rwa [lesDiffCochain_apply] at h) := rfl

theorem lesDeltaCochain_apply_i (c : ↥C.ρ.invariants) (b : ↥B) (hb : D.pBC b = c.1)
    (x y : G) :
    D.iAB ((lesDeltaCochain D c b hb).1 x y) = B.ρ y b - B.ρ x b := by
  rw [lesDeltaCochain_apply]
  exact lesLift_spec D _ _

/-- The cycle of the Kummer cochain. -/
noncomputable def lesDeltaCycle (c : ↥C.ρ.invariants) (b : ↥B) (hb : D.pBC b = c.1) :
    ↥(((TopRep.homogeneousCochains A).sc' 0 1 2).cycles) :=
  lesCycleOfCochain A (lesDeltaCochain D c b hb)
    (lesLiftCochain_d D (lesDiffCochain D c b hb) (lesDiffCochain_pBC D c b hb)
      (lesDiffCochain_cocycle D c b hb))

theorem lesDeltaCycle_iCycles (c : ↥C.ρ.invariants) (b : ↥B) (hb : D.pBC b = c.1) :
    ((TopRep.homogeneousCochains A).sc' 0 1 2).iCycles (lesDeltaCycle D c b hb) =
      lesDeltaCochain D c b hb :=
  lesCycleOfCochain_iCycles A _ _

/-- A chosen preimage of `c` under `p` (surjectivity). -/
noncomputable def lesPreimage (c : ↥C.ρ.invariants) : ↥B :=
  Classical.choose (D.hpBC c.1)

theorem lesPreimage_spec (c : ↥C.ρ.invariants) :
    D.pBC (lesPreimage D c) = c.1 :=
  Classical.choose_spec (D.hpBC c.1)

/-- The `sc'`-level connecting class of `c`, from the chosen preimage.
Independence of the preimage is `lesDelta'_eq` below. -/
noncomputable def lesDelta' (c : ↥C.ρ.invariants) :
    ↥(((TopRep.homogeneousCochains A).sc' 0 1 2).homology) :=
  ((TopRep.homogeneousCochains A).sc' 0 1 2).homologyπ
    (lesDeltaCycle D c (lesPreimage D c) (lesPreimage_spec D c))

/-- Changing the lift by an element of `A` changes the Kummer cochain by
the coboundary of the orbit `0`-cochain of that element (stated as a
difference, so the two sides live in the two carrier spellings of the
same `1`-cochain object). -/
theorem lesDeltaCochain_add_i (c : ↥C.ρ.invariants) (b : ↥B) (hb : D.pBC b = c.1)
    (a₀ : ↥A) :
    lesDeltaCochain D c (b + D.iAB a₀) (by rw [les_pBC_add, hb, D.hcompAB, add_zero]) -
        lesDeltaCochain D c b hb =
      ((TopRep.homogeneousCochains A).sc' 0 1 2).f (lesOrbitCochain A D.hsmA a₀) := by
  apply Subtype.ext
  ext x y
  have hsub : (lesDeltaCochain D c (b + D.iAB a₀)
        (by rw [les_pBC_add, hb, D.hcompAB, add_zero]) -
      lesDeltaCochain D c b hb).1 x y =
      (lesDeltaCochain D c (b + D.iAB a₀)
        (by rw [les_pBC_add, hb, D.hcompAB, add_zero])).1 x y -
        (lesDeltaCochain D c b hb).1 x y := rfl
  rw [hsub, les_sc'_f_apply, lesDeltaCochain_apply, lesDeltaCochain_apply]
  have hz : B.ρ y (b + D.iAB a₀) - B.ρ x (b + D.iAB a₀) =
      (B.ρ y b - B.ρ x b) + D.iAB (A.ρ y a₀ - A.ρ x a₀) := by
    have e1 : ∀ σ : G, B.ρ σ (b + D.iAB a₀) = B.ρ σ b + D.iAB (A.ρ σ a₀) := by
      intro σ
      rw [map_add, D.iAB.hom.isIntertwining]
    rw [e1, e1, les_iAB_sub]
    abel
  apply D.hiAB
  rw [les_iAB_sub, lesLift_spec, lesLift_spec, hz]
  exact add_sub_cancel_left _ _

theorem lesDeltaCochain_congr (c : ↥C.ρ.invariants) {b b' : ↥B} (h : b = b')
    (hb : D.pBC b = c.1) (hb' : D.pBC b' = c.1) :
    lesDeltaCochain D c b hb = lesDeltaCochain D c b' hb' := by
  subst h
  rfl

/-- The difference of the Kummer cochains of two lifts of `c` is a
coboundary (of the orbit cochain of the lift of the difference). -/
theorem lesDeltaCochain_sub (c : ↥C.ρ.invariants) (b b₁ : ↥B) (hb : D.pBC b = c.1)
    (hb₁ : D.pBC b₁ = c.1) :
    lesDeltaCochain D c b hb - lesDeltaCochain D c b₁ hb₁ =
      ((TopRep.homogeneousCochains A).sc' 0 1 2).f
        (lesOrbitCochain A D.hsmA (lesLift D (b - b₁)
          (by rw [les_pBC_sub, hb, hb₁, sub_self]))) := by
  set a₀ := lesLift D (b - b₁) (by rw [les_pBC_sub, hb, hb₁, sub_self]) with ha₀
  have hb' : b = b₁ + D.iAB a₀ := by
    have e : D.iAB a₀ = b - b₁ := lesLift_spec D _ _
    rw [e]
    exact (add_sub_cancel b₁ b).symm
  have e2 := lesDeltaCochain_add_i D c b₁ hb₁ a₀
  have e3 : lesDeltaCochain D c b hb =
      lesDeltaCochain D c (b₁ + D.iAB a₀)
        (by rw [les_pBC_add, hb₁, D.hcompAB, add_zero]) :=
    lesDeltaCochain_congr D c hb' hb _
  rw [e3]
  exact e2

/-- **Independence of the lift**: the `sc'` connecting class of `c` is
the class of the Kummer cycle of *any* chosen preimage. -/
theorem lesDelta'_eq (c : ↥C.ρ.invariants) (b : ↥B) (hb : D.pBC b = c.1) :
    lesDelta' D c =
      ((TopRep.homogeneousCochains A).sc' 0 1 2).homologyπ (lesDeltaCycle D c b hb) := by
  have h0 : ((TopRep.homogeneousCochains A).sc' 0 1 2).homologyπ
      (lesDeltaCycle D c b hb -
        lesDeltaCycle D c (lesPreimage D c) (lesPreimage_spec D c)) = 0 := by
    rw [homologyπ_eq_zero_iff]
    refine ⟨lesOrbitCochain A D.hsmA (lesLift D (b - lesPreimage D c)
      (by rw [les_pBC_sub, hb, lesPreimage_spec, sub_self])), ?_⟩
    have hsub : ((TopRep.homogeneousCochains A).sc' 0 1 2).iCycles
          (lesDeltaCycle D c b hb -
            lesDeltaCycle D c (lesPreimage D c) (lesPreimage_spec D c)) =
        ((TopRep.homogeneousCochains A).sc' 0 1 2).iCycles (lesDeltaCycle D c b hb) -
        ((TopRep.homogeneousCochains A).sc' 0 1 2).iCycles
          (lesDeltaCycle D c (lesPreimage D c) (lesPreimage_spec D c)) :=
      map_sub _ _ _
    rw [hsub, lesDeltaCycle_iCycles, lesDeltaCycle_iCycles]
    exact (lesDeltaCochain_sub D c b (lesPreimage D c) hb (lesPreimage_spec D c)).symm
  have hsub : ((TopRep.homogeneousCochains A).sc' 0 1 2).homologyπ
        (lesDeltaCycle D c b hb -
          lesDeltaCycle D c (lesPreimage D c) (lesPreimage_spec D c)) =
      ((TopRep.homogeneousCochains A).sc' 0 1 2).homologyπ (lesDeltaCycle D c b hb) -
      ((TopRep.homogeneousCochains A).sc' 0 1 2).homologyπ
        (lesDeltaCycle D c (lesPreimage D c) (lesPreimage_spec D c)) :=
    map_sub _ _ _
  rw [hsub] at h0
  have e := sub_eq_zero.mp h0
  have e2 : lesDelta' D c =
      ((TopRep.homogeneousCochains A).sc' 0 1 2).homologyπ
        (lesDeltaCycle D c (lesPreimage D c) (lesPreimage_spec D c)) := rfl
  exact e2.trans e.symm


/-! ### The connecting homomorphism as a group homomorphism -/

/-- The Kummer cochain is additive in the pair `(c, b)` (pointwise, by
`lesLift_add` after applying the injective `i`). -/
theorem lesDeltaCochain_add (c₁ c₂ : ↥C.ρ.invariants) (b₁ b₂ : ↥B)
    (hb₁ : D.pBC b₁ = c₁.1) (hb₂ : D.pBC b₂ = c₂.1)
    (hb : D.pBC (b₁ + b₂) = (c₁ + c₂).1) :
    lesDeltaCochain D (c₁ + c₂) (b₁ + b₂) hb =
      lesDeltaCochain D c₁ b₁ hb₁ + lesDeltaCochain D c₂ b₂ hb₂ := by
  apply Subtype.ext
  ext x y
  have hsum : (lesDeltaCochain D c₁ b₁ hb₁ + lesDeltaCochain D c₂ b₂ hb₂).1 x y =
      (lesDeltaCochain D c₁ b₁ hb₁).1 x y + (lesDeltaCochain D c₂ b₂ hb₂).1 x y := rfl
  rw [hsum, lesDeltaCochain_apply, lesDeltaCochain_apply, lesDeltaCochain_apply]
  apply D.hiAB
  rw [lesLift_spec, les_iAB_add, lesLift_spec, lesLift_spec, map_add, map_add]
  abel

/-- The Kummer cycle is additive in the pair `(c, b)`. -/
theorem lesDeltaCycle_add (c₁ c₂ : ↥C.ρ.invariants) (b₁ b₂ : ↥B)
    (hb₁ : D.pBC b₁ = c₁.1) (hb₂ : D.pBC b₂ = c₂.1)
    (hb : D.pBC (b₁ + b₂) = (c₁ + c₂).1) :
    lesDeltaCycle D (c₁ + c₂) (b₁ + b₂) hb =
      lesDeltaCycle D c₁ b₁ hb₁ + lesDeltaCycle D c₂ b₂ hb₂ := by
  apply les_cycles_ext
  have e : ((TopRep.homogeneousCochains A).sc' 0 1 2).iCycles
        (lesDeltaCycle D c₁ b₁ hb₁ + lesDeltaCycle D c₂ b₂ hb₂) =
      ((TopRep.homogeneousCochains A).sc' 0 1 2).iCycles (lesDeltaCycle D c₁ b₁ hb₁) +
      ((TopRep.homogeneousCochains A).sc' 0 1 2).iCycles (lesDeltaCycle D c₂ b₂ hb₂) :=
    map_add _ _ _
  rw [e, lesDeltaCycle_iCycles, lesDeltaCycle_iCycles, lesDeltaCycle_iCycles]
  exact lesDeltaCochain_add D c₁ c₂ b₁ b₂ hb₁ hb₂ hb

/-- The `sc'` connecting class is additive in `c`. -/
theorem lesDelta'_add (c₁ c₂ : ↥C.ρ.invariants) :
    lesDelta' D (c₁ + c₂) = lesDelta' D c₁ + lesDelta' D c₂ := by
  have hb : D.pBC (lesPreimage D c₁ + lesPreimage D c₂) = (c₁ + c₂).1 := by
    show D.pBC (lesPreimage D c₁ + lesPreimage D c₂) = c₁.1 + c₂.1
    rw [les_pBC_add, lesPreimage_spec, lesPreimage_spec]
  rw [lesDelta'_eq D (c₁ + c₂) _ hb, lesDelta'_eq D c₁ _ (lesPreimage_spec D c₁),
    lesDelta'_eq D c₂ _ (lesPreimage_spec D c₂),
    lesDeltaCycle_add D c₁ c₂ _ _ (lesPreimage_spec D c₁) (lesPreimage_spec D c₂) hb]
  exact map_add _ _ _

/-- If a lift `b` of `c` has all its differences `τ • b - σ • b` equal to
`0` (e.g. `b = 0`, or `b` itself invariant), the connecting class of `c`
at that lift vanishes. -/
theorem lesDeltaCycle_homologyπ_eq_zero_of (c : ↥C.ρ.invariants) (b : ↥B)
    (hb : D.pBC b = c.1) (h : ∀ x y : G, B.ρ y b - B.ρ x b = 0) :
    ((TopRep.homogeneousCochains A).sc' 0 1 2).homologyπ (lesDeltaCycle D c b hb) = 0 := by
  have hc0 : lesDeltaCochain D c b hb = 0 := by
    apply Subtype.ext
    ext x y
    show (lesDeltaCochain D c b hb).1 x y = 0
    rw [lesDeltaCochain_apply]
    exact (lesLift_congr D (h x y) _ (les_pBC_zero D)).trans (lesLift_zero D (les_pBC_zero D))
  have hcy : lesDeltaCycle D c b hb = 0 := by
    apply les_cycles_ext
    rw [lesDeltaCycle_iCycles, hc0]
    exact (map_zero _).symm
  rw [hcy]
  exact map_zero _

/-- **The connecting homomorphism** `δ : C^G → H¹(G, A)` of the short
exact sequence, as a group homomorphism: the transport of the `sc'`
connecting class. -/
noncomputable def lesDelta : ↥C.ρ.invariants →+ ↥(continuousCohomology 1 A) where
  toFun c := lesTransport A (lesDelta' D c)
  map_zero' := by
    have hb0 : D.pBC (0 : ↥B) = (0 : ↥C.ρ.invariants).1 := les_pBC_zero D
    show lesTransport A (lesDelta' D (0 : ↥C.ρ.invariants)) = 0
    rw [lesDelta'_eq D (0 : ↥C.ρ.invariants) (0 : ↥B) hb0,
      lesDeltaCycle_homologyπ_eq_zero_of D (0 : ↥C.ρ.invariants) (0 : ↥B) hb0
        (fun x y => by rw [map_zero, map_zero, sub_self])]
    exact map_zero _
  map_add' := by
    intro c₁ c₂
    show lesTransport A (lesDelta' D (c₁ + c₂)) =
      lesTransport A (lesDelta' D c₁) + lesTransport A (lesDelta' D c₂)
    rw [lesDelta'_add]
    exact map_add _ _ _

/-- The connecting homomorphism at `c` is the transport of the class of
the Kummer cycle of *any* chosen preimage `b` of `c`. -/
theorem lesDelta_eq (c : ↥C.ρ.invariants) (b : ↥B) (hb : D.pBC b = c.1) :
    lesDelta D c = lesTransport A
      (((TopRep.homogeneousCochains A).sc' 0 1 2).homologyπ (lesDeltaCycle D c b hb)) := by
  show lesTransport A (lesDelta' D c) = _
  rw [lesDelta'_eq D c b hb]

/-- **Exactness at `H⁰(C)`**: `δ c = 0` iff `c` is the image of a
`G`-invariant element of `B` under `H⁰(p)`. -/
theorem lesDelta_eq_zero_iff (c : ↥C.ρ.invariants) :
    lesDelta D c = 0 ↔ ∃ b₀ : ↥B.ρ.invariants, lesH0Map D.pBC b₀ = c := by
  constructor
  · intro h
    have h' : lesDelta' D c = 0 := by
      have e : lesTransport A (lesDelta' D c) = 0 := h
      exact (lesTransport_eq_zero_iff A (lesDelta' D c)).mp e
    rw [lesDelta'_eq D c (lesPreimage D c) (lesPreimage_spec D c)] at h'
    rw [homologyπ_eq_zero_iff] at h'
    obtain ⟨y, hy⟩ := h'
    rw [lesDeltaCycle_iCycles] at hy
    have hpt : ∀ σ : G, y.1 σ - y.1 1 =
        (lesDeltaCochain D c (lesPreimage D c) (lesPreimage_spec D c)).1 1 σ := by
      intro σ
      have e := congrArg (fun F : ↥((TopRep.homogeneousCochains A).X 1) => F.1 1 σ) hy
      rwa [les_sc'_f_apply] at e
    have key : ∀ σ : G, D.iAB (y.1 σ) =
        (B.ρ σ (lesPreimage D c) - lesPreimage D c) + D.iAB (y.1 1) := by
      intro σ
      have e : D.iAB (y.1 σ - y.1 1) =
          B.ρ σ (lesPreimage D c) - lesPreimage D c := by
        have e0 := congrArg D.iAB (hpt σ)
        rwa [lesDeltaCochain_apply_i, les_rho_one_apply] at e0
      rw [les_iAB_sub] at e
      exact eq_add_of_sub_eq e
    have hinv : ∀ σ : G, B.ρ σ (lesPreimage D c - D.iAB (y.1 1)) =
        lesPreimage D c - D.iAB (y.1 1) := by
      intro σ
      rw [map_sub, ← D.iAB.hom.isIntertwining, ← les_X0_apply, key σ]
      abel
    refine ⟨⟨lesPreimage D c - D.iAB (y.1 1),
      (ContRepresentation.mem_invariants _).mpr hinv⟩, ?_⟩
    apply Subtype.ext
    show D.pBC (lesPreimage D c - D.iAB (y.1 1)) = c.1
    rw [les_pBC_sub, lesPreimage_spec, D.hcompAB, sub_zero]
  · rintro ⟨b₀, rfl⟩
    have hb : D.pBC b₀.1 = (lesH0Map D.pBC b₀).1 := (lesH0Map_apply D.pBC b₀).symm
    rw [lesDelta_eq D (lesH0Map D.pBC b₀) b₀.1 hb,
      lesDeltaCycle_homologyπ_eq_zero_of D (lesH0Map D.pBC b₀) b₀.1 hb (fun x y => by
        have e1 : ∀ σ : G, B.ρ σ b₀.1 = b₀.1 :=
          (ContRepresentation.mem_invariants b₀.1).mp b₀.2
        rw [e1, e1, sub_self])]
    exact map_zero _



/-! ### Exactness at `H¹(A)` and `H¹(B)` -/

/-- `iCycles` of a `cyclesMap` is the `τ₂`-component applied to
`iCycles` (pointwise form of `ShortComplex.cyclesMap_i`). -/
theorem les_cyclesMap_iCycles {V W : TopRep ℤ G} (f : V ⟶ W)
    (z : ↥(((TopRep.homogeneousCochains V).sc' 0 1 2).cycles)) :
    ((TopRep.homogeneousCochains W).sc' 0 1 2).iCycles
        (ShortComplex.cyclesMap (psiOf f) z) =
      (psiOf f).τ₂ (((TopRep.homogeneousCochains V).sc' 0 1 2).iCycles z) := by
  have e := CategoryTheory.ConcreteCategory.congr_hom
    (ShortComplex.cyclesMap_i (psiOf f)) z
  rwa [CategoryTheory.ConcreteCategory.comp_apply,
    CategoryTheory.ConcreteCategory.comp_apply] at e

/-- Every `H¹` class is the transport of a `homologyπ` of a cycle. -/
theorem lesH1_rep {V : TopRep ℤ G} (x : ↥(continuousCohomology 1 V)) :
    ∃ z : ↥(((TopRep.homogeneousCochains V).sc' 0 1 2).cycles),
      lesTransport V (((TopRep.homogeneousCochains V).sc' 0 1 2).homologyπ z) = x := by
  obtain ⟨z, hz⟩ := les_homologyπ_surjective
    ((TopRep.homogeneousCochains V).sc' 0 1 2) (lesTransportInv V x)
  refine ⟨z, ?_⟩
  rw [hz]
  exact lesTransport_apply V x

/-- A cycle's underlying cochain satisfies the cocycle identity
pointwise (its second differential vanishes, since `g ∘ iCycles = 0`). -/
theorem les_iCycles_cocycle {V : TopRep ℤ G}
    (z : ↥(((TopRep.homogeneousCochains V).sc' 0 1 2).cycles)) (x y w : G) :
    (((TopRep.homogeneousCochains V).sc' 0 1 2).iCycles z).1 y w -
      ((((TopRep.homogeneousCochains V).sc' 0 1 2).iCycles z).1 x w -
        (((TopRep.homogeneousCochains V).sc' 0 1 2).iCycles z).1 x y) = 0 := by
  have h0 : ((TopRep.homogeneousCochains V).sc' 0 1 2).g
      (((TopRep.homogeneousCochains V).sc' 0 1 2).iCycles z) = 0 := by
    have e := CategoryTheory.ConcreteCategory.congr_hom
      (ShortComplex.iCycles_g (S := ((TopRep.homogeneousCochains V).sc' 0 1 2))) z
    rwa [CategoryTheory.ConcreteCategory.comp_apply] at e
  have hg2 : (TopRep.d V 2).hom
      (((TopRep.homogeneousCochains V).sc' 0 1 2).iCycles z).1 = 0 := by
    rw [← les_sc'_g_val, h0]
    rfl
  have e := congrArg (fun H : C(G, C(G, C(G, ↥V))) => H x y w) hg2
  rw [les_d2_apply] at e
  simpa using e

/-- **Exactness at `H¹(A)`, forward**: the composite
`C^G —δ→ H¹(A) —H¹(i)→ H¹(B)` is zero: the image of the Kummer cycle
under `i` is the coboundary of the orbit cochain of the lift. -/
theorem lesH1Map_iAB_delta (c : ↥C.ρ.invariants) :
    lesH1Map D.iAB (lesDelta D c) = 0 := by
  rw [lesDelta_eq D c (lesPreimage D c) (lesPreimage_spec D c),
    lesH1Map_homologyπ]
  rw [lesTransport_eq_zero_iff]
  rw [homologyπ_eq_zero_iff]
  refine ⟨lesOrbitCochain B D.hsmB (lesPreimage D c), ?_⟩
  apply Subtype.ext
  ext x y
  show (((TopRep.homogeneousCochains B).sc' 0 1 2).f
      (lesOrbitCochain B D.hsmB (lesPreimage D c))).1 x y =
    (((TopRep.homogeneousCochains B).sc' 0 1 2).iCycles
      (ShortComplex.cyclesMap (psiOf D.iAB) (lesDeltaCycle D c
        (lesPreimage D c) (lesPreimage_spec D c)))).1 x y
  rw [les_sc'_f_apply, les_cyclesMap_iCycles, psiOf_tau₂_apply,
    lesDeltaCycle_iCycles, lesDeltaCochain_apply_i]
  show B.ρ y (lesPreimage D c) - B.ρ x (lesPreimage D c) =
    B.ρ y (lesPreimage D c) - B.ρ x (lesPreimage D c)
  rfl

/-- **Exactness at `H¹(B)`, forward**: the composite
`H¹(A) —H¹(i)→ H¹(B) —H¹(p)→ H¹(C)` is zero, since `p ∘ i = 0`
pointwise. -/
theorem lesH1Map_pBC_comp_iAB (x : ↥(continuousCohomology 1 A)) :
    lesH1Map D.pBC (lesH1Map D.iAB x) = 0 := by
  obtain ⟨z, hz⟩ := lesH1_rep x
  rw [← hz, lesH1Map_homologyπ, lesH1Map_homologyπ]
  rw [lesTransport_eq_zero_iff]
  have hw : ShortComplex.cyclesMap (psiOf D.pBC)
      (ShortComplex.cyclesMap (psiOf D.iAB) z) = 0 := by
    apply les_cycles_ext
    have h0 : ((TopRep.homogeneousCochains C).sc' 0 1 2).iCycles
        (ShortComplex.cyclesMap (psiOf D.pBC)
          (ShortComplex.cyclesMap (psiOf D.iAB) z)) = 0 := by
      apply Subtype.ext
      ext x y
      show (((TopRep.homogeneousCochains C).sc' 0 1 2).iCycles
          (ShortComplex.cyclesMap (psiOf D.pBC)
            (ShortComplex.cyclesMap (psiOf D.iAB) z))).1 x y =
        (0 : ↥((TopRep.homogeneousCochains C).X 1)).1 x y
      rw [les_cyclesMap_iCycles, psiOf_tau₂_apply, les_cyclesMap_iCycles,
        psiOf_tau₂_apply]
      exact D.hcompAB _
    rw [h0]
    exact (map_zero _).symm
  rw [hw]
  exact map_zero _


/-- **Exactness at `H¹(A)`, converse**: a class in `H¹(A)` killed by
`H¹(i)` is in the range of `δ`. From `H¹(i)[z] = 0` one gets a
`B`-valued `0`-cochain `u` with `f u = i ∘ z`; then `p(u(1))` is
`G`-invariant, and its Kummer cycle is `z` itself. -/
theorem les_delta_of_ker_H1i (x : ↥(continuousCohomology 1 A))
    (hx : lesH1Map D.iAB x = 0) :
    ∃ c : ↥C.ρ.invariants, lesDelta D c = x := by
  obtain ⟨z, hz⟩ := lesH1_rep x
  rw [← hz, lesH1Map_homologyπ] at hx
  rw [lesTransport_eq_zero_iff] at hx
  rw [homologyπ_eq_zero_iff] at hx
  obtain ⟨u, hu⟩ := hx
  have hpt : ∀ x y : G, D.iAB
      ((((TopRep.homogeneousCochains A).sc' 0 1 2).iCycles z :
        ↥((TopRep.homogeneousCochains A).X 1)).1 x y) =
        u.1 y - u.1 x := by
    intro x y
    have e := congrArg (fun F : ↥((TopRep.homogeneousCochains B).X 1) =>
      F.1 x y) hu
    rw [les_sc'_f_apply, les_cyclesMap_iCycles, psiOf_tau₂_apply] at e
    exact e.symm
  have hpu : ∀ σ : G, D.pBC (u.1 σ) = D.pBC (u.1 1) := by
    intro σ
    have e2 := congrArg D.pBC (hpt 1 σ)
    rw [les_pBC_sub, D.hcompAB] at e2
    exact sub_eq_zero.mp e2.symm
  have hinv : ∀ σ : G, C.ρ σ (D.pBC (u.1 1)) = D.pBC (u.1 1) := by
    intro σ
    rw [← D.pBC.hom.isIntertwining σ (u.1 1), ← les_X0_apply u σ]
    exact hpu σ
  set c : ↥C.ρ.invariants :=
    ⟨D.pBC (u.1 1), (ContRepresentation.mem_invariants _).mpr hinv⟩ with hc
  refine ⟨c, ?_⟩
  have hb : D.pBC (u.1 1) = c.1 := by rw [hc]
  rw [← hz, lesDelta_eq D c (u.1 1) hb]
  congr 1
  have hcy : lesDeltaCycle D c (u.1 1) hb = z := by
    apply les_cycles_ext
    rw [lesDeltaCycle_iCycles]
    apply Subtype.ext
    ext x y
    show (lesDeltaCochain D c (u.1 1) hb).1 x y =
      (((TopRep.homogeneousCochains A).sc' 0 1 2).iCycles z).1 x y
    apply D.hiAB
    rw [lesDeltaCochain_apply_i, ← les_X0_apply u y, ← les_X0_apply u x]
    exact (hpt x y).symm
  rw [hcy]

/-- **Exactness at `H¹(B)`, converse**: a class in `H¹(B)` killed by
`H¹(p)` is in the range of `H¹(i)`. Correcting a representing cycle by
the coboundary of an orbit cochain of a lift of the bounding
`0`-cochain's value at `1` lands it in `ker p`, where it lifts to `A`. -/
theorem les_range_H1i_of_ker_H1p (yH : ↥(continuousCohomology 1 B))
    (hy : lesH1Map D.pBC yH = 0) :
    ∃ x : ↥(continuousCohomology 1 A), lesH1Map D.iAB x = yH := by
  obtain ⟨zB, hzB⟩ := lesH1_rep yH
  rw [← hzB, lesH1Map_homologyπ] at hy
  rw [lesTransport_eq_zero_iff] at hy
  rw [homologyπ_eq_zero_iff] at hy
  obtain ⟨u, hu⟩ := hy
  have hpt : ∀ x y : G, D.pBC
      ((((TopRep.homogeneousCochains B).sc' 0 1 2).iCycles zB :
        ↥((TopRep.homogeneousCochains B).X 1)).1 x y) =
        u.1 y - u.1 x := by
    intro x y
    have e := congrArg (fun F : ↥((TopRep.homogeneousCochains C).X 1) =>
      F.1 x y) hu
    rw [les_sc'_f_apply, les_cyclesMap_iCycles, psiOf_tau₂_apply] at e
    exact e.symm
  obtain ⟨b0, hb0⟩ := D.hpBC (u.1 1)
  set F' : ↥((TopRep.homogeneousCochains B).X 1) :=
    ((TopRep.homogeneousCochains B).sc' 0 1 2).iCycles zB -
      ((TopRep.homogeneousCochains B).sc' 0 1 2).f
        (lesOrbitCochain B D.hsmB b0) with hF'def
  have hF'pt : ∀ x y : G, F'.1 x y =
      (((TopRep.homogeneousCochains B).sc' 0 1 2).iCycles zB).1 x y -
        (B.ρ y b0 - B.ρ x b0) := by
    intro x y
    have hsub : F'.1 x y =
        (((TopRep.homogeneousCochains B).sc' 0 1 2).iCycles zB).1 x y -
          (((TopRep.homogeneousCochains B).sc' 0 1 2).f
            (lesOrbitCochain B D.hsmB b0)).1 x y := rfl
    rw [hsub, les_sc'_f_apply]
    show (((TopRep.homogeneousCochains B).sc' 0 1 2).iCycles zB).1 x y -
        (B.ρ y b0 - B.ρ x b0) =
      (((TopRep.homogeneousCochains B).sc' 0 1 2).iCycles zB).1 x y -
        (B.ρ y b0 - B.ρ x b0)
    rfl
  have e1 : ∀ σ : G, D.pBC (B.ρ σ b0) = u.1 σ := by
    intro σ
    rw [D.pBC.hom.isIntertwining σ b0, hb0]
    exact (les_X0_apply u σ).symm
  have hF' : ∀ x y : G, D.pBC (F'.1 x y) = 0 := by
    intro x y
    rw [hF'pt, les_pBC_sub, hpt, les_pBC_sub, e1, e1]
    exact sub_self _
  have hF'coc : ∀ x y w : G, F'.1 y w - (F'.1 x w - F'.1 x y) = 0 := by
    intro x y w
    rw [hF'pt, hF'pt, hF'pt]
    have hA : (((TopRep.homogeneousCochains B).sc' 0 1 2).iCycles zB).1 y w =
        (((TopRep.homogeneousCochains B).sc' 0 1 2).iCycles zB).1 x w -
          (((TopRep.homogeneousCochains B).sc' 0 1 2).iCycles zB).1 x y :=
      sub_eq_zero.mp (les_iCycles_cocycle zB x y w)
    have hB : (B.ρ w b0 - B.ρ y b0) =
        (B.ρ w b0 - B.ρ x b0) - (B.ρ y b0 - B.ρ x b0) := by
      rw [← sub_eq_zero]
      abel
    rw [hA, hB]
    abel
  set zA : ↥(((TopRep.homogeneousCochains A).sc' 0 1 2).cycles) :=
    lesCycleOfCochain A (lesLiftCochain D F' hF' hF'coc)
      (lesLiftCochain_d D F' hF' hF'coc) with hzAdef
  refine ⟨lesTransport A
    (((TopRep.homogeneousCochains A).sc' 0 1 2).homologyπ zA), ?_⟩
  have hdiff : ((TopRep.homogeneousCochains B).sc' 0 1 2).homologyπ
      (zB - ShortComplex.cyclesMap (psiOf D.iAB) zA) = 0 := by
    rw [homologyπ_eq_zero_iff]
    refine ⟨lesOrbitCochain B D.hsmB b0, ?_⟩
    rw [map_sub]
    have e2 : ((TopRep.homogeneousCochains B).sc' 0 1 2).iCycles
        (ShortComplex.cyclesMap (psiOf D.iAB) zA) = F' := by
      apply Subtype.ext
      ext x y
      show (((TopRep.homogeneousCochains B).sc' 0 1 2).iCycles
          (ShortComplex.cyclesMap (psiOf D.iAB) zA)).1 x y = F'.1 x y
      rw [les_cyclesMap_iCycles, psiOf_tau₂_apply, hzAdef,
        lesCycleOfCochain_iCycles, lesLiftCochain_apply_i]
    rw [e2, hF'def]
    abel
  have hsub3 : ((TopRep.homogeneousCochains B).sc' 0 1 2).homologyπ
        (zB - ShortComplex.cyclesMap (psiOf D.iAB) zA) =
      ((TopRep.homogeneousCochains B).sc' 0 1 2).homologyπ zB -
        ((TopRep.homogeneousCochains B).sc' 0 1 2).homologyπ
          (ShortComplex.cyclesMap (psiOf D.iAB) zA) := map_sub _ _ _
  rw [hsub3] at hdiff
  rw [lesH1Map_homologyπ, ← hzB]
  congr 1
  exact (sub_eq_zero.mp hdiff).symm

/-- **The four-term exact segment**, assembled: exactness at `H⁰(C)`
(`lesDelta_eq_zero_iff`), at `H¹(A)` (image of `δ` = kernel of
`H¹(i)`), and at `H¹(B)` (image of `H¹(i)` = kernel of `H¹(p)`). -/
theorem les_exact_H1A (x : ↥(continuousCohomology 1 A)) :
    lesH1Map D.iAB x = 0 ↔ ∃ c : ↥C.ρ.invariants, lesDelta D c = x :=
  ⟨les_delta_of_ker_H1i D x, fun ⟨c, hc⟩ => by
    rw [← hc]
    exact lesH1Map_iAB_delta D c⟩

theorem les_exact_H1B (y : ↥(continuousCohomology 1 B)) :
    lesH1Map D.pBC y = 0 ↔
      ∃ x : ↥(continuousCohomology 1 A), lesH1Map D.iAB x = y :=
  ⟨les_range_H1i_of_ker_H1p D y, fun ⟨x, hx⟩ => by
    rw [← hx]
    exact lesH1Map_pBC_comp_iAB D x⟩

end SES

/-! ### Tier (b): the concrete 143a1 sequence and the agreement theorem -/

/-- The inclusion `E[3] ↪ E(K̄)` as a morphism of `TopRep`s
(S3-2's `seqIncl`, packaged). -/
noncomputable def lesInclMor : E3TopRep ⟶ EbarTopRep :=
  TopRep.ofHom ⟨seqIncl, fun σ => by
    ext P
    exact (seqIncl_equivariant σ P).symm⟩

/-- Multiplication by `3` on `E(K̄)` as a morphism of `TopRep`s
(S3-2's `seqMul3`, packaged). -/
noncomputable def lesMul3Mor : EbarTopRep ⟶ EbarTopRep :=
  TopRep.ofHom ⟨seqMul3, fun σ => by
    ext P
    show seqMul3 (galAct σ P) = galAct σ (seqMul3 P)
    exact (seqMul3_equivariant σ P).symm⟩

theorem lesInclMor_apply (P : ↥E3) : lesInclMor P = seqIncl P := rfl

theorem lesMul3Mor_apply (Q : E143KbarPoints) : lesMul3Mor Q = seqMul3 Q := rfl

/-- Smoothness of the `E[3]` action: every orbit map is locally
constant (the same fiber argument as S3-3's `kummerCoboundaryFun`). -/
theorem les_hsm_E3' (a : ↥E3) :
    IsLocallyConstant fun σ : Field.absoluteGaloisGroup K43 => E3TopRep.ρ σ a := by
  have h : IsLocallyConstant fun σ : Field.absoluteGaloisGroup K43 => σ • a := by
    rw [IsLocallyConstant.iff_isOpen_fiber_apply]
    intro σ
    show IsOpen ((fun σ' : Field.absoluteGaloisGroup K43 => σ' • a) ⁻¹' {σ • a})
    have hcont : Continuous fun σ' : Field.absoluteGaloisGroup K43 => σ' • a :=
      continuous_id.smul continuous_const
    exact hcont.isOpen_preimage _ (isOpen_discrete _)
  exact h

theorem les_hsm_E3 (a : ↥E3TopRep) :
    IsLocallyConstant fun σ : Field.absoluteGaloisGroup K43 => E3TopRep.ρ σ a :=
  les_hsm_E3' a

/-- Smoothness of the `E(K̄)` action: every orbit map is locally
constant (S3-3's `orbit_fiber_isOpen`). -/
theorem les_hsm_Ebar' (b : E143KbarPoints) :
    IsLocallyConstant fun σ : Field.absoluteGaloisGroup K43 => EbarTopRep.ρ σ b := by
  have h : IsLocallyConstant fun σ : Field.absoluteGaloisGroup K43 => σ • b := by
    rw [IsLocallyConstant.iff_isOpen_fiber_apply]
    intro σ
    show IsOpen ((fun σ' : Field.absoluteGaloisGroup K43 => σ' • b) ⁻¹' {σ • b})
    have hset : (fun σ' : Field.absoluteGaloisGroup K43 => σ' • b) ⁻¹' {σ • b} =
        {σ' : Field.absoluteGaloisGroup K43 | σ' • b = σ • b} := by
      ext σ'
      simp
    rw [hset]
    exact orbit_fiber_isOpen b (σ • b)
  exact h

theorem les_hsm_Ebar (b : ↥EbarTopRep) :
    IsLocallyConstant fun σ : Field.absoluteGaloisGroup K43 => EbarTopRep.ρ σ b :=
  les_hsm_Ebar' b

/-- **The concrete LES data** for the 143a1 Kummer sequence
`0 → E[3] → E(K̄) —×3→ E(K̄) → 0`, assembled from S3-1/S3-2. -/
noncomputable def kummerLESData : LESData E3TopRep EbarTopRep EbarTopRep where
  iAB := lesInclMor
  pBC := lesMul3Mor
  hiAB := by
    intro a b h
    exact seqIncl_injective h
  hpBC := by
    intro Q
    obtain ⟨Q', hQ'⟩ := seqMul3_surjective Q
    exact ⟨Q', hQ'⟩
  hcompAB := by
    intro a
    exact seqMul3_comp_incl a
  hkerAB := by
    intro b hb
    have hb0 : 3 • (b : E143KbarPoints) = 0 := hb
    refine ⟨⟨(b : E143KbarPoints), mem_E3.mpr hb0⟩, ?_⟩
    show seqIncl (⟨(b : E143KbarPoints), mem_E3.mpr hb0⟩ : ↥E3) =
      (b : E143KbarPoints)
    exact rfl
  hsmA := les_hsm_E3
  hsmB := les_hsm_Ebar
  discA := inferInstanceAs (DiscreteTopology ↥E3)
  discB := inferInstanceAs (DiscreteTopology E143KbarPoints)

/-- The invariant element of `E(K̄)` determined by a `K43`-rational
point (S3-3's `iotaEK`, with its Galois invariance). -/
noncomputable def lesIotaInv (P : E143KPoints) : ↥EbarTopRep.ρ.invariants :=
  ⟨iotaEK P, (ContRepresentation.mem_invariants _).mpr
    fun σ => galAct_iotaEK σ P⟩

/-- **Agreement theorem**: the general connecting homomorphism of the
concrete LES data, evaluated at a rational point, *is* S3-3's
hand-rolled Kummer connecting homomorphism `kummerDelta`. This
certifies `kummerDelta` as THE connecting map of the Kummer
sequence. -/
theorem lesDelta_eq_kummerDelta (P : E143KPoints) :
    lesDelta kummerLESData (lesIotaInv P) = kummerDelta P := by
  have hb : kummerLESData.pBC (kummerPreimage P) = (lesIotaInv P).1 := by
    show seqMul3 (kummerPreimage P) = iotaEK P
    rw [seqMul3_apply]
    exact kummerPreimage_spec P
  have hcy : lesDeltaCycle kummerLESData (lesIotaInv P) (kummerPreimage P) hb =
      kummerCycle' P (kummerPreimage P) (kummerPreimage_spec P) := by
    apply les_cycles_ext
    have eL := lesDeltaCycle_iCycles kummerLESData (lesIotaInv P)
      (kummerPreimage P) hb
    have eR := kummerCycle'_iCycles P (kummerPreimage P) (kummerPreimage_spec P)
    rw [eL, eR]
    apply Subtype.ext
    ext x y
    apply seqIncl_injective
    have e1 : seqIncl ((lesDeltaCochain kummerLESData (lesIotaInv P)
          (kummerPreimage P) hb).1 x y) =
        y • (kummerPreimage P) - x • (kummerPreimage P) :=
      lesDeltaCochain_apply_i kummerLESData (lesIotaInv P) (kummerPreimage P)
        hb x y
    rw [e1]
    exact (kummerCochainFun_apply P (kummerPreimage P) (kummerPreimage_spec P)
      x y).symm
  rw [lesDelta_eq kummerLESData (lesIotaInv P) (kummerPreimage P) hb,
    kummerDelta_eq P (kummerPreimage P) (kummerPreimage_spec P)]
  show kummerTransport (((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).homologyπ
      (lesDeltaCycle kummerLESData (lesIotaInv P) (kummerPreimage P) hb)) =
    kummerTransport (((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).homologyπ
      (kummerCycle' P (kummerPreimage P) (kummerPreimage_spec P)))
  rw [hcy]

end

end Towers.BSD
