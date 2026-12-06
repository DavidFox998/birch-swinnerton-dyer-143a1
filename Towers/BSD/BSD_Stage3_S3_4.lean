/-
# Stage 3, part S3-4: the `3`-Selmer group of `143a1` over `K43` (PIPE PART, scratch)

Scope: STUDY2-STAGE3-SELMER-GROUNDING-2026-12-05.md, step S3-4, consuming
the interface of S3-5 (PART-REPORT-S3-5.md): the local condition subgroups
`H1fSub M` and the restriction maps `resSub M` at the decomposition
subgroups `Gal(Kbar/M)`, `M : IntermediateField K43 Kbar` (Setting B of
S3-5). Contents:

* **Packaging.** The Setting-B `3`-Selmer group
  `SelmerSub = {c ∈ H¹(G_K, E[3]) | ∀ M, resSub M c ∈ H1fSub M}` as an
  `AddSubgroup` of the global `H¹`, with its membership characterization;
  the Selmer exactness facts in Setting-B form:
  `E(K)/3E(K) ↪ Sel⁽³⁾ → Sel⁽³⁾ ⧸ δ(E(K))`, i.e. S3-3's Kummer quotient
  map codomain-restricted to `SelmerSub` (injective), and the quotient
  map onto the Setting-B Sha-shaped quotient with kernel the Kummer
  image. The locally trivial subgroup (Setting-B form of the kernel the
  pin's `tateShafarevich` cuts out in Setting A) is defined and shown to
  sit inside `SelmerSub`. Identifying Setting B's quotient with the
  pin's Setting-A `tateShafarevich` is S3-6's step and is NOT claimed
  here.

* **The `⊥`-collapse.** The quantification over *all* intermediate
  fields includes `M = ⊥`, whose decomposition subgroup is the whole
  Galois group and whose local condition is the *global* Kummer
  condition. Transport along the resulting group isomorphism
  (`resSub ⊥` is bijective, and `iotaKM ⊥` is surjective) gives the
  reverse inclusion `SelmerSub ≤ range kummerDelta`, hence
  `SelmerSub = range kummerDelta`: in Setting B the Selmer group *is*
  the Kummer image, and `Finite ↥SelmerSub ↔ Finite (E(K)/3E(K))` —
  the weak Mordell–Weil statement at `3`. See PART-REPORT-S3-4.md for
  what this means for the finiteness attack and for the classical
  (place-indexed) Selmer condition.

No `axiom`, no `opaque`, no `sorry`. Nothing is pushed; this file is a
scratch pipe part. The tree files it imports are unmodified, so the K12
socket and the descent module are untouched.
-/

import Towers.BSD.BSD_Stage3_S3_5

open WeierstrassCurve CategoryTheory Limits
open scoped Pointwise Topology

namespace Towers.BSD

noncomputable section

/-! ### The Selmer subgroup (Setting B) -/

/-- The **Setting-B `3`-Selmer group** `Sel⁽³⁾(E/K43)`: the subgroup of
`H¹(G_K, E[3])` of classes whose restriction to every decomposition
subgroup `Gal(Kbar/M)` satisfies the local condition of S3-5. The
quantification over all intermediate fields `M` is the
decomposition-subgroup form of the place-wise local condition (see the
header for the `⊥`-collapse caveat). -/
def SelmerSub : AddSubgroup ↥(continuousCohomology 1 E3TopRep) where
  carrier := {c | ∀ M : IntermediateField K43 Kbar, resSub M c ∈ H1fSub M}
  zero_mem' := by
    intro M
    rw [map_zero]
    exact zero_mem _
  add_mem' := by
    intro a b ha hb M
    rw [map_add]
    exact add_mem (ha M) (hb M)
  neg_mem' := by
    intro a ha M
    rw [map_neg]
    exact neg_mem (ha M)

/-- Membership in the Selmer group is the local condition at every
intermediate field. -/
theorem mem_SelmerSub {c : ↥(continuousCohomology 1 E3TopRep)} :
    c ∈ SelmerSub ↔
      ∀ M : IntermediateField K43 Kbar, resSub M c ∈ H1fSub M :=
  Iff.rfl

/-- The range of the Kummer map, as a subgroup of `H¹`: taken as the
range of S3-3's quotient map `kummerDeltaQuotient`. (At the pin,
`AddMonoidHom.range kummerDelta` does not elaborate: S3-3's stored
`kummerDelta` carries the Point `instAddZeroClass` in its hom type,
while `AddMonoidHom.range` requires the group-derived instance on the
domain. The two ranges have the same carrier, by the membership
characterization `mem_range_kummerDeltaQuotient`.) -/
theorem mem_range_kummerDeltaQuotient
    {c : ↥(continuousCohomology 1 E3TopRep)} :
    c ∈ AddMonoidHom.range kummerDeltaQuotient ↔
      ∃ P : E143KPoints, kummerDelta P = c := by
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact ⟨P, (kummerDeltaQuotient_mk P).symm⟩
  · rintro ⟨P, rfl⟩
    exact ⟨QuotientAddGroup.mk P, (kummerDeltaQuotient_mk P).symm⟩

/-- The global Kummer image lies in the Selmer group: S3-5's
`kummerDelta_resSub_mem_H1fSub`, one intermediate field at a time. -/
theorem range_kummerDelta_le_SelmerSub :
    AddMonoidHom.range kummerDeltaQuotient ≤ SelmerSub := by
  rintro c ⟨q, rfl⟩
  obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [kummerDeltaQuotient_mk]
  exact fun M => kummerDelta_resSub_mem_H1fSub M P

/-! ### The induced map `E(K)/3E(K) → Sel⁽³⁾` -/

/-- The induced map `E(K)/3E(K) → Sel⁽³⁾(E/K43)`: S3-3's Kummer quotient
map, codomain-restricted along `range_kummerDelta_le_SelmerSub`. -/
noncomputable def kummerDeltaSelmer : E143KPoints ⧸ D3 →+ ↥SelmerSub :=
  kummerDeltaQuotient.codRestrict SelmerSub (fun q => by
    obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [kummerDeltaQuotient_mk]
    exact range_kummerDelta_le_SelmerSub
      (AddMonoidHom.mem_range.mpr
        ⟨QuotientAddGroup.mk P, kummerDeltaQuotient_mk P⟩))

theorem kummerDeltaSelmer_mk (P : E143KPoints) :
    kummerDeltaSelmer (QuotientAddGroup.mk P) =
      ⟨kummerDelta P, range_kummerDelta_le_SelmerSub
        (AddMonoidHom.mem_range.mpr
          ⟨QuotientAddGroup.mk P, kummerDeltaQuotient_mk P⟩)⟩ :=
  Subtype.ext (kummerDeltaQuotient_mk P)

/-- The induced map `E(K)/3E(K) → Sel⁽³⁾` is injective: it is the
codomain restriction of S3-3's injective Kummer quotient map. -/
theorem kummerDeltaSelmer_injective : Function.Injective kummerDeltaSelmer := by
  intro x y h
  apply kummerDeltaQuotient_injective
  exact congrArg (fun z : ↥SelmerSub =>
    (z : ↥(continuousCohomology 1 E3TopRep))) h

/-! ### The locally trivial subgroup (Setting-B Sha kernel) -/

/-- The **Setting-B locally trivial subgroup**: the classes of
`H¹(G_K, E[3])` whose restriction to every decomposition subgroup
vanishes. This is the fixing-subgroup form of the kernel that the pin's
`tateShafarevich` cuts out in Setting A (S3-5's `resLoc` form);
identifying the two is S3-6's step, not claimed here. -/
def LocallyTrivialSub : AddSubgroup ↥(continuousCohomology 1 E3TopRep) :=
  ⨅ M : IntermediateField K43 Kbar, AddMonoidHom.ker (resSub M)

theorem mem_LocallyTrivialSub {c : ↥(continuousCohomology 1 E3TopRep)} :
    c ∈ LocallyTrivialSub ↔
      ∀ M : IntermediateField K43 Kbar, resSub M c = 0 := by
  simp only [LocallyTrivialSub, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]

/-- Locally trivial classes satisfy every local condition. -/
theorem locallyTrivialSub_le_SelmerSub : LocallyTrivialSub ≤ SelmerSub := by
  intro c hc
  rw [mem_SelmerSub]
  intro M
  rw [(mem_LocallyTrivialSub.mp hc) M]
  exact zero_mem _

/-! ### The Sha-shaped quotient and Selmer exactness -/

/-- The Kummer image, viewed as a subgroup of the Selmer group. -/
def rangeKummerDeltaSub : AddSubgroup ↥SelmerSub :=
  (AddMonoidHom.range kummerDeltaQuotient).addSubgroupOf SelmerSub

theorem mem_rangeKummerDeltaSub {c : ↥SelmerSub} :
    c ∈ rangeKummerDeltaSub ↔
      (c : ↥(continuousCohomology 1 E3TopRep)) ∈
        AddMonoidHom.range kummerDeltaQuotient :=
  AddSubgroup.mem_addSubgroupOf

instance : rangeKummerDeltaSub.Normal :=
  ⟨fun n hn g => by
    have e : g + n + -g = n := by abel
    rwa [e]⟩

/-- The **Setting-B Sha-shaped quotient** `Sel⁽³⁾ ⧸ δ(E(K))`: the third
term of the Setting-B Selmer sequence. Its identification with the
`3`-torsion of the pin's Setting-A `tateShafarevich` group is S3-6's
step and is NOT claimed here. -/
abbrev SelmerShaB : Type :=
  ↥SelmerSub ⧸ rangeKummerDeltaSub

/-- The quotient map `Sel⁽³⁾ → Sel⁽³⁾ ⧸ δ(E(K))`. -/
def selmerQuotientMap : ↥SelmerSub →+ SelmerShaB :=
  QuotientAddGroup.mk' rangeKummerDeltaSub

/-- The kernel of the quotient map is exactly the Kummer image. -/
theorem selmerQuotientMap_ker :
    AddMonoidHom.ker selmerQuotientMap = rangeKummerDeltaSub :=
  QuotientAddGroup.ker_mk' _

/-- The Selmer sequence is exact at `Sel⁽³⁾`: the composite
`E(K)/3E(K) → Sel⁽³⁾ → Sel⁽³⁾ ⧸ δ(E(K))` is zero. -/
theorem selmerQuotientMap_comp_kummerDeltaSelmer :
    selmerQuotientMap.comp kummerDeltaSelmer = 0 := by
  apply AddMonoidHom.ext
  intro q
  obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply, kummerDeltaSelmer_mk]
  show selmerQuotientMap ⟨kummerDelta P, _⟩ = 0
  rw [show selmerQuotientMap ⟨kummerDelta P, _⟩ =
      QuotientAddGroup.mk' rangeKummerDeltaSub ⟨kummerDelta P, _⟩ from rfl,
    QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact mem_rangeKummerDeltaSub.mpr
    (AddMonoidHom.mem_range.mpr
      ⟨QuotientAddGroup.mk P, kummerDeltaQuotient_mk P⟩)

/-- **Setting-B Selmer exactness**, packaged: the sequence
`E(K)/3E(K) ↪ Sel⁽³⁾(E/K43) → Sel⁽³⁾ ⧸ δ(E(K))` has injective first
map, kernel of the second map equal to the Kummer image, and
surjective second map — the Setting-B form of
`E(K)/3 ↪ Sel⁽³⁾ → Ш[3]`. -/
theorem selmer_exact :
    Function.Injective kummerDeltaSelmer ∧
      AddMonoidHom.ker selmerQuotientMap = rangeKummerDeltaSub ∧
        Function.Surjective selmerQuotientMap := by
  refine ⟨kummerDeltaSelmer_injective, selmerQuotientMap_ker, ?_⟩
  intro q
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective q
  exact ⟨c, rfl⟩

/-! ## §5. The bottom field: `resSub ⊥` is bijective

`galSubgroup ⊥ = ⊤` (the fixing subgroup of the bottom intermediate field is
the whole Galois group), so the "local" Kummer condition at `⊥` is the
*global* Kummer condition. The inclusion `subIncl ⊥` is a bijection of
profinite groups with explicit two-sided inverse `botInclInv`; the
restricted representation at the bottom is *equal* (by `rfl`) to `E3TopRep`
after transport along `botInclInv`, the coefficient morphism of the inverse
cohomology map is `eqToHom` of that equality, and both composite identities
hold — proved via `ContinuousCohomology.map_comp` and definitional equality
against `ContinuousCohomology.map_id` (the pin has no `res`-congruence API;
the equalities used are definitional at this pin). -/

theorem galSubgroup_bot :
    galSubgroup (⊥ : IntermediateField K43 Kbar) = ⊤ :=
  IntermediateField.fixingSubgroup_bot

/-- The inverse of `subIncl ⊥`: the fixing subgroup of `⊥` is everything. -/
noncomputable def botInclInv :
    Field.absoluteGaloisGroup K43 →ₜ* ↥(galSubgroup (⊥ : IntermediateField K43 Kbar)) where
  toFun σ := ⟨σ, by
    rw [galSubgroup_bot]
    exact Subgroup.mem_top σ⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := Continuous.subtype_mk continuous_id
    (fun σ => by rw [galSubgroup_bot]; exact Subgroup.mem_top σ)

theorem subIncl_bot_comp_botInclInv :
    (subIncl (⊥ : IntermediateField K43 Kbar)).comp botInclInv =
      ContinuousMonoidHom.id _ := by
  ext σ : 1
  show σ = σ
  rfl

theorem botInclInv_comp_subIncl_bot :
    botInclInv.comp (subIncl (⊥ : IntermediateField K43 Kbar)) =
      ContinuousMonoidHom.id _ := by
  ext σ : 1
  apply Subtype.ext
  show σ.1 = σ.1
  rfl

/-- The bottom restricted representation, transported back along
`botInclInv`, is *equal* to `E3TopRep` (definitional at this pin). -/
theorem res_botInclInv_E3TopRep :
    TopRep.res botInclInv
      ((TopRep.res (subIncl (⊥ : IntermediateField K43 Kbar)) E3TopRep :
        TopRep ℤ ↥(galSubgroup (⊥ : IntermediateField K43 Kbar)))) = E3TopRep :=
  rfl

/-- The inverse of `resSub ⊥` on H¹, via `ContinuousCohomology.map` along
`botInclInv` with the `eqToHom` coefficient of `res_botInclInv_E3TopRep`. -/
noncomputable def resBotInv :
    ↥(continuousCohomology 1 (E3TopRepSub (⊥ : IntermediateField K43 Kbar))) →+
      ↥(continuousCohomology 1 E3TopRep) :=
  (ContinuousCohomology.map botInclInv (eqToHom res_botInclInv_E3TopRep) 1).hom.toAddMonoidHom

theorem map_subIncl_bot_comp_map_botInclInv :
    ContinuousCohomology.map (subIncl (⊥ : IntermediateField K43 Kbar)) (𝟙 _) 1 ≫
      ContinuousCohomology.map botInclInv (eqToHom res_botInclInv_E3TopRep) 1 = 𝟙 _ := by
  rw [← ContinuousCohomology.map_comp]
  exact ContinuousCohomology.map_id _ _

theorem map_botInclInv_comp_map_subIncl_bot :
    ContinuousCohomology.map botInclInv (eqToHom res_botInclInv_E3TopRep) 1 ≫
      ContinuousCohomology.map (subIncl (⊥ : IntermediateField K43 Kbar)) (𝟙 _) 1 = 𝟙 _ := by
  rw [← ContinuousCohomology.map_comp]
  exact ContinuousCohomology.map_id _ _

theorem resBotInv_comp_resSub_bot :
    resBotInv.comp (resSub (⊥ : IntermediateField K43 Kbar)) = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro c
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
  have e : resBotInv (resSub (⊥ : IntermediateField K43 Kbar) c) =
      (ContinuousCohomology.map (subIncl (⊥ : IntermediateField K43 Kbar)) (𝟙 _) 1 ≫
        ContinuousCohomology.map botInclInv (eqToHom res_botInclInv_E3TopRep) 1) c :=
    rfl
  rw [e, map_subIncl_bot_comp_map_botInclInv]
  rfl

theorem resSub_comp_resBotInv_bot :
    (resSub (⊥ : IntermediateField K43 Kbar)).comp resBotInv = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro c
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
  have e : resSub (⊥ : IntermediateField K43 Kbar) (resBotInv c) =
      (ContinuousCohomology.map botInclInv (eqToHom res_botInclInv_E3TopRep) 1 ≫
        ContinuousCohomology.map (subIncl (⊥ : IntermediateField K43 Kbar)) (𝟙 _) 1) c :=
    rfl
  rw [e, map_botInclInv_comp_map_subIncl_bot]
  rfl

theorem resSub_bot_bijective :
    Function.Bijective (resSub (⊥ : IntermediateField K43 Kbar)) := by
  constructor
  · intro a b h
    have ha := congrFun (congrArg DFunLike.coe resBotInv_comp_resSub_bot) a
    have hb := congrFun (congrArg DFunLike.coe resBotInv_comp_resSub_bot) b
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply] at ha hb
    rw [← ha, ← hb, h]
  · intro c
    refine ⟨resBotInv c, ?_⟩
    have h := congrFun (congrArg DFunLike.coe resSub_comp_resBotInv_bot) c
    simpa only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply] using h

theorem resSub_bot_injective :
    Function.Injective (resSub (⊥ : IntermediateField K43 Kbar)) :=
  resSub_bot_bijective.1

theorem resSub_bot_surjective :
    Function.Surjective (resSub (⊥ : IntermediateField K43 Kbar)) :=
  resSub_bot_bijective.2

/-- Every `⊥`-rational point of `E(K̄)` comes from `E(K)`: at the bottom
field the fixing subgroup is everything, so a fixed point descends
(S3-3's Galois-descent criterion). -/
theorem iotaKM_bot_surjective :
    Function.Surjective (iotaKM (⊥ : IntermediateField K43 Kbar)) := by
  intro P'
  have hfix : ∀ σ : Field.absoluteGaloisGroup K43,
      galAct σ (iotaM (⊥ : IntermediateField K43 Kbar) P') =
        iotaM (⊥ : IntermediateField K43 Kbar) P' := by
    cases P' with
    | zero =>
      intro σ
      rw [← WeierstrassCurve.Affine.Point.zero_def, map_zero, map_zero]
    | some x y h =>
      intro σ
      obtain ⟨pf, h1⟩ : ∃ pf : E143KbarCurve.Nonsingular
          (algebraMap (⊥ : IntermediateField K43 Kbar) Kbar x)
          (algebraMap (⊥ : IntermediateField K43 Kbar) Kbar y),
          iotaM (⊥ : IntermediateField K43 Kbar)
            (WeierstrassCurve.Affine.Point.some x y h) =
            WeierstrassCurve.Affine.Point.some
              (algebraMap (⊥ : IntermediateField K43 Kbar) Kbar x)
              (algebraMap (⊥ : IntermediateField K43 Kbar) Kbar y) pf := ⟨_, rfl⟩
      obtain ⟨a, ha⟩ : (x : Kbar) ∈ Set.range (algebraMap K43 Kbar) :=
        IntermediateField.mem_bot.mp x.2
      obtain ⟨b, hb⟩ : (y : Kbar) ∈ Set.range (algebraMap K43 Kbar) :=
        IntermediateField.mem_bot.mp y.2
      have hxa : (AlgEquiv.toAlgHom σ)
          (algebraMap (⊥ : IntermediateField K43 Kbar) Kbar x) =
          algebraMap (⊥ : IntermediateField K43 Kbar) Kbar x := by
        have hval : algebraMap (⊥ : IntermediateField K43 Kbar) Kbar x =
            (x : Kbar) := rfl
        rw [hval, ← ha]
        exact AlgEquiv.commutes σ a
      have hyb : (AlgEquiv.toAlgHom σ)
          (algebraMap (⊥ : IntermediateField K43 Kbar) Kbar y) =
          algebraMap (⊥ : IntermediateField K43 Kbar) Kbar y := by
        have hval : algebraMap (⊥ : IntermediateField K43 Kbar) Kbar y =
            (y : Kbar) := rfl
        rw [hval, ← hb]
        exact AlgEquiv.commutes σ b
      rw [h1, galAct_apply, WeierstrassCurve.Affine.Point.map_some,
        WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨hxa, hyb⟩
  obtain ⟨P, hP⟩ := exists_iotaEK_of_forall_galAct_eq _ hfix
  refine ⟨P, ?_⟩
  apply iotaM_injective (⊥ : IntermediateField K43 Kbar)
  rw [iotaM_iotaKM]
  exact hP


/-! ## §6. The collapse: `SelmerSub = range δ`

The `∀ M` condition includes `M = ⊥`, where the local condition is the
global Kummer condition (§5). Hence a Selmer class already lies in the
Kummer range: the Setting-B Selmer group *equals* `range δ`. In
particular `Finite ↥SelmerSub ↔ Finite (E(K)/3E(K))` — the finiteness
question for the Selmer group is *equivalent* to the weak
Mordell–Weil statement at `m = 3` (the weak-MW part's blocked register,
whose `D3` has the same carrier by the two `mem_D3` characterizations).
Neither side is proved here; §6 is the exact reduction. -/

theorem SelmerSub_le_range_kummerDeltaQuotient :
    SelmerSub ≤ AddMonoidHom.range kummerDeltaQuotient := by
  intro c hc
  rw [mem_range_kummerDeltaQuotient]
  have hbot := mem_SelmerSub.mp hc (⊥ : IntermediateField K43 Kbar)
  obtain ⟨P', hP'⟩ := hbot
  obtain ⟨P, hP⟩ := iotaKM_bot_surjective P'
  refine ⟨P, ?_⟩
  apply resSub_bot_injective
  rw [resSub_kummerDelta, hP, hP']

theorem SelmerSub_eq_range_kummerDeltaQuotient :
    SelmerSub = AddMonoidHom.range kummerDeltaQuotient :=
  le_antisymm SelmerSub_le_range_kummerDeltaQuotient range_kummerDelta_le_SelmerSub

/-- The Kummer map is a bijection `E(K)/3E(K) ≃+ Sel⁽³⁾` in Setting B. -/
noncomputable def kummerDeltaSelmerEquiv : (E143KPoints ⧸ D3) ≃+ ↥SelmerSub :=
  AddEquiv.ofBijective kummerDeltaSelmer ⟨kummerDeltaSelmer_injective, fun ⟨c, hc⟩ => by
    have hcr : c ∈ AddMonoidHom.range kummerDeltaQuotient :=
      SelmerSub_eq_range_kummerDeltaQuotient ▸ hc
    obtain ⟨q, hq⟩ := hcr
    exact ⟨q, by
      apply Subtype.ext
      exact hq⟩⟩

/-- **The reduction.** Finiteness of the Setting-B Selmer group is
equivalent to finiteness of `E(K)/3E(K)` (weak Mordell–Weil at `m = 3`).
Neither side is proved in this module. -/
theorem finite_SelmerSub_iff :
    Finite ↥SelmerSub ↔ Finite (E143KPoints ⧸ D3) :=
  ⟨fun _ => Finite.of_equiv _ kummerDeltaSelmerEquiv.symm.toEquiv,
   fun _ => Finite.of_equiv _ kummerDeltaSelmerEquiv.toEquiv⟩

/-- **The Setting-B Sha-shaped quotient is trivial.** By the collapse
(§6), every Selmer class is a Kummer class, so `SelmerShaB = 0`. This is
a feature of the Setting-B (all-fixing-subgroups) condition, which
includes the global condition at `M = ⊥`; the classical place-wise
Sha group is Setting-A content, and its identification is S3-6's step,
not claimed here. -/
theorem selmerShaB_eq_zero (x : SelmerShaB) : x = 0 := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective rangeKummerDeltaSub x
  have hc : (c : ↥(continuousCohomology 1 E3TopRep)) ∈
      AddMonoidHom.range kummerDeltaQuotient :=
    SelmerSub_eq_range_kummerDeltaQuotient ▸ c.2
  obtain ⟨q, hq⟩ := hc
  have hcq : c = kummerDeltaSelmer q := by
    apply Subtype.ext
    exact hq.symm
  rw [hcq]
  show selmerQuotientMap (kummerDeltaSelmer q) = 0
  have h := DFunLike.congr_fun selmerQuotientMap_comp_kummerDeltaSelmer q
  simpa using h

end

end Towers.BSD
