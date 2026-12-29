import Towers.BSD.BSD_KolyvaginGrounding
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# BSD_K14G2Glue — Bridge-K14, piece 3 (G2): inflation–restriction
exactness at the kernel and the supplier for `BSD_K14_grounded`

Built on top of `Towers.BSD.BSD_KolyvaginGrounding` (the A-PORTed
grounding module, §§10–13), at pin v4.36.0. This module discharges
gap G2 of PROBE-K14-RECORD-2026-12-28: the joint-injectivity
hypothesis `(ι, g, hinj)` of `BSD_K14_grounded` is supplied by the
model's own H¹(⟨conj⟩, E(K)) — no finiteness of that group is
claimed or needed here (that is gap G1, a separate brick), and
nothing from (KLG)/(BR)/(GEN₂) is consumed.

Contents, in the probe's order:
(a) `BSD_pi_eq_one_iff` — `BSD_pi τ = 1` iff `τ` lies in the
    fixing subgroup of `BSD_jEmbed.fieldRange`.
(b) `BSD_point_mem_range_of_fixed` — a point of E(ℚ̄) fixed by
    the whole fixing subgroup has both coordinates in the fixed
    field `= fieldRange BSD_jEmbed`
    (`InfiniteGalois.fixedField_fixingSubgroup` at this pin),
    hence is `BSD_jPointMap` of a point of E(K). The lift of
    conjugation to ℚ̄ (`BSD_conjLift`, with
    `BSD_pi BSD_conjLift = BSD_conj`) is built from
    `IsAlgClosed.surjective_domRestrict_of_isAlgebraic` plus the
    finite-root-set argument that a ℚ-algebra endomorphism of ℚ̄
    is surjective.
(c) `BSD_inflation_injective` and `BSD_ker_res_H1` — the
    inflation–restriction exactness in the discrete-cocycle
    model: `BSD_inflation` is injective and
    `ker BSD_res_H1 = range BSD_inflation`.
(d) `BSD_K14_g` and `BSD_K14_hinj` — the supplier assembly, in
    exactly the form `BSD_K14_grounded` consumes: `BSD_K14_g` is
    built by choice-factorization through the kernel (a chosen
    section of `BSD_res` on its range, then the unique inflation
    preimage), and `(BSD_res, BSD_K14_g)` is jointly injective.

Classical trio only. No new axiom, no opaque, no native decide.
-/

namespace Towers.BSD

open Polynomial WeierstrassCurve

-- ============================================================
-- (a). The kernel of `BSD_pi` is the fixing subgroup of the
-- embedded K
-- ============================================================

/-- **The fixing subgroup of the embedded K**: the subgroup of
    `G_ℚ` fixing `BSD_jEmbed.fieldRange`
    pointwise — the `Gal(ℚ̄/K)` of the classical
    inflation–restriction sequence, in Mathlib's
    infinite-Galois form at this pin. -/
noncomputable def BSD_fixingSubgroupK :
    Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ) :=
  (BSD_jEmbed.fieldRange).fixingSubgroup

/-- **(a) The kernel coordinate of `BSD_pi`**: `BSD_pi τ = 1`
    if and only if `τ` fixes the embedded K pointwise. The
    forward direction is `BSD_pi_spec` read at the value `1`;
    the backward direction is the defining equation of the
    `1`-branch of `BSD_pi`. -/
theorem BSD_pi_eq_one_iff (τ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ) :
    BSD_pi τ = 1 ↔ τ ∈ BSD_fixingSubgroupK := by
  classical
  constructor
  · intro hτ
    rw [BSD_fixingSubgroupK, IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    obtain ⟨x, hx⟩ := AlgHom.mem_fieldRange.mp hy
    have hspec := BSD_pi_spec τ
    have h1 : ((1 : BSD_K43 ≃ₐ[ℚ] BSD_K43).toAlgHom) =
        AlgHom.id ℚ BSD_K43 := AlgHom.ext fun x => rfl
    rw [hτ, h1, AlgHom.comp_id] at hspec
    have h2 := AlgHom.congr_fun hspec x
    rw [← hx]
    exact h2.symm
  · intro hτ
    rw [BSD_fixingSubgroupK, IntermediateField.mem_fixingSubgroup_iff] at hτ
    have hcomp : τ.toAlgHom.comp BSD_jEmbed = BSD_jEmbed := by
      apply AlgHom.ext
      intro x
      exact hτ (BSD_jEmbed x) (AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩)
    show (if τ.toAlgHom.comp BSD_jEmbed = BSD_jEmbed
      then (1 : BSD_K43 ≃ₐ[ℚ] BSD_K43) else BSD_conj) = 1
    exact ite_eq_left hcomp

/-- The `conj` value of `BSD_pi` is the complement of the
    fixing subgroup: `BSD_pi` lands in `{1, conj}`
    (`BSD_pi_mem`) and `conj ≠ 1`. -/
theorem BSD_pi_eq_conj_iff (τ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ) :
    BSD_pi τ = BSD_conj ↔ τ ∉ BSD_fixingSubgroupK := by
  constructor
  · intro hpi hmem
    have h1 : BSD_pi τ = 1 := (BSD_pi_eq_one_iff _).mpr hmem
    rw [hpi] at h1
    exact BSD_conj_ne_one h1
  · intro hmem
    rcases BSD_pi_mem τ with h | h
    · exact absurd ((BSD_pi_eq_one_iff _).mp h) hmem
    · exact h

/-- Restriction from K lands in the fixing subgroup:
    `BSD_pi (BSD_resGroupHom σ) = 1`, since the restricted
    automorphism fixes the embedded K pointwise (it is
    K-linear on K̄). -/
theorem BSD_pi_resGroupHom (σ : BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43) :
    BSD_pi (BSD_resGroupHom σ) = 1 := by
  rw [BSD_pi_eq_one_iff, BSD_fixingSubgroupK,
    IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  obtain ⟨x, hx⟩ := AlgHom.mem_fieldRange.mp hy
  rw [← hx, BSD_resGroupHom_apply, BSD_jEmbed_apply,
    AlgEquiv.symm_apply_apply, AlgEquiv.commutes]

/-- The restriction hom is surjective onto the fixing
    subgroup: a ℚ-automorphism of ℚ̄ fixing the embedded K
    transports along `BSD_closureEquiv` to a K-automorphism
    of K̄ (it fixes K pointwise, so the transport is
    K-linear), and restriction of that transport is the
    original automorphism. -/
theorem BSD_resGroupHom_surjective_fixing
    {τ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ} (hτ : τ ∈ BSD_fixingSubgroupK) :
    ∃ σ : BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43, BSD_resGroupHom σ = τ := by
  classical
  rw [BSD_fixingSubgroupK, IntermediateField.mem_fixingSubgroup_iff] at hτ
  set α : BSD_Kbar43 ≃ₐ[ℚ] BSD_Kbar43 :=
    (BSD_closureEquiv.trans τ).trans BSD_closureEquiv.symm with hαdef
  have hα : ∀ x : BSD_K43, α (algebraMap BSD_K43 BSD_Kbar43 x) =
      algebraMap BSD_K43 BSD_Kbar43 x := by
    intro x
    have hfix : τ (BSD_jEmbed x) = BSD_jEmbed x :=
      hτ (BSD_jEmbed x) (AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩)
    show BSD_closureEquiv.symm (τ (BSD_closureEquiv
      (algebraMap BSD_K43 BSD_Kbar43 x))) = _
    rw [← BSD_jEmbed_apply, hfix, BSD_jEmbed_apply,
      AlgEquiv.symm_apply_apply]
  refine ⟨AlgEquiv.ofRingEquiv (f := α.toRingEquiv) hα, ?_⟩
  apply AlgEquiv.ext
  intro z
  rw [BSD_resGroupHom_apply]
  show BSD_closureEquiv (α (BSD_closureEquiv.symm z)) = τ z
  show BSD_closureEquiv (BSD_closureEquiv.symm
    (τ (BSD_closureEquiv (BSD_closureEquiv.symm z)))) = τ z
  rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

-- ============================================================
-- (b). Fixed points of E(ℚ̄) are points over K; the lift of
-- conjugation to ℚ̄
-- ============================================================

/-- **(b), field form**: an element of ℚ̄ fixed by the whole
    fixing subgroup of the embedded K lies in the fixed
    field, which is the embedded K itself by
    `InfiniteGalois.fixedField_fixingSubgroup` at this pin
    (`IsGalois ℚ ℚ̄` is an instance for the algebraic
    closure). -/
theorem BSD_mem_fieldRange_of_fixed (x : BSD_KbarQ)
    (hx : ∀ τ ∈ BSD_fixingSubgroupK, τ x = x) :
    x ∈ BSD_jEmbed.fieldRange := by
  have h1 : x ∈ IntermediateField.fixedField BSD_fixingSubgroupK :=
    (IntermediateField.mem_fixedField_iff BSD_fixingSubgroupK x).mpr hx
  have h2 : IntermediateField.fixedField BSD_fixingSubgroupK =
      BSD_jEmbed.fieldRange := by
    show IntermediateField.fixedField
        (BSD_jEmbed.fieldRange).fixingSubgroup = _
    exact InfiniteGalois.fixedField_fixingSubgroup _
  rwa [h2] at h1

/-- **(b), point form**: a point of `E(ℚ̄)` fixed by every
    element of the fixing subgroup of the embedded K is the
    image of a point of `E(K)` under `BSD_jPointMap`. The
    coordinates are fixed, hence lie in the embedded K by
    the field form; the nonsingularity of the preimage
    point is `baseChange_nonsingular` read backwards along
    the injective embedding. -/
theorem BSD_point_mem_range_of_fixed (P : BSD_E143Points BSD_KbarQ)
    (hP : ∀ τ ∈ BSD_fixingSubgroupK, BSD_galoisAction_Q τ P = P) :
    ∃ Q : BSD_E143Points BSD_K43, BSD_jPointMap Q = P := by
  classical
  cases P with
  | zero => exact ⟨0, map_zero _⟩
  | some x y h =>
    have hx : ∀ τ ∈ BSD_fixingSubgroupK, τ x = x := by
      intro τ hτ
      have h2 := hP τ hτ
      simp only [BSD_galoisAction_Q,
        WeierstrassCurve.Affine.Point.map_some] at h2
      exact (WeierstrassCurve.Affine.Point.some.inj h2).1
    have hy : ∀ τ ∈ BSD_fixingSubgroupK, τ y = y := by
      intro τ hτ
      have h2 := hP τ hτ
      simp only [BSD_galoisAction_Q,
        WeierstrassCurve.Affine.Point.map_some] at h2
      exact (WeierstrassCurve.Affine.Point.some.inj h2).2
    obtain ⟨a, ha⟩ := AlgHom.mem_fieldRange.mp
      (BSD_mem_fieldRange_of_fixed x hx)
    obtain ⟨b, hb⟩ := AlgHom.mem_fieldRange.mp
      (BSD_mem_fieldRange_of_fixed y hy)
    have h' := (WeierstrassCurve.Affine.baseChange_nonsingular
        BSD_E143 BSD_jEmbed.injective a b).mp (by
      have hns := h
      rw [← ha, ← hb] at hns
      exact hns)
    refine ⟨WeierstrassCurve.Affine.Point.some a b h', ?_⟩
    subst ha
    subst hb
    rw [BSD_jPointMap, WeierstrassCurve.Affine.Point.map_some]

/-- A ℚ-algebra endomorphism of ℚ̄ is surjective: the image
    of the finite root set of `minpoly ℚ y` under an
    injective endomorphism is the whole root set (an
    endomorphism permutes the roots, by
    `Polynomial.aeval_algHom_apply`), and `y` is one of the
    roots. -/
theorem BSD_algHom_QbarQ_surjective (φ : BSD_KbarQ →ₐ[ℚ] BSD_KbarQ) :
    Function.Surjective φ := by
  intro y
  classical
  set p : ℚ[X] := minpoly ℚ y with hp
  have hp0 : p ≠ 0 := minpoly.ne_zero
    (isAlgebraic_iff_isIntegral.mp (Algebra.IsAlgebraic.isAlgebraic y))
  have hmap0 : p.map (algebraMap ℚ BSD_KbarQ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff
      (FaithfulSMul.algebraMap_injective ℚ BSD_KbarQ)).mpr hp0
  have hmaps : Set.MapsTo φ (p.rootSet BSD_KbarQ) (p.rootSet BSD_KbarQ) := by
    intro z hz
    rw [Polynomial.mem_rootSet'] at hz ⊢
    refine ⟨hmap0, ?_⟩
    rw [Polynomial.aeval_algHom_apply φ z p, hz.2, map_zero]
  have hbij : Set.BijOn φ (p.rootSet BSD_KbarQ) (p.rootSet BSD_KbarQ) :=
    ((Polynomial.rootSet_finite p BSD_KbarQ).injOn_iff_bijOn_of_mapsTo
      hmaps).mp φ.injective.injOn
  have hy : y ∈ p.rootSet BSD_KbarQ := by
    rw [Polynomial.mem_rootSet']
    exact ⟨hmap0, minpoly.aeval ℚ y⟩
  obtain ⟨z, _, hzy⟩ := hbij.surjOn hy
  exact ⟨z, hzy⟩

/-- The conjugation-twisted inclusion of the embedded K
    into ℚ̄: the intermediate field `fieldRange BSD_jEmbed`,
    identified back with K, conjugated, and re-embedded. -/
noncomputable def BSD_conjTwist :
    ↥(BSD_jEmbed.fieldRange) →ₐ[ℚ] BSD_KbarQ :=
  (BSD_jEmbed.comp BSD_conj.toAlgHom).comp
    (AlgHom.equivFieldRange BSD_jEmbed).symm.toAlgHom

/-- The twisted inclusion applies as conjugation on K,
    read through the embedding. -/
theorem BSD_conjTwist_apply (x : BSD_K43) :
    BSD_conjTwist ⟨BSD_jEmbed x,
      AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩⟩ = BSD_jEmbed (BSD_conj x) := by
  have h1 : (AlgHom.equivFieldRange BSD_jEmbed) x =
      ⟨BSD_jEmbed x, AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩⟩ :=
    Subtype.ext (AlgHom.equivFieldRange_apply_coe BSD_jEmbed x)
  show BSD_jEmbed (BSD_conj
    ((AlgHom.equivFieldRange BSD_jEmbed).symm
      ⟨BSD_jEmbed x, AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩⟩)) = _
  rw [← h1, AlgEquiv.symm_apply_apply]

/-- **The lift of conjugation to ℚ̄, as a ℚ-algebra hom**:
    the extension of the twisted inclusion of the embedded
    K to an endomorphism of ℚ̄, supplied by
    `IsAlgClosed.surjective_domRestrict_of_isAlgebraic` at
    this pin (ℚ̄ is algebraically closed and algebraic over
    the embedded K). -/
noncomputable def BSD_conjLiftHom : BSD_KbarQ →ₐ[ℚ] BSD_KbarQ :=
  Classical.choose (IsAlgClosed.surjective_domRestrict_of_isAlgebraic
    (K := ℚ) (L := ↥(BSD_jEmbed.fieldRange))
    (M := BSD_KbarQ) (E := BSD_KbarQ) BSD_conjTwist)

/-- The lift hom restricts to the twisted inclusion on the
    embedded K. -/
theorem BSD_conjLiftHom_spec :
    BSD_conjLiftHom.domRestrict
        ↥(BSD_jEmbed.fieldRange) = BSD_conjTwist :=
  Classical.choose_spec (IsAlgClosed.surjective_domRestrict_of_isAlgebraic
    (K := ℚ) (L := ↥(BSD_jEmbed.fieldRange))
    (M := BSD_KbarQ) (E := BSD_KbarQ) BSD_conjTwist)

/-- The lift hom applies on embedded points as conjugation. -/
theorem BSD_conjLiftHom_apply_jEmbed (x : BSD_K43) :
    BSD_conjLiftHom (BSD_jEmbed x) = BSD_jEmbed (BSD_conj x) := by
  have h := AlgHom.congr_fun BSD_conjLiftHom_spec
    ⟨BSD_jEmbed x, AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩⟩
  rw [BSD_conjTwist_apply] at h
  exact h

/-- **The lift of conjugation to ℚ̄**, as a ℚ-algebra
    equivalence: the lift hom is injective (a field hom)
    and surjective (the root-set argument above). -/
noncomputable def BSD_conjLift : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ :=
  AlgEquiv.ofBijective BSD_conjLiftHom
    ⟨BSD_conjLiftHom.injective, BSD_algHom_QbarQ_surjective BSD_conjLiftHom⟩

/-- The lift applies on embedded points as conjugation. -/
theorem BSD_conjLift_apply_jEmbed (x : BSD_K43) :
    BSD_conjLift (BSD_jEmbed x) = BSD_jEmbed (BSD_conj x) :=
  BSD_conjLiftHom_apply_jEmbed x

/-- The lift of conjugation projects to conjugation:
    `BSD_pi BSD_conjLift = BSD_conj`, by the defining
    property of `BSD_pi` and the determination of
    equivalences of K by their composite with the
    embedding (`BSD_equiv_ext_of_jEmbed`). -/
theorem BSD_pi_conjLift : BSD_pi BSD_conjLift = BSD_conj := by
  apply BSD_equiv_ext_of_jEmbed
  rw [BSD_pi_spec]
  apply AlgHom.ext
  intro x
  exact BSD_conjLift_apply_jEmbed x

-- ============================================================
-- (c). Inflation–restriction exactness in the discrete
-- cocycle model
-- ============================================================

open Classical in
/-- The point transport `BSD_ptsMap` is injective
    (`Affine.Point.map` along an injective hom). -/
theorem BSD_ptsMap_injective : Function.Injective BSD_ptsMap :=
  WeierstrassCurve.Affine.Point.map_injective _

open Classical in
/-- The embedded point map `BSD_jPointMap` is injective. -/
theorem BSD_jPointMap_injective : Function.Injective BSD_jPointMap :=
  WeierstrassCurve.Affine.Point.map_injective _

open Classical in
/-- The point transport inverts the point map along the
    identification: transporting along
    `BSD_closureEquiv` and back is the identity. -/
theorem BSD_ptsMap_map_closureEquiv (Q : BSD_E143Points BSD_Kbar43) :
    BSD_ptsMap (WeierstrassCurve.Affine.Point.map
      BSD_closureEquiv.toAlgHom Q) = Q := by
  calc BSD_ptsMap (WeierstrassCurve.Affine.Point.map
        BSD_closureEquiv.toAlgHom Q)
      = WeierstrassCurve.Affine.Point.map
          (BSD_closureEquiv.symm.toAlgHom.comp
            BSD_closureEquiv.toAlgHom) Q := by
        rw [BSD_ptsMap, WeierstrassCurve.Affine.Point.map_map]
    _ = WeierstrassCurve.Affine.Point.map
          (Algebra.ofId BSD_Kbar43 BSD_Kbar43) Q :=
        BSD_pointMap_congr _ _ (fun x =>
          BSD_closureEquiv.symm_apply_apply x) _
    _ = Q := WeierstrassCurve.Affine.Point.map_id _

open Classical in
/-- Computation of inflation on a quotient representative. -/
theorem BSD_inflation_mk' (a : ↥(AddMonoidHom.ker BSD_oneAddConj)) :
    BSD_inflation (QuotientAddGroup.mk' _ a) =
      QuotientAddGroup.mk' _ (BSD_inflationCocycle a) :=
  QuotientAddGroup.map_mk' _ _ _ _ _

/-- Restriction kills inflated cocycles: the restricted
    automorphism lies in the fixing subgroup
    (`BSD_pi_resGroupHom`), where the inflation cocycle
    vanishes by definition. -/
theorem BSD_resCocycle_inflationCocycle
    (a : ↥(AddMonoidHom.ker BSD_oneAddConj)) :
    BSD_resCocycle (BSD_inflationCocycle a) = 0 := by
  ext σ
  show BSD_ptsMap ((BSD_inflationCocycle a).1 (BSD_resGroupHom σ)) = 0
  rw [BSD_inflationCocycle_apply, BSD_pi_resGroupHom,
    ite_eq_right (fun h => BSD_conj_ne_one h.symm), map_zero]

/-- **Exactness, first half**: inflation lands in the
    kernel of restriction, `range BSD_inflation ≤
    ker BSD_res_H1`. -/
theorem BSD_res_H1_inflation (a : BSD_H1_conj) :
    BSD_res_H1 (BSD_inflation a) = 0 := by
  obtain ⟨ã, rfl⟩ := QuotientAddGroup.mk'_surjective
    (AddMonoidHom.range BSD_conjDiff) a
  rw [BSD_inflation_mk', BSD_res_H1_mk', BSD_resCocycle_inflationCocycle]
  exact map_zero _

/-- The range of inflation is contained in the kernel of
    restriction. -/
theorem BSD_range_inflation_le_ker :
    AddMonoidHom.range BSD_inflation ≤ AddMonoidHom.ker BSD_res_H1 := by
  intro x hx
  obtain ⟨a, rfl⟩ := hx
  rw [AddMonoidHom.mem_ker]
  exact BSD_res_H1_inflation a

/-- **Inflation is injective**: if an inflated class is a
    coboundary of a point `P` of `E(ℚ̄)`, then `P` is fixed
    by the fixing subgroup (the inflated cocycle vanishes
    there), so by (b) `P` comes from `E(K)`; evaluating at
    the lift of conjugation then exhibits the
    anti-invariant representative as a `(conj − 1)`-boundary. -/
theorem BSD_inflation_eq_zero {a : BSD_H1_conj}
    (ha : BSD_inflation a = 0) : a = 0 := by
  classical
  obtain ⟨ã, rfl⟩ := QuotientAddGroup.mk'_surjective
    (AddMonoidHom.range BSD_conjDiff) a
  rw [BSD_inflation_mk'] at ha
  have hmem : BSD_inflationCocycle ã ∈
      AddMonoidHom.range BSD_coboundary_Q :=
    (QuotientAddGroup.eq_zero_iff _).mp ha
  obtain ⟨P, hP⟩ := hmem
  have hfix : ∀ τ ∈ BSD_fixingSubgroupK, BSD_galoisAction_Q τ P = P := by
    intro τ hτ
    have h1 : (BSD_inflationCocycle ã).1 τ =
        BSD_galoisAction_Q τ P - P :=
      (congrFun (congrArg Subtype.val hP) τ).symm
    rw [BSD_inflationCocycle_apply,
      ite_eq_right (by
        have hpi : BSD_pi τ = 1 := (BSD_pi_eq_one_iff _).mpr hτ
        rw [hpi]
        exact fun h => BSD_conj_ne_one h.symm)] at h1
    exact sub_eq_zero.mp h1.symm
  obtain ⟨Q, hQ⟩ := BSD_point_mem_range_of_fixed P hfix
  have h1 : (BSD_inflationCocycle ã).1 BSD_conjLift =
      BSD_galoisAction_Q BSD_conjLift P - P :=
    (congrFun (congrArg Subtype.val hP) BSD_conjLift).symm
  rw [BSD_inflationCocycle_apply, BSD_pi_conjLift, ite_eq_left rfl,
    ← hQ, BSD_actionQ_jPointMap, BSD_pi_conjLift] at h1
  have h2 : ã.1 = WeierstrassCurve.Affine.Point.map BSD_conj.toAlgHom Q - Q := by
    apply BSD_jPointMap_injective
    rw [h1, ← map_sub]
  have h3 : ã = BSD_conjDiff Q := by
    apply Subtype.ext
    rw [BSD_conjDiff_apply]
    exact h2
  rw [h3]
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨Q, rfl⟩

/-- **(c) Inflation is injective.** -/
theorem BSD_inflation_injective : Function.Injective BSD_inflation := by
  intro a b hab
  have h : BSD_inflation (a - b) = 0 := by
    rw [map_sub, hab, sub_self]
  exact sub_eq_zero.mp (BSD_inflation_eq_zero h)

/-- **Exactness, second half**: the kernel of restriction
    is contained in the range of inflation. The diagram
    chase in the discrete model: a cocycle whose
    restriction is a K-side coboundary is adjusted by a
    ℚ-side coboundary (transporting the K-side point along
    the identification) to a cocycle `g` vanishing on the
    fixing subgroup; `g` then factors through `BSD_pi`
    (same `BSD_pi`-value, same value), its value at the
    lift of conjugation is fixed by the fixing subgroup —
    hence, by (b), an embedded point of `E(K)` — and is
    anti-invariant (evaluating at the square of the lift);
    so `g` is the inflation of that point's class. -/
theorem BSD_ker_res_H1_le_range :
    AddMonoidHom.ker BSD_res_H1 ≤ AddMonoidHom.range BSD_inflation := by
  classical
  intro x hx
  rw [AddMonoidHom.mem_ker] at hx
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk'_surjective
    (AddMonoidHom.range BSD_coboundary_Q) x
  rw [BSD_res_H1_mk'] at hx
  have hmem : BSD_resCocycle f ∈ AddMonoidHom.range BSD_coboundary :=
    (QuotientAddGroup.eq_zero_iff _).mp hx
  obtain ⟨Q, hQ⟩ := hmem
  set P : BSD_E143Points BSD_KbarQ :=
    WeierstrassCurve.Affine.Point.map BSD_closureEquiv.toAlgHom Q with hPdef
  have hpts : BSD_ptsMap P = Q := BSD_ptsMap_map_closureEquiv Q
  have hkey : ∀ σ : BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43,
      f.1 (BSD_resGroupHom σ) =
        BSD_galoisAction_Q (BSD_resGroupHom σ) P - P := by
    intro σ
    apply BSD_ptsMap_injective
    have e1 : BSD_ptsMap (f.1 (BSD_resGroupHom σ)) =
        BSD_galoisAction σ Q - Q :=
      (congrFun (congrArg Subtype.val hQ) σ).symm
    rw [e1, map_sub, BSD_res_action_compat, hpts]
  set g : BSD_cocycleSubgroup_Q := f - BSD_coboundary_Q P with hgdef
  have hg_apply : ∀ τ, g.1 τ =
      f.1 τ - (BSD_galoisAction_Q τ P - P) := fun τ => rfl
  have hg_fix : ∀ τ ∈ BSD_fixingSubgroupK, g.1 τ = 0 := by
    intro τ hτ
    obtain ⟨σ, hσ⟩ := BSD_resGroupHom_surjective_fixing hτ
    rw [hg_apply, ← hσ, hkey σ, sub_self]
  have hg_factor : ∀ σ τ, BSD_pi σ = BSD_pi τ → g.1 σ = g.1 τ := by
    intro σ τ hστ
    have hpi : BSD_pi (τ⁻¹ * σ) = 1 := by
      have h2 : BSD_pi τ⁻¹ = (BSD_pi τ)⁻¹ := by
        have h3 : BSD_pi (τ⁻¹ * τ) = 1 := by
          rw [inv_mul_cancel, BSD_pi_one]
        rw [BSD_pi_mul] at h3
        exact eq_inv_of_mul_eq_one_left h3
      rw [BSD_pi_mul, h2, hστ, inv_mul_cancel]
    have h0 : g.1 (τ⁻¹ * σ) = 0 :=
      hg_fix _ ((BSD_pi_eq_one_iff _).mp hpi)
    have hcoc : g.1 (τ * (τ⁻¹ * σ)) =
        g.1 τ + BSD_galoisAction_Q τ (g.1 (τ⁻¹ * σ)) := g.2 τ (τ⁻¹ * σ)
    rw [mul_inv_cancel_left, h0, map_zero, add_zero] at hcoc
    exact hcoc
  have haQ_fixed : ∀ τ ∈ BSD_fixingSubgroupK,
      BSD_galoisAction_Q τ (g.1 BSD_conjLift) = g.1 BSD_conjLift := by
    intro τ hτ
    have hcoc : g.1 (τ * BSD_conjLift) =
        g.1 τ + BSD_galoisAction_Q τ (g.1 BSD_conjLift) := g.2 τ BSD_conjLift
    rw [hg_fix τ hτ, zero_add] at hcoc
    have hpi : BSD_pi (τ * BSD_conjLift) = BSD_pi BSD_conjLift := by
      rw [BSD_pi_mul, (BSD_pi_eq_one_iff _).mpr hτ, BSD_pi_conjLift, one_mul]
    have hfac := hg_factor (τ * BSD_conjLift) BSD_conjLift hpi
    rw [hcoc] at hfac
    exact hfac
  obtain ⟨a₀, ha₀⟩ := BSD_point_mem_range_of_fixed (g.1 BSD_conjLift) haQ_fixed
  have hanti : BSD_oneAddConj a₀ = 0 := by
    have hcoc : g.1 (BSD_conjLift * BSD_conjLift) =
        g.1 BSD_conjLift + BSD_galoisAction_Q BSD_conjLift
          (g.1 BSD_conjLift) := g.2 _ _
    have hpi : BSD_pi (BSD_conjLift * BSD_conjLift) = 1 := by
      rw [BSD_pi_mul, BSD_pi_conjLift, BSD_conj_mul_self]
    have h0 : g.1 (BSD_conjLift * BSD_conjLift) = 0 :=
      hg_fix _ ((BSD_pi_eq_one_iff _).mp hpi)
    rw [h0, ← ha₀, BSD_actionQ_jPointMap, BSD_pi_conjLift] at hcoc
    have h4 : BSD_jPointMap (BSD_oneAddConj a₀) = 0 := by
      rw [BSD_oneAddConj_apply, map_add]
      exact hcoc.symm
    exact BSD_jPointMap_injective (h4.trans (map_zero _).symm)
  set ã : ↥(AddMonoidHom.ker BSD_oneAddConj) :=
    ⟨a₀, by rwa [AddMonoidHom.mem_ker]⟩ with hãdef
  have hgeq : g = BSD_inflationCocycle ã := by
    ext τ
    rw [BSD_inflationCocycle_apply]
    by_cases hτ : BSD_pi τ = BSD_conj
    · rw [ite_eq_left hτ]
      have hfac := hg_factor τ BSD_conjLift (by rw [hτ, BSD_pi_conjLift])
      rw [hfac]
      exact ha₀.symm
    · rw [ite_eq_right hτ]
      have hpi : BSD_pi τ = 1 := by
        rcases BSD_pi_mem τ with h | h
        · exact h
        · exact absurd h hτ
      exact hg_fix τ ((BSD_pi_eq_one_iff _).mp hpi)
  have hxf : (QuotientAddGroup.mk' (AddMonoidHom.range BSD_coboundary_Q)) f =
      BSD_inflation (QuotientAddGroup.mk' (AddMonoidHom.range BSD_conjDiff) ã) := by
    have hfg : f = g + BSD_coboundary_Q P := by
      rw [hgdef]
      exact (sub_add_cancel f _).symm
    conv_lhs => rw [hfg]
    rw [map_add, BSD_inflation_mk', ← hgeq]
    have h0 : (QuotientAddGroup.mk' (AddMonoidHom.range BSD_coboundary_Q))
        (BSD_coboundary_Q P) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨P, rfl⟩
    rw [h0, add_zero]
  exact AddMonoidHom.mem_range.mpr ⟨_, hxf.symm⟩

/-- **(c) Inflation–restriction exactness at the kernel**:
    `ker BSD_res_H1 = range BSD_inflation` in the
    discrete-cocycle model. -/
theorem BSD_ker_res_H1 :
    AddMonoidHom.ker BSD_res_H1 = AddMonoidHom.range BSD_inflation :=
  le_antisymm BSD_ker_res_H1_le_range BSD_range_inflation_le_ker

-- ============================================================
-- (d). The supplier assembly for `BSD_K14_grounded`
-- ============================================================

open Classical in
/-- **The chosen section of `BSD_res` on its range**: for
    `s : ↥BSD_Sha_K` in the range of `BSD_res`, a chosen
    preimage in `↥BSD_Sha_Q`; `0` off the range. Pure
    choice — the factorization in (d) only ever evaluates
    it on the range. -/
noncomputable def BSD_K14_sec : ↥BSD_Sha_K → ↥BSD_Sha_Q :=
  fun s => if h : ∃ x : ↥BSD_Sha_Q, BSD_res x = s then Classical.choose h else 0

open Classical in
/-- The section is a section on the range of `BSD_res`. -/
theorem BSD_res_K14_sec (x : ↥BSD_Sha_Q) :
    BSD_res (BSD_K14_sec (BSD_res x)) = BSD_res x := by
  have hex : ∃ y : ↥BSD_Sha_Q, BSD_res y = BSD_res x := ⟨x, rfl⟩
  show BSD_res (if h : ∃ y : ↥BSD_Sha_Q, BSD_res y = BSD_res x
    then Classical.choose h else 0) = BSD_res x
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

/-- The kernel element attached to `x : ↥BSD_Sha_Q` —
    `x` minus the chosen lift of its restriction — has an
    inflation preimage, by the exactness of (c): its
    restriction vanishes by the section property. -/
theorem BSD_K14_g_exists (x : ↥BSD_Sha_Q) :
    ∃ z : BSD_H1_conj, BSD_inflation z =
      ((x - BSD_K14_sec (BSD_res x) : ↥BSD_Sha_Q) : BSD_H1_model_Q) := by
  have hker : ((x - BSD_K14_sec (BSD_res x) : ↥BSD_Sha_Q) : BSD_H1_model_Q) ∈
      AddMonoidHom.ker BSD_res_H1 := by
    rw [AddMonoidHom.mem_ker, AddSubgroup.coe_sub, map_sub]
    have e1 : BSD_res_H1 ((x : ↥BSD_Sha_Q) : BSD_H1_model_Q) =
        ((BSD_res x : ↥BSD_Sha_K) : BSD_H1_model) := (BSD_res_apply x).symm
    have e2 : BSD_res_H1
        ((BSD_K14_sec (BSD_res x) : ↥BSD_Sha_Q) : BSD_H1_model_Q) =
        ((BSD_res x : ↥BSD_Sha_K) : BSD_H1_model) := by
      rw [(BSD_res_apply _).symm, BSD_res_K14_sec]
    rw [e1, e2, sub_self]
  rw [BSD_ker_res_H1] at hker
  exact AddMonoidHom.mem_range.mp hker

/-- **(d) The supplier map** `BSD_K14_g : ↥BSD_Sha_Q →
    BSD_H1_conj`: the unique inflation preimage of the
    kernel element `x − sec (res x)`, chosen by
    choice-factorization through the kernel of (c). -/
noncomputable def BSD_K14_g : ↥BSD_Sha_Q → BSD_H1_conj :=
  fun x => Classical.choose (BSD_K14_g_exists x)

/-- The supplier map's defining property: inflation of
    `BSD_K14_g x` is the kernel element attached to `x`. -/
theorem BSD_K14_g_spec (x : ↥BSD_Sha_Q) :
    BSD_inflation (BSD_K14_g x) =
      ((x - BSD_K14_sec (BSD_res x) : ↥BSD_Sha_Q) : BSD_H1_model_Q) :=
  Classical.choose_spec (BSD_K14_g_exists x)

/-- **(d) Joint injectivity**: `(BSD_res, BSD_K14_g)` is
    injective on `↥BSD_Sha_Q`. If `res x = res y` and
    `g x = g y`, applying inflation to the second equality
    and using the defining property of `g` gives
    `x − sec (res x) = y − sec (res y)` in `BSD_H1_model_Q`
    with a common section term, hence `x = y`. This is the
    `hinj` that `BSD_K14_grounded` consumes, with
    `ι := BSD_H1_conj` and `g := BSD_K14_g`. -/
theorem BSD_K14_hinj :
    Function.Injective (fun x => (BSD_res x, BSD_K14_g x)) := by
  intro x y h
  have h1 : BSD_res x = BSD_res y := congrArg Prod.fst h
  have h2 : BSD_K14_g x = BSD_K14_g y := congrArg Prod.snd h
  have h3 := congrArg BSD_inflation h2
  rw [BSD_K14_g_spec, BSD_K14_g_spec] at h3
  have h4 : BSD_K14_sec (BSD_res x) = BSD_K14_sec (BSD_res y) := by rw [h1]
  rw [h4, AddSubgroup.coe_sub, AddSubgroup.coe_sub] at h3
  have h5 : (x : BSD_H1_model_Q) = (y : BSD_H1_model_Q) := by
    have h6 := congrArg
      (· + ((BSD_K14_sec (BSD_res y) : ↥BSD_Sha_Q) : BSD_H1_model_Q)) h3
    simpa [sub_add_cancel] using h6
  exact Subtype.ext h5

end Towers.BSD
