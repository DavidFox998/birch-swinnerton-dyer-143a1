import Towers.BSD.BSD_HMW_Step2a_Model
import Mathlib.FieldTheory.Galois.Infinite

/-!
# BSD_HMW_Step2a_FixedPoints — K3 sprint, Item 2a: the fixed-point identification

Sprint: K3 (David's word 2026-12-29). The Step2a model's global
Kummer domain is built from `BSD_fixedPoints ⊤` — the ⊤-fixed
points of E(K̄) — and stage 1 explicitly did not identify these
with the K43-points. This module proves the identification:
base change along `algebraMap K43 Kbar43` is an additive
equivalence of `BSD_E143Points BSD_K43` onto `BSD_fixedPoints ⊤`.
The field-level input is the fixed-field theorem for the
algebraic closure: the fixed field of the whole absolute Galois
group is ⊥. The point-level patterns follow the G2 glue's
`BSD_point_mem_range_of_fixed`.
-/

namespace Towers.BSD

/-- The fixed field of the whole absolute Galois group of
    `BSD_Kbar43 / BSD_K43` is the bottom field. -/
theorem BSD_fixedField_top_eq_bot :
    IntermediateField.fixedField
      (⊤ : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43)) = ⊥ := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup
    (⊥ : IntermediateField BSD_K43 BSD_Kbar43)]
  congr 1
  ext σ
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro _ x hx
    obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.mp hx
    exact AlgEquiv.commutes σ r
  · intro _
    exact Subgroup.mem_top σ

/-- An element of `BSD_Kbar43` fixed by every K43-automorphism
    lies in the range of `algebraMap` from `BSD_K43`. -/
theorem BSD_mem_range_of_fixed (x : BSD_Kbar43)
    (hx : ∀ σ : BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43, σ x = x) :
    x ∈ Set.range (algebraMap BSD_K43 BSD_Kbar43) := by
  have h1 : x ∈ IntermediateField.fixedField
      (⊤ : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43)) := by
    rw [IntermediateField.mem_fixedField_iff]
    intro σ _
    exact hx σ
  rw [BSD_fixedField_top_eq_bot] at h1
  exact IntermediateField.mem_bot.mp h1

open Classical in
/-- Base change of points along `K43 → Kbar43`, as a hom of
    point groups (Mathlib's `Affine.Point.baseChange`). -/
noncomputable def BSD_baseChangePointHom :
    BSD_E143Points BSD_K43 →+ BSD_E143Points BSD_Kbar43 :=
  WeierstrassCurve.Affine.Point.baseChange BSD_K43 BSD_Kbar43

open Classical in
/-- A base-changed K43-point is fixed by every Galois
    automorphism: the automorphism fixes the coordinates,
    which lie in `K43`. -/
theorem BSD_galoisAction_baseChange
    (σ : BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43)
    (P : BSD_E143Points BSD_K43) :
    BSD_galoisAction σ (BSD_baseChangePointHom P) =
      BSD_baseChangePointHom P := by
  have hcomp : σ.toAlgHom.comp (Algebra.ofId BSD_K43 BSD_Kbar43) =
      Algebra.ofId BSD_K43 BSD_Kbar43 :=
    AlgHom.ext fun a => AlgEquiv.commutes σ a
  show WeierstrassCurve.Affine.Point.map σ.toAlgHom
      (WeierstrassCurve.Affine.Point.map
        (Algebra.ofId BSD_K43 BSD_Kbar43) P) =
    WeierstrassCurve.Affine.Point.map
      (Algebra.ofId BSD_K43 BSD_Kbar43) P
  rw [WeierstrassCurve.Affine.Point.map_map, hcomp]

open Classical in
/-- Base change of points, landed in the ⊤-fixed points. -/
noncomputable def BSD_fixedPointHom :
    BSD_E143Points BSD_K43 →+ ↥(BSD_fixedPoints ⊤) :=
  BSD_baseChangePointHom.codRestrict (BSD_fixedPoints ⊤)
    (fun P => BSD_mem_fixedPoints.mpr
      (fun σ => BSD_galoisAction_baseChange σ.1 P))

open Classical in
/-- The landed fixed-point hom, read in the ambient point
    group, is base change. -/
theorem BSD_fixedPointHom_val (P : BSD_E143Points BSD_K43) :
    (BSD_fixedPointHom P).1 = BSD_baseChangePointHom P :=
  rfl

open Classical in
/-- Base change of points is injective. -/
theorem BSD_baseChangePointHom_injective :
    Function.Injective BSD_baseChangePointHom :=
  WeierstrassCurve.Affine.Point.map_injective
    (Algebra.ofId BSD_K43 BSD_Kbar43)

open Classical in
/-- The fixed-point hom is injective. -/
theorem BSD_fixedPointHom_injective :
    Function.Injective BSD_fixedPointHom := by
  intro P Q h
  apply BSD_baseChangePointHom_injective
  have h2 := congrArg Subtype.val h
  simpa only [BSD_fixedPointHom_val] using h2

open Classical in
/-- Every ⊤-fixed point of E(K̄) is the base change of a
    K43-point: its coordinates are fixed by every
    automorphism, hence lie in `K43`. -/
theorem BSD_fixedPointHom_surjective :
    Function.Surjective BSD_fixedPointHom := by
  intro Q
  obtain ⟨P, hP⟩ : ∃ P : BSD_E143Points BSD_K43,
      BSD_baseChangePointHom P = Q.1 := by
    cases hQ : Q.1 with
    | zero =>
      exact ⟨0, map_zero _⟩
    | some x y h =>
      have hx : ∀ σ : BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43, σ x = x := by
        intro σ
        have h2 := BSD_mem_fixedPoints.mp Q.2 ⟨σ, Subgroup.mem_top σ⟩
        rw [hQ] at h2
        simp only [BSD_galoisAction,
          WeierstrassCurve.Affine.Point.map_some] at h2
        exact (WeierstrassCurve.Affine.Point.some.inj h2).1
      have hy : ∀ σ : BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43, σ y = y := by
        intro σ
        have h2 := BSD_mem_fixedPoints.mp Q.2 ⟨σ, Subgroup.mem_top σ⟩
        rw [hQ] at h2
        simp only [BSD_galoisAction,
          WeierstrassCurve.Affine.Point.map_some] at h2
        exact (WeierstrassCurve.Affine.Point.some.inj h2).2
      obtain ⟨a, ha⟩ := BSD_mem_range_of_fixed x hx
      obtain ⟨b, hb⟩ := BSD_mem_range_of_fixed y hy
      have hns : WeierstrassCurve.Affine.Nonsingular
          (BSD_E143.baseChange BSD_Kbar43)
          (algebraMap BSD_K43 BSD_Kbar43 a)
          (algebraMap BSD_K43 BSD_Kbar43 b) := by
        rw [← ha, ← hb] at h
        exact h
      have h' := (WeierstrassCurve.Affine.baseChange_nonsingular
          BSD_E143
          ((Algebra.ofId BSD_K43 BSD_Kbar43).restrictScalars ℚ).injective
          a b).mp hns
      refine ⟨WeierstrassCurve.Affine.Point.some a b h', ?_⟩
      have hmap : BSD_baseChangePointHom
            (WeierstrassCurve.Affine.Point.some a b h') =
          WeierstrassCurve.Affine.Point.some
            (algebraMap BSD_K43 BSD_Kbar43 a)
            (algebraMap BSD_K43 BSD_Kbar43 b) hns :=
        WeierstrassCurve.Affine.Point.map_some
          (Algebra.ofId BSD_K43 BSD_Kbar43) h'
      rw [hmap]
      subst ha
      subst hb
      rfl
  exact ⟨P, Subtype.ext hP⟩

open Classical in
/-- **The fixed-point identification**: the K43-points are
    exactly the ⊤-fixed points of E(K̄), as additive groups. -/
noncomputable def BSD_fixedPointEquiv :
    BSD_E143Points BSD_K43 ≃+ ↥(BSD_fixedPoints ⊤) :=
  AddEquiv.ofBijective BSD_fixedPointHom
    ⟨BSD_fixedPointHom_injective, BSD_fixedPointHom_surjective⟩

open Classical in
/-- The identification, read in the ambient point group, is
    base change. -/
theorem BSD_fixedPointEquiv_val (P : BSD_E143Points BSD_K43) :
    (BSD_fixedPointEquiv P).1 = BSD_baseChangePointHom P :=
  rfl

end Towers.BSD
