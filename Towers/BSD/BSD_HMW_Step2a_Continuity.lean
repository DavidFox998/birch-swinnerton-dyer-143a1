import Towers.BSD.BSD_HMW_Step2a_Model
import Towers.BSD.BSD_HMW_Step2a_TorsionFinite

/-!
# BSD_HMW_Step2a_Continuity — L4-CONT: the continuity piece

Piece: L4-CONT (David's fire 2026-12-30 08:01 PST). This module
closes the continuity socket named in the Item 4a stop
(`BSD_K3_4a_chi_closed`): in the model's discrete cocycle
language, the restriction of a global `E[2]`-class to the
pointwise stabilizer `D₂` of `E[2]` is a genuine homomorphism
`χ_ξ : D₂ →+ BSD_E2` (coboundaries vanish on `D₂`, so the
restricted cocycle itself is the canonical representative),
and its kernel is of finite index in `D₂` — equivalently
`χ_ξ` factors through the finite quotient `D₂ ⧸ ker χ_ξ`.
The proof is at the strength the route gives for EVERY class
`ξ ∈ BSD_H1_E2`, not only Selmer classes: the Galois action
on the finite type `BSD_E2` (Item 0, `BSD_E2_finite`) factors
through the finite group `Equiv.Perm BSD_E2`, so `D₂` itself
has finite index in `G_K`; and `χ_ξ`, a hom into the finite
group `BSD_E2`, has finite-index kernel because its range is
finite (first isomorphism theorem). The Selmer form is the
immediate corollary `BSD_K3_4a_chi_closed_selmer`.
-/

namespace Towers.BSD

open Classical in
/-- **D₂**, the pointwise stabilizer of `BSD_E2` under the
    Galois action `BSD_galoisActionE2`: the subgroup of
    `G_K` fixing every 2-torsion point. This is the kernel
    of the action hom into `Equiv.Perm BSD_E2`
    (`BSD_D2_eq_ker_actionPerm` below). -/
noncomputable def BSD_D2 :
    Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43) where
  carrier := {σ | ∀ P : BSD_E2, BSD_galoisActionE2 σ P = P}
  one_mem' := fun P => BSD_galoisActionE2_one P
  mul_mem' := by
    intro σ τ hσ hτ P
    show BSD_galoisActionE2 (σ * τ) P = P
    rw [← BSD_galoisActionE2_mul, hτ, hσ]
  inv_mem' := by
    intro σ hσ P
    have h := hσ (BSD_galoisActionE2 σ⁻¹ P)
    rw [BSD_galoisActionE2_mul, mul_inv_cancel,
      BSD_galoisActionE2_one] at h
    exact h.symm

open Classical in
/-- Membership in `D₂` is the pointwise fixed-point
    condition on `E[2]`. -/
theorem BSD_mem_D2 {σ : BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43} :
    σ ∈ BSD_D2 ↔ ∀ P : BSD_E2, BSD_galoisActionE2 σ P = P :=
  Iff.rfl

open Classical in
/-- The Galois action on `E[2]` as a hom into the finite
    permutation group of the finite type `BSD_E2`. -/
noncomputable def BSD_actionPermHom :
    (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43) →* Equiv.Perm BSD_E2 where
  toFun := fun σ =>
    { toFun := fun P => BSD_galoisActionE2 σ P
      invFun := fun P => BSD_galoisActionE2 σ⁻¹ P
      left_inv := fun P => by
        show BSD_galoisActionE2 σ⁻¹ (BSD_galoisActionE2 σ P) = P
        rw [BSD_galoisActionE2_mul, inv_mul_cancel,
          BSD_galoisActionE2_one]
      right_inv := fun P => by
        show BSD_galoisActionE2 σ (BSD_galoisActionE2 σ⁻¹ P) = P
        rw [BSD_galoisActionE2_mul, mul_inv_cancel,
          BSD_galoisActionE2_one] }
  map_one' :=
    Equiv.ext fun P => BSD_galoisActionE2_one P
  map_mul' := fun σ τ =>
    Equiv.ext fun P => (BSD_galoisActionE2_mul σ τ P).symm

open Classical in
/-- `D₂` is the kernel of the action hom into
    `Equiv.Perm BSD_E2`: the action of `G_K` on `E[2]`
    factors through the finite quotient `G_K ⧸ D₂`. -/
theorem BSD_D2_eq_ker_actionPerm :
    BSD_D2 = MonoidHom.ker BSD_actionPermHom := by
  ext σ
  constructor
  · intro h
    rw [MonoidHom.mem_ker, Equiv.ext_iff]
    intro P
    show BSD_galoisActionE2 σ P = P
    exact BSD_mem_D2.mp h P
  · intro h P
    rw [MonoidHom.mem_ker, Equiv.ext_iff] at h
    have hP := h P
    show BSD_galoisActionE2 σ P = P
    exact hP

open Classical in
/-- `D₂` has finite index in `G_K`: it is the kernel of a
    hom into the permutation group of the finite type
    `BSD_E2` (Item 0). -/
theorem BSD_D2_finiteIndex : BSD_D2.FiniteIndex := by
  classical
  haveI : Finite BSD_E2 := BSD_E2_finite
  haveI : Finite (Equiv.Perm BSD_E2) := by
    haveI : Fintype BSD_E2 := Fintype.ofFinite BSD_E2
    haveI : Fintype (Equiv.Perm BSD_E2) := inferInstance
    exact Finite.of_fintype _
  rw [BSD_D2_eq_ker_actionPerm]
  haveI : Finite ((BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43) ⧸
      MonoidHom.ker BSD_actionPermHom) :=
    (Equiv.finite_iff
      (QuotientGroup.quotientKerEquivRange BSD_actionPermHom).toEquiv).mpr
        inferInstance
  exact Subgroup.finiteIndex_of_finite_quotient

open Classical in
/-- On `D₂` the action is trivial, so a `D₂`-cocycle with
    `E[2]` coefficients is a homomorphism: the cocycle's
    underlying function, read through
    `Multiplicative.ofAdd` (the Galois group `D₂` is
    multiplicative, `E[2]` additive). -/
noncomputable def BSD_cocycleD2_homFun
    (f : BSD_cocycleSubgroupOfE2 BSD_D2) :
    BSD_D2 →* Multiplicative BSD_E2 where
  toFun := fun σ => Multiplicative.ofAdd (f.1 σ)
  map_one' := by
    have h := f.2 1 1
    simp only [one_mul, Subgroup.coe_one,
      BSD_galoisActionE2_one] at h
    have h0 : f.1 1 = 0 :=
      add_left_cancel (show f.1 1 + f.1 1 = f.1 1 + 0 by
        rw [add_zero]; exact h.symm)
    simp [h0]
  map_mul' := by
    intro σ τ
    have h := f.2 σ τ
    rw [BSD_mem_D2.mp σ.2 (f.1 τ)] at h
    show Multiplicative.ofAdd (f.1 (σ * τ)) =
      Multiplicative.ofAdd (f.1 σ) * Multiplicative.ofAdd (f.1 τ)
    rw [h]
    exact ofAdd_add _ _

open Classical in
/-- A representing cocycle of a global class: every class
    of `BSD_H1_E2` is the quotient of a cocycle. -/
theorem BSD_exists_cocycle_rep (ξ : BSD_H1_E2) :
    ∃ z : BSD_cocycleSubgroupE2, QuotientAddGroup.mk' _ z = ξ :=
  QuotientAddGroup.mk'_surjective _ ξ

open Classical in
/-- **χ_ξ**: the canonical restriction hom of a global
    `E[2]`-class to `D₂`, defined from a chosen representing
    cocycle. The choice is immaterial
    (`BSD_chi_eq_of_rep`): two representatives differ by a
    global coboundary, whose restriction to `D₂` vanishes
    because `D₂` fixes `E[2]` pointwise. -/
noncomputable def BSD_chi (ξ : BSD_H1_E2) :
    BSD_D2 →* Multiplicative BSD_E2 :=
  BSD_cocycleD2_homFun (BSD_restrictCocycleE2 BSD_D2
    (Classical.choose (BSD_exists_cocycle_rep ξ)))

open Classical in
/-- The hom of a `D₂`-cocycle, evaluated: it is the
    cocycle's value itself, through `Multiplicative.ofAdd`. -/
theorem BSD_cocycleD2_homFun_apply
    (f : BSD_cocycleSubgroupOfE2 BSD_D2) (σ : BSD_D2) :
    BSD_cocycleD2_homFun f σ = Multiplicative.ofAdd (f.1 σ) :=
  rfl

open Classical in
/-- χ evaluated at a `D₂` element is the chosen
    representative's restricted cocycle value. -/
theorem BSD_chi_apply (ξ : BSD_H1_E2) (σ : BSD_D2) :
    BSD_chi ξ σ = Multiplicative.ofAdd
      ((BSD_restrictCocycleE2 BSD_D2
        (Classical.choose (BSD_exists_cocycle_rep ξ))).1 σ) :=
  rfl

open Classical in
/-- Two cocycles representing the same class have the
    same restricted hom on `D₂`: they differ by a global
    coboundary, whose restriction to `D₂` vanishes because
    `D₂` fixes `E[2]` pointwise. -/
theorem BSD_homFun_restrict_eq {z z₀ : BSD_cocycleSubgroupE2}
    (h : QuotientAddGroup.mk'
        (AddMonoidHom.range BSD_coboundaryE2) z =
      QuotientAddGroup.mk'
        (AddMonoidHom.range BSD_coboundaryE2) z₀) :
    BSD_cocycleD2_homFun (BSD_restrictCocycleE2 BSD_D2 z) =
      BSD_cocycleD2_homFun (BSD_restrictCocycleE2 BSD_D2 z₀) := by
  have hsub : z - z₀ ∈ AddMonoidHom.range BSD_coboundaryE2 :=
    QuotientAddGroup.eq_iff_sub_mem.mp h
  obtain ⟨P, hP⟩ := hsub
  apply MonoidHom.ext
  intro σ
  rw [BSD_cocycleD2_homFun_apply, BSD_cocycleD2_homFun_apply]
  have hpt : z.1 σ.1 - z₀.1 σ.1 = 0 := by
    have e2 : ((z - z₀).1 σ.1).1 =
        ((BSD_coboundaryE2 P).1 σ.1).1 := by rw [← hP]
    simp only [AddSubgroup.coe_sub, Pi.sub_apply,
      BSD_coboundaryE2_apply] at e2
    have hfix : BSD_galoisAction σ.1 P.1 = P.1 := by
      rw [← BSD_galoisActionE2_apply, BSD_mem_D2.mp σ.2 P]
    rw [hfix, sub_self] at e2
    apply Subtype.ext
    simp only [AddSubgroup.coe_sub, AddSubgroup.coe_zero]
    exact e2
  have hval : z.1 σ.1 = z₀.1 σ.1 := sub_eq_zero.mp hpt
  show Multiplicative.ofAdd (z.1 σ.1) =
    Multiplicative.ofAdd (z₀.1 σ.1)
  rw [hval]

open Classical in
/-- χ computed from any representing cocycle: if
    `z` represents `ξ`, then `BSD_chi ξ` is the hom of the
    restricted cocycle `z|_{D₂}`. -/
theorem BSD_chi_eq_of_rep (ξ : BSD_H1_E2)
    (z : BSD_cocycleSubgroupE2)
    (hz : QuotientAddGroup.mk' _ z = ξ) :
    BSD_chi ξ = BSD_cocycleD2_homFun
      (BSD_restrictCocycleE2 BSD_D2 z) :=
  BSD_homFun_restrict_eq (z :=
      Classical.choose (BSD_exists_cocycle_rep ξ)) (z₀ := z)
    (by rw [Classical.choose_spec (BSD_exists_cocycle_rep ξ), hz])

open Classical in
/-- **BSD_K3_4a_chi_closed — the continuity statement.**
    For every class `ξ ∈ H¹(G_K, E[2])`, the kernel of the
    canonical restriction hom `χ_ξ : D₂ → E[2]` has finite
    index in `D₂`; the quotient `D₂ ⧸ ker χ_ξ` is a finite
    type; and `χ_ξ` factors through that finite quotient
    (via an injective hom out of it). This is the closedness
    of `ker χ_ξ` in the form the counting assembly
    consumes: `χ_ξ` is a continuous (finite-quotient) hom
    on `D₂`. Proved for all classes, not only Selmer
    classes: `χ_ξ` lands in the finite group `BSD_E2`
    (Item 0), so its range is finite and the first
    isomorphism theorem gives the finite quotient. -/
theorem BSD_K3_4a_chi_closed (ξ : BSD_H1_E2) :
    (MonoidHom.ker (BSD_chi ξ)).FiniteIndex ∧
    Finite (BSD_D2 ⧸ MonoidHom.ker (BSD_chi ξ)) ∧
    ∃ φ : (BSD_D2 ⧸ MonoidHom.ker (BSD_chi ξ)) →*
        Multiplicative BSD_E2,
      Function.Injective φ ∧
      φ.comp (QuotientGroup.mk' _) = BSD_chi ξ := by
  haveI : Finite BSD_E2 := BSD_E2_finite
  haveI : Finite (Multiplicative BSD_E2) := inferInstance
  haveI : Finite (BSD_D2 ⧸ MonoidHom.ker (BSD_chi ξ)) :=
    (Equiv.finite_iff
      (QuotientGroup.quotientKerEquivRange (BSD_chi ξ)).toEquiv).mpr
        inferInstance
  refine ⟨Subgroup.finiteIndex_of_finite_quotient, inferInstance, ?_⟩
  refine ⟨(MonoidHom.range (BSD_chi ξ)).subtype.comp
    (QuotientGroup.quotientKerEquivRange (BSD_chi ξ)).toMonoidHom,
    ?_, ?_⟩
  · exact (Subgroup.subtype_injective _).comp
      (QuotientGroup.quotientKerEquivRange (BSD_chi ξ)).injective
  · ext σ
    rfl

open Classical in
/-- The Selmer form of `BSD_K3_4a_chi_closed`: every
    Selmer class has continuous (finite-quotient)
    restriction to `D₂` — the form the Item 4a counting
    assembly consumes. -/
theorem BSD_K3_4a_chi_closed_selmer (ξ : BSD_H1_E2)
    (_hξ : ξ ∈ BSD_Selmer2) :
    (MonoidHom.ker (BSD_chi ξ)).FiniteIndex ∧
    Finite (BSD_D2 ⧸ MonoidHom.ker (BSD_chi ξ)) ∧
    ∃ φ : (BSD_D2 ⧸ MonoidHom.ker (BSD_chi ξ)) →*
        Multiplicative BSD_E2,
      Function.Injective φ ∧
      φ.comp (QuotientGroup.mk' _) = BSD_chi ξ :=
  BSD_K3_4a_chi_closed ξ

end Towers.BSD
