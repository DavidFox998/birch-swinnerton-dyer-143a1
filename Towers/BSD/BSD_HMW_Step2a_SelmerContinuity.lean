import Towers.BSD.BSD_HMW_Step2a_LocalFactII

/-!
# BSD_HMW_Step2a_SelmerContinuity — CHEB programme, bridge piece β1

Piece: BRIDGE-β1 (SCOPE-BRIDGE-RECORD-2026-12-30 §4; priced
200–450 ln; David's approvals 2026-12-30 20:16 PST and
2026-12-31 00:29 PST). Local Kummer continuity: a local class
in `BSD_localCond D` vanishes, at every `σ : D` with
`σ.1 ∈ BSD_D2`, on the fixing subgroup of a finite Galois
field built from the coordinates of the halvings
representing it. Proved by closure induction over
`BSD_localCond` — the B6 pattern of
`BSD_localCond_cocycle_value_eq_zero`
(`BSD_HMW_Step2a_LocalFactII`), with `fixingSubgroup(F)` in
place of the inertia group and the coordinate-fixing lemma
in place of B5's `BSD_inertia_fixes_halving`. The character
form at a place
(`BSD_selmer_chi_vanishes_on_fixingSubgroup`) is the β1
locus of SCOPE-ROUTE2-RECORD-2026-12-31 §0, the form β2
consumes.

Disambiguation banked: the scopes' shorthand "coordinate
fields of the halvable points" is read as the coordinate
fields of the HALVING points `BSD_kummerHalving D P` — the
Kummer cocycle is `σ ↦ σQ − Q` for the halving `Q`, and
`σ` fixing only `P = 2Q` does not kill it (`σQ − Q ∈ E[2]`
is the Kummer value itself). The point-field reading is
false; the halving-field reading is what is proved here.

β1's statement depends only on landed model pieces; no
form dependency on CHEB-3d's frozen output (the task's
sequencing condition is discharged by inspection of the
statements below).
-/

namespace Towers.BSD

/-- **β1 rep-independence.** Two cocycle reps of one local
    class at `D` agree at every `σ : D` with `σ.1 ∈ BSD_D2`:
    they differ by a coboundary of an `E[2]` point `S`, whose
    value at `σ` is `σS − S = 0` since `D₂` fixes `E[2]`
    pointwise. (The prime-free form of B6's
    `BSD_cocycle_value_eq_zero_of_rep_eq`.) -/
theorem BSD_cocycle_value_eq_of_rep_eq (D : Subgroup BSD_GK)
    (u v : BSD_cocycleSubgroupOfE2 D)
    (huv : QuotientAddGroup.mk' (AddMonoidHom.range (BSD_coboundaryOfE2 D)) u =
      QuotientAddGroup.mk' (AddMonoidHom.range (BSD_coboundaryOfE2 D)) v)
    {σ : D} (hσ : σ.1 ∈ BSD_D2) : u.1 σ = v.1 σ := by
  classical
  have hmem : u - v ∈ AddMonoidHom.range (BSD_coboundaryOfE2 D) :=
    QuotientAddGroup.eq_iff_sub_mem.mp huv
  obtain ⟨S, hS⟩ := AddMonoidHom.mem_range.mp hmem
  have hval : (u - v).1 σ = 0 := by
    rw [← hS]
    apply Subtype.ext
    show ((BSD_coboundaryOfE2 D S).1 σ).1 = ((0 : BSD_E2)).1
    rw [BSD_coboundaryOfE2_apply]
    have hfix : BSD_galoisAction σ.1 S.1 = S.1 := by
      have h7 := congrArg
        (fun P : BSD_E2 => (P : BSD_E143Points BSD_Kbar43)) (BSD_mem_D2.mp hσ S)
      rwa [BSD_galoisActionE2_apply] at h7
    show BSD_galoisAction σ.1 S.1 - S.1 = ((0 : BSD_E2)).1
    rw [hfix]
    exact sub_self _
  have e : (u - v).1 σ = u.1 σ - v.1 σ := rfl
  rw [e] at hval
  exact sub_eq_zero.mp hval

/-- **β1 coordinate fixing.** If `σ` fixes the two
    coordinates of a point `Q`, it fixes `Q`: the Galois
    action on points is coordinatewise
    (`BSD_xCoord_galois`, `BSD_yCoord_galois`) and points
    are determined by their coordinates
    (`BSD_point_eq_of_coords`). -/
theorem BSD_galoisAction_eq_of_coord_fixed {σ : BSD_GK}
    (Q : BSD_E143Points BSD_Kbar43)
    (hx : σ (BSD_xCoord Q) = BSD_xCoord Q)
    (hy : σ (BSD_yCoord Q) = BSD_yCoord Q) :
    BSD_galoisAction σ Q = Q := by
  apply BSD_point_eq_of_coords
  · rw [BSD_xCoord_galois]; exact hx
  · rw [BSD_yCoord_galois]; exact hy

set_option maxHeartbeats 1600000 in
/-- **β1, finite-set form.** Every local class
    `η ∈ BSD_localCond D` carries a finite set `s` of
    elements of `K̄` such that every cocycle rep of `η`
    vanishes at every `σ : D` with `σ.1 ∈ BSD_D2` fixing
    `s` pointwise. The set is built by closure induction:
    for a Kummer generator it is the two coordinates of
    the chosen halving; sums take unions. -/
theorem BSD_localCond_vanishing_finset (D : Subgroup BSD_GK)
    (η : BSD_H1_localE2 D) (hη : η ∈ BSD_localCond D) :
    ∃ s : Finset BSD_Kbar43, ∀ σ : D, σ.1 ∈ BSD_D2 →
      (∀ z ∈ s, σ.1 z = z) → ∀ w : BSD_cocycleSubgroupOfE2 D,
        QuotientAddGroup.mk' (AddMonoidHom.range (BSD_coboundaryOfE2 D)) w = η →
        w.1 σ = 0 := by
  classical
  have hη' : η ∈ AddSubgroup.closure (Set.range (BSD_kummerClass D)) := hη
  refine AddSubgroup.closure_induction
    (p := fun x _ => ∃ s : Finset BSD_Kbar43, ∀ σ : D, σ.1 ∈ BSD_D2 →
      (∀ z ∈ s, σ.1 z = z) → ∀ w : BSD_cocycleSubgroupOfE2 D,
        QuotientAddGroup.mk' (AddMonoidHom.range (BSD_coboundaryOfE2 D)) w = x →
        w.1 σ = 0) ?_ ?_ ?_ ?_ hη'
  · rintro x ⟨P, rfl⟩
    refine ⟨{BSD_xCoord (BSD_kummerHalving D P),
      BSD_yCoord (BSD_kummerHalving D P)}, ?_⟩
    intro σ hσ2 hσfix w hw
    have hQ : BSD_galoisAction σ.1 (BSD_kummerHalving D P) =
        BSD_kummerHalving D P :=
      BSD_galoisAction_eq_of_coord_fixed _
        (hσfix _ (by simp)) (hσfix _ (by simp))
    have hval : (BSD_kummerCocycle D P).1 σ = 0 := by
      apply Subtype.ext
      show ((BSD_kummerCocycle D P).1 σ).1 = ((0 : BSD_E2)).1
      rw [BSD_kummerCocycle_apply, hQ]
      exact sub_self _
    have hRI := BSD_cocycle_value_eq_of_rep_eq D (BSD_kummerCocycle D P) w hw.symm hσ2
    rw [hval] at hRI
    exact hRI.symm
  · refine ⟨∅, ?_⟩
    intro σ hσ2 _ w hw
    have huv : QuotientAddGroup.mk' (AddMonoidHom.range (BSD_coboundaryOfE2 D)) w =
        QuotientAddGroup.mk' (AddMonoidHom.range (BSD_coboundaryOfE2 D))
          (0 : BSD_cocycleSubgroupOfE2 D) :=
      hw.trans (map_zero _).symm
    have h0 : (0 : BSD_cocycleSubgroupOfE2 D).1 σ = 0 := rfl
    have hRI := BSD_cocycle_value_eq_of_rep_eq D 0 w huv.symm hσ2
    rw [h0] at hRI
    exact hRI.symm
  · rintro x y _ _ ih₁ ih₂
    obtain ⟨s₁, hs₁⟩ := ih₁
    obtain ⟨s₂, hs₂⟩ := ih₂
    refine ⟨s₁ ∪ s₂, ?_⟩
    intro σ hσ2 hσfix w hw
    obtain ⟨w₁, hw₁⟩ := QuotientAddGroup.mk'_surjective (AddMonoidHom.range (BSD_coboundaryOfE2 D)) x
    obtain ⟨w₂, hw₂⟩ := QuotientAddGroup.mk'_surjective (AddMonoidHom.range (BSD_coboundaryOfE2 D)) y
    have hmk : QuotientAddGroup.mk' (AddMonoidHom.range (BSD_coboundaryOfE2 D)) (w₁ + w₂) =
        QuotientAddGroup.mk' (AddMonoidHom.range (BSD_coboundaryOfE2 D)) w := by
      rw [map_add, hw₁, hw₂]; exact hw.symm
    have h1 : w₁.1 σ = 0 :=
      hs₁ σ hσ2 (fun z hz => hσfix z (Finset.mem_union_left _ hz)) w₁ hw₁
    have h2 : w₂.1 σ = 0 :=
      hs₂ σ hσ2 (fun z hz => hσfix z (Finset.mem_union_right _ hz)) w₂ hw₂
    have e : (w₁ + w₂).1 σ = w₁.1 σ + w₂.1 σ := rfl
    have hsum : (w₁ + w₂).1 σ = 0 := by rw [e, h1, h2, add_zero]
    have hRI := BSD_cocycle_value_eq_of_rep_eq D (w₁ + w₂) w hmk hσ2
    rw [hsum] at hRI
    exact hRI.symm
  · rintro x _ ih
    obtain ⟨s, hs⟩ := ih
    refine ⟨s, ?_⟩
    intro σ hσ2 hσfix w hw
    obtain ⟨w₁, hw₁⟩ := QuotientAddGroup.mk'_surjective (AddMonoidHom.range (BSD_coboundaryOfE2 D)) x
    have hmk : QuotientAddGroup.mk' (AddMonoidHom.range (BSD_coboundaryOfE2 D)) (-w₁) =
        QuotientAddGroup.mk' (AddMonoidHom.range (BSD_coboundaryOfE2 D)) w := by
      rw [map_neg, hw₁]; exact hw.symm
    have h1 : w₁.1 σ = 0 := hs σ hσ2 hσfix w₁ hw₁
    have e : (-w₁).1 σ = -(w₁.1 σ) := rfl
    have hneg : (-w₁).1 σ = 0 := by rw [e, h1, neg_zero]
    have hRI := BSD_cocycle_value_eq_of_rep_eq D (-w₁) w hmk hσ2
    rw [hneg] at hRI
    exact hRI.symm

/-- **β1, field form.** Every local class
    `η ∈ BSD_localCond D` carries a finite Galois field
    `F/K43` in `K̄` such that every cocycle rep of `η`
    vanishes at every `σ : D` with `σ.1 ∈ BSD_D2` and
    `σ.1 ∈ F.fixingSubgroup`. The field is the normal
    closure of the adjoin of the finite set of
    `BSD_localCond_vanishing_finset`. -/
theorem BSD_localCond_vanishing_field (D : Subgroup BSD_GK)
    (η : BSD_H1_localE2 D) (hη : η ∈ BSD_localCond D) :
    ∃ F : IntermediateField BSD_K43 BSD_Kbar43,
      FiniteDimensional BSD_K43 F ∧ IsGalois BSD_K43 F ∧
      ∀ σ : D, σ.1 ∈ BSD_D2 → σ.1 ∈ F.fixingSubgroup →
        ∀ w : BSD_cocycleSubgroupOfE2 D,
          QuotientAddGroup.mk' (AddMonoidHom.range (BSD_coboundaryOfE2 D)) w = η →
          w.1 σ = 0 := by
  classical
  obtain ⟨s, hs⟩ := BSD_localCond_vanishing_finset D η hη
  haveI : Finite (↑s : Set BSD_Kbar43) := s.finite_toSet
  refine ⟨IntermediateField.normalClosure BSD_K43
    (IntermediateField.adjoin BSD_K43 (↑s : Set BSD_Kbar43)) BSD_Kbar43,
    inferInstance, inferInstance, ?_⟩
  intro σ hσ2 hσF w hw
  apply hs σ hσ2 _ w hw
  intro z hz
  have hzF : z ∈ IntermediateField.normalClosure BSD_K43
      (IntermediateField.adjoin BSD_K43 (↑s : Set BSD_Kbar43)) BSD_Kbar43 :=
    IntermediateField.le_normalClosure _
      (IntermediateField.subset_adjoin _ _ (Finset.mem_coe.mpr hz))
  have hfix := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσF
  exact hfix z hzF

/-- **β1, character form (the locus β2 consumes).** For a
    Selmer class `ξ` and a place `𝔓`, there is a finite
    Galois field `F/K43` such that `χ_ξ` vanishes at every
    `σ ∈ BSD_D2 ∩ BSD_decompGroup 𝔓.1` fixing `F`
    pointwise. (SCOPE-ROUTE2-RECORD-2026-12-31 §0, the β1
    locus; the read from the local class to `χ_ξ` is B6's
    representative read of `BSD_chi_eq_zero_of_inertia`.) -/
theorem BSD_selmer_chi_vanishes_on_fixingSubgroup (ξ : BSD_H1_E2)
    (hξ : ξ ∈ BSD_Selmer2) (𝔓 : BSD_PlaceK) :
    ∃ F : IntermediateField BSD_K43 BSD_Kbar43,
      FiniteDimensional BSD_K43 F ∧ IsGalois BSD_K43 F ∧
      ∀ σ : BSD_GK, ∀ hσ2 : σ ∈ BSD_D2, σ ∈ BSD_decompGroup 𝔓.1 →
        σ ∈ F.fixingSubgroup →
        (⟨σ, hσ2⟩ : BSD_D2) ∈ MonoidHom.ker (BSD_chi ξ) := by
  classical
  obtain ⟨F, hFfin, hFgal, hF⟩ := BSD_localCond_vanishing_field
    (BSD_decompGroup 𝔓.1) (BSD_restrictionE2 (BSD_decompGroup 𝔓.1) ξ)
    ((BSD_mem_selmer2_iff ξ).mp hξ 𝔓)
  refine ⟨F, hFfin, hFgal, ?_⟩
  intro σ hσ2 hσD hσF
  rw [MonoidHom.mem_ker]
  obtain ⟨z, hz⟩ := QuotientAddGroup.mk'_surjective (AddMonoidHom.range BSD_coboundaryE2) ξ
  have hw0 : (BSD_restrictCocycleE2 (BSD_decompGroup 𝔓.1) z).1 ⟨σ, hσD⟩ = 0 :=
    hF ⟨σ, hσD⟩ hσ2 hσF _ (by
      rw [← hz]
      exact (BSD_restrictionE2_mk' (BSD_decompGroup 𝔓.1) z).symm)
  have hz0 : z.1 σ = 0 := by
    have h1 : ((BSD_restrictCocycleE2 (BSD_decompGroup 𝔓.1) z).1 ⟨σ, hσD⟩ :
        BSD_E2).1 = (z.1 σ : BSD_E2).1 :=
      BSD_restrictCocycleE2_apply (BSD_decompGroup 𝔓.1) z ⟨σ, hσD⟩
    have h2 : ((BSD_restrictCocycleE2 (BSD_decompGroup 𝔓.1) z).1 ⟨σ, hσD⟩ :
        BSD_E2).1 = ((0 : BSD_E2)).1 := congrArg Subtype.val hw0
    exact Subtype.ext (h1.symm.trans h2)
  have hchi : BSD_chi ξ =
      BSD_cocycleD2_homFun (BSD_restrictCocycleE2 BSD_D2 z) :=
    BSD_chi_eq_of_rep ξ z hz
  rw [hchi, BSD_cocycleD2_homFun_apply]
  have h3 : (BSD_restrictCocycleE2 BSD_D2 z).1 ⟨σ, hσ2⟩ = 0 := by
    apply Subtype.ext
    show ((BSD_restrictCocycleE2 BSD_D2 z).1 ⟨σ, hσ2⟩ : BSD_E2).1 =
      ((0 : BSD_E2)).1
    rw [BSD_restrictCocycleE2_apply]
    exact congrArg Subtype.val hz0
  rw [h3]
  simp

end Towers.BSD
