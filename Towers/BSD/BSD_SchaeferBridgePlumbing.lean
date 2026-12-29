import Towers.BSD.BSD_SchaeferBetaRestrict
import Towers.BSD.BSD_SchaeferBetaFh

/-!
# Bridge S3 plumbing: the local value, and the (β) assembly
# conditional on the bridge existential

S3 of the corrected bridge route (BRIDGE-STATEMENT-2026-12-24,
§4–§5; the sheeted S-B2 form is dead and is not restated
here). This file builds the connective lemmas between the
detecting-place joints and the β-assembly that do NOT depend
on S4/S5 output:

* (V1) the local value of a local E[2]-cocycle at
  `τ ∈ Fix(E[2]) ⊓ D` is class-independent on
  `BSD_H1_localE2_Q D` — the local form of the computation
  inside β-3's `BSD_extractedHom_eq_of_restrictionE2_eq_Q`.
* (V4) the value is additive and vanishes on
  `BSD_localCond_Q D` for every class, given the halving
  clause at `D` (τ fixes the chosen halving of every
  Kummer-domain point at `D`); the Kummer generator case is
  (V3) read at τ.
* The assembly implication: bridge conclusion at a place
  𝔮 (τ.1 ∈ decomp(𝔮), halving clause at decomp(𝔮)) plus
  Selmer membership gives `(BSD_extractedHom_Q f) τ = 1`,
  via β-3's restriction square (V2, landed).
* Hence `BSD_Krho_Q h ≤ MonoidHom.ker h`, `BSD_ContQ h`,
  and the sheeted (β) `BSD_Selmer2_Q ≤ BSD_H1_contQ`, each
  CONDITIONAL on the bridge existential, which is carried
  as an explicit hypothesis (a named socket): the bridge
  itself is produced by S1+S2+S4+S5 and is NOT proved here.

Honesty: model-internal. The bridge existential is a
hypothesis in every conditional statement below, never
discharged here. (LIFT) is not consumed in any form.
`BSD_SchaeferSUnitGen_Q` is untouched. No fenced
content.
-/

namespace Towers.BSD

/-- **The local value** of a local E[2]-cocycle at
    `τ ∈ Fix(E[2]) ⊓ D`: the cocycle's value at the
    `D`-component of `τ`, read through `Multiplicative.ofAdd`.
    This is the value β-3's restriction square identifies
    with the extracted hom at the Fix-component of `τ`. -/
def BSD_localCocycleValue_Q
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (c : BSD_cocycleSubgroupOfE2_Q D)
    (τ : ↥(BSD_FixSubgroup_Q ⊓ D)) : Multiplicative BSD_E2_Q :=
  Multiplicative.ofAdd (c.1 ⟨τ.1, (Subgroup.mem_inf.mp τ.2).2⟩)

/-- The local value is additive in the cocycle. -/
theorem BSD_localCocycleValue_Q_add
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (c₁ c₂ : BSD_cocycleSubgroupOfE2_Q D)
    (τ : ↥(BSD_FixSubgroup_Q ⊓ D)) :
    BSD_localCocycleValue_Q D (c₁ + c₂) τ
      = BSD_localCocycleValue_Q D c₁ τ
        * BSD_localCocycleValue_Q D c₂ τ := by
  show Multiplicative.ofAdd ((c₁ + c₂).1 _)
    = Multiplicative.ofAdd (c₁.1 _) * Multiplicative.ofAdd (c₂.1 _)
  rw [AddSubgroup.coe_add, Pi.add_apply, ofAdd_add]

/-- The local value of the zero cocycle is 1. -/
theorem BSD_localCocycleValue_Q_zero
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (τ : ↥(BSD_FixSubgroup_Q ⊓ D)) :
    BSD_localCocycleValue_Q D 0 τ = 1 := by
  show Multiplicative.ofAdd ((0 : BSD_cocycleSubgroupOfE2_Q D).1 _) = 1
  rw [AddSubgroup.coe_zero, Pi.zero_apply, ofAdd_zero]

/-- The local value negates to the inverse. -/
theorem BSD_localCocycleValue_Q_neg
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (c : BSD_cocycleSubgroupOfE2_Q D)
    (τ : ↥(BSD_FixSubgroup_Q ⊓ D)) :
    BSD_localCocycleValue_Q D (-c) τ
      = (BSD_localCocycleValue_Q D c τ)⁻¹ := by
  show Multiplicative.ofAdd ((-c).1 _)
    = (Multiplicative.ofAdd (c.1 _))⁻¹
  rw [AddSubgroup.coe_neg, Pi.neg_apply, ofAdd_neg]

open Classical in
/-- **The local value of a coboundary is 1** at every
    `τ ∈ Fix(E[2]) ⊓ D`: the coboundary of an E[2] point
    `R` has value `τR − R` at `τ`, and `τ` fixes E[2]
    pointwise. -/
theorem BSD_localCocycleValue_Q_coboundary
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (R : BSD_E2_Q) (τ : ↥(BSD_FixSubgroup_Q ⊓ D)) :
    BSD_localCocycleValue_Q D (BSD_coboundaryOfE2_Q D R) τ = 1 := by
  have h1 : (BSD_coboundaryOfE2_Q D R).1
        ⟨τ.1, (Subgroup.mem_inf.mp τ.2).2⟩ = 0 := by
    apply Subtype.ext
    show ((BSD_coboundaryOfE2_Q D R).1
        ⟨τ.1, (Subgroup.mem_inf.mp τ.2).2⟩).1
      = (0 : BSD_E143Points BSD_KbarQ)
    rw [BSD_coboundaryOfE2_Q_apply]
    have hfix : BSD_galoisActionE2_Q τ.1 R = R :=
      (Subgroup.mem_inf.mp τ.2).1 R
    have h2 : BSD_galoisAction_Q τ.1 R.1 = R.1 := by
      have h3 := congrArg Subtype.val hfix
      rwa [BSD_galoisActionE2_Q_apply] at h3
    rw [h2, sub_self]
  show Multiplicative.ofAdd
      ((BSD_coboundaryOfE2_Q D R).1
        ⟨τ.1, (Subgroup.mem_inf.mp τ.2).2⟩) = 1
  rw [h1, ofAdd_zero]

/-- **(V1): the local value is class-independent.** Two
    local cocycles with the same class in
    `BSD_H1_localE2_Q D` have the same local value at
    every `τ ∈ Fix(E[2]) ⊓ D`. -/
theorem BSD_localCocycleValue_Q_eq_of_mk'_eq
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (c₁ c₂ : BSD_cocycleSubgroupOfE2_Q D)
    (τ : ↥(BSD_FixSubgroup_Q ⊓ D))
    (h : (QuotientAddGroup.mk'
            (AddMonoidHom.range (BSD_coboundaryOfE2_Q D)) c₁ :
          BSD_H1_localE2_Q D)
        = QuotientAddGroup.mk'
            (AddMonoidHom.range (BSD_coboundaryOfE2_Q D)) c₂) :
    BSD_localCocycleValue_Q D c₁ τ
      = BSD_localCocycleValue_Q D c₂ τ := by
  have hsub : c₁ - c₂ ∈ AddMonoidHom.range (BSD_coboundaryOfE2_Q D) :=
    QuotientAddGroup.eq_iff_sub_mem.mp h
  obtain ⟨R, hR⟩ := AddMonoidHom.mem_range.mp hsub
  have hval : BSD_localCocycleValue_Q D (c₁ - c₂) τ = 1 := by
    rw [← hR]
    exact BSD_localCocycleValue_Q_coboundary D R τ
  have hsub2 : BSD_localCocycleValue_Q D (c₁ - c₂) τ
      = BSD_localCocycleValue_Q D c₁ τ
        / BSD_localCocycleValue_Q D c₂ τ := by
    rw [sub_eq_add_neg, BSD_localCocycleValue_Q_add,
      BSD_localCocycleValue_Q_neg, div_eq_mul_inv]
  rw [hsub2] at hval
  have h4 : BSD_localCocycleValue_Q D c₁ τ
      = (BSD_localCocycleValue_Q D c₁ τ
          / BSD_localCocycleValue_Q D c₂ τ)
        * BSD_localCocycleValue_Q D c₂ τ :=
    (div_mul_cancel _ _).symm
  rw [hval, one_mul] at h4
  exact h4

open Classical in
/-- **(V3) at τ**: if `τ` fixes the chosen halving of a
    Kummer-domain point `P` at `D`, the local value of the
    Kummer cocycle of `P` at `τ` is 1 — its value is
    `ofAdd (τQ − Q)` with `Q` the chosen halving. -/
theorem BSD_localCocycleValue_Q_kummerCocycle_of_fixed
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (P : BSD_kummerDomain_Q D)
    (τ : ↥(BSD_FixSubgroup_Q ⊓ D))
    (hP : BSD_galoisAction_Q τ.1 (BSD_kummerHalving_Q D P)
        = BSD_kummerHalving_Q D P) :
    BSD_localCocycleValue_Q D (BSD_kummerCocycle_Q D P) τ = 1 := by
  have h1 : (BSD_kummerCocycle_Q D P).1
        ⟨τ.1, (Subgroup.mem_inf.mp τ.2).2⟩ = 0 := by
    apply Subtype.ext
    show ((BSD_kummerCocycle_Q D P).1
        ⟨τ.1, (Subgroup.mem_inf.mp τ.2).2⟩).1
      = (0 : BSD_E143Points BSD_KbarQ)
    rw [BSD_kummerCocycle_Q_apply, hP, sub_self]
  show Multiplicative.ofAdd
      ((BSD_kummerCocycle_Q D P).1
        ⟨τ.1, (Subgroup.mem_inf.mp τ.2).2⟩) = 1
  rw [h1, ofAdd_zero]

/-- **(V4): the local value vanishes on the local
    condition**, given the halving clause at `D`: if `τ`
    fixes the chosen halving of every Kummer-domain point
    at `D`, then every class in `BSD_localCond_Q D` has
    local value 1 at `τ`. The local condition is the
    closure of the Kummer range; the value is additive
    and is 1 on the generators by
    `BSD_localCocycleValue_Q_kummerCocycle_of_fixed`. -/
theorem BSD_localCocycleValue_Q_eq_one_of_mem_localCond
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (τ : ↥(BSD_FixSubgroup_Q ⊓ D))
    (hhalv : ∀ P : BSD_kummerDomain_Q D,
      BSD_galoisAction_Q τ.1 (BSD_kummerHalving_Q D P)
        = BSD_kummerHalving_Q D P)
    (x : BSD_H1_localE2_Q D) (hx : x ∈ BSD_localCond_Q D)
    (c : BSD_cocycleSubgroupOfE2_Q D)
    (hc : QuotientAddGroup.mk'
        (AddMonoidHom.range (BSD_coboundaryOfE2_Q D)) c = x) :
    BSD_localCocycleValue_Q D c τ = 1 := by
  classical
  let S : AddSubgroup (BSD_H1_localE2_Q D) :=
    { carrier := {y | ∀ c' : BSD_cocycleSubgroupOfE2_Q D,
        QuotientAddGroup.mk'
            (AddMonoidHom.range (BSD_coboundaryOfE2_Q D)) c' = y →
        BSD_localCocycleValue_Q D c' τ = 1}
      zero_mem' := by
        intro c' hc'
        have h0 : QuotientAddGroup.mk'
              (AddMonoidHom.range (BSD_coboundaryOfE2_Q D)) c'
            = QuotientAddGroup.mk'
                (AddMonoidHom.range (BSD_coboundaryOfE2_Q D))
                (0 : BSD_cocycleSubgroupOfE2_Q D) := by
          rw [map_zero]
          exact hc'
        rw [BSD_localCocycleValue_Q_eq_of_mk'_eq D c' 0 τ h0]
        exact BSD_localCocycleValue_Q_zero D τ
      add_mem' := by
        intro y₁ y₂ hy₁ hy₂ c' hc'
        obtain ⟨c₁, hc₁⟩ := QuotientAddGroup.mk'_surjective
          (AddMonoidHom.range (BSD_coboundaryOfE2_Q D)) y₁
        obtain ⟨c₂, hc₂⟩ := QuotientAddGroup.mk'_surjective
          (AddMonoidHom.range (BSD_coboundaryOfE2_Q D)) y₂
        have hcc : QuotientAddGroup.mk'
              (AddMonoidHom.range (BSD_coboundaryOfE2_Q D)) (c₁ + c₂)
            = y₁ + y₂ := by
          have h := map_add (QuotientAddGroup.mk'
            (AddMonoidHom.range (BSD_coboundaryOfE2_Q D))) c₁ c₂
          rw [hc₁, hc₂] at h
          exact h
        have h1 : BSD_localCocycleValue_Q D (c₁ + c₂) τ = 1 := by
          rw [BSD_localCocycleValue_Q_add, hy₁ c₁ hc₁, hy₂ c₂ hc₂,
            mul_one]
        have h2 : BSD_localCocycleValue_Q D c' τ
            = BSD_localCocycleValue_Q D (c₁ + c₂) τ :=
          BSD_localCocycleValue_Q_eq_of_mk'_eq D c' (c₁ + c₂) τ
            (hc'.trans hcc.symm)
        rw [h2]
        exact h1
      neg_mem' := by
        intro y hy c' hc'
        obtain ⟨c₁, hc₁⟩ := QuotientAddGroup.mk'_surjective
          (AddMonoidHom.range (BSD_coboundaryOfE2_Q D)) y
        have hcc : QuotientAddGroup.mk'
              (AddMonoidHom.range (BSD_coboundaryOfE2_Q D)) (-c₁)
            = -y := by
          rw [map_neg]
          exact congrArg Neg.neg hc₁
        have h1 : BSD_localCocycleValue_Q D (-c₁) τ = 1 := by
          rw [BSD_localCocycleValue_Q_neg, hy c₁ hc₁, inv_one]
        have h2 : BSD_localCocycleValue_Q D c' τ
            = BSD_localCocycleValue_Q D (-c₁) τ :=
          BSD_localCocycleValue_Q_eq_of_mk'_eq D c' (-c₁) τ
            (hc'.trans hcc.symm)
        rw [h2]
        exact h1 }
  have hle : BSD_localCond_Q D ≤ S := by
    rw [BSD_localCond_Q, AddSubgroup.closure_le]
    rintro y ⟨P, rfl⟩
    intro c' hc'
    have hc'' : QuotientAddGroup.mk'
          (AddMonoidHom.range (BSD_coboundaryOfE2_Q D)) c'
        = QuotientAddGroup.mk'
            (AddMonoidHom.range (BSD_coboundaryOfE2_Q D))
            (BSD_kummerCocycle_Q D P) := hc'
    rw [BSD_localCocycleValue_Q_eq_of_mk'_eq D c'
      (BSD_kummerCocycle_Q D P) τ hc'']
    exact BSD_localCocycleValue_Q_kummerCocycle_of_fixed D P τ
      (hhalv P)
  exact hle hx c hc

/-- **The assembly implication**: the bridge conclusion
    at a place `𝔮` — `τ.1 ∈ decomp(𝔮)` and the halving
    clause at `decomp(𝔮)` — plus Selmer membership of
    `mk' f` gives `(BSD_extractedHom_Q f) τ = 1`. Route:
    β-3's restriction square at `𝔮` (V2) reads the
    extracted value as the local value of the restricted
    cocycle; Selmer membership puts the restricted class
    in the local condition at `𝔮`; (V4) kills the value. -/
theorem BSD_extractedHom_eq_one_of_selmer_and_halving_Q
    (f : BSD_cocycleSubgroupE2_Q) (𝔮 : BSD_PlaceQ)
    (τ : BSD_FixSubgroup_Q) (hτD : τ.1 ∈ BSD_decompGroup_Q 𝔮.1)
    (hSel : QuotientAddGroup.mk'
        (AddMonoidHom.range BSD_coboundaryE2_Q) f ∈ BSD_Selmer2_Q)
    (hhalv : ∀ P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1),
      BSD_galoisAction_Q τ.1
          (BSD_kummerHalving_Q (BSD_decompGroup_Q 𝔮.1) P)
        = BSD_kummerHalving_Q (BSD_decompGroup_Q 𝔮.1) P) :
    (BSD_extractedHom_Q f) τ = 1 := by
  classical
  have hsq : (BSD_extractedHom_Q f) τ
      = BSD_localCocycleValue_Q (BSD_decompGroup_Q 𝔮.1)
          (BSD_restrictCocycleE2_Q (BSD_decompGroup_Q 𝔮.1) f)
          (⟨τ.1, Subgroup.mem_inf.mpr ⟨τ.2, hτD⟩⟩ :
            ↥(BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1)) :=
    BSD_extractedHom_restrict_square_Q (BSD_decompGroup_Q 𝔮.1) f
      ⟨τ.1, Subgroup.mem_inf.mpr ⟨τ.2, hτD⟩⟩
  have hloc : BSD_restrictionE2_Q (BSD_decompGroup_Q 𝔮.1)
        (QuotientAddGroup.mk'
          (AddMonoidHom.range BSD_coboundaryE2_Q) f)
      ∈ BSD_localCond_Q (BSD_decompGroup_Q 𝔮.1) :=
    (BSD_mem_selmer2_iff_Q _).mp hSel 𝔮
  rw [BSD_restrictionE2_Q_mk'] at hloc
  have h2 := BSD_localCocycleValue_Q_eq_one_of_mem_localCond
    (BSD_decompGroup_Q 𝔮.1)
    (⟨τ.1, Subgroup.mem_inf.mpr ⟨τ.2, hτD⟩⟩ :
      ↥(BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1))
    hhalv _ hloc _ rfl
  rw [hsq]
  exact h2

/-- **Krho ≤ ker, conditional on the bridge**: if every
    `τ ∈ BSD_Krho_Q (BSD_extractedHom_Q f)` with
    `(BSD_extractedHom_Q f) τ ≠ 1` admits a detecting
    place in the corrected form (membership in `decomp(𝔮)`
    plus the halving clause at `decomp(𝔮)`), and `mk' f`
    is Selmer, then `BSD_Krho_Q (BSD_extractedHom_Q f)
    ≤ MonoidHom.ker (BSD_extractedHom_Q f)`. The bridge
    existential is the hypothesis `hbridge` — a named
    socket, discharged by S1+S2+S4+S5, not here. -/
theorem BSD_Krho_le_ker_of_bridge_Q
    (f : BSD_cocycleSubgroupE2_Q)
    (hSel : QuotientAddGroup.mk'
        (AddMonoidHom.range BSD_coboundaryE2_Q) f ∈ BSD_Selmer2_Q)
    (hbridge : ∀ τ : BSD_FixSubgroup_Q,
      τ ∈ BSD_Krho_Q (BSD_extractedHom_Q f) →
      (BSD_extractedHom_Q f) τ ≠ 1 →
      ∃ 𝔮 : BSD_PlaceQ, τ.1 ∈ BSD_decompGroup_Q 𝔮.1 ∧
        ∀ P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1),
          BSD_galoisAction_Q τ.1
              (BSD_kummerHalving_Q (BSD_decompGroup_Q 𝔮.1) P)
            = BSD_kummerHalving_Q (BSD_decompGroup_Q 𝔮.1) P) :
    BSD_Krho_Q (BSD_extractedHom_Q f)
      ≤ MonoidHom.ker (BSD_extractedHom_Q f) := by
  intro τ hτ
  rw [MonoidHom.mem_ker]
  by_contra hne
  obtain ⟨𝔮, hτD, hhalv⟩ := hbridge τ hτ hne
  exact hne (BSD_extractedHom_eq_one_of_selmer_and_halving_Q
    f 𝔮 τ hτD hSel hhalv)

/-- **Continuity of the extracted hom, conditional on
    the bridge**: under the bridge hypothesis for `f`
    (as in `BSD_Krho_le_ker_of_bridge_Q`) and Selmer
    membership of `mk' f`, `BSD_extractedHom_Q f` is
    continuous. The witness is the fixed field of the
    normal core of `(ker h).map (subtype Fix)`: finite
    over ℚ by the β-2 finiteness pattern, Galois as the
    fixed field of a normal subgroup, containing `K0`;
    a Fix-element fixing it pointwise fixes `Fh`
    pointwise, i.e. lies in `Krho`, and
    `BSD_Krho_le_ker_of_bridge_Q` applies. -/
theorem BSD_contQ_extractedHom_of_bridge_Q
    (f : BSD_cocycleSubgroupE2_Q)
    (hSel : QuotientAddGroup.mk'
        (AddMonoidHom.range BSD_coboundaryE2_Q) f ∈ BSD_Selmer2_Q)
    (hbridge : ∀ τ : BSD_FixSubgroup_Q,
      τ ∈ BSD_Krho_Q (BSD_extractedHom_Q f) →
      (BSD_extractedHom_Q f) τ ≠ 1 →
      ∃ 𝔮 : BSD_PlaceQ, τ.1 ∈ BSD_decompGroup_Q 𝔮.1 ∧
        ∀ P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1),
          BSD_galoisAction_Q τ.1
              (BSD_kummerHalving_Q (BSD_decompGroup_Q 𝔮.1) P)
            = BSD_kummerHalving_Q (BSD_decompGroup_Q 𝔮.1) P) :
    BSD_ContQ (BSD_extractedHom_Q f) := by
  classical
  set H₀ : Subgroup BSD_galoisGroup_Q :=
    (MonoidHom.ker (BSD_extractedHom_Q f)).map
      (Subgroup.subtype BSD_FixSubgroup_Q) with hH₀
  set N : IntermediateField ℚ BSD_KbarQ :=
    IntermediateField.fixedField H₀.normalCore with hN
  have hFhN : BSD_Fh_Q (BSD_extractedHom_Q f) ≤ N := by
    intro z hz
    have hz' : z ∈ IntermediateField.fixedField H₀ := hz
    refine (IntermediateField.mem_fixedField_iff _ _).mpr ?_
    intro σ hσ
    exact (IntermediateField.mem_fixedField_iff _ _).mp hz' σ
      (Subgroup.normalCore_le H₀ hσ)
  have hfin : FiniteDimensional ℚ ↥N := by
    haveI hFixFin : (BSD_FixSubgroup_Q).FiniteIndex := by
      rw [BSD_fixSubgroup_eq_ker_e2Perm_Q]
      infer_instance
    haveI hKerFin : (MonoidHom.ker
        (BSD_extractedHom_Q f)).FiniteIndex := by
      infer_instance
    haveI hH₀fin : H₀.FiniteIndex := by
      rw [hH₀, Subgroup.finiteIndex_iff, Subgroup.index_map_subtype]
      exact Nat.mul_ne_zero (Subgroup.index_ne_zero)
        (Subgroup.index_ne_zero)
    haveI hCoreFin : H₀.normalCore.FiniteIndex := inferInstance
    have hle : H₀.normalCore ≤ N.fixingSubgroup :=
      (IntermediateField.le_fixedField_iff_le_fixingSubgroup
        _ _).mp le_rfl
    haveI hNfixFin : N.fixingSubgroup.FiniteIndex :=
      Subgroup.finiteIndex_of_le hle
    by_contra hinf
    have hfr : Module.finrank ℚ ↥N = N.fixingSubgroup.index :=
      IntermediateField.finrank_eq_fixingSubgroup_index
        (E' := BSD_KbarQ) (L := N)
    rw [Module.finrank_of_infinite_dimensional hinf] at hfr
    exact Subgroup.index_ne_zero hfr.symm
  have hgal : IsGalois ℚ ↥N := by
    rw [hN]
    infer_instance
  refine ⟨N, hfin, hgal,
    (BSD_K0_le_Fh_Q (BSD_extractedHom_Q f)).trans hFhN, ?_⟩
  intro τ hτ
  have hτFh : ∀ z ∈ BSD_Fh_Q (BSD_extractedHom_Q f), τ.1 z = z :=
    fun z hz => hτ z (hFhN hz)
  have hτK : τ ∈ BSD_Krho_Q (BSD_extractedHom_Q f) :=
    fun z hz => hτFh z hz
  by_cases h1 : (BSD_extractedHom_Q f) τ = 1
  · exact h1
  · obtain ⟨𝔮, hτD, hhalv⟩ := hbridge τ hτK h1
    exact absurd
      (BSD_extractedHom_eq_one_of_selmer_and_halving_Q
        f 𝔮 τ hτD hSel hhalv) h1

/-- **(β), conditional on the bridge**: if the bridge
    existential holds for every cocycle `f` and every
    `τ ∈ BSD_Krho_Q (BSD_extractedHom_Q f)` with
    `(BSD_extractedHom_Q f) τ ≠ 1`, then
    `BSD_Selmer2_Q ≤ BSD_H1_contQ` — the sheeted (β)
    final. Assembly: a Selmer class has a representative
    `f`; `BSD_contQ_extractedHom_of_bridge_Q` makes its
    extracted hom continuous; β-1
    (`BSD_mem_H1_cont_of_cont_extractedHom_Q`) puts the
    class in `BSD_H1_contQ`. The bridge existential is
    the hypothesis — the named socket S1+S2+S4+S5
    discharges. -/
theorem BSD_selmer_le_H1_cont_of_bridge_Q
    (hbridge : ∀ (f : BSD_cocycleSubgroupE2_Q)
      (τ : BSD_FixSubgroup_Q),
      τ ∈ BSD_Krho_Q (BSD_extractedHom_Q f) →
      (BSD_extractedHom_Q f) τ ≠ 1 →
      ∃ 𝔮 : BSD_PlaceQ, τ.1 ∈ BSD_decompGroup_Q 𝔮.1 ∧
        ∀ P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1),
          BSD_galoisAction_Q τ.1
              (BSD_kummerHalving_Q (BSD_decompGroup_Q 𝔮.1) P)
            = BSD_kummerHalving_Q (BSD_decompGroup_Q 𝔮.1) P) :
    BSD_Selmer2_Q ≤ BSD_H1_contQ := by
  intro x hx
  obtain ⟨f, hf⟩ := QuotientAddGroup.mk'_surjective
    (AddMonoidHom.range BSD_coboundaryE2_Q) x
  have hSel : QuotientAddGroup.mk'
        (AddMonoidHom.range BSD_coboundaryE2_Q) f
      ∈ BSD_Selmer2_Q := hf ▸ hx
  exact BSD_mem_H1_cont_of_cont_extractedHom_Q f
    (BSD_contQ_extractedHom_of_bridge_Q f hSel (hbridge f)) x hf

end Towers.BSD
