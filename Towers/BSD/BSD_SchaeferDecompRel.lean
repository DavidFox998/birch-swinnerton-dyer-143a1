import Towers.BSD.BSD_KolyvaginGrounding
import Towers.BSD.BSD_SchaeferPlaceId

namespace Towers.BSD

/-! # (γ) layer, S-G1: relative decomposition groups

For a finite place `𝔮` of `ℚ̄` (a prime of
`BSD_IntClosureQ`) and an intermediate field
`F : IntermediateField ℚ BSD_KbarQ`, the decomposition
group of `𝔮` relative to `F`: the absolute decomposition
group `BSD_decompGroup_Q 𝔮.1` cut down to the subgroup
fixing `F` pointwise (Mathlib's
`IntermediateField.fixingSubgroup`). First properties:
at `F = ⊥` it is the absolute decomposition group; it is
antitone in `F`; and the contraction of a place to `𝓞_L`
(γ-0, `BSD_contractToL_Q`) is invariant under the
`L`-fixing part of the Galois group — the relative group
at `L` sees only the contracted prime.

Statement sheet S-G1 (STATEMENT-SHEET-2026-12-23).
Model-internal. No finiteness / Sel² = 0 / Ш[2] = 0
claim. -/

/-- **S-G1, the relative decomposition group** of the
    place `𝔮` over the intermediate field `F`: the
    absolute decomposition group at `𝔮`, intersected
    with the subgroup of `G_ℚ` fixing `F` pointwise. -/
noncomputable def BSD_decompGroupRel_Q (𝔮 : BSD_PlaceQ)
    (F : IntermediateField ℚ BSD_KbarQ) :
    Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ) :=
  BSD_decompGroup_Q 𝔮.1 ⊓ F.fixingSubgroup

/-- Membership in the relative decomposition group:
    stabilize the place, and fix `F` pointwise. -/
theorem BSD_mem_decompGroupRel_Q (𝔮 : BSD_PlaceQ)
    (F : IntermediateField ℚ BSD_KbarQ)
    (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ) :
    σ ∈ BSD_decompGroupRel_Q 𝔮 F ↔
      σ ∈ BSD_decompGroup_Q 𝔮.1 ∧ ∀ x ∈ F, σ x = x := by
  rw [BSD_decompGroupRel_Q, Subgroup.mem_inf,
    IntermediateField.mem_fixingSubgroup_iff]

/-- **S-G1 (i)**: at `F = ⊥` (the fixer of `ℚ` is all of
    `G_ℚ`) the relative decomposition group is the
    absolute decomposition group. -/
theorem BSD_decompGroupRel_Q_bot (𝔮 : BSD_PlaceQ) :
    BSD_decompGroupRel_Q 𝔮 ⊥ = BSD_decompGroup_Q 𝔮.1 := by
  rw [BSD_decompGroupRel_Q, IntermediateField.fixingSubgroup_bot,
    inf_top_eq]

/-- **S-G1 (ii)**: the relative decomposition group is
    antitone in the intermediate field — a larger field
    has a smaller fixing subgroup. -/
theorem BSD_decompGroupRel_Q_anti (𝔮 : BSD_PlaceQ)
    {F F' : IntermediateField ℚ BSD_KbarQ} (h : F ≤ F') :
    BSD_decompGroupRel_Q 𝔮 F' ≤ BSD_decompGroupRel_Q 𝔮 F :=
  inf_le_inf le_rfl (IntermediateField.fixingSubgroup_antitone h)

/-- The model's cubic field `L` as an intermediate field
    of `ℚ̄`, via the chosen embedding `ι₀`
    (`BSD_schaeferEmb0_Q`). This is the `F` of S-G1 (iii):
    "`L` as embedded". -/
noncomputable def BSD_Lfield_Q : IntermediateField ℚ BSD_KbarQ :=
  BSD_schaeferEmb0_Q.fieldRange

/-- The action of `G_ℚ` on places: `σ` carries the place
    `𝔮` to the place at the mapped prime ideal. -/
noncomputable def BSD_mapPlace_Q
    (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ) (𝔮 : BSD_PlaceQ) :
    BSD_PlaceQ :=
  ⟨Ideal.map (BSD_intClosureEquiv_Q σ) 𝔮.1,
    by
      haveI := 𝔮.2.1
      refine ⟨inferInstance, ?_⟩
      intro hbot
      apply 𝔮.2.2
      rwa [Ideal.map_eq_bot_iff_of_injective
        (BSD_intClosureEquiv_Q σ).injective] at hbot⟩

/-- A member of the absolute decomposition group fixes
    its place under the action. -/
theorem BSD_mapPlace_Q_of_mem_decompGroup (𝔮 : BSD_PlaceQ)
    {σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ}
    (hσ : σ ∈ BSD_decompGroup_Q 𝔮.1) :
    BSD_mapPlace_Q σ 𝔮 = 𝔮 := by
  exact Subtype.ext hσ

/-- **S-G1 (iii), contraction invariance**: an element
    of `G_ℚ` fixing the embedded `L` pointwise does not
    move the contraction of a place to `𝓞_L`. So the
    contraction of `𝔮` — the prime of `𝓞_L` the later
    (γ) bricks read the transport rows from — depends
    only on the `L`-fixer orbit of `𝔮`, and the relative
    decomposition group at `L` is a group over one fixed
    contracted prime. -/
theorem BSD_contractToL_Q_mapPlace_of_fixL (𝔮 : BSD_PlaceQ)
    {σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ}
    (hσ : ∀ x : BSD_SchaeferL_Q,
      σ (BSD_schaeferEmb0_Q x) = BSD_schaeferEmb0_Q x) :
    BSD_contractToL_Q (BSD_mapPlace_Q σ 𝔮)
      = BSD_contractToL_Q 𝔮 := by
  classical
  -- the two pointwise identities for the canonical hom
  have key : ∀ x : BSD_SchaeferOL_Q,
      (BSD_intClosureEquiv_Q σ) (BSD_OLtoIntClosure_Q x)
          = BSD_OLtoIntClosure_Q x
        ∧ (BSD_intClosureEquiv_Q σ).symm
            (BSD_OLtoIntClosure_Q x) = BSD_OLtoIntClosure_Q x := by
    intro x
    have h1 : σ (BSD_schaeferEmb0_Q (x : BSD_SchaeferL_Q))
        = BSD_schaeferEmb0_Q (x : BSD_SchaeferL_Q) := hσ x
    constructor
    · apply Subtype.ext
      show σ ((BSD_OLtoIntClosure_Q x : BSD_KbarQ))
        = (BSD_OLtoIntClosure_Q x : BSD_KbarQ)
      rw [BSD_OLtoIntClosure_apply_Q]
      exact h1
    · have h2 : σ.symm (BSD_schaeferEmb0_Q (x : BSD_SchaeferL_Q))
          = σ.symm (σ (BSD_schaeferEmb0_Q (x : BSD_SchaeferL_Q))) := by
        rw [h1]
      rw [AlgEquiv.symm_apply_apply] at h2
      apply Subtype.ext
      show σ.symm ((BSD_OLtoIntClosure_Q x : BSD_KbarQ))
        = (BSD_OLtoIntClosure_Q x : BSD_KbarQ)
      rw [BSD_OLtoIntClosure_apply_Q]
      exact h2
  ext x
  show BSD_OLtoIntClosure_Q x
      ∈ Ideal.map (BSD_intClosureEquiv_Q σ).toRingHom 𝔮.1 ↔
    BSD_OLtoIntClosure_Q x ∈ 𝔮.1
  rw [Ideal.mem_map_iff_of_surjective
    (BSD_intClosureEquiv_Q σ).toRingHom
    (BSD_intClosureEquiv_Q σ).surjective]
  constructor
  · rintro ⟨y, hy, hxy⟩
    have hxy' : (BSD_intClosureEquiv_Q σ) y
        = BSD_OLtoIntClosure_Q x := hxy
    have h3 : y = (BSD_intClosureEquiv_Q σ).symm
        (BSD_OLtoIntClosure_Q x) := by
      rw [← hxy']
      exact (RingEquiv.symm_apply_apply _ _).symm
    rw [h3, (key x).2] at hy
    exact hy
  · intro hx
    refine ⟨BSD_OLtoIntClosure_Q x, hx, ?_⟩
    show (BSD_intClosureEquiv_Q σ).toRingHom
        (BSD_OLtoIntClosure_Q x) = BSD_OLtoIntClosure_Q x
    exact (key x).1

/-- **S-G1 (iii), group form**: a member of the relative
    decomposition group at `L` does not move the
    contraction of its place to `𝓞_L`. -/
theorem BSD_contractToL_Q_mapPlace_of_mem_decompGroupRel
    (𝔮 : BSD_PlaceQ) {σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ}
    (hσ : σ ∈ BSD_decompGroupRel_Q 𝔮 BSD_Lfield_Q) :
    BSD_contractToL_Q (BSD_mapPlace_Q σ 𝔮)
      = BSD_contractToL_Q 𝔮 := by
  have hfix : ∀ x : BSD_SchaeferL_Q,
      σ (BSD_schaeferEmb0_Q x) = BSD_schaeferEmb0_Q x := by
    intro x
    have hmem : σ ∈ BSD_Lfield_Q.fixingSubgroup := hσ.2
    rw [IntermediateField.mem_fixingSubgroup_iff] at hmem
    apply hmem
    rw [BSD_Lfield_Q, AlgHom.mem_fieldRange]
    exact ⟨x, rfl⟩
  exact BSD_contractToL_Q_mapPlace_of_fixL 𝔮 hfix

end Towers.BSD
