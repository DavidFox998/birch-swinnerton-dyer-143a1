import Towers.BSD.BSD_VAN_Produce

/-!
# VAN continuation — (COMPAT): the coset characterization

Scoped in `BUILD-COMPOSITION-RECORD-2027-01-01.md` §1.
The frozen condition `BSD_COMPAT ξ N₀ σ` (brick A1-3,
`BSD_VAN_Produce`) is, under the χ-level hypothesis
(brick A1-2b, carried here as a named hypothesis in the
programme's idiom), exactly the per-instance coset
condition

  `∃ ε : BSD_D2, (ε : BSD_GK) ∈ N₀.fixingSubgroup ∧
     BSD_chi ξ (⟨σ, hσ⟩ * ε) = 1`,

i.e. `χ_ξ σ ∈ χ_ξ (fixingSubgroup N₀ ∩ D₂)`: the
γ-fiber of (COMPAT) is the coset of
`BSD_restrictHom W σ` (for
`W := N₀ ⊔ BSD_chiLevelField ξ`) by the restrictions
of `fixingSubgroup N₀ ∩ D₂`, and `BSD_chiEval` reads
`χ_ξ` of any lift. At `N₀ = BSD_chiLevelField ξ` the
coset collapses (χ-level), so (COMPAT) there is
exactly `χ_ξ σ = 1`; consequently the ∀-form `hC`
consumed by `BSD_chiKill_of_compat` would force every
Selmer character to be trivial on `D₂`
(`BSD_chi_eq_one_of_compat_all`). The ∀-discharge of
(COMPAT) is therefore not a theorem of the landed
stock; this module banks the characterization and the
collapse as proved implications.
-/

namespace Towers.BSD

open NumberField IntermediateField WeierstrassCurve Polynomial
open scoped Pointwise

noncomputable section

/-- **(COMPAT), characterized.** Under the χ-level
hypothesis, (COMPAT) at `(ξ, N₀, σ)` is the coset
condition: some element of `fixingSubgroup N₀ ∩ D₂`
moves `σ` into `ker χ_ξ`. -/
theorem BSD_compat_iff {ξ : BSD_H1_E2} (hL : BSD_ChiLevel ξ)
    (N₀ : IntermediateField BSD_K43 BSD_Kbar43)
    [FiniteDimensional BSD_K43 N₀] [IsGalois BSD_K43 N₀]
    {σ : BSD_GK} (hσ : σ ∈ BSD_D2) :
    BSD_COMPAT ξ N₀ σ ↔
      ∃ ε : BSD_D2, (ε : BSD_GK) ∈ N₀.fixingSubgroup ∧
        BSD_chi ξ (⟨σ, hσ⟩ * ε) = 1 := by
  constructor
  · -- (⟹) From a fiber element `γ`, the difference
    -- `δ = γ₀⁻¹γ` lifts to `fixingSubgroup N₀ ∩ D₂`.
    rintro ⟨γ, hγE, hγN, hγeval⟩
    -- `δ` acts trivially on the `N₀`-coordinates.
    have hδN : ∀ x : BSD_Kbar43, ∀ hx : x ∈ N₀,
        ((((BSD_restrictHom (N₀ ⊔ BSD_chiLevelField ξ) σ)⁻¹ * γ)
            ⟨x, (IsConcreteLE.le_iff.mp le_sup_left) hx⟩ :
          ↥(N₀ ⊔ BSD_chiLevelField ξ)) : BSD_Kbar43) = x := by
      intro x hx
      have h1 : ((γ ⟨x, (IsConcreteLE.le_iff.mp le_sup_left) hx⟩ :
          ↥(N₀ ⊔ BSD_chiLevelField ξ)) : BSD_Kbar43) = σ x :=
        hγN x hx
      have h2 : ((((BSD_restrictHom (N₀ ⊔ BSD_chiLevelField ξ) σ)⁻¹
            * γ) ⟨x, (IsConcreteLE.le_iff.mp le_sup_left) hx⟩ :
          ↥(N₀ ⊔ BSD_chiLevelField ξ)) : BSD_Kbar43) =
          σ⁻¹ ((γ ⟨x, (IsConcreteLE.le_iff.mp le_sup_left) hx⟩ :
            ↥(N₀ ⊔ BSD_chiLevelField ξ)) : BSD_Kbar43) := by
        have hγ₀inv : (BSD_restrictHom (N₀ ⊔ BSD_chiLevelField ξ) σ)⁻¹
            = BSD_restrictHom (N₀ ⊔ BSD_chiLevelField ξ) σ⁻¹ :=
          (map_inv _ _).symm
        rw [AlgEquiv.mul_apply, hγ₀inv,
          BSD_restrictHom_apply_coe]
      rw [h2, h1, ← AlgEquiv.mul_apply, inv_mul_cancel,
        AlgEquiv.one_apply]
    -- `δ` acts trivially on the `E[2]`-coordinates.
    have hδE : ∀ x : BSD_Kbar43, ∀ hx : x ∈ BSD_E2CoordField,
        ((((BSD_restrictHom (N₀ ⊔ BSD_chiLevelField ξ) σ)⁻¹ * γ)
            ⟨x, le_trans (BSD_E2CoordField_le_chiLevelField ξ)
              le_sup_right hx⟩ :
          ↥(N₀ ⊔ BSD_chiLevelField ξ)) : BSD_Kbar43) = x := by
      intro x hx
      have h1 : ((γ ⟨x, le_trans (BSD_E2CoordField_le_chiLevelField ξ)
          le_sup_right hx⟩ :
          ↥(N₀ ⊔ BSD_chiLevelField ξ)) : BSD_Kbar43) = x :=
        hγE x hx
      have h2 : ((((BSD_restrictHom (N₀ ⊔ BSD_chiLevelField ξ) σ)⁻¹
            * γ) ⟨x, le_trans (BSD_E2CoordField_le_chiLevelField ξ)
              le_sup_right hx⟩ :
          ↥(N₀ ⊔ BSD_chiLevelField ξ)) : BSD_Kbar43) =
          σ⁻¹ ((γ ⟨x, le_trans (BSD_E2CoordField_le_chiLevelField ξ)
              le_sup_right hx⟩ :
            ↥(N₀ ⊔ BSD_chiLevelField ξ)) : BSD_Kbar43) := by
        have hγ₀inv : (BSD_restrictHom (N₀ ⊔ BSD_chiLevelField ξ) σ)⁻¹
            = BSD_restrictHom (N₀ ⊔ BSD_chiLevelField ξ) σ⁻¹ :=
          (map_inv _ _).symm
        rw [AlgEquiv.mul_apply, hγ₀inv,
          BSD_restrictHom_apply_coe]
      rw [h2, h1]
      have hσinv : σ⁻¹ ∈ BSD_E2CoordField.fixingSubgroup := by
        rw [← BSD_D2_eq_fixingSubgroup_E2CoordField]
        exact inv_mem hσ
      exact (IntermediateField.mem_fixingSubgroup_iff BSD_E2CoordField σ⁻¹).mp
        hσinv x hx
    -- Any lift of `δ` lies in `fixingSubgroup N₀ ∩ D₂`.
    obtain ⟨ε₀, hε₀⟩ := BSD_restrictHom_surjective
      (N₀ ⊔ BSD_chiLevelField ξ)
      ((BSD_restrictHom (N₀ ⊔ BSD_chiLevelField ξ) σ)⁻¹ * γ)
    have hε₀N : ε₀ ∈ N₀.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff N₀ ε₀]
      intro x hx
      have h3 : ((ε₀ x : BSD_Kbar43)) =
          ((((BSD_restrictHom (N₀ ⊔ BSD_chiLevelField ξ) σ)⁻¹ * γ)
            ⟨x, (IsConcreteLE.le_iff.mp le_sup_left) hx⟩ :
            ↥(N₀ ⊔ BSD_chiLevelField ξ)) : BSD_Kbar43) := by
        rw [← hε₀]
        exact (BSD_restrictHom_apply_coe (N₀ ⊔ BSD_chiLevelField ξ)
          ε₀ ⟨x, (IsConcreteLE.le_iff.mp le_sup_left) hx⟩).symm
      rw [h3]; exact hδN x hx
    have hε₀D : ε₀ ∈ BSD_D2 := by
      have hfix : ε₀ ∈ BSD_E2CoordField.fixingSubgroup := by
        rw [IntermediateField.mem_fixingSubgroup_iff BSD_E2CoordField ε₀]
        intro x hx
        have h3 : ((ε₀ x : BSD_Kbar43)) =
            ((((BSD_restrictHom (N₀ ⊔ BSD_chiLevelField ξ) σ)⁻¹ * γ)
              ⟨x, le_trans (BSD_E2CoordField_le_chiLevelField ξ)
                le_sup_right hx⟩ :
              ↥(N₀ ⊔ BSD_chiLevelField ξ)) : BSD_Kbar43) := by
          rw [← hε₀]
          exact (BSD_restrictHom_apply_coe (N₀ ⊔ BSD_chiLevelField ξ)
            ε₀ ⟨x, le_trans (BSD_E2CoordField_le_chiLevelField ξ)
              le_sup_right hx⟩).symm
        rw [h3]; exact hδE x hx
      rw [BSD_D2_eq_fixingSubgroup_E2CoordField]
      exact hfix
    refine ⟨⟨ε₀, hε₀D⟩, hε₀N, ?_⟩
    -- The evaluation at `γ` is `χ` of the product lift.
    have hρ : BSD_restrictHom (N₀ ⊔ BSD_chiLevelField ξ)
        (σ * ε₀) = γ := by
      rw [map_mul, hε₀, ← mul_assoc, mul_inv_cancel, one_mul]
    have hev := BSD_chiEval_eq ξ hL N₀ γ hγE
      (mul_mem hσ hε₀D) hρ
    have hsub : (⟨σ * ε₀, mul_mem hσ hε₀D⟩ : BSD_D2)
        = ⟨σ, hσ⟩ * ⟨ε₀, hε₀D⟩ := Subtype.ext rfl
    rw [hsub] at hev
    rw [hev] at hγeval
    exact hγeval
  · -- (⟸) A kernel shift `ε` gives the fiber element
    -- `BSD_restrictHom W (σ * ε)`.
    rintro ⟨ε, hεfix, hχ⟩
    have hρD : σ * (ε : BSD_GK) ∈ BSD_D2 := mul_mem hσ ε.2
    have hγE : ∀ x : BSD_Kbar43, ∀ hx : x ∈ BSD_E2CoordField,
        ((BSD_restrictHom (N₀ ⊔ BSD_chiLevelField ξ)
            (σ * (ε : BSD_GK))
          ⟨x, le_trans (BSD_E2CoordField_le_chiLevelField ξ)
            le_sup_right hx⟩ :
          ↥(N₀ ⊔ BSD_chiLevelField ξ)) : BSD_Kbar43) = x := by
      intro x hx
      rw [BSD_restrictHom_apply_coe]
      have hfix : σ * (ε : BSD_GK) ∈
          BSD_E2CoordField.fixingSubgroup := by
        rw [← BSD_D2_eq_fixingSubgroup_E2CoordField]
        exact hρD
      exact (IntermediateField.mem_fixingSubgroup_iff
        BSD_E2CoordField (σ * (ε : BSD_GK))).mp hfix x hx
    have hγN : ∀ x : BSD_Kbar43, ∀ hx : x ∈ N₀,
        ((BSD_restrictHom (N₀ ⊔ BSD_chiLevelField ξ)
            (σ * (ε : BSD_GK))
          ⟨x, (IsConcreteLE.le_iff.mp le_sup_left) hx⟩ :
          ↥(N₀ ⊔ BSD_chiLevelField ξ)) : BSD_Kbar43) = σ x := by
      intro x hx
      rw [BSD_restrictHom_apply_coe, AlgEquiv.mul_apply]
      have hεx : (ε : BSD_GK) x = x :=
        (IntermediateField.mem_fixingSubgroup_iff
          N₀ (ε : BSD_GK)).mp hεfix x hx
      exact congrArg σ hεx
    refine ⟨BSD_restrictHom (N₀ ⊔ BSD_chiLevelField ξ)
      (σ * (ε : BSD_GK)), hγE, hγN, ?_⟩
    have hev := BSD_chiEval_eq ξ hL N₀
      (BSD_restrictHom (N₀ ⊔ BSD_chiLevelField ξ)
        (σ * (ε : BSD_GK))) hγE hρD rfl
    have hsub : (⟨σ * (ε : BSD_GK), hρD⟩ : BSD_D2)
        = ⟨σ, hσ⟩ * ε := Subtype.ext rfl
    rw [hev, hsub]
    exact hχ

/-- **(COMPAT) at the χ-level field collapses.** Under
the χ-level hypothesis, (COMPAT) at
`N₀ = BSD_chiLevelField ξ` is exactly the vanishing of
the ghost's own character value: the fiber's coset is
trivial there. -/
theorem BSD_compat_chiLevelField_iff {ξ : BSD_H1_E2}
    (hL : BSD_ChiLevel ξ) {σ : BSD_GK} (hσ : σ ∈ BSD_D2) :
    BSD_COMPAT ξ (BSD_chiLevelField ξ) σ ↔
      BSD_chi ξ ⟨σ, hσ⟩ = 1 := by
  rw [BSD_compat_iff hL (BSD_chiLevelField ξ) hσ]
  constructor
  · rintro ⟨ε, hεfix, hχ⟩
    have hχε : BSD_chi ξ ε = 1 := by
      have h := hL (ε : BSD_GK) ε.2 hεfix
      rwa [MonoidHom.mem_ker] at h
    rwa [map_mul, hχε, mul_one] at hχ
  · intro hχ
    exact ⟨1, Subgroup.one_mem _,
      by rwa [mul_one]⟩

/-- **The ∀-form of (COMPAT) collapses the characters.**
If the hypothesis `hC` consumed by
`BSD_chiKill_of_compat` held — (COMPAT) at every
instance, with the χ-level — then every Selmer
character `χ_ξ` would be trivial on `D₂`: instantiate
at `N₀ = BSD_chiLevelField ξ` and `M = ⊥`. The
∀-discharge of (COMPAT) is therefore exactly as
strong as the triviality of the characters the trace
evaluates; it is not a consequence of the landed
stock. -/
theorem BSD_chi_eq_one_of_compat_all
    (hC : ∀ (ξ : BSD_H1_E2), ξ ∈ BSD_Selmer2 →
      ∀ (N₀ : IntermediateField BSD_K43 BSD_Kbar43)
        [FiniteDimensional BSD_K43 N₀] [IsGalois BSD_K43 N₀]
        (σ : BSD_GK), σ ∈ BSD_D2 →
        ∀ (M : IntermediateField BSD_K43 BSD_Kbar43),
          σ ∈ M.fixingSubgroup → BSD_COMPAT ξ N₀ σ)
    (hL : ∀ ξ : BSD_H1_E2, BSD_ChiLevel ξ)
    (ξ : BSD_H1_E2) (hξ : ξ ∈ BSD_Selmer2)
    (σ : BSD_GK) (hσ : σ ∈ BSD_D2) :
    BSD_chi ξ ⟨σ, hσ⟩ = 1 :=
  (BSD_compat_chiLevelField_iff (hL ξ) hσ).mp
    (hC ξ hξ (BSD_chiLevelField ξ) σ hσ ⊥ (by
      rw [IntermediateField.fixingSubgroup_bot]
      exact Subgroup.mem_top σ))

end

end Towers.BSD
