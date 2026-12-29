import Towers.BSD.BSD_KLGDecision
import Towers.BSD.BSD_SchaeferKummer

/-!
# Continuous cocycles and the closedness discharge (C1-1)

Route C1, brick 1: the continuity repair of the model's
cocycle language after the (E) block. `BSD_ContQ` on
extracted homs `h : ↥Fix →* Multiplicative ↥E[2]` (h is
trivial on the Fix-elements fixing some finite Galois
`N ⊇ K0` pointwise); the global predicate
`BSD_ContCocycle_Q` on cocycles; the continuous cocycle
subgroup and `BSD_H1_contQ`, the continuous part of
`BSD_H1_E2_Q`. Key theorem `BSD_closed_of_cont_Q`: for
a continuous h, closedness is DISCHARGED —
`BSD_Krho_Q h ≤ MonoidHom.ker h` — by the finite
Galois correspondence inside the witnessing field N;
with `BSD_ker_le_Krho_Q`, `MonoidHom.ker h =
BSD_Krho_Q h` for continuous h.

## Honesty lines

Model-internal, continuous part only. Identification
OPEN, B-I1 owed, now in standard form. (KLG)/(GEN₂)
OPEN both directions; bypassed, not decided. δ_G
injective landed; abstract-surjective FALSE; T2 iso
dead. (E)-cont is the replacement, claimed only as
proved for continuous classes (C1-2/C1-3). Continuity
is predicated only of the new objects named here; no
landed abstract object is asserted continuous. No
finiteness / Sel² = 0 / Ш[2] = 0 claim.
-/

namespace Towers.BSD

/-- The fixed field of Fix: the model's K0. -/
noncomputable def BSD_K0_Q : IntermediateField ℚ BSD_KbarQ :=
  IntermediateField.fixedField BSD_FixSubgroup_Q

/-- The fixed field of ker h: the field Fh of the (E)
    measure. -/
noncomputable def BSD_Fh_Q
    (h : BSD_FixSubgroup_Q →* Multiplicative BSD_E2_Q) :
    IntermediateField ℚ BSD_KbarQ :=
  IntermediateField.fixedField
    ((MonoidHom.ker h).map (Subgroup.subtype BSD_FixSubgroup_Q))

/-- The pointwise stabilizer of Fh in Fix: Kρ(h). -/
def BSD_Krho_Q
    (h : BSD_FixSubgroup_Q →* Multiplicative BSD_E2_Q) :
    Subgroup BSD_FixSubgroup_Q where
  carrier := {τ | ∀ z ∈ BSD_Fh_Q h, τ.1 z = z}
  one_mem' := by
    intro z _
    show ((1 : BSD_FixSubgroup_Q).1) z = z
    rw [Subgroup.coe_one]
    rfl
  mul_mem' := by
    intro σ τ hσ hτ z hz
    show (σ.1 * τ.1) z = z
    rw [AlgEquiv.mul_apply, hτ z hz, hσ z hz]
  inv_mem' := by
    intro τ hτ z hz
    show ((τ⁻¹ : BSD_FixSubgroup_Q).1) z = z
    rw [Subgroup.coe_inv]
    show (τ.1).symm z = z
    rw [AlgEquiv.symm_apply_eq]
    exact (hτ z hz).symm

/-- ker h always fixes Fh pointwise. -/
theorem BSD_ker_le_Krho_Q
    (h : BSD_FixSubgroup_Q →* Multiplicative BSD_E2_Q) :
    MonoidHom.ker h ≤ BSD_Krho_Q h := by
  intro τ hτ z hz
  have h1 : τ.1 ∈ (MonoidHom.ker h).map
      (Subgroup.subtype BSD_FixSubgroup_Q) := ⟨τ, hτ, rfl⟩
  exact (IntermediateField.mem_fixedField_iff _ z).mp hz τ.1 h1

/-- **Continuity** of an extracted hom: h is trivial
    on the Fix-elements fixing some finite Galois
    `N ⊇ K0` pointwise. -/
def BSD_ContQ
    (h : BSD_FixSubgroup_Q →* Multiplicative BSD_E2_Q) :
    Prop :=
  ∃ N : IntermediateField ℚ BSD_KbarQ,
    FiniteDimensional ℚ N ∧ IsGalois ℚ N ∧ BSD_K0_Q ≤ N ∧
    ∀ τ : BSD_FixSubgroup_Q, (∀ z ∈ N, τ.1 z = z) → h τ = 1

/-- **Closedness discharged for continuous h**: the
    finite Galois correspondence inside the witnessing
    field N identifies the two image subgroups of
    Gal(N/ℚ), and the kernel of restriction lies in
    ker h by continuity. -/
theorem BSD_closed_of_cont_Q
    (h : BSD_FixSubgroup_Q →* Multiplicative BSD_E2_Q)
    (hcont : BSD_ContQ h) : BSD_Krho_Q h ≤ MonoidHom.ker h := by
  obtain ⟨N, hfin, hgal, -, hcontN⟩ := hcont
  haveI := hfin
  haveI := hgal
  let ρ : BSD_FixSubgroup_Q →* (↥N ≃ₐ[ℚ] ↥N) :=
    (AlgEquiv.restrictNormalHom ↥N).comp
      (Subgroup.subtype BSD_FixSubgroup_Q)
  have hρapply : ∀ (τ : BSD_FixSubgroup_Q) (x : ↥N),
      ((ρ τ) x : BSD_KbarQ) = τ.1 (x : BSD_KbarQ) :=
    fun τ x => AlgEquiv.restrictNormalHom_apply N τ.1 x
  have hfix : IntermediateField.fixedField ((MonoidHom.ker h).map ρ)
      = IntermediateField.fixedField ((BSD_Krho_Q h).map ρ) := by
    apply le_antisymm
    · intro x hx
      have hxFh : (x : BSD_KbarQ) ∈ BSD_Fh_Q h := by
        rw [BSD_Fh_Q, IntermediateField.mem_fixedField_iff]
        intro σ hσ
        obtain ⟨τ, hτ, rfl⟩ := hσ
        have h1 : ρ τ ∈ (MonoidHom.ker h).map ρ := ⟨τ, hτ, rfl⟩
        have h2 := (IntermediateField.mem_fixedField_iff _ x).mp hx
          (ρ τ) h1
        have h3 := hρapply τ x
        rw [h2] at h3
        show τ.1 (x : BSD_KbarQ) = (x : BSD_KbarQ)
        exact h3.symm
      rw [IntermediateField.mem_fixedField_iff] at hx ⊢
      intro φ hφ
      obtain ⟨κ, hκ, rfl⟩ := hφ
      have hκ' : ∀ z ∈ BSD_Fh_Q h, κ.1 z = z := hκ
      apply Subtype.ext
      rw [hρapply κ x]
      exact hκ' (x : BSD_KbarQ) hxFh
    · intro x hx
      rw [IntermediateField.mem_fixedField_iff] at hx ⊢
      intro φ hφ
      exact hx φ (Subgroup.map_mono (BSD_ker_le_Krho_Q h) hφ)
  have hAB : (MonoidHom.ker h).map ρ = (BSD_Krho_Q h).map ρ := by
    have h1 := IntermediateField.fixingSubgroup_fixedField
      ((MonoidHom.ker h).map ρ)
    have h2 := IntermediateField.fixingSubgroup_fixedField
      ((BSD_Krho_Q h).map ρ)
    rw [hfix] at h1
    exact h1.symm.trans h2
  intro τ hτ
  have hρτ : ρ τ ∈ (BSD_Krho_Q h).map ρ := ⟨τ, hτ, rfl⟩
  rw [← hAB] at hρτ
  obtain ⟨τ₀, hτ₀, hτ₀'⟩ := hρτ
  have hker : τ * τ₀⁻¹ ∈ MonoidHom.ker ρ := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hτ₀', mul_inv_cancel]
  have hfixN : ∀ z ∈ N, (τ * τ₀⁻¹).1 z = z := by
    have h1 : (τ * τ₀⁻¹).1
        ∈ (AlgEquiv.restrictNormalHom ↥N).ker := hker
    rw [IntermediateField.restrictNormalHom_ker] at h1
    exact (IntermediateField.mem_fixingSubgroup_iff N _).mp h1
  have h2 : h (τ * τ₀⁻¹) = 1 := hcontN (τ * τ₀⁻¹) hfixN
  have h3 : τ * τ₀⁻¹ ∈ MonoidHom.ker h := h2
  have h4 : τ = (τ * τ₀⁻¹) * τ₀ := by group
  rw [h4]
  exact Subgroup.mul_mem _ h3 hτ₀

/-- For a continuous h, closedness holds with
    equality: ker h = Kρ(h). -/
theorem BSD_ker_eq_Krho_of_cont_Q
    (h : BSD_FixSubgroup_Q →* Multiplicative BSD_E2_Q)
    (hcont : BSD_ContQ h) :
    MonoidHom.ker h = BSD_Krho_Q h :=
  le_antisymm (BSD_ker_le_Krho_Q h) (BSD_closed_of_cont_Q h hcont)

/-- **Global continuity** of a cocycle: it vanishes on
    the subgroup fixing some finite Galois N
    pointwise (inflation from Gal(N/ℚ)). -/
def BSD_ContCocycle_Q (f : BSD_cocycleSubgroupE2_Q) : Prop :=
  ∃ N : IntermediateField ℚ BSD_KbarQ,
    FiniteDimensional ℚ N ∧ IsGalois ℚ N ∧
    ∀ σ : BSD_galoisGroup_Q, (∀ z ∈ N, σ z = z) → f.1 σ = 0

/-- The compositum of two finite Galois fields is
    finite Galois. -/
theorem BSD_isGalois_sup_Q (N₁ N₂ : IntermediateField ℚ BSD_KbarQ)
    [FiniteDimensional ℚ N₁] [FiniteDimensional ℚ N₂]
    [IsGalois ℚ N₁] [IsGalois ℚ N₂] :
    IsGalois ℚ ↥(N₁ ⊔ N₂) := by
  have hN : Normal ℚ ↥(N₁ ⊔ N₂) := by
    rw [IntermediateField.normal_iff_forall_map_eq']
    intro σ
    rw [IntermediateField.map_sup,
      IntermediateField.normal_iff_forall_map_eq'.mp
        (inferInstance : Normal ℚ N₁) σ,
      IntermediateField.normal_iff_forall_map_eq'.mp
        (inferInstance : Normal ℚ N₂) σ]
  haveI : Normal ℚ ↥(N₁ ⊔ N₂) := hN
  haveI : Algebra.IsSeparable ℚ ↥(N₁ ⊔ N₂) := inferInstance
  exact IsGalois.mk

/-- The continuous cocycles: an additive subgroup of
    the cocycle group. -/
noncomputable def BSD_cocycleSubgroupContE2_Q :
    AddSubgroup BSD_cocycleSubgroupE2_Q where
  carrier := {f | BSD_ContCocycle_Q f}
  zero_mem' := by
    refine ⟨⊥, inferInstance, inferInstance, ?_⟩
    intro σ _
    rfl
  add_mem' := by
    rintro f g ⟨N₁, hf₁, hg₁, hfg₁⟩ ⟨N₂, hf₂, hg₂, hfg₂⟩
    haveI := hf₁
    haveI := hf₂
    haveI := hg₁
    haveI := hg₂
    refine ⟨N₁ ⊔ N₂, inferInstance,
      BSD_isGalois_sup_Q N₁ N₂, ?_⟩
    intro σ hσ
    have h1 : f.1 σ = 0 := hfg₁ σ (fun z hz => hσ z (SetLike.le_def.mp le_sup_left hz))
    have h2 : g.1 σ = 0 := hfg₂ σ (fun z hz => hσ z (SetLike.le_def.mp le_sup_right hz))
    show ((f + g : BSD_cocycleSubgroupE2_Q).1) σ = 0
    rw [AddSubgroup.coe_add, Pi.add_apply, h1, h2, add_zero]
  neg_mem' := by
    rintro f ⟨N, hf, hg, hfg⟩
    refine ⟨N, hf, hg, ?_⟩
    intro σ hσ
    show ((-f : BSD_cocycleSubgroupE2_Q).1) σ = 0
    rw [AddSubgroup.coe_neg, Pi.neg_apply, hfg σ hσ, neg_zero]

/-- **H¹_cont**: the continuous part of `BSD_H1_E2_Q` —
    classes with a continuous representative. -/
noncomputable def BSD_H1_contQ : AddSubgroup BSD_H1_E2_Q :=
  AddSubgroup.map
    (QuotientAddGroup.mk'
      (AddMonoidHom.range BSD_coboundaryE2_Q))
    BSD_cocycleSubgroupContE2_Q

/-- Membership in H¹_cont is representability by a
    continuous cocycle. -/
theorem BSD_mem_H1_contQ {c : BSD_H1_E2_Q} :
    c ∈ BSD_H1_contQ ↔
      ∃ f ∈ BSD_cocycleSubgroupContE2_Q,
        (QuotientAddGroup.mk'
          (AddMonoidHom.range BSD_coboundaryE2_Q)) f = c :=
  AddSubgroup.mem_map

end Towers.BSD
