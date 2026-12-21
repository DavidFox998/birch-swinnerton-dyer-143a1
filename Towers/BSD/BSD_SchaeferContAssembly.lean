import Towers.BSD.BSD_SchaeferContinuous

/-!
# D1-G: the global-origin assembly (Route C1)

For a global continuous class `c` with extracted hom
`h`, `(T1)(h)` is a Kummer class over Fix: some
`a : Lˣ` has `δ_Fix([a]) = (T1)(h)`. **Global origin
is a hypothesis**: the class is `f.1` for `f` in the
continuous cocycle subgroup; the trivialization is
built from the global cocycle itself. For arbitrary
continuous `h` the statement is FALSE (counterexample
banked in the D1 stop record); no arbitrary-`h` form
is stated or attempted here.

## Honesty lines

Model-internal, continuous part, extracted `h` only.
B-I1 OPEN, standard-form identification owed.
(KLG)/(GEN₂) OPEN both directions; bypassed.
Missing arrows: 1, Φ-kernel inclusion at B-L4.
-/

namespace Towers.BSD

open Polynomial TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The root action is a group action (multiplicativity). -/
theorem BSD_rootAct_mul_Q (σ τ : BSD_galoisGroup_Q)
    (r : BSD_SchaeferRootSet_Q) : BSD_rootAct_Q (σ * τ) r
      = BSD_rootAct_Q σ (BSD_rootAct_Q τ r) := by
  apply Subtype.ext
  show (σ * τ) r.1 = σ (τ r.1)
  rw [AlgEquiv.mul_apply]

/-- The root action fixes roots at the identity. -/
theorem BSD_rootAct_one_Q (r : BSD_SchaeferRootSet_Q) :
    BSD_rootAct_Q 1 r = r := by
  apply Subtype.ext
  show (1 : BSD_galoisGroup_Q) r.1 = r.1
  rfl

/-- A sign-vector value squares to 1. -/
theorem BSD_signVec_sq_apply_Q (T : BSD_E2_Q)
    (r : BSD_SchaeferRootSet_Q) :
    (BSD_signVec_Q T r) ^ 2 = 1 := by
  have h := congrFun (BSD_signVec_sq_Q T) r
  simpa [Pi.pow_apply, Pi.one_apply] using h
/-- Sign-vector values are Galois-fixed (they are ±1). -/
theorem BSD_signVec_fixed_Q (σ : BSD_galoisGroup_Q)
    (T : BSD_E2_Q) (r : BSD_SchaeferRootSet_Q) :
    σ (BSD_signVec_Q T r) = BSD_signVec_Q T r := by
  rcases sq_eq_one_iff.mp (BSD_signVec_sq_apply_Q T r)
    with h | h
  · rw [h, map_one]
  · rw [h, map_neg, map_one]

/-- A sign-vector value is 1 or -1. -/
theorem BSD_signVec_eq_one_or_neg_Q (T : BSD_E2_Q)
    (r : BSD_SchaeferRootSet_Q) :
    BSD_signVec_Q T r = 1 ∨ BSD_signVec_Q T r = -1 :=
  sq_eq_one_iff.mp (BSD_signVec_sq_apply_Q T r)

/-- Sign-vector values lie in every intermediate field. -/
theorem BSD_signVec_mem_Q
    (N : IntermediateField ℚ BSD_KbarQ) (T : BSD_E2_Q)
    (r : BSD_SchaeferRootSet_Q) :
    BSD_signVec_Q T r ∈ N := by
  have h1 : (1 : BSD_KbarQ) ∈ N := IntermediateField.one_mem N
  rcases BSD_signVec_eq_one_or_neg_Q T r with h | h
  · rw [h]; exact h1
  · rw [h]; exact neg_mem h1
/-- μ₂-level equivariance of the sign map. -/
theorem BSD_mu2Act_signMu2_Q (σ : BSD_galoisGroup_Q)
    (T : BSD_E2_Q) :
    BSD_mu2Act_Q σ (BSD_signMu2_Q T)
      = BSD_signMu2_Q (BSD_galoisActionE2_Q σ T) := by
  apply Subtype.ext
  apply Units.ext
  apply BSD_tensorSplit_Q.injective
  show BSD_tensorSplit_Q (BSD_tensorAct_Q σ (BSD_signElem_Q T))
      = BSD_tensorSplit_Q
        (BSD_signElem_Q (BSD_galoisActionE2_Q σ T))
  rw [BSD_tensorSplit_apply_Q, BSD_split_intertwine_Q,
    ← BSD_tensorSplit_apply_Q, BSD_tensorSplit_signElem_Q,
    BSD_tensorSplit_signElem_Q, BSD_signVec_galois_Q]

/-- The Fix-side (T1)-cocycle of a hom on Fix. -/
noncomputable def BSD_inclCocycleFix_Q
    (h : BSD_FixSubgroup_Q →* Multiplicative BSD_E2_Q) :
    BSD_cocycleSubgroupMu2Fix_Q :=
  ⟨fun σ => BSD_signMu2_Q (Multiplicative.toAdd (h σ)), by
    intro σ τ
    show BSD_signMu2_Q (Multiplicative.toAdd (h (σ * τ)))
        = BSD_signMu2_Q (Multiplicative.toAdd (h σ))
          * BSD_mu2Act_Q σ.1
            (BSD_signMu2_Q (Multiplicative.toAdd (h τ)))
    rw [map_mul, toAdd_mul, BSD_signMu2_mul_Q,
      BSD_mu2Act_signMu2_Q]
    congr 1
    exact congrArg BSD_signMu2_Q (σ.2 _).symm⟩

/-- Extraction: a global cocycle restricts to a hom
    on Fix (coboundaries vanish there). -/
noncomputable def BSD_extractedHom_Q
    (f : BSD_cocycleSubgroupE2_Q) :
    BSD_FixSubgroup_Q →* Multiplicative BSD_E2_Q where
  toFun := fun σ => Multiplicative.ofAdd
    ((BSD_restrictCocycleE2_Q BSD_FixSubgroup_Q f).1 σ)
  map_one' := by
    show Multiplicative.ofAdd
        ((BSD_restrictCocycleE2_Q BSD_FixSubgroup_Q f).1 1) = 1
    show Multiplicative.ofAdd (f.1 1) = 1
    have h0 : f.1 1 = 0 := by
      have h := f.2 1 1
      rw [mul_one, BSD_galoisActionE2_Q_one] at h
      have h' : f.1 1 + 0 = f.1 1 + f.1 1 := by
        rw [add_zero]; exact h
      exact (add_left_cancel h').symm
    rw [h0, ofAdd_zero]
  map_mul' := by
    intro σ τ
    show Multiplicative.ofAdd ((BSD_restrictCocycleE2_Q
          BSD_FixSubgroup_Q f).1 (σ * τ))
        = Multiplicative.ofAdd ((BSD_restrictCocycleE2_Q
            BSD_FixSubgroup_Q f).1 σ) * Multiplicative.ofAdd
          ((BSD_restrictCocycleE2_Q BSD_FixSubgroup_Q f).1 τ)
    rw [← ofAdd_add]
    congr 1
    have h := (BSD_restrictCocycleE2_Q BSD_FixSubgroup_Q f).2 σ τ
    rw [h]
    congr 1
    exact σ.2 _

/-- (T1): the Fix-side Kummer class of a global cocycle. -/
noncomputable def BSD_T1_Q (f : BSD_cocycleSubgroupE2_Q) :
    BSD_H1Mu2Fix_Q :=
  BSD_H1Mu2Fix_mk'_Q
    (BSD_inclCocycleFix_Q (BSD_extractedHom_Q f))
/-- The included extracted cocycle, evaluated. -/
theorem BSD_inclCocycleFix_extracted_apply_Q
    (f : BSD_cocycleSubgroupE2_Q) (σ : BSD_FixSubgroup_Q) :
    (BSD_inclCocycleFix_Q (BSD_extractedHom_Q f)).1 σ
      = BSD_signMu2_Q (f.1 σ.1) := by
  show BSD_signMu2_Q
      (Multiplicative.toAdd (BSD_extractedHom_Q f σ))
    = BSD_signMu2_Q (f.1 σ.1)
  apply congrArg BSD_signMu2_Q
  apply Subtype.ext
  show ((BSD_restrictCocycleE2_Q BSD_FixSubgroup_Q f).1 σ).1
      = (f.1 σ.1).1
  exact BSD_restrictCocycleE2_Q_apply BSD_FixSubgroup_Q f σ

/-- The stabilizer of a root in the full Galois group. -/
def BSD_rootStab_Q (s₀ : BSD_SchaeferRootSet_Q) :
    Subgroup BSD_galoisGroup_Q where
  carrier := {σ | BSD_rootAct_Q σ s₀ = s₀}
  one_mem' := BSD_rootAct_one_Q s₀
  mul_mem' := by
    intro σ τ hσ hτ
    have hσ' : BSD_rootAct_Q σ s₀ = s₀ := hσ
    have hτ' : BSD_rootAct_Q τ s₀ = s₀ := hτ
    show BSD_rootAct_Q (σ * τ) s₀ = s₀
    rw [BSD_rootAct_mul_Q, hτ', hσ']
  inv_mem' := by
    intro σ hσ
    have hσ' : BSD_rootAct_Q σ s₀ = s₀ := hσ
    show BSD_rootAct_Q σ⁻¹ s₀ = s₀
    have h : BSD_rootAct_Q (σ⁻¹ * σ) s₀ = s₀ := by
      rw [inv_mul_cancel, BSD_rootAct_one_Q]
    rwa [BSD_rootAct_mul_Q, hσ'] at h

/-- A stabilizer element's inverse also fixes the root. -/
theorem BSD_rootAct_symm_of_mem_stab_Q
    (s₀ : BSD_SchaeferRootSet_Q) (σ : BSD_galoisGroup_Q)
    (hσ : BSD_rootAct_Q σ s₀ = s₀) :
    BSD_rootAct_Q σ.symm s₀ = s₀ := by
  apply Subtype.ext
  show σ.symm s₀.1 = s₀.1
  have hσ1 : σ s₀.1 = s₀.1 := congrArg Subtype.val hσ
  rw [← hσ1, AlgEquiv.symm_apply_apply]
  exact hσ1.symm

/-- The sign cocycle at a fixed root, over the
    stabilizer (second factor untwisted). -/
theorem BSD_signVec_stab_cocycle_Q
    (f : BSD_cocycleSubgroupE2_Q)
    (s₀ : BSD_SchaeferRootSet_Q)
    (σ τ : BSD_rootStab_Q s₀) :
    BSD_signVec_Q (f.1 (σ.1 * τ.1)) s₀
      = BSD_signVec_Q (f.1 σ.1) s₀
        * σ.1 (BSD_signVec_Q (f.1 τ.1) s₀) := by
  have hsymm : BSD_rootAct_Q σ.1.symm s₀ = s₀ :=
    BSD_rootAct_symm_of_mem_stab_Q s₀ σ.1 σ.2
  have h1 : BSD_signVec_Q (f.1 (σ.1 * τ.1)) s₀
      = BSD_signVec_Q (f.1 σ.1) s₀
        * BSD_signVec_Q
            (BSD_galoisActionE2_Q σ.1 (f.1 τ.1)) s₀ := by
    have h := congrFun (BSD_signVec_add_Q (f.1 σ.1)
      (BSD_galoisActionE2_Q σ.1 (f.1 τ.1))) s₀
    rw [Pi.mul_apply] at h
    rw [f.2 σ.1 τ.1]
    exact h
  rw [h1]
  congr 1
  have h2 : BSD_signVec_Q
        (BSD_galoisActionE2_Q σ.1 (f.1 τ.1)) s₀
      = σ.1 (BSD_signVec_Q (f.1 τ.1) s₀) := by
    have h := congrFun (BSD_signVec_galois_Q σ.1
      (f.1 τ.1)) s₀
    rw [h]
    show σ.1 (BSD_signVec_Q (f.1 τ.1)
        (BSD_rootAct_Q σ.1.symm s₀))
      = σ.1 (BSD_signVec_Q (f.1 τ.1) s₀)
    rw [hsymm]
  exact h2

/-- The twisted identity: the sign cocycle transported
    along a root orbit. -/
theorem BSD_signVec_twist_Q (f : BSD_cocycleSubgroupE2_Q)
    (σ τ : BSD_galoisGroup_Q) (s : BSD_SchaeferRootSet_Q) :
    BSD_signVec_Q (f.1 (σ * τ)) (BSD_rootAct_Q (σ * τ) s)
      = BSD_signVec_Q (f.1 σ) (BSD_rootAct_Q (σ * τ) s)
        * BSD_signVec_Q (f.1 τ) (BSD_rootAct_Q τ s) := by
  have h1 : BSD_signVec_Q (f.1 (σ * τ))
        (BSD_rootAct_Q (σ * τ) s)
      = BSD_signVec_Q (f.1 σ) (BSD_rootAct_Q (σ * τ) s)
        * BSD_signVec_Q (BSD_galoisActionE2_Q σ (f.1 τ))
            (BSD_rootAct_Q (σ * τ) s) := by
    have h := congrFun (BSD_signVec_add_Q (f.1 σ)
      (BSD_galoisActionE2_Q σ (f.1 τ)))
      (BSD_rootAct_Q (σ * τ) s)
    rw [Pi.mul_apply] at h
    rw [f.2 σ τ]
    exact h
  rw [h1]
  congr 1
  have h2 : BSD_signVec_Q (BSD_galoisActionE2_Q σ (f.1 τ))
        (BSD_rootAct_Q (σ * τ) s)
      = σ (BSD_signVec_Q (f.1 τ) (BSD_rootAct_Q τ s)) := by
    have h := congrFun (BSD_signVec_galois_Q σ (f.1 τ))
      (BSD_rootAct_Q (σ * τ) s)
    rw [h]
    show σ (BSD_signVec_Q (f.1 τ)
        (BSD_rootAct_Q σ.symm (BSD_rootAct_Q (σ * τ) s)))
      = σ (BSD_signVec_Q (f.1 τ) (BSD_rootAct_Q τ s))
    rw [← BSD_rootAct_mul_Q,
      show σ.symm * (σ * τ) = τ from by
        show σ⁻¹ * (σ * τ) = τ; group]
  rw [h2, BSD_signVec_fixed_Q]

/-- Finite Hilbert 90 (Dedekind averaging): every
    1-cocycle `Γ → Nˣ` is a coboundary. Ported from
    the banked probe_c2. -/
theorem BSD_finiteHilbert90_Q {F N : Type} [Field F]
    [Field N] [Algebra F N] (Γ : Subgroup (N ≃ₐ[F] N))
    [Finite Γ] (c : Γ → N) (hc0 : ∀ γ, c γ ≠ 0)
    (hc : ∀ γ δ, c (γ * δ) = c γ * γ.1 (c δ)) :
    ∃ β : N, β ≠ 0 ∧ ∀ δ, c δ = β * (δ.1 β)⁻¹ := by
  classical
  haveI : Fintype Γ := Fintype.ofFinite Γ
  have hindep : LinearIndependent N
      (fun γ : Γ => (γ.1.toAlgHom : N →ₐ[F] N).toLinearMap) :=
    (linearIndependent_algHom_toLinearMap F N N).comp
      (fun γ : Γ => γ.1.toAlgHom) (by
        intro γ₁ γ₂ h; apply Subtype.ext; apply AlgEquiv.ext
        intro x; exact AlgHom.ext_iff.mp h x)
  obtain ⟨x₀, hx₀⟩ : ∃ x : N, (Finset.sum Finset.univ
      (fun γ : Γ => c γ * γ.1 x)) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have hsum : Finset.sum Finset.univ
        (fun γ : Γ => c γ
          • (γ.1.toAlgHom : N →ₐ[F] N).toLinearMap) = 0 := by
      apply LinearMap.ext; intro x
      simp only [LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul, LinearMap.zero_apply]
      exact hcon x
    exact hc0 1 ((Fintype.linearIndependent_iff.mp hindep)
      (fun γ => c γ) hsum 1)
  refine ⟨Finset.sum Finset.univ (fun γ : Γ => c γ * γ.1 x₀),
    hx₀, fun δ => ?_⟩
  set β := Finset.sum Finset.univ (fun γ : Γ => c γ * γ.1 x₀)
    with hβ
  have hterm : ∀ γ : Γ, δ.1 (c γ * γ.1 x₀)
      = (c δ)⁻¹ * (c (δ * γ) * (δ * γ).1 x₀) := by
    intro γ
    have hcγ : δ.1 (c γ) = (c δ)⁻¹ * c (δ * γ) := by
      have h1 := hc δ γ
      rw [h1, ← mul_assoc, inv_mul_cancel₀ (hc0 δ), one_mul]
    calc δ.1 (c γ * γ.1 x₀) = δ.1 (c γ) * δ.1 (γ.1 x₀) :=
          map_mul _ _ _
      _ = ((c δ)⁻¹ * c (δ * γ)) * ((δ * γ).1 x₀) := by
          rw [hcγ, Subgroup.coe_mul, AlgEquiv.mul_apply]
      _ = (c δ)⁻¹ * (c (δ * γ) * (δ * γ).1 x₀) := by
          rw [mul_assoc]
  have hδβ : δ.1 β = (c δ)⁻¹ * β := by
    calc δ.1 β = Finset.sum Finset.univ
          (fun γ : Γ => δ.1 (c γ * γ.1 x₀)) := by
          rw [hβ, map_sum]
      _ = Finset.sum Finset.univ
            (fun γ : Γ => (c δ)⁻¹
              * (c (δ * γ) * (δ * γ).1 x₀)) :=
          Finset.sum_congr rfl (fun γ _ => hterm γ)
      _ = (c δ)⁻¹ * Finset.sum Finset.univ
            (fun γ : Γ => c (δ * γ) * (δ * γ).1 x₀) := by
          rw [Finset.mul_sum]
      _ = (c δ)⁻¹ * β := by
          rw [hβ]
          exact congrArg _ (Equiv.sum_comp (Equiv.mulLeft δ)
            (fun γ : Γ => c γ * γ.1 x₀))
  have hδβne : δ.1 β ≠ 0 := by
    rw [hδβ]
    exact mul_ne_zero (inv_ne_zero (hc0 δ)) hx₀
  rw [eq_mul_inv_iff_mul_eq₀ hδβne, hδβ, ← mul_assoc,
    mul_inv_cancel₀ (hc0 δ), one_mul]

/-- Stabilizer elements with the same image in
    `Gal(N/ℚ)` give the same sign value at the fixed
    root, for `f` continuous at `N` (their ratio fixes
    `N` pointwise, so `f` vanishes on it). -/
theorem BSD_signVec_eq_of_rho_eq_Q
    (f : BSD_cocycleSubgroupE2_Q)
    (N : IntermediateField ℚ BSD_KbarQ) [Normal ℚ ↥N]
    (hfN : ∀ σ : BSD_galoisGroup_Q,
      (∀ z ∈ N, σ z = z) → f.1 σ = 0)
    (s₀ : BSD_SchaeferRootSet_Q) (σ τ : BSD_rootStab_Q s₀)
    (hστ : (AlgEquiv.restrictNormalHom ↥N) σ.1
      = (AlgEquiv.restrictNormalHom ↥N) τ.1) :
    BSD_signVec_Q (f.1 σ.1) s₀
      = BSD_signVec_Q (f.1 τ.1) s₀ := by
  have hκfix : ∀ z ∈ N, ((σ.1)⁻¹ * τ.1) z = z := by
    have hκ : (σ.1)⁻¹ * τ.1
        ∈ (AlgEquiv.restrictNormalHom ↥N).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hστ,
        inv_mul_cancel]
    rw [IntermediateField.restrictNormalHom_ker] at hκ
    exact (IntermediateField.mem_fixingSubgroup_iff N _).mp hκ
  have hκ0 : f.1 ((σ.1)⁻¹ * τ.1) = 0 := hfN _ hκfix
  have hκstab : (σ.1)⁻¹ * τ.1 ∈ BSD_rootStab_Q s₀ := by
    have hσ' : BSD_rootAct_Q σ.1 s₀ = s₀ := σ.2
    have hτ' : BSD_rootAct_Q τ.1 s₀ = s₀ := τ.2
    show BSD_rootAct_Q ((σ.1)⁻¹ * τ.1) s₀ = s₀
    rw [BSD_rootAct_mul_Q, hτ']
    exact BSD_rootAct_symm_of_mem_stab_Q s₀ σ.1 hσ'
  have h : BSD_signVec_Q (f.1 (σ.1 * ((σ.1)⁻¹ * τ.1))) s₀
      = BSD_signVec_Q (f.1 σ.1) s₀
        * σ.1 (BSD_signVec_Q (f.1 ((σ.1)⁻¹ * τ.1)) s₀) :=
    BSD_signVec_stab_cocycle_Q f s₀ σ
      ⟨(σ.1)⁻¹ * τ.1, hκstab⟩
  rw [hκ0] at h
  have h1 : BSD_signVec_Q (0 : BSD_E2_Q) s₀ = 1 :=
    congrFun BSD_signVec_zero_Q s₀
  rw [h1, map_one, mul_one] at h
  have hτeq : σ.1 * ((σ.1)⁻¹ * τ.1) = τ.1 := by group
  rw [hτeq] at h
  exact h.symm

/-- The finite quotient of the root stabilizer seen
    by the continuity witness `N`. -/
noncomputable abbrev BSD_stabRange_Q
    (N : IntermediateField ℚ BSD_KbarQ)
    [Normal ℚ ↥N] (s₀ : BSD_SchaeferRootSet_Q) :
    Subgroup (↥N ≃ₐ[ℚ] ↥N) :=
  MonoidHom.range ((AlgEquiv.restrictNormalHom ↥N).comp
    (BSD_rootStab_Q s₀).subtype)

/-- The sign cocycle at the root, on the finite
    quotient (value at a chosen lift; well-defined by
    `BSD_signVec_eq_of_rho_eq_Q`). -/
noncomputable def BSD_cocycleAtRoot_Q
    (f : BSD_cocycleSubgroupE2_Q)
    (N : IntermediateField ℚ BSD_KbarQ) [Normal ℚ ↥N]
    (s₀ : BSD_SchaeferRootSet_Q)
    (γ : ↥(BSD_stabRange_Q N s₀)) : ↥N :=
  ⟨BSD_signVec_Q (f.1 (Classical.choose
      (MonoidHom.mem_range.mp γ.2)).1) s₀,
    BSD_signVec_mem_Q N _ _⟩
/-- The quotient cocycle computed at any prescribed lift. -/
theorem BSD_cocycleAtRoot_eq_of_rho_eq_Q
    (f : BSD_cocycleSubgroupE2_Q)
    (N : IntermediateField ℚ BSD_KbarQ) [Normal ℚ ↥N]
    (hfN : ∀ σ : BSD_galoisGroup_Q,
      (∀ z ∈ N, σ z = z) → f.1 σ = 0)
    (s₀ : BSD_SchaeferRootSet_Q) (σ : BSD_rootStab_Q s₀)
    (γ : ↥(BSD_stabRange_Q N s₀))
    (hγ : (AlgEquiv.restrictNormalHom ↥N) σ.1 = γ.1) :
    BSD_cocycleAtRoot_Q f N s₀ γ
      = ⟨BSD_signVec_Q (f.1 σ.1) s₀,
          BSD_signVec_mem_Q N _ _⟩ := by
  apply Subtype.ext
  show BSD_signVec_Q (f.1 (Classical.choose
      (MonoidHom.mem_range.mp γ.2)).1) s₀
    = BSD_signVec_Q (f.1 σ.1) s₀
  have hρ : (AlgEquiv.restrictNormalHom ↥N)
        (Classical.choose (MonoidHom.mem_range.mp γ.2)).1
      = (AlgEquiv.restrictNormalHom ↥N) σ.1 :=
    (Classical.choose_spec
      (MonoidHom.mem_range.mp γ.2)).trans hγ.symm
  exact BSD_signVec_eq_of_rho_eq_Q f N hfN s₀ _ σ hρ

/-- The quotient sign cocycle is a cocycle. -/
theorem BSD_cocycleAtRoot_cocycle_Q
    (f : BSD_cocycleSubgroupE2_Q)
    (N : IntermediateField ℚ BSD_KbarQ) [Normal ℚ ↥N]
    (hfN : ∀ σ : BSD_galoisGroup_Q,
      (∀ z ∈ N, σ z = z) → f.1 σ = 0)
    (s₀ : BSD_SchaeferRootSet_Q)
    (γ δ : ↥(BSD_stabRange_Q N s₀)) :
    BSD_cocycleAtRoot_Q f N s₀ (γ * δ)
      = BSD_cocycleAtRoot_Q f N s₀ γ
        * γ.1 (BSD_cocycleAtRoot_Q f N s₀ δ) := by
  set σγ := Classical.choose (MonoidHom.mem_range.mp γ.2)
    with hσγdef
  set σδ := Classical.choose (MonoidHom.mem_range.mp δ.2)
    with hσδdef
  have hγ : (AlgEquiv.restrictNormalHom ↥N) σγ.1 = γ.1 :=
    Classical.choose_spec (MonoidHom.mem_range.mp γ.2)
  have hδ : (AlgEquiv.restrictNormalHom ↥N) σδ.1 = δ.1 :=
    Classical.choose_spec (MonoidHom.mem_range.mp δ.2)
  have hprod : (AlgEquiv.restrictNormalHom ↥N) (σγ * σδ).1
      = (γ * δ).1 := by
    rw [Subgroup.coe_mul, map_mul, hγ, hδ, Subgroup.coe_mul]
  rw [BSD_cocycleAtRoot_eq_of_rho_eq_Q f N hfN s₀ (σγ * σδ)
      (γ * δ) hprod,
    BSD_cocycleAtRoot_eq_of_rho_eq_Q f N hfN s₀ σγ γ hγ,
    BSD_cocycleAtRoot_eq_of_rho_eq_Q f N hfN s₀ σδ δ hδ]
  apply Subtype.ext
  show BSD_signVec_Q (f.1 (σγ * σδ).1) s₀
      = (⟨BSD_signVec_Q (f.1 σγ.1) s₀, BSD_signVec_mem_Q N _ _⟩
          : ↥N) * γ.1 ⟨BSD_signVec_Q (f.1 σδ.1) s₀,
            BSD_signVec_mem_Q N _ _⟩
  have e4 : ((γ.1 ⟨BSD_signVec_Q (f.1 σδ.1) s₀,
        BSD_signVec_mem_Q N _ _⟩ : ↥N) : BSD_KbarQ)
      = σγ.1 (BSD_signVec_Q (f.1 σδ.1) s₀) := by
    rw [← hγ, AlgEquiv.restrictNormalHom_apply]
  rw [e4, Subgroup.coe_mul]
  exact BSD_signVec_stab_cocycle_Q f s₀ σγ σδ

/-- The quotient sign cocycle is nowhere zero. -/
theorem BSD_cocycleAtRoot_ne_zero_Q
    (f : BSD_cocycleSubgroupE2_Q)
    (N : IntermediateField ℚ BSD_KbarQ) [Normal ℚ ↥N]
    (s₀ : BSD_SchaeferRootSet_Q)
    (γ : ↥(BSD_stabRange_Q N s₀)) :
    BSD_cocycleAtRoot_Q f N s₀ γ ≠ 0 := by
  intro h0
  have h1 : (BSD_cocycleAtRoot_Q f N s₀ γ).1 = 0 :=
    congrArg Subtype.val h0
  have h2 : (BSD_cocycleAtRoot_Q f N s₀ γ).1
      = BSD_signVec_Q (f.1 (Classical.choose
        (MonoidHom.mem_range.mp γ.2)).1) s₀ := rfl
  rw [h2] at h1
  rcases BSD_signVec_eq_one_or_neg_Q _ _ with h | h
  · rw [h] at h1; exact one_ne_zero h1
  · rw [h] at h1; exact (neg_ne_zero.mpr one_ne_zero) h1
/-- The root eigenvector, from finite Hilbert 90 on
    the stabilizer quotient. -/
theorem BSD_exists_stab_eigen_Q
    (f : BSD_cocycleSubgroupContE2_Q)
    (s₀ : BSD_SchaeferRootSet_Q) :
    ∃ B₀ : BSD_KbarQ, B₀ ≠ 0 ∧
      ∀ (σ : BSD_galoisGroup_Q), σ ∈ BSD_rootStab_Q s₀ →
        σ B₀ = (BSD_signVec_Q (f.1.1 σ) s₀)⁻¹ * B₀ := by
  obtain ⟨N, hNfin, hNgal, hfN⟩ := f.2
  haveI := hNfin
  haveI := hNgal
  haveI : Finite ↥(BSD_stabRange_Q N s₀) :=
    Finite.of_injective
      (fun γ : ↥(BSD_stabRange_Q N s₀) =>
        (γ.1 : ↥N ≃ₐ[ℚ] ↥N)) Subtype.val_injective
  obtain ⟨b₀, hb₀, htriv₀⟩ := BSD_finiteHilbert90_Q
    (BSD_stabRange_Q N s₀) (BSD_cocycleAtRoot_Q f.1 N s₀)
    (BSD_cocycleAtRoot_ne_zero_Q f.1 N s₀)
    (BSD_cocycleAtRoot_cocycle_Q f.1 N hfN s₀)
  have hB₀ : (b₀ : BSD_KbarQ) ≠ 0 :=
    fun h => hb₀ (Subtype.ext h)
  have hstab' : ∀ σ : BSD_rootStab_Q s₀, σ.1 (b₀ : BSD_KbarQ)
      = (BSD_signVec_Q (f.1.1 σ.1) s₀)⁻¹ * (b₀ : BSD_KbarQ) := by
    intro σ
    set γ₀ : ↥(BSD_stabRange_Q N s₀) :=
      ⟨(AlgEquiv.restrictNormalHom ↥N) σ.1, ⟨σ, rfl⟩⟩
      with hγ₀
    have hγ := htriv₀ γ₀
    have e1 : BSD_cocycleAtRoot_Q f.1 N s₀ γ₀
        = ⟨BSD_signVec_Q (f.1.1 σ.1) s₀,
            BSD_signVec_mem_Q N _ _⟩ :=
      BSD_cocycleAtRoot_eq_of_rho_eq_Q f.1 N hfN s₀ σ γ₀ rfl
    rw [e1] at hγ
    have e2 : γ₀.1 = (AlgEquiv.restrictNormalHom ↥N) σ.1 := rfl
    rw [e2] at hγ
    have h3 := congrArg (fun x : ↥N => (x : BSD_KbarQ)) hγ
    rw [IntermediateField.coe_mul N,
      IntermediateField.coe_inv N,
      AlgEquiv.restrictNormalHom_apply] at h3
    have h3' : BSD_signVec_Q (f.1.1 σ.1) s₀
        = (b₀ : BSD_KbarQ)
          * (σ.1 (b₀ : BSD_KbarQ))⁻¹ := h3
    have hne : σ.1 (b₀ : BSD_KbarQ) ≠ 0 := fun hh =>
      hB₀ (by
        have h4 := congrArg σ.1.symm hh
        rwa [AlgEquiv.symm_apply_apply, map_zero] at h4)
    have hsv : BSD_signVec_Q (f.1.1 σ.1) s₀ ≠ 0 := by
      rcases BSD_signVec_eq_one_or_neg_Q _ _ with h1 | h1 <;>
        rw [h1] <;> norm_num
    rw [eq_inv_mul_iff_mul_eq₀ hsv, h3', mul_assoc,
      inv_mul_cancel₀ hne, mul_one]
  exact ⟨(b₀ : BSD_KbarQ), hB₀,
    fun σ hσ => hstab' ⟨σ, hσ⟩⟩

/-- **D1-G, the global-origin assembly**: a global
    continuous class's (T1)-class is Kummer over Fix. -/
theorem BSD_assembly_cont_Q
    (f : BSD_cocycleSubgroupContE2_Q) :
    ∃ a : BSD_SchaeferL_Qˣ, BSD_kummerDeltaFix_Q
      (BSD_SchaeferClassOf_Q a) = BSD_T1_Q f.1 := by
  set s₀ : BSD_SchaeferRootSet_Q := ⟨BSD_schaeferRoot0_Q,
    (Polynomial.mem_rootSet_of_ne
      BSD_SchaeferCubic_monic_Q.ne_zero).mpr
      BSD_schaeferRoot0_spec_Q⟩ with hs₀def
  obtain ⟨B₀, hB₀, hstab'⟩ := BSD_exists_stab_eigen_Q f s₀
  have htrans : ∀ s : BSD_SchaeferRootSet_Q,
      ∃ τ : BSD_galoisGroup_Q, BSD_rootAct_Q τ s₀ = s := by
    intro s
    have hmin : ∀ r : BSD_SchaeferRootSet_Q,
        minpoly ℚ r.1 = BSD_SchaeferCubic_Q := fun r =>
      (minpoly.eq_of_irreducible_of_monic
        BSD_SchaeferCubic_irreducible_Q ((Polynomial.mem_rootSet_of_ne
          BSD_SchaeferCubic_monic_Q.ne_zero).mp r.2)
        BSD_SchaeferCubic_monic_Q).symm
    have hconj : IsConjRoot ℚ s₀.1 s.1 :=
      (hmin s₀).trans (hmin s).symm
    obtain ⟨τ, hτ⟩ := hconj.exists_algEquiv
    refine ⟨τ.symm, Subtype.ext ?_⟩
    show τ.symm s₀.1 = s.1
    rw [← hτ, AlgEquiv.symm_apply_apply]
  let b : BSD_SchaeferRootSet_Q → BSD_KbarQ := fun s =>
    (Classical.choose (htrans s)) B₀ * (BSD_signVec_Q
      (f.1.1 (Classical.choose (htrans s))) (BSD_rootAct_Q
        (Classical.choose (htrans s)) s₀))⁻¹
  have hb : ∀ s : BSD_SchaeferRootSet_Q, b s
      = (Classical.choose (htrans s)) B₀ * (BSD_signVec_Q
          (f.1.1 (Classical.choose (htrans s))) (BSD_rootAct_Q
            (Classical.choose (htrans s)) s₀))⁻¹ := fun s => rfl
  have hbchoice : ∀ s : BSD_SchaeferRootSet_Q,
      BSD_rootAct_Q (Classical.choose (htrans s)) s₀ = s :=
    fun s => Classical.choose_spec (htrans s)
  have hbne : ∀ s : BSD_SchaeferRootSet_Q, b s ≠ 0 := by
    intro s
    rw [hb]
    apply mul_ne_zero
    · exact fun hh => hB₀ (by
        have h4 := congrArg
          (Classical.choose (htrans s)).symm hh
        rwa [AlgEquiv.symm_apply_apply, map_zero] at h4)
    · exact inv_ne_zero (fun hx => by
        rcases BSD_signVec_eq_one_or_neg_Q _ _ with h1 | h1 <;>
          rw [h1] at hx <;> norm_num at hx)
  have hbindep : ∀ (τ : BSD_galoisGroup_Q)
      (s : BSD_SchaeferRootSet_Q), BSD_rootAct_Q τ s₀ = s →
      τ B₀ * (BSD_signVec_Q (f.1.1 τ)
        (BSD_rootAct_Q τ s₀))⁻¹ = b s := by
    intro τ s hτs
    set τ₀ := Classical.choose (htrans s) with hτ₀def
    set h : BSD_galoisGroup_Q := τ₀⁻¹ * τ with hhdef
    have hhmem : h ∈ BSD_rootStab_Q s₀ := by
      show BSD_rootAct_Q (τ₀⁻¹ * τ) s₀ = s₀
      rw [BSD_rootAct_mul_Q, hτs, ← hbchoice s,
        ← BSD_rootAct_mul_Q, inv_mul_cancel,
        BSD_rootAct_one_Q]
    have hhmem' : BSD_rootAct_Q h s₀ = s₀ := hhmem
    have hτdec : τ = τ₀ * h := by
      rw [hhdef, ← mul_assoc, mul_inv_cancel, one_mul]
    have hcs : BSD_signVec_Q (f.1.1 τ)
          (BSD_rootAct_Q τ s₀)
        = BSD_signVec_Q (f.1.1 τ₀) (BSD_rootAct_Q τ₀ s₀)
          * BSD_signVec_Q (f.1.1 h) s₀ := by
      have hA := BSD_signVec_twist_Q f.1 τ₀ h s₀
      rw [BSD_rootAct_mul_Q, hhmem', ← hτdec] at hA
      rw [hbchoice s] at hA
      rw [hτs, hbchoice s]
      exact hA
    have hτB : τ B₀
        = (BSD_signVec_Q (f.1.1 h) s₀)⁻¹ * τ₀ B₀ := by
      have hh := hstab' h hhmem
      calc τ B₀ = τ₀ (h B₀) := by
            rw [hτdec, AlgEquiv.mul_apply]
        _ = (BSD_signVec_Q (f.1.1 h) s₀)⁻¹ * τ₀ B₀ := by
            rw [hh, map_mul, map_inv₀, BSD_signVec_fixed_Q]
    have hsqh : (BSD_signVec_Q (f.1.1 h) s₀) ^ 2 = 1 :=
      BSD_signVec_sq_apply_Q _ _
    have hι : (BSD_signVec_Q (f.1.1 h) s₀)⁻¹
        = BSD_signVec_Q (f.1.1 h) s₀ :=
      inv_eq_of_mul_eq_one_left (by
        rw [← pow_two]; exact hsqh)
    rw [hcs, hτB, mul_inv, hb, hι]
    linear_combination (τ₀ B₀ * (BSD_signVec_Q (f.1.1 τ₀)
      (BSD_rootAct_Q τ₀ s₀))⁻¹) * hsqh
  have hmain : ∀ (σ : BSD_galoisGroup_Q)
      (r : BSD_SchaeferRootSet_Q),
      σ (b (BSD_rootAct_Q σ.symm r))
        = BSD_signVec_Q (f.1.1 σ) r * b r := by
    intro σ r
    set τ_r := Classical.choose (htrans r) with hτrdef
    set cs : BSD_KbarQ := BSD_signVec_Q (f.1.1 (σ.symm * τ_r))
      (BSD_rootAct_Q (σ.symm * τ_r) s₀) with hcsdef
    have hspec_r : BSD_rootAct_Q τ_r s₀ = r :=
      Classical.choose_spec (htrans r)
    have hστ : σ * (σ.symm * τ_r) = τ_r := by
      show σ * (σ⁻¹ * τ_r) = τ_r; group
    have hA : BSD_signVec_Q (f.1.1 τ_r)
          (BSD_rootAct_Q τ_r s₀)
        = BSD_signVec_Q (f.1.1 σ) (BSD_rootAct_Q τ_r s₀)
          * cs := by
      have h := BSD_signVec_twist_Q f.1 σ (σ.symm * τ_r) s₀
      rwa [hστ] at h
    have hside : BSD_rootAct_Q (σ.symm * τ_r) s₀
        = BSD_rootAct_Q σ.symm r := by
      rw [BSD_rootAct_mul_Q, hspec_r]
    have h2 := hbindep (σ.symm * τ_r)
      (BSD_rootAct_Q σ.symm r) hside
    have hbr : b r = τ_r B₀ * (BSD_signVec_Q (f.1.1 τ_r)
        (BSD_rootAct_Q τ_r s₀))⁻¹ :=
      (hbindep τ_r r hspec_r).symm
    have hsq2 : (BSD_signVec_Q (f.1.1 σ) r) ^ 2 = 1 :=
      BSD_signVec_sq_apply_Q _ _
    have hι : (BSD_signVec_Q (f.1.1 σ) r)⁻¹
        = BSD_signVec_Q (f.1.1 σ) r :=
      inv_eq_of_mul_eq_one_left (by
        rw [← pow_two]; exact hsq2)
    calc σ (b (BSD_rootAct_Q σ.symm r))
        = σ ((σ.symm * τ_r) B₀ * cs⁻¹) := by
          rw [h2]
      _ = τ_r B₀ * cs⁻¹ := by
          rw [map_mul, map_inv₀, BSD_signVec_fixed_Q,
            ← AlgEquiv.mul_apply, hστ]
      _ = BSD_signVec_Q (f.1.1 σ) r * b r := by
          rw [hbr, hA, hspec_r, mul_inv, hι]
          linear_combination (-(τ_r B₀ * cs⁻¹)) * hsq2
  let β : BSD_SchaeferTensor_Q := BSD_tensorSplit_Q.symm b
  have hβdef : β = BSD_tensorSplit_Q.symm b := rfl
  have hβ : ∀ σ : BSD_galoisGroup_Q,
      BSD_tensorAct_Q σ β
        = BSD_signElem_Q (f.1.1 σ) * β := by
    intro σ
    apply BSD_tensorSplit_Q.injective
    rw [BSD_tensorSplit_apply_Q, BSD_split_intertwine_Q,
      ← BSD_tensorSplit_apply_Q, hβdef,
      AlgEquiv.apply_symm_apply, map_mul,
      BSD_tensorSplit_signElem_Q,
      AlgEquiv.apply_symm_apply]
    funext r
    exact hmain σ r
  let β' : BSD_SchaeferTensor_Q :=
    BSD_tensorSplit_Q.symm (fun s => (b s)⁻¹)
  have hβ'def : β' = BSD_tensorSplit_Q.symm
      (fun s => (b s)⁻¹) := rfl
  have hββ' : β * β' = 1 := by
    apply BSD_tensorSplit_Q.injective
    rw [hβdef, hβ'def, map_mul, AlgEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply, map_one]
    funext s
    rw [Pi.mul_apply, Pi.one_apply]
    exact mul_inv_cancel₀ (hbne s)
  let βᵤ : BSD_SchaeferTensor_Qˣ :=
    ⟨β, β', hββ', by rw [mul_comm]; exact hββ'⟩
  have hβᵤval : (βᵤ : BSD_SchaeferTensor_Q) = β := rfl
  have htrivU : ∀ σ : BSD_galoisGroup_Q,
      BSD_tensorActUnits_Q σ βᵤ
        = (BSD_signMu2_Q (f.1.1 σ)).1 * βᵤ := by
    intro σ
    apply Units.ext
    show BSD_tensorAct_Q σ β = BSD_signElem_Q (f.1.1 σ) * β
    exact hβ σ
  have hsign : ∀ T : BSD_E2_Q,
      (BSD_signMu2_Q T).1 ^ 2 = 1 :=
    fun T => BSD_signUnit_sq_Q T
  have hsqinv : ∀ σ : BSD_galoisGroup_Q,
      BSD_tensorAct_Q σ ((βᵤ : BSD_SchaeferTensor_Q) ^ 2)
        = (βᵤ : BSD_SchaeferTensor_Q) ^ 2 := by
    intro σ
    have h2 : BSD_tensorActUnits_Q σ (βᵤ ^ 2) = βᵤ ^ 2 := by
      rw [map_pow, htrivU σ, mul_pow, hsign, one_mul]
    have h3 := congrArg (fun u : BSD_SchaeferTensor_Qˣ =>
      (u : BSD_SchaeferTensor_Q)) h2
    rwa [BSD_tensorActUnits_apply_Q,
      Units.val_pow_eq_pow_val] at h3
  obtain ⟨d, hd⟩ := BSD_tensorFixed_Q
    ((βᵤ : BSD_SchaeferTensor_Q) ^ 2) hsqinv
  have hdne : d ≠ 0 := by
    intro hd0
    have h8 : (BSD_tensorSplit_Q
          ((βᵤ : BSD_SchaeferTensor_Q) ^ 2)) s₀
        = BSD_embAt_Q s₀ d := by
      rw [hd, BSD_tensorSplit_apply_Q,
        BSD_splitHom_tmul_Q, mul_one]
    rw [hd0, map_zero] at h8
    rw [map_pow, hβᵤval, hβdef,
      AlgEquiv.apply_symm_apply, Pi.pow_apply] at h8
    exact pow_ne_zero 2 (hbne s₀) h8
  set a : BSD_SchaeferL_Qˣ := Units.mk0 d hdne with hadef
  have hdiag : BSD_diagUnit_Q a = βᵤ ^ 2 := by
    apply Units.ext
    rw [BSD_diagUnit_val_Q]
    show d ⊗ₜ[ℚ] (1 : BSD_KbarQ)
      = ((βᵤ ^ 2 : BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q)
    rw [Units.val_pow_eq_pow_val]
    exact hd.symm
  refine ⟨a, ?_⟩
  rw [BSD_kummerDeltaFix_apply_Q]
  show BSD_H1Mu2Fix_mk'_Q (BSD_tensorKummerCocycleOfFix_Q a
      (BSD_kummerRoot_Q a) (BSD_kummerRoot_sq_Q a)) = BSD_T1_Q f.1
  rw [BSD_kummerClassMu2Fix_indep_Q a (BSD_kummerRoot_Q a)
    βᵤ (BSD_kummerRoot_sq_Q a) hdiag.symm]
  show BSD_H1Mu2Fix_mk'_Q (BSD_tensorKummerCocycleOfFix_Q a
      βᵤ hdiag.symm) = BSD_H1Mu2Fix_mk'_Q (BSD_inclCocycleFix_Q
        (BSD_extractedHom_Q f.1))
  congr 1
  apply Subtype.ext
  funext σ
  rw [BSD_inclCocycleFix_extracted_apply_Q]
  apply Subtype.ext
  show BSD_tensorActUnits_Q σ.1 βᵤ * βᵤ⁻¹
    = (BSD_signMu2_Q (f.1.1 σ.1)).1
  rw [htrivU σ.1, mul_assoc, mul_inv_cancel, mul_one]

end Towers.BSD
