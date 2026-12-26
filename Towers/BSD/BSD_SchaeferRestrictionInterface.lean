import Towers.BSD.BSD_SchaeferGammaTransfer
import Towers.BSD.BSD_SchaeferKummerEval
import Towers.BSD.BSD_SchaeferACoreSigned
import Towers.BSD.BSD_SchaeferXCoord

namespace Towers.BSD

/-! # Track 1 piece (a): restriction interface +
    (SQ-δ) strengthening with global factors

LANDING under David's T-MEP 2026-12-26 06:52 PST (cap
raised, Track 1 build approved in full).  Record:
READOUT-RECORD-2026-12-24 §J.7-CONT (Track 1 entry:
the restricted statements; the full-domain (B+-β)
forms stay FALSE and are never built).

## What is in this file

The restriction interface: the local readout at a
restricted global point is the global readout (a1);
the readout transfer class of a restricted global
point is the algebraic descent class `δ_alg` (a2);
the global-generator transport for restrictions (a3);
and the (SQ-δ) strengthening (a4): for a continuous
class whose restriction at `D` lies in the closure of
the GLOBAL Kummer generators at `D`, the (SQ-δ)
factor `Ψ` lies in the closure of the readout
transfer classes at the SAME global points.  The
global-membership hypothesis is carried explicitly —
it is the named input the tail supplies; it is not
asserted for arbitrary Selmer classes here. -/

/-- (a0) The global-point inclusion sends `0` to `0`. -/
theorem BSD_kummerDomain_of_global_Q_zero
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)) :
    BSD_kummerDomain_of_global_Q D 0 = 0 :=
  Subtype.ext rfl

open Classical in
/-- (a1) **Restriction interface**: the local readout
    at a restricted global point is the global readout. -/
theorem BSD_readoutCompUnitLocal_of_global_Q
    (𝔮 : BSD_PlaceQ) (P₀ : BSD_kummerDomain_Q ⊤)
    (hP2 : 2 • P₀.1 ≠ 0) :
    BSD_readoutCompUnitLocal_Q 𝔮
        (BSD_kummerDomain_of_global_Q
          (BSD_decompGroup_Q 𝔮.1) P₀)
        (BSD_kummerDomain_of_global_Q_val _ _
          ▸ hP2)
      = BSD_readoutCompUnit_Q 𝔮 P₀ := by
  by_cases hP0 : P₀ = 0
  · subst hP0
    exfalso
    apply hP2
    simp
  · have e1 : BSD_readoutCompUnit_Q 𝔮 P₀
        = Units.mk0
            ⟨BSD_schaeferEmb0_Q (BSD_SchaeferDescentElt_Q
                (4 * BSD_pointXrat_Q P₀)),
              BSD_descentElt_mem_compositum_Q 𝔮 P₀⟩
            (BSD_descentElt_comp_ne_zero_Q 𝔮 P₀) := by
      rw [BSD_readoutCompUnit_Q, if_neg hP0]
    rw [e1]
    apply Units.ext
    show (⟨4 * BSD_pointX_Q P₀.1
        - BSD_schaeferEmb0_Q BSD_SchaeferTheta_Q, _⟩ :
        ↥(BSD_compositum_Q 𝔮))
      = ⟨BSD_schaeferEmb0_Q (BSD_SchaeferDescentElt_Q
          (4 * BSD_pointXrat_Q P₀)), _⟩
    apply Subtype.ext
    simp only [BSD_SchaeferDescentElt_Q, map_sub,
      AlgHom.commutes, map_mul, map_ofNat,
      BSD_pointXrat_spec_Q]

open Classical in
/-- (a2) **The transfer class of a restricted global
    point is `δ_alg`**, generic readout case. -/
theorem BSD_readoutTransferClass_of_global_generic_Q
    (𝔮 : BSD_PlaceQ) (P₀ : BSD_kummerDomain_Q ⊤)
    (hP : P₀ ≠ 0) (hP2 : 2 • P₀.1 ≠ 0) :
    BSD_readoutTransferClass_Q 𝔮
        (BSD_kummerDomain_of_global_Q
          (BSD_decompGroup_Q 𝔮.1) P₀)
      = Additive.toMul (BSD_deltaAlg_Q P₀) := by
  have hne : BSD_kummerDomain_of_global_Q
        (BSD_decompGroup_Q 𝔮.1) P₀ ≠ 0 := by
    intro h
    apply hP
    apply Subtype.ext
    have h1 := congrArg
      (fun P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1)
        => P.1) h
    rw [BSD_kummerDomain_of_global_Q_val] at h1
    rw [h1]
    rfl
  have hP2' : 2 • (BSD_kummerDomain_of_global_Q
        (BSD_decompGroup_Q 𝔮.1) P₀).1 ≠ 0 :=
    BSD_kummerDomain_of_global_Q_val _ _ ▸ hP2
  have hread : BSD_readoutCompUnitLocal_Q 𝔮
        (BSD_kummerDomain_of_global_Q
          (BSD_decompGroup_Q 𝔮.1) P₀) hP2'
      = BSD_readoutCompUnit_Q 𝔮 P₀ :=
    BSD_readoutCompUnitLocal_of_global_Q 𝔮 P₀ hP2
  unfold BSD_readoutTransferClass_Q
  rw [dite_eq_right hne, dite_eq_right hP2', hread]
  have h := congrArg Additive.toMul
    (BSD_transferComp_readout_Q 𝔮 P₀)
  exact h

/-- (a3) **Global-generator transport**: the
    restriction of a global Kummer combination at `⊤`
    is a global Kummer combination at `D`. -/
theorem BSD_restrictionE2_global_transport_Q
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    {x : BSD_H1_E2_Q}
    (hx : x ∈ AddSubgroup.closure
      (Set.range BSD_kummerClassGlobal_Q)) :
    BSD_restrictionE2_Q D x
      ∈ AddSubgroup.closure (Set.range
        (BSD_kummerClass_Q D
          ∘ BSD_kummerDomain_of_global_Q D)) := by
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
      obtain ⟨P₀, rfl⟩ := hy
      rw [BSD_restrictionE2_Q_kummerClassGlobal_Q_eq]
      exact AddSubgroup.subset_closure ⟨P₀, rfl⟩
  | zero =>
      rw [map_zero]
      exact AddSubgroup.zero_mem _
  | add y z _ _ ihy ihz =>
      rw [map_add]
      exact AddSubgroup.add_mem _ ihy ihz
  | neg y _ ihy =>
      rw [map_neg]
      exact AddSubgroup.neg_mem _ ihy

/-- (a4, generator form) **(SQ-δ) at a global
    combination**: a local class in the closure of the
    global Kummer generators at `D` has an (SQ-δ)
    factor `Ψ` in the closure of the readout transfer
    classes at the same global points.  Closure
    induction on the landed signedSquare pattern, with
    the factor bookkeeping carried along. -/
theorem BSD_signedSquare_global_of_mem_Q
    (𝔮 : BSD_PlaceQ)
    {x : BSD_H1_localE2_Q (BSD_decompGroup_Q 𝔮.1)}
    (hx : x ∈ AddSubgroup.closure (Set.range
      (BSD_kummerClass_Q (BSD_decompGroup_Q 𝔮.1)
        ∘ BSD_kummerDomain_of_global_Q
          (BSD_decompGroup_Q 𝔮.1)))) :
    ∃ Ψ : BSD_SchaeferSqClasses_Q,
      Ψ ∈ Subgroup.closure (Set.range
          (BSD_readoutTransferClass_Q 𝔮
            ∘ BSD_kummerDomain_of_global_Q
              (BSD_decompGroup_Q 𝔮.1)))
      ∧ ∃ Δ : BSD_H1Mu2Of_Q
          (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1),
        BSD_kummerDeltaOf_Q
            (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1)
            Ψ
          = BSD_T1Shadow_Q 𝔮 x * Δ
        ∧ Δ ∈ Subgroup.closure
            (Set.range (BSD_discr_Q 𝔮)) := by
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
      obtain ⟨P₀, rfl⟩ := hy
      exact ⟨BSD_readoutTransferClass_Q 𝔮
          (BSD_kummerDomain_of_global_Q
            (BSD_decompGroup_Q 𝔮.1) P₀),
        Subgroup.subset_closure ⟨P₀, rfl⟩,
        BSD_discr_Q 𝔮
          (BSD_kummerDomain_of_global_Q
            (BSD_decompGroup_Q 𝔮.1) P₀),
        BSD_kummerDeltaOf_readoutTransferClass_Q 𝔮 _,
        Subgroup.subset_closure ⟨_, rfl⟩⟩
  | zero =>
      refine ⟨1, Subgroup.one_mem _, 1, ?_,
        Subgroup.one_mem _⟩
      rw [map_one, BSD_T1Shadow_zero_Q, mul_one]
  | add y z _ _ ihy ihz =>
      obtain ⟨Ψ₁, hΨ₁, Δ₁, h₁, hΔ₁⟩ := ihy
      obtain ⟨Ψ₂, hΨ₂, Δ₂, h₂, hΔ₂⟩ := ihz
      refine ⟨Ψ₁ * Ψ₂, Subgroup.mul_mem _ hΨ₁ hΨ₂,
        Δ₁ * Δ₂, ?_, Subgroup.mul_mem _ hΔ₁ hΔ₂⟩
      rw [map_mul, h₁, h₂, BSD_T1Shadow_add_Q,
        mul_mul_mul_comm]
  | neg y _ ihy =>
      obtain ⟨Ψ, hΨ, Δ, h, hΔ⟩ := ihy
      have hT : BSD_T1Shadow_Q 𝔮 (-y)
          = (BSD_T1Shadow_Q 𝔮 y)⁻¹ := by
        have hsum := BSD_T1Shadow_add_Q 𝔮 y (-y)
        rw [add_neg_cancel, BSD_T1Shadow_zero_Q]
          at hsum
        have hmul : BSD_T1Shadow_Q 𝔮 (-y)
            * BSD_T1Shadow_Q 𝔮 y = 1 := by
          rw [mul_comm]
          exact hsum.symm
        exact eq_inv_of_mul_eq_one_left hmul
      refine ⟨Ψ⁻¹, Subgroup.inv_mem _ hΨ,
        Δ⁻¹, ?_, Subgroup.inv_mem _ hΔ⟩
      rw [map_inv, h, hT, mul_inv_rev, mul_comm]

/-- (a4) **(SQ-δ) with global factors**: if the
    restriction of `c.1` at `D` lies in the closure of
    the global Kummer generators at `D`, the (SQ-δ)
    factor `Ψ` at `𝔮` lies in the closure of the
    readout transfer classes at the same global
    points, with the same carried discrepancy `Δ` and
    the same standalone `δ(Φ c / Ψ) = Δ⁻¹`. -/
theorem BSD_signedSquare_global_Q (𝔮 : BSD_PlaceQ)
    (c : BSD_H1_contQ)
    (hglob : BSD_restrictionE2_Q
        (BSD_decompGroup_Q 𝔮.1) c.1
      ∈ AddSubgroup.closure (Set.range
        (BSD_kummerClass_Q (BSD_decompGroup_Q 𝔮.1)
          ∘ BSD_kummerDomain_of_global_Q
            (BSD_decompGroup_Q 𝔮.1)))) :
    ∃ Ψ : BSD_SchaeferSqClasses_Q,
      Ψ ∈ Subgroup.closure (Set.range
          (BSD_readoutTransferClass_Q 𝔮
            ∘ BSD_kummerDomain_of_global_Q
              (BSD_decompGroup_Q 𝔮.1)))
      ∧ ∃ Δ : BSD_H1Mu2Of_Q
          (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1),
        BSD_kummerDeltaOf_Q
            (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1)
            Ψ
          = BSD_T1Shadow_Q 𝔮
              (BSD_restrictionE2_Q
                (BSD_decompGroup_Q 𝔮.1) c.1) * Δ
        ∧ Δ ∈ Subgroup.closure
            (Set.range (BSD_discr_Q 𝔮))
        ∧ BSD_kummerDeltaOf_Q
            (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1)
            (Additive.toMul (BSD_comparison_Q c) / Ψ)
          = Δ⁻¹ := by
  obtain ⟨Ψ, hΨ, Δ, hΨΔ, hΔ⟩ :=
    BSD_signedSquare_global_of_mem_Q 𝔮 hglob
  refine ⟨Ψ, hΨ, Δ, hΨΔ, hΔ, ?_⟩
  rw [map_div, BSD_kummerDeltaOf_comparison_Q, hΨΔ,
    div_eq_mul_inv, mul_inv_rev,
    mul_comm (Δ⁻¹) _, ← mul_assoc, mul_inv_cancel,
    one_mul]

/-- (a5) **(SQ-δ) with global factors, class form**:
    a continuous class whose underlying class is a
    global Kummer combination has the global-factor
    (SQ-δ) at every place. -/
theorem BSD_signedSquare_of_global_Q (𝔮 : BSD_PlaceQ)
    (c : BSD_H1_contQ)
    (hcT : c.1 ∈ AddSubgroup.closure
      (Set.range BSD_kummerClassGlobal_Q)) :
    ∃ Ψ : BSD_SchaeferSqClasses_Q,
      Ψ ∈ Subgroup.closure (Set.range
          (BSD_readoutTransferClass_Q 𝔮
            ∘ BSD_kummerDomain_of_global_Q
              (BSD_decompGroup_Q 𝔮.1)))
      ∧ ∃ Δ : BSD_H1Mu2Of_Q
          (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1),
        BSD_kummerDeltaOf_Q
            (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1)
            Ψ
          = BSD_T1Shadow_Q 𝔮
              (BSD_restrictionE2_Q
                (BSD_decompGroup_Q 𝔮.1) c.1) * Δ
        ∧ Δ ∈ Subgroup.closure
            (Set.range (BSD_discr_Q 𝔮))
        ∧ BSD_kummerDeltaOf_Q
            (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1)
            (Additive.toMul (BSD_comparison_Q c) / Ψ)
          = Δ⁻¹ :=
  BSD_signedSquare_global_Q 𝔮 c
    (BSD_restrictionE2_global_transport_Q _ hcT)

end Towers.BSD
