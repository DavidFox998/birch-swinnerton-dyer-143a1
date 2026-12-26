import Towers.BSD.BSD_SchaeferRestrictionInterface
import Towers.BSD.BSD_SchaeferBplusBetaE2
import Towers.BSD.BSD_SchaeferSUnitGen

namespace Towers.BSD

/-! # Track 1 piece (b): restricted (B+-β) for
    global points

LANDING under David's T-MEP 2026-12-26 06:52 PST (cap
raised, Track 1 build approved in full).  Record:
READOUT-RECORD-2026-12-24 §J.7-CONT (Track 1 entry:
the restricted statements; the full-domain (B+-β)
forms stay FALSE and are never built).

## What is in this file

The restricted (B+-β) for global (rational) points,
in two forms.  The kernel-facing uniform form:
`Λ*_pin` of the readout transfer class at a
restricted global point vanishes (b3), assembled from
the `P₀ = 0` case (`Λ*(1) = 0`), the E2 case
(piece (c), hypothesis-free) and the generic case.
The generic case is `Λ*_pin (δ_alg P₀) = 0` (b1),
proved here under `BSD_SchaeferSUnitGen_Q` carried as
a hypothesis argument (the house rule for SUnitGen
consumers; γ-red itself takes `hS` as its first
argument and the B-L5 end state supplies it):
`δ_alg P₀ ∈ LC-I` (`BSD_deltaAlg_mem_localCondAlg_Q`),
the LC-I row `![0, 1, 0, 0, 0, 0, 0]` is `e 1 = 0`,
and G1 turns coordinates into `Λ*_pin`.  The
hypothesis-free form of (b) — the legPin formula's
M-side sum evaluation at `[M : L] = 1` (orbit pairing
trivial, descent identity at the distinguished prime,
§J.5 M4) — remains the named open remnant of this
piece; nothing here asserts it. -/

/-- (b1) **`Λ*_pin (δ_alg P₀) = 0` under SUnitGen**
    (hypothesis argument, house rule): the class lies
    in LC-I, whose row `![0, 1, 0, 0, 0, 0, 0]` is the
    `e 1` coordinate, and G1 evaluates `Λ*_pin` on the
    span as `e 1`. -/
theorem BSD_LambdaStarPin_deltaAlg_Q
    (hS : BSD_SchaeferSUnitGen_Q)
    (P₀ : BSD_kummerDomain_Q ⊤) :
    BSD_LambdaStarPin_Q
      (Additive.toMul (BSD_deltaAlg_Q P₀)) = 0 := by
  by_cases hP : P₀ = 0
  · subst hP
    have h0 : BSD_deltaAlg_Q 0 = 0 := by
      simp [BSD_deltaAlg_Q, BSD_deltaAlgUnit_Q,
        BSD_classOf_one_Q]
    rw [h0]
    show BSD_LambdaStarPin_Q 1 = 0
    exact BSD_LambdaStarPin_one_Q
  · obtain ⟨e, hrows, he⟩ :=
      (BSD_mem_localCondAlg_Q _).mp
        (BSD_deltaAlg_mem_localCondAlg_Q hS P₀ hP)
    have he' : BSD_SchaeferP_Q e
        = Additive.toMul (BSD_deltaAlg_Q P₀) := by
      have h2 : BSD_SchaeferCoordHom_Q e
          = Additive.ofMul (BSD_SchaeferP_Q e) := rfl
      rw [h2] at he
      calc BSD_SchaeferP_Q e
          = Additive.toMul (BSD_SchaeferCoordHom_Q e) :=
            rfl
        _ = Additive.toMul (BSD_deltaAlg_Q P₀) :=
            congrArg Additive.toMul he
    have hrow : BSD_SchaeferDot_Q ![0, 1, 0, 0, 0, 0, 0] e
        = 0 := hrows _ (by simp [BSD_SchaeferLocalRows_Q])
    have he1 : e 1 = 0 := by
      have hd : BSD_SchaeferDot_Q ![0, 1, 0, 0, 0, 0, 0] e
          = e 1 := by
        simp [BSD_SchaeferDot_Q, Fin.sum_univ_seven]
      rw [hd] at hrow
      exact hrow
    rw [← he', BSD_LambdaStarPin_eq_coord_one_Q]
    exact he1

open Classical in
/-- (b2) **(B+-β), restricted to global points**
    (generic readout), under SUnitGen carried as a
    hypothesis argument: the pinned `Λ*` of the
    transfer of the local readout at a restricted
    global point vanishes.  The place hypothesis of
    the scratch form is carried verbatim; it is not
    consumed — the restriction that carries the truth
    is the global point. -/
theorem BSD_Bplus_beta_restricted_Q
    (hS : BSD_SchaeferSUnitGen_Q) (𝔮 : BSD_PlaceQ)
    (h𝔮 : BSD_contractToL_Q 𝔮
        = Ideal.span {BSD_SchaeferPi11aO_Q}
      ∨ BSD_contractToL_Q 𝔮
        = Ideal.span {BSD_SchaeferPi13aO_Q})
    (P₀ : BSD_kummerDomain_Q ⊤)
    (hP : P₀ ≠ 0) (hP2 : 2 • P₀.1 ≠ 0) :
    BSD_LambdaStarPin_Q (BSD_SchaeferClassOf_Q
      (BSD_transferComp_Q 𝔮
        (BSD_readoutCompUnitLocal_Q 𝔮
          (BSD_kummerDomain_of_global_Q
            (BSD_decompGroup_Q 𝔮.1) P₀)
          (BSD_kummerDomain_of_global_Q_val _ _
            ▸ hP2)))) = 0 := by
  have hread : BSD_readoutCompUnitLocal_Q 𝔮
        (BSD_kummerDomain_of_global_Q
          (BSD_decompGroup_Q 𝔮.1) P₀)
        (BSD_kummerDomain_of_global_Q_val _ _
          ▸ hP2)
      = BSD_readoutCompUnit_Q 𝔮 P₀ :=
    BSD_readoutCompUnitLocal_of_global_Q 𝔮 P₀ hP2
  rw [hread]
  have h := congrArg Additive.toMul
    (BSD_transferComp_readout_Q 𝔮 P₀)
  have h2 : BSD_SchaeferClassOf_Q
      (BSD_transferComp_Q 𝔮 (BSD_readoutCompUnit_Q 𝔮 P₀))
      = Additive.toMul (BSD_deltaAlg_Q P₀) := h
  rw [h2]
  exact BSD_LambdaStarPin_deltaAlg_Q hS P₀

open Classical in
/-- (b3) **(B+-β) in readout-transfer-class form,
    uniform over global points**, under SUnitGen:
    at every restricted global point — zero, E2, or
    generic — the pinned `Λ*` of the transfer factor
    vanishes.  This is the kernel-facing shape the
    (SQ-δ) strengthening (a4) feeds. -/
theorem BSD_Bplus_beta_rtc_restricted_Q
    (hS : BSD_SchaeferSUnitGen_Q) (𝔮 : BSD_PlaceQ)
    (P₀ : BSD_kummerDomain_Q ⊤) :
    BSD_LambdaStarPin_Q
      (BSD_readoutTransferClass_Q 𝔮
        (BSD_kummerDomain_of_global_Q
          (BSD_decompGroup_Q 𝔮.1) P₀)) = 0 := by
  by_cases hP : P₀ = 0
  · subst hP
    rw [BSD_kummerDomain_of_global_Q_zero]
    unfold BSD_readoutTransferClass_Q
    rw [dite_eq_left rfl]
    exact BSD_LambdaStarPin_one_Q
  · by_cases hP2 : 2 • P₀.1 = 0
    · have hne : BSD_kummerDomain_of_global_Q
            (BSD_decompGroup_Q 𝔮.1) P₀ ≠ 0 := by
        intro h
        apply hP
        apply Subtype.ext
        have h1 := congrArg
          (fun P : BSD_kummerDomain_Q
              (BSD_decompGroup_Q 𝔮.1) => P.1) h
        rw [BSD_kummerDomain_of_global_Q_val] at h1
        rw [h1]
        rfl
      have hP2' : 2 • (BSD_kummerDomain_of_global_Q
            (BSD_decompGroup_Q 𝔮.1) P₀).1 = 0 :=
        BSD_kummerDomain_of_global_Q_val _ _ ▸ hP2
      exact BSD_Bplus_beta_E2_rtc_Q 𝔮 _ hne hP2'
    · rw [BSD_readoutTransferClass_of_global_generic_Q
        𝔮 P₀ hP hP2]
      exact BSD_LambdaStarPin_deltaAlg_Q hS P₀

end Towers.BSD
