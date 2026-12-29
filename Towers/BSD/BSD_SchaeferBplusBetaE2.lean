import Towers.BSD.BSD_SchaeferBplusG1
import Towers.BSD.BSD_SchaeferE2TransferEval
import Towers.BSD.BSD_SchaeferACoreSigned

namespace Towers.BSD

/-! # (B+-β-E2) restricted — Track 1 piece (c)

LANDING under David's T-MEP 2026-12-26 06:52 PST (cap
raised, Track 1 build approved in full).  Record:
READOUT-RECORD-2026-12-24 §J.7-CONT (Track 1 entry:
the restricted statements; the full-domain (B+-β)
forms stay FALSE and are never built).

## What is in this file

The E2 side of the restricted (B+-β): the E2 transfer
class is the single class `[f'(θ)]` (G4,
`BSD_E2_transfer_eval_Q`, landed `fe02628`), independent
of the place `𝔮` and of the point `P`.  That class is
the span class `SchaeferP ![1, 0, 0, 0, 1, 0, 1]`
(signature 81 of the Track 1 probe), via the exact
factorisation

  `f'(θ) = (−1) · π₁₁ᵦ · π₁₃ᵦ · w²`,
  `w = elt(16/13, 7/13, −1/26)`, `N(w) = 16`

(verified by exact rational arithmetic before
formalisation).  The pinned `Λ*` of the class is then
`e 1 = 0` by G1 (`BSD_LambdaStarPin_eq_coord_one_Q`,
landed `4193c74`).  No vanishing over any refuted
domain is asserted: the E2 readout's transfer is
evaluated, not restricted. -/

/-- The square root in the `f'(θ)` factorisation:
    `w = elt(16/13, 7/13, −1/26)`, of norm `16`. -/
noncomputable def BSD_fderiv_theta_w_Q : BSD_SchaeferL_Q :=
  BSD_SchaeferElt_Q (16 / 13) (7 / 13) (-1 / 26)

theorem BSD_fderiv_theta_w_norm_Q :
    Algebra.norm ℚ BSD_fderiv_theta_w_Q = 16 := by
  simp only [BSD_fderiv_theta_w_Q, BSD_SchaeferNorm_formula_Q]
  norm_num

theorem BSD_fderiv_theta_w_ne_zero_Q :
    BSD_fderiv_theta_w_Q ≠ 0 :=
  BSD_SchaeferNeZeroOfNorm_Q BSD_fderiv_theta_w_norm_Q
    (by norm_num)

/-- **The `f'(θ)` factorisation** in `L`:
    `f'(θ) = (−1) · π₁₁ᵦ · π₁₃ᵦ · w²` with `w` as above.
    Certificate computed by exact rational arithmetic
    (polynomial division by the cubic relation). -/
theorem BSD_fderiv_theta_factor_Q :
    (3 * BSD_SchaeferTheta_Q ^ 2 - 8 * BSD_SchaeferTheta_Q
        - 16 : BSD_SchaeferL_Q)
      = (-1) * BSD_SchaeferPi11b_Q * BSD_SchaeferPi13b_Q
        * BSD_fderiv_theta_w_Q * BSD_fderiv_theta_w_Q := by
  simp only [BSD_fderiv_theta_w_Q, BSD_SchaeferPi11b_Q,
    BSD_SchaeferPi13b_Q, BSD_SchaeferElt_Q, map_div₀,
    map_neg, map_one, map_zero, map_ofNat]
  linear_combination
    (((211 / 2197 : BSD_SchaeferL_Q)
      + (197 / 4394 : BSD_SchaeferL_Q) * BSD_SchaeferTheta_Q
      - (54 / 2197 : BSD_SchaeferL_Q)
        * BSD_SchaeferTheta_Q ^ 2
      + (97 / 35152 : BSD_SchaeferL_Q)
        * BSD_SchaeferTheta_Q ^ 3
      - (3 / 35152 : BSD_SchaeferL_Q)
        * BSD_SchaeferTheta_Q ^ 4)
      * BSD_SchaeferTheta_rel_Q)

/-- The span class of signature `81`, expanded:
    `SchaeferP ![1, 0, 0, 0, 1, 0, 1]` is the product of
    the basis classes at coordinates `0`, `4`, `6`. -/
theorem BSD_SchaeferP_e81_Q :
    BSD_SchaeferP_Q ![1, 0, 0, 0, 1, 0, 1]
      = BSD_SchaeferClassOf_Q (-1)
        * BSD_SchaeferClassOf_Q BSD_SchaeferPi11bUnit_Q
        * BSD_SchaeferClassOf_Q BSD_SchaeferPi13bUnit_Q := by
  have he : (![1, 0, 0, 0, 1, 0, 1] : Fin 7 → ZMod 2)
      = Pi.single 0 1 + Pi.single 4 1 + Pi.single 6 1 := by
    funext i
    fin_cases i <;> simp [Fin.isValue]
  rw [he, BSD_SchaeferP_add_Q, BSD_SchaeferP_add_Q,
    BSD_SchaeferP_single_Q, BSD_SchaeferP_single_Q,
    BSD_SchaeferP_single_Q]
  simp [BSD_SchaeferU_Q]

/-- **The E2 transfer class**: `[f'(θ)]` is the span
    class of signature `81`. -/
theorem BSD_fderiv_theta_class_Q :
    BSD_SchaeferClassOf_Q (Units.mk0
        (3 * BSD_SchaeferTheta_Q ^ 2
          - 8 * BSD_SchaeferTheta_Q - 16)
        BSD_fderiv_theta_ne_zero_Q)
      = BSD_SchaeferP_Q ![1, 0, 0, 0, 1, 0, 1] := by
  rw [BSD_SchaeferP_e81_Q]
  have hU : Units.mk0
        (3 * BSD_SchaeferTheta_Q ^ 2
          - 8 * BSD_SchaeferTheta_Q - 16)
        BSD_fderiv_theta_ne_zero_Q
      = ((-1) * BSD_SchaeferPi11bUnit_Q
          * BSD_SchaeferPi13bUnit_Q)
        * (Units.mk0 BSD_fderiv_theta_w_Q
            BSD_fderiv_theta_w_ne_zero_Q
          * Units.mk0 BSD_fderiv_theta_w_Q
            BSD_fderiv_theta_w_ne_zero_Q) := by
    apply Units.ext
    simp only [Units.val_mul, Units.val_neg, Units.val_one,
      Units.val_mk0, BSD_SchaeferPi11bUnit_Q,
      BSD_SchaeferPi13bUnit_Q, BSD_SchaeferUnitOf_Q]
    rw [BSD_fderiv_theta_factor_Q]
    ring
  have hsq : BSD_SchaeferClassOf_Q
        (Units.mk0 BSD_fderiv_theta_w_Q
            BSD_fderiv_theta_w_ne_zero_Q
          * Units.mk0 BSD_fderiv_theta_w_Q
            BSD_fderiv_theta_w_ne_zero_Q) = 1 :=
    (BSD_SchaeferClassOf_eq_one_Q _).mpr
      ⟨Units.mk0 BSD_fderiv_theta_w_Q
          BSD_fderiv_theta_w_ne_zero_Q, rfl⟩
  have hmul : ∀ a b : BSD_SchaeferL_Qˣ,
      BSD_SchaeferClassOf_Q (a * b)
        = BSD_SchaeferClassOf_Q a
          * BSD_SchaeferClassOf_Q b :=
    fun a b => map_mul (QuotientGroup.mk' _) a b
  rw [hU, hmul, hsq, mul_one, hmul, hmul]

open Classical in
/-- **(B+-β-E2), restricted form** (Track 1 piece (c)):
    the pinned `Λ*` of the E2 transfer class vanishes.
    The E2 transfer is the single class `[f'(θ)]` at
    every place and every 2-torsion point (G4), so no
    place hypothesis is consumed. -/
theorem BSD_Bplus_beta_E2_restricted_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP : P ≠ 0) (hP2 : 2 • P.1 = 0) :
    BSD_LambdaStarPin_Q (BSD_SchaeferClassOf_Q
      (BSD_transferComp_Q 𝔮
        (BSD_readoutCompUnitLocalE2_Q 𝔮 P hP hP2))) = 0 := by
  rw [BSD_E2_transfer_eval_Q, BSD_fderiv_theta_class_Q,
    BSD_LambdaStarPin_eq_coord_one_Q]
  decide

/-- The pinned `Λ*` of the trivial class vanishes
    (the `P = 0` factor of the readout transfer class). -/
theorem BSD_LambdaStarPin_one_Q :
    BSD_LambdaStarPin_Q 1 = 0 := by
  have h : (1 : BSD_SchaeferSqClasses_Q)
      = BSD_SchaeferP_Q 0 := (BSD_SchaeferP_zero_Q).symm
  rw [h, BSD_LambdaStarPin_eq_coord_one_Q]
  rfl

open Classical in
/-- **(B+-β-E2) in readout-transfer-class form**: at a
    2-torsion local point the `Λ*` of the transfer
    factor vanishes (the kernel-facing shape). -/
theorem BSD_Bplus_beta_E2_rtc_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP : P ≠ 0) (hP2 : 2 • P.1 = 0) :
    BSD_LambdaStarPin_Q
      (BSD_readoutTransferClass_Q 𝔮 P) = 0 := by
  unfold BSD_readoutTransferClass_Q
  rw [dite_eq_right hP, dite_eq_left hP2]
  exact BSD_Bplus_beta_E2_restricted_Q 𝔮 P hP hP2

end Towers.BSD
