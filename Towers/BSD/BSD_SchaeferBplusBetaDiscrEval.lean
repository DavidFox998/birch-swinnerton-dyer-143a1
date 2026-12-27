import Towers.BSD.BSD_SchaeferBplusBetaE2

/-!
# (d) BUILD, Module B — `BSD_SchaeferBplusBetaDiscrEval`

Per-factor evaluation of the signed criteria inputs over a
local decomposition (DESIGN-D3-RECORD-2026-12-26 §4,
component B).  This first landing is the **E2 sector**:
DESIGN-D2-RECORD-2026-12-26 §2 Parts 1–3, consumed exact.

* (E2-δ) `BSD_discr_E2_Q`: at a 2-torsion local factor the
  discrepancy `discr_𝔮(P)` is the `Fix ⊓ D` Kummer class of
  `[f'(θ)]` against the T1-shadow of the factor's own
  Kummer class.  No hypothesis consumed.
* (E2-N′) `BSD_kummerDeltaOf_fderiv_Q`: the numerator
  `δ_{Fix⊓D}([f'(θ)])` in factorised form, through
  (c)'s `[f'(θ)] = SchaeferP ![1,0,0,0,1,0,1]` and the
  e81 expansion.  NOTE (design deviation, banked in
  BUILD-D-RECORD-2026-12-26): D2's (E2-N) as stated asks
  for `c₈₁ : BSD_H1_contQ` with `Φ c₈₁ = [f'(θ)]`; no such
  class exists — every `Φ`-image lies in `ker NormSq`
  (`BSD_comparison_mem_kerN_Q`) while
  `NormSq [f'(θ)] = [11] ≠ 1` ((E2-NS) below).  The
  factorised form here is the consumable content of the
  numerator evaluation: `δ` of the fixed span class
  `[f'(θ)]` through its three explicit factors.
* (E2-NS) `BSD_NormSq_fderiv_Q`: `NormSq [f'(θ)]` is the
  rational square class of `11` (`N(f'(θ)) = 475904
  = 2⁸·11·13²`, measured in D2 §5).
-/

namespace Towers.BSD

open Classical in
/-- (E2-δ) **Through-transfer form** (DESIGN-D2 §2,
    Part 1): at a 2-torsion local factor `P`, the
    discrepancy factor is the `Fix ⊓ D` Kummer class of
    `[f'(θ)]` times the inverse T1-shadow of `P`'s own
    Kummer class.  Definitional unfold of `BSD_discr_Q`,
    the unified readout's E2 branch (G4,
    `BSD_E2_transfer_eval_Q`), and (D7)
    (`BSD_kummerDeltaInv_T1Shadow_Q`) for the
    denominator. -/
theorem BSD_discr_E2_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP : P ≠ 0) (hP2 : 2 • P.1 = 0) :
    BSD_discr_Q 𝔮 P
      = BSD_kummerDeltaOf_Q
          (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1)
          (BSD_SchaeferClassOf_Q (Units.mk0
            (3 * BSD_SchaeferTheta_Q ^ 2
              - 8 * BSD_SchaeferTheta_Q - 16)
            BSD_fderiv_theta_ne_zero_Q))
        * (BSD_T1Shadow_Q 𝔮
            (BSD_kummerClass_Q _ P))⁻¹ := by
  have hrtc : BSD_readoutTransferClass_Q 𝔮 P
      = BSD_SchaeferClassOf_Q (Units.mk0
          (3 * BSD_SchaeferTheta_Q ^ 2
            - 8 * BSD_SchaeferTheta_Q - 16)
          BSD_fderiv_theta_ne_zero_Q) := by
    unfold BSD_readoutTransferClass_Q
    rw [dif_neg hP, dif_pos hP2]
    exact BSD_E2_transfer_eval_Q 𝔮 P hP hP2
  unfold BSD_discr_Q
  rw [hrtc, BSD_kummerDeltaInv_T1Shadow_Q]

/-- (E2-N′) **Numerator evaluation, factorised form**
    (DESIGN-D2 §2 Part 2, in the form that exists — see
    the module header for the `c₈₁` obstruction): the
    `Fix ⊓ D` Kummer class of `[f'(θ)]` is the product of
    the Kummer classes of its three explicit factors
    `[-1]`, `[π₁₁ᵦ]`, `[π₁₃ᵦ]`, by (c)'s
    `BSD_fderiv_theta_class_Q` and the e81 expansion
    `BSD_SchaeferP_e81_Q`; `δ` is a homomorphism. -/
theorem BSD_kummerDeltaOf_fderiv_Q (𝔮 : BSD_PlaceQ) :
    BSD_kummerDeltaOf_Q
        (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1)
        (BSD_SchaeferClassOf_Q (Units.mk0
          (3 * BSD_SchaeferTheta_Q ^ 2
            - 8 * BSD_SchaeferTheta_Q - 16)
          BSD_fderiv_theta_ne_zero_Q))
      = BSD_kummerDeltaOf_Q
            (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1)
            (BSD_SchaeferClassOf_Q (-1))
        * BSD_kummerDeltaOf_Q
            (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1)
            (BSD_SchaeferClassOf_Q
              BSD_SchaeferPi11bUnit_Q)
        * BSD_kummerDeltaOf_Q
            (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1)
            (BSD_SchaeferClassOf_Q
              BSD_SchaeferPi13bUnit_Q) := by
  rw [BSD_fderiv_theta_class_Q, BSD_SchaeferP_e81_Q,
    map_mul, map_mul]

/-- The norm of `f'(θ) = 3θ² − 8θ − 16`, by the landed
    norm formula at `elt(−16, −8, 3)`: `475904
    = 2⁸·11·13²` (D2 §5, measured). -/
theorem BSD_norm_fderiv_theta_Q :
    Algebra.norm ℚ
        (3 * BSD_SchaeferTheta_Q ^ 2
          - 8 * BSD_SchaeferTheta_Q - 16)
      = 475904 := by
  have hElt : (3 * BSD_SchaeferTheta_Q ^ 2
        - 8 * BSD_SchaeferTheta_Q - 16)
      = BSD_SchaeferElt_Q (-16) (-8) 3 := by
    simp [BSD_SchaeferElt_Q]
    ring
  rw [hElt, BSD_SchaeferNorm_formula_Q]
  norm_num

/-- (E2-NS) **NormSq evaluation** (DESIGN-D2 §2,
    Part 3): `NormSq [f'(θ)]` is the rational square
    class of `11`.  By `BSD_SchaeferNormSq_mk_Q` the
    descended norm is the class of the unit norm
    `475904 = 11 · 208²`. -/
theorem BSD_NormSq_fderiv_Q :
    BSD_SchaeferNormSq_Q
        (BSD_SchaeferClassOf_Q (Units.mk0
          (3 * BSD_SchaeferTheta_Q ^ 2
            - 8 * BSD_SchaeferTheta_Q - 16)
          BSD_fderiv_theta_ne_zero_Q))
      = QuotientGroup.mk
          (Units.mk0 (11 : ℚ) (by norm_num)) := by
  have hNU : BSD_SchaeferNormUnit_Q (Units.mk0
        (3 * BSD_SchaeferTheta_Q ^ 2
          - 8 * BSD_SchaeferTheta_Q - 16)
        BSD_fderiv_theta_ne_zero_Q)
      = Units.mk0 (475904 : ℚ) (by norm_num) := by
    apply Units.ext
    rw [BSD_SchaeferNormUnit_apply_Q]
    simp only [Units.val_mk0]
    exact BSD_norm_fderiv_theta_Q
  rw [BSD_SchaeferNormSq_mk_Q, hNU, QuotientGroup.eq,
    BSD_SchaeferSqSubRat_mem_Q]
  refine ⟨Units.mk0 (1 / 208 : ℚ) (by norm_num), ?_⟩
  apply Units.ext
  simp only [Units.val_mul, Units.val_inv_eq_inv_val,
    Units.val_mk0]
  norm_num

end Towers.BSD
