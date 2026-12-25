/- BSD_SchaeferG2Node.lean — G2 brick, 11a part: the
   I₁/node package at `𝔭₁₁ₐ` (READOUT-RECORD §J.7-CONT,
   (G2-node)). The consumer is the (B+) par row
   `BSD_Bplus_par_Q` at a place `𝔮` contracting to
   `span {π₁₁ₐO}`: via (c)
   (`BSD_transferComp_parity_normSum_Q`) it is the
   evenness of the (c) norm sum at `𝔭₁₁ₐ`. The local
   package: (n1) `E` mod `11` is singular exactly at
   `(1, 5)`, a nonsplit node with tangent cone
   `Y² = 2X²` (`2` a nonsquare in `F₁₁`); (n2) the
   uniformizer element `θ − 4` at the ramified sibling
   prime `𝔭₁₁ᵦ` has normalized valuation `1` (odd), via
   the exact factorization `θ − 4 = ε² · π₂⁴ · π₁₁ᵦ`;
   (n3) no `D(𝔮₁₁ₐ)`-fixed local point reduces to the
   node — the residue-field input excluding the
   odd-valuation branch at the ramified primes above
   `𝔭₁₁ₐ` (banked separately; see the record).

   Model-internal. No finiteness / Sel² = 0 / Ш[2] = 0
   claim. (hγ) is untouched by this module. -/

import Towers.BSD.BSD_SchaeferSUnitGen
import Towers.BSD.BSD_SchaeferSUnitPrimes
import Towers.BSD.BSD_SchaeferTransferParity
import Towers.BSD.BSD_SchaeferResidueField

namespace Towers.BSD

open scoped NumberField

/-! ## (n1) The `F₁₁` geometry of `E` mod `11`

`E = BSD_E143` has affine equation `y² + y = x³ − x² − x − 2`;
mod `11` (where `Δ = −1859 = −11 · 13²`) it is a nodal
cubic. All statements are finite checks over `ZMod 11`. -/

/-- (n1) The singular locus of `E` mod `11` is exactly
    the point `(1, 5)`: a point of the affine curve over
    `F₁₁` at which both partial derivatives vanish is
    `(1, 5)`. -/
theorem BSD_E11_singular_unique_Q (x y : ZMod 11)
    (hcurve : y ^ 2 + y = x ^ 3 - x ^ 2 - x - 2)
    (hdy : 2 * y + 1 = 0) (hdx : -3 * x ^ 2 + 2 * x + 1 = 0) :
    x = 1 ∧ y = 5 := by
  revert x y
  decide

/-- (n1) The tangent cone at the node `(1, 5)`: with
    `X = x − 1`, `Y = y − 5` the shifted equation over
    `F₁₁` is `Y² = 2X² + X³`, whose degree-`2` part is
    the cone `Y² = 2X²`. -/
theorem BSD_E11_tangent_cone_Q (X Y : ZMod 11) :
    (Y + 5) ^ 2 + (Y + 5) = (X + 1) ^ 3 - (X + 1) ^ 2 - (X + 1) - 2
      ↔ Y ^ 2 = 2 * X ^ 2 + X ^ 3 := by
  revert X Y
  decide

/-- (n1) `2` is a nonsquare in `F₁₁`: the node at
    `(1, 5)` is nonsplit (Kodaira type `I₁`, nonsplit
    multiplicative reduction at `11`). -/
theorem BSD_E11_two_not_isSquare_Q :
    ¬ IsSquare (2 : ZMod 11) := by
  decide

/-- (n1) The horizontal-tangent fiber of `E` mod `11`:
    a point of the curve with `2y + 1 = 0` has
    `y = 5` and `x ∈ {1, 10}` — the node `(1, 5)`
    (double root of `x³ − x² − x + 1 = (x−1)²(x+1)`)
    and the `F₁₁`-rational `2`-torsion point `(10, 5)`. -/
theorem BSD_E11_horizontal_fiber_Q (x y : ZMod 11)
    (hcurve : y ^ 2 + y = x ^ 3 - x ^ 2 - x - 2)
    (hdy : 2 * y + 1 = 0) :
    (x = 1 ∨ x = 10) ∧ y = 5 := by
  revert x y
  decide


/-! ## (n2) The factorization of `θ − 4`

`θ − 4 = ε² · π₂⁴ · π₁₁ᵦ` in `L` (exact; the quotient
certificates against the cubic relation are small).
Hence at the ramified sibling prime `𝔭₁₁ᵦ` the element
`θ − 4` is a uniformizer: normalized valuation `1`,
odd — the banked (n2). At `𝔭₁₁ₐ` it is a unit. -/

/-- `ε²` in `Elt` coordinates. -/
theorem BSD_eps_sq_elt_Q : BSD_SchaeferEps_Q ^ 2
    = BSD_SchaeferElt_Q (-11 / 13) (-4 / 13) (3 / 52) := by
  simp only [BSD_SchaeferEps_Q, BSD_SchaeferElt_Q, map_div₀,
    map_neg, map_one, map_ofNat]
  linear_combination ((-3 / 338 + BSD_SchaeferTheta_Q / 2704 :
    BSD_SchaeferL_Q)) * BSD_SchaeferTheta_rel_Q

/-- `π₂²` in `Elt` coordinates. -/
theorem BSD_pi2_sq_elt_Q : BSD_SchaeferPi2_Q ^ 2
    = BSD_SchaeferElt_Q (-8 / 13) (3 / 13) (1 / 52) := by
  simp only [BSD_SchaeferPi2_Q, BSD_SchaeferElt_Q, map_div₀,
    map_neg, map_one, map_ofNat]
  linear_combination ((-3 / 338 + BSD_SchaeferTheta_Q / 2704 :
    BSD_SchaeferL_Q)) * BSD_SchaeferTheta_rel_Q

/-- `π₂⁴` in `Elt` coordinates, as `(π₂²)²`. -/
theorem BSD_pi2_pow4_elt_Q : BSD_SchaeferPi2_Q ^ 4
    = BSD_SchaeferElt_Q (20 / 13) (-1 / 13) (1 / 13) := by
  have h2 : BSD_SchaeferPi2_Q ^ 4
      = (BSD_SchaeferPi2_Q ^ 2) ^ 2 := by ring
  rw [h2, BSD_pi2_sq_elt_Q]
  simp only [BSD_SchaeferElt_Q, map_div₀, map_neg, map_one,
    map_ofNat]
  linear_combination ((7 / 676 + BSD_SchaeferTheta_Q / 2704 :
    BSD_SchaeferL_Q)) * BSD_SchaeferTheta_rel_Q

/-- `ε² · π₂⁴` in `Elt` coordinates. -/
theorem BSD_eps_sq_mul_pi2_pow4_elt_Q :
    BSD_SchaeferElt_Q (-11 / 13) (-4 / 13) (3 / 52)
      * BSD_SchaeferElt_Q (20 / 13) (-1 / 13) (1 / 13)
    = BSD_SchaeferElt_Q (-32 / 13) (-1 / 13) (1 / 13) := by
  simp only [BSD_SchaeferElt_Q, map_div₀, map_neg, map_one,
    map_ofNat]
  linear_combination ((-7 / 676
    + 3 * BSD_SchaeferTheta_Q / 676 :
    BSD_SchaeferL_Q)) * BSD_SchaeferTheta_rel_Q

/-- `(ε² · π₂⁴) · π₁₁ᵦ = θ − 4` in `L`. -/
theorem BSD_elt_mul_pi11b_Q :
    BSD_SchaeferElt_Q (-32 / 13) (-1 / 13) (1 / 13)
      * BSD_SchaeferPi11b_Q
    = BSD_SchaeferTheta_Q - 4 := by
  simp only [BSD_SchaeferPi11b_Q, BSD_SchaeferElt_Q, map_div₀,
    map_neg, map_one, map_ofNat]
  linear_combination ((-7 / 676
    + 3 * BSD_SchaeferTheta_Q / 676 :
    BSD_SchaeferL_Q)) * BSD_SchaeferTheta_rel_Q

/-- **The exact factorization of `θ − 4` in `L`**:
    `θ − 4 = ε² · π₂⁴ · π₁₁ᵦ`. (Norms: `176 = 1 · 16 · 11`.) -/
theorem BSD_theta_sub_four_factor_Q :
    BSD_SchaeferTheta_Q - 4
      = BSD_SchaeferEps_Q ^ 2
        * (BSD_SchaeferPi2_Q ^ 4 * BSD_SchaeferPi11b_Q) := by
  rw [BSD_eps_sq_elt_Q, BSD_pi2_pow4_elt_Q, ← mul_assoc,
    BSD_eps_sq_mul_pi2_pow4_elt_Q, BSD_elt_mul_pi11b_Q]

/-- `θ − 4 ≠ 0` in `L`. -/
theorem BSD_theta_sub_four_ne_zero_Q :
    BSD_SchaeferTheta_Q - 4 ≠ 0 := by
  rw [BSD_theta_sub_four_factor_Q]
  exact mul_ne_zero
    (pow_ne_zero 2 (BSD_SchaeferNeZeroOfNorm_Q
      BSD_SchaeferNorm_eps_Q (by norm_num)))
    (mul_ne_zero
      (pow_ne_zero 4 (BSD_SchaeferNeZeroOfNorm_Q
        BSD_SchaeferNorm_pi2_Q (by norm_num)))
      (BSD_SchaeferNeZeroOfNorm_Q BSD_SchaeferNorm_pi11b_Q
        (by norm_num)))

/-- **The exact factorization of `θ − 4` in `𝓞_L`**:
    `θ − 4 = ε² · π₂⁴ · π₁₁ᵦ` as integral elements. -/
theorem BSD_thetaO_sub_four_factor_Q :
    BSD_SchaeferThetaO_Q - 4
      = BSD_SchaeferEpsO_Q ^ 2
        * (BSD_SchaeferPi2O_Q ^ 4 * BSD_SchaeferPi11bO_Q) := by
  apply Subtype.ext
  show (BSD_SchaeferTheta_Q - 4 : BSD_SchaeferL_Q)
    = BSD_SchaeferEps_Q ^ 2
      * (BSD_SchaeferPi2_Q ^ 4 * BSD_SchaeferPi11b_Q)
  exact BSD_theta_sub_four_factor_Q


/-- The prime above `2` differs from the prime above
    `11` at `π₁₁ᵦ`. -/
theorem BSD_span_pi2O_ne_span_pi11bO_Q :
    Ideal.span {BSD_SchaeferPi2O_Q}
      ≠ Ideal.span {BSD_SchaeferPi11bO_Q} := by
  intro h
  have hmem : BSD_SchaeferPi2O_Q
      ∈ Ideal.span {BSD_SchaeferPi11bO_Q} := by
    rw [← h]; exact Ideal.mem_span_singleton_self _
  exact BSD_SchaeferPi2O_not_mem_pi11bO_Q hmem

/-- The prime above `2` differs from `𝔭₁₁ₐ`. -/
theorem BSD_span_pi2O_ne_span_pi11aO_Q :
    Ideal.span {BSD_SchaeferPi2O_Q}
      ≠ Ideal.span {BSD_SchaeferPi11aO_Q} := by
  intro h
  have hmem : BSD_SchaeferPi2O_Q
      ∈ Ideal.span {BSD_SchaeferPi11aO_Q} := by
    rw [← h]; exact Ideal.mem_span_singleton_self _
  exact BSD_SchaeferPi2O_not_mem_pi11aO_Q hmem

/-- The ramified prime above `11` differs from
    `𝔭₁₁ₐ`. -/
theorem BSD_span_pi11bO_ne_span_pi11aO_Q :
    Ideal.span {BSD_SchaeferPi11bO_Q}
      ≠ Ideal.span {BSD_SchaeferPi11aO_Q} := by
  intro h
  have hmem : BSD_SchaeferPi11aO_Q
      ∈ Ideal.span {BSD_SchaeferPi11bO_Q} := by
    have hself := Ideal.mem_span_singleton_self
      BSD_SchaeferPi11aO_Q
    rw [← h] at hself
    exact hself
  exact BSD_SchaeferPi11aO_not_mem_pi11bO_Q hmem

/-- **Factorization of `(θ − 4)`**:
    `(θ − 4) = 𝔭₂⁴ · 𝔭₁₁ᵦ` as ideals — the only prime
    above `11` dividing `θ − 4` is the ramified
    `𝔭₁₁ᵦ`, to the first power. -/
theorem BSD_factorization_thetaO_sub_four_Q :
    factorization (Ideal.span {BSD_SchaeferThetaO_Q - 4})
      = 4 • Finsupp.single (Ideal.span {BSD_SchaeferPi2O_Q}) 1
        + Finsupp.single (Ideal.span {BSD_SchaeferPi11bO_Q}) 1 := by
  have hspan : Ideal.span {BSD_SchaeferThetaO_Q - 4}
      = (Ideal.span {BSD_SchaeferPi2O_Q}) ^ 4
        * Ideal.span {BSD_SchaeferPi11bO_Q} := by
    calc Ideal.span {BSD_SchaeferThetaO_Q - 4}
        = Ideal.span {BSD_SchaeferEpsO_Q ^ 2
            * (BSD_SchaeferPi2O_Q ^ 4
              * BSD_SchaeferPi11bO_Q)} := by
          rw [BSD_thetaO_sub_four_factor_Q]
      _ = Ideal.span {BSD_SchaeferEpsO_Q ^ 2}
            * (Ideal.span {BSD_SchaeferPi2O_Q ^ 4}
              * Ideal.span {BSD_SchaeferPi11bO_Q}) := by
          rw [Ideal.span_singleton_mul_span_singleton,
            Ideal.span_singleton_mul_span_singleton]
      _ = (Ideal.span {BSD_SchaeferPi2O_Q}) ^ 4
            * Ideal.span {BSD_SchaeferPi11bO_Q} := by
          rw [← Ideal.span_singleton_pow,
            ← Ideal.span_singleton_pow,
            BSD_SchaeferEpsO_span_top_Q, pow_two,
            Ideal.top_mul, Ideal.top_mul]
  have hne1 : ((Ideal.span {BSD_SchaeferPi2O_Q}) ^ 4 :
      Ideal BSD_SchaeferOL_Q) ≠ 0 :=
    pow_ne_zero 4 (fun h => BSD_SchaeferPi2O_ne_zero_Q
      (Ideal.span_singleton_eq_bot.mp h))
  have hne2 : (Ideal.span {BSD_SchaeferPi11bO_Q} :
      Ideal BSD_SchaeferOL_Q) ≠ 0 :=
    fun h => BSD_SchaeferPi11bO_ne_zero_Q
      (Ideal.span_singleton_eq_bot.mp h)
  rw [hspan, factorization_mul hne1 hne2, factorization_pow,
    BSD_SchaeferFactorization_pi2O_Q,
    BSD_SchaeferFactorization_pi11bO_Q]

/-- The factorization of the unit ideal is empty. -/
theorem BSD_factorization_span_one_Q :
    factorization (Ideal.span {(1 : BSD_SchaeferOL_Q)}) = 0 := by
  rw [Ideal.span_singleton_eq_top.mpr isUnit_one,
    ← Ideal.one_eq_top]
  exact factorization_one

/-- **(n2), valuation form**: the normalized
    `𝔭₁₁ᵦ`-adic valuation of `θ − 4` is `1` — `θ − 4`
    is a uniformizer at the ramified sibling prime
    (the `M₁₁ = ℚ₁₁(√-11)` valuation of `θ − 4` at the
    `ρ₁`-embedding is `1`, odd). -/
theorem BSD_theta_sub_four_valuationFrac_pi11b_Q :
    BSD_valuationFrac_Q (Ideal.span {BSD_SchaeferPi11bO_Q})
      (Units.mk0 (BSD_SchaeferTheta_Q - 4)
        BSD_theta_sub_four_ne_zero_Q) = 1 := by
  have hcoe : ((BSD_SchaeferThetaO_Q - 4 :
      BSD_SchaeferOL_Q) : BSD_SchaeferL_Q)
      = BSD_SchaeferTheta_Q - 4 := rfl
  have h := BSD_valuationFrac_spec_Q
    (Ideal.span {BSD_SchaeferPi11bO_Q})
    (u := Units.mk0 (BSD_SchaeferTheta_Q - 4)
      BSD_theta_sub_four_ne_zero_Q)
    (z₁ := BSD_SchaeferThetaO_Q - 4) (z₂ := 1)
    (by simp) (by
      show (BSD_SchaeferTheta_Q - 4 : BSD_SchaeferL_Q)
        = ((BSD_SchaeferThetaO_Q - 4 : BSD_SchaeferOL_Q)
          : BSD_SchaeferL_Q) / ((1 : BSD_SchaeferOL_Q)
          : BSD_SchaeferL_Q)
      rw [hcoe]; simp)
  rw [h, BSD_factorization_thetaO_sub_four_Q,
    BSD_factorization_span_one_Q]
  simp [Finsupp.add_apply,
    BSD_span_pi2O_ne_span_pi11bO_Q]

/-- **(n2), companion at `𝔭₁₁ₐ`**: `θ − 4` is a unit
    at `𝔭₁₁ₐ` (normalized valuation `0`; the residue
    of `θ` at `𝔭₁₁ₐ` is `7`, not `4`). -/
theorem BSD_theta_sub_four_valuationFrac_pi11a_Q :
    BSD_valuationFrac_Q (Ideal.span {BSD_SchaeferPi11aO_Q})
      (Units.mk0 (BSD_SchaeferTheta_Q - 4)
        BSD_theta_sub_four_ne_zero_Q) = 0 := by
  have hcoe : ((BSD_SchaeferThetaO_Q - 4 :
      BSD_SchaeferOL_Q) : BSD_SchaeferL_Q)
      = BSD_SchaeferTheta_Q - 4 := rfl
  have h := BSD_valuationFrac_spec_Q
    (Ideal.span {BSD_SchaeferPi11aO_Q})
    (u := Units.mk0 (BSD_SchaeferTheta_Q - 4)
      BSD_theta_sub_four_ne_zero_Q)
    (z₁ := BSD_SchaeferThetaO_Q - 4) (z₂ := 1)
    (by simp) (by
      show (BSD_SchaeferTheta_Q - 4 : BSD_SchaeferL_Q)
        = ((BSD_SchaeferThetaO_Q - 4 : BSD_SchaeferOL_Q)
          : BSD_SchaeferL_Q) / ((1 : BSD_SchaeferOL_Q)
          : BSD_SchaeferL_Q)
      rw [hcoe]; simp)
  rw [h, BSD_factorization_thetaO_sub_four_Q,
    BSD_factorization_span_one_Q]
  simp [Finsupp.add_apply,
    BSD_span_pi2O_ne_span_pi11aO_Q,
    BSD_span_pi11bO_ne_span_pi11aO_Q]

/-- `θ − 4 ∈ 𝔭₁₁ᵦ`: the uniformizer element lies in
    the ramified prime. -/
theorem BSD_thetaO_sub_four_mem_pi11bO_Q :
    BSD_SchaeferThetaO_Q - 4
      ∈ Ideal.span {BSD_SchaeferPi11bO_Q} := by
  rw [Ideal.mem_span_singleton]
  exact ⟨BSD_SchaeferEpsO_Q ^ 2 * BSD_SchaeferPi2O_Q ^ 4, by
    rw [BSD_thetaO_sub_four_factor_Q]; ring⟩


/-- `θ − 4 ∉ 𝔭₁₁ᵦ²`: the valuation at `𝔭₁₁ᵦ` is
    exactly `1`, not more — `θ − 4` is a uniformizer
    there, in membership form. -/
theorem BSD_thetaO_sub_four_not_mem_pi11b_sq_Q :
    BSD_SchaeferThetaO_Q - 4
      ∉ (Ideal.span {BSD_SchaeferPi11bO_Q}) ^ 2 := by
  intro h
  have hdvd : (Ideal.span {BSD_SchaeferPi11bO_Q}) ^ 2
      ∣ Ideal.span {BSD_SchaeferThetaO_Q - 4} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_le).mpr
      (Set.singleton_subset_iff.mpr h))
  obtain ⟨C, hC⟩ := hdvd
  have hne2 : ((Ideal.span {BSD_SchaeferPi11bO_Q}) ^ 2 :
      Ideal BSD_SchaeferOL_Q) ≠ 0 :=
    pow_ne_zero 2 (fun hh => BSD_SchaeferPi11bO_ne_zero_Q
      (Ideal.span_singleton_eq_bot.mp hh))
  have hne : (Ideal.span {BSD_SchaeferThetaO_Q - 4} :
      Ideal BSD_SchaeferOL_Q) ≠ 0 := by
    intro hh
    have h0 : BSD_SchaeferThetaO_Q - 4 = 0 :=
      Ideal.span_singleton_eq_bot.mp hh
    apply BSD_theta_sub_four_ne_zero_Q
    have h2 := congrArg
      (algebraMap BSD_SchaeferOL_Q BSD_SchaeferL_Q) h0
    rw [BSD_algebraMap_coe_Q, map_zero] at h2
    exact h2
  have hC0 : C ≠ 0 := by
    intro hC0
    apply hne
    rw [hC, hC0, mul_zero]
  have e1 : factorization
      (Ideal.span {BSD_SchaeferThetaO_Q - 4})
      (Ideal.span {BSD_SchaeferPi11bO_Q}) = 1 := by
    rw [BSD_factorization_thetaO_sub_four_Q]
    simp [Finsupp.add_apply,
      BSD_span_pi2O_ne_span_pi11bO_Q]
  have e2 : factorization
      ((Ideal.span {BSD_SchaeferPi11bO_Q}) ^ 2)
      (Ideal.span {BSD_SchaeferPi11bO_Q}) = 2 := by
    rw [factorization_pow,
      BSD_SchaeferFactorization_pi11bO_Q]
    simp
  have e3 : factorization
      (Ideal.span {BSD_SchaeferThetaO_Q - 4})
      (Ideal.span {BSD_SchaeferPi11bO_Q})
    = factorization ((Ideal.span {BSD_SchaeferPi11bO_Q}) ^ 2)
        (Ideal.span {BSD_SchaeferPi11bO_Q})
      + factorization C
        (Ideal.span {BSD_SchaeferPi11bO_Q}) := by
    conv_lhs => rw [hC]
    rw [factorization_mul hne2 hC0]
    simp only [Finsupp.add_apply]
  rw [e1, e2] at e3
  omega


open Classical in
/-- **(G2-node), consumer reduction at the 11a prime**:
    the `11a` case of the (B+) par row `BSD_Bplus_par_Q`,
    stated at the prime `span {pi11aO}` itself: the
    parity there equals the parity of the (c) norm sum
    at the contracted prime (which is `span {pi11aO}`
    by `hq`). This is (c)
    `BSD_transferComp_parity_normSum_Q` with its
    parity side transported along `hq`; the remaining
    content of the brick is the evaluation of that sum
    (the node package (n1)-(n3)). -/
theorem BSD_Bplus_par_11a_iff_sum_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0)
    (h𝔮 : BSD_contractToL_Q 𝔮
      = Ideal.span {BSD_SchaeferPi11aO_Q})
    [NumberField ↥BSD_Lfield_Q]
    [NumberField ↥(IntermediateField.adjoin ↥BSD_Lfield_Q
      {((BSD_readoutCompUnitLocal_Q 𝔮 P hP2 :
          ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ)})]
    [(Ideal.map (NumberField.RingOfIntegers.mapRingEquiv
        BSD_LfieldEquiv_Q.toRingEquiv).toRingHom
        (BSD_contractToL_Q 𝔮)).IsMaximal]
    [FiniteDimensional ℚ ↥((IntermediateField.adjoin
        ↥BSD_Lfield_Q
        {((BSD_readoutCompUnitLocal_Q 𝔮 P hP2 :
            ↥(BSD_compositum_Q 𝔮)) :
          BSD_KbarQ)}).restrictScalars ℚ)] :
    Even (BSD_valuationParity_Q (Ideal.span {BSD_SchaeferPi11aO_Q})
        (BSD_SchaeferClassOf_Q (BSD_transferComp_Q 𝔮
          (BSD_readoutCompUnitLocal_Q 𝔮 P hP2))))
      ↔ Even (∑ 𝔓 : (Ideal.map
            (NumberField.RingOfIntegers.mapRingEquiv
              BSD_LfieldEquiv_Q.toRingEquiv).toRingHom
            (BSD_contractToL_Q 𝔮)).primesOver
          (𝓞 ↥(IntermediateField.adjoin ↥BSD_Lfield_Q
            {((BSD_readoutCompUnitLocal_Q 𝔮 P hP2 :
                ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ)})),
        (𝔓.1.inertiaDeg (𝓞 ↥BSD_Lfield_Q) : ℤ)
          * BSD_valuationFracOf_Q
              ((IntermediateField.adjoin ↥BSD_Lfield_Q
                {((BSD_readoutCompUnitLocal_Q 𝔮 P hP2 :
                    ↥(BSD_compositum_Q 𝔮)) :
                  BSD_KbarQ)}).restrictScalars ℚ)
              𝔓.1
              (BSD_unitRestrictScalars_Q (Units.mk0
                ⟨((BSD_readoutCompUnitLocal_Q 𝔮 P hP2 :
                    ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ),
                  IntermediateField.mem_adjoin_simple_self
                    ↥BSD_Lfield_Q _⟩
                (by
                  intro h
                  apply Units.ne_zero
                    (BSD_readoutCompUnitLocal_Q 𝔮 P hP2)
                  apply Subtype.ext
                  have h2 := congrArg
                    (fun x : ↥(IntermediateField.adjoin
                        ↥BSD_Lfield_Q
                        {((BSD_readoutCompUnitLocal_Q 𝔮 P hP2 :
                            ↥(BSD_compositum_Q 𝔮)) :
                          BSD_KbarQ)}) =>
                      (x : BSD_KbarQ)) h
                  exact h2)))) := by
  have h := BSD_transferComp_parity_normSum_Q 𝔮 P hP2
  simp only [h𝔮] at h
  exact h

end Towers.BSD
