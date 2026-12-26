/- BSD_SchaeferG2Par13a.lean — G2 brick, 13a part:
   the identity-form completion at `𝔭₁₃ₐ`
   (READOUT-RECORD §J.7-CONT; David's ruling (i),
   T-MEP 2026-12-25 16:45 PST: (B+-par) restated =
   (c) as landed, vanishing dropped; (PARITY-13a)
   FALSE stands unretracted — the refuting P
   (M = L(√3), x = 1 + 2√3, s = 85 + 96√3,
   Norm_{M/L}(s) = −20423 = −13·1571) is cited in
   the header of the first theorem).

   Contents: the consumer reduction at 13a (the
   identity form of the (B+) par row), and the
   evaluation of the (c) sum at 13a via the
   reduction S ≡ v_𝔭(Norm_{M/L} s) (mod 2): the
   degree-1 case is even (Norm s a square in L);
   in degree 2 the value is carried by the identity,
   odd at the refuter, not forced to zero.

   Model-internal. No finiteness / Sel² = 0 / Ш[2] = 0
   claim. (hγ) is untouched by this module. -/

import Towers.BSD.BSD_SchaeferSUnitGen
import Towers.BSD.BSD_SchaeferSUnitPrimes
import Towers.BSD.BSD_SchaeferTransferParity
import Towers.BSD.BSD_SchaeferResidueField
import Towers.BSD.BSD_SchaeferG2Star
import Towers.BSD.BSD_SchaeferNormFormula
import Towers.BSD.BSD_SchaeferG3Core

namespace Towers.BSD

open scoped NumberField

open Classical in
/-- **(G2-τ), consumer reduction at the 13a prime — IDENTITY FORM**
    (David's ruling (i), T-MEP 2026-12-25 16:45 PST): the
    `13a` case of the (B+) par row `BSD_Bplus_par_Q`,
    restated as the identity (c) itself, the vanishing
    dropped: the parity of the transfer class at
    `span {pi13aO}` equals the parity of the (c) norm sum
    at the contracted prime (which is `span {pi13aO}` by
    `hq`). This is (c)
    `BSD_transferComp_parity_normSum_Q` with its parity
    side transported along `hq`. The vanishing form is
    FALSE at 13a (refuting P: M = L(√3), x = 1 + 2√3,
    transfer representative θ² − 8θ − 176 with
    v_{𝔭₁₃ₐ} = 1 ODD; READOUT-RECORD §J.7-CONT, Audits
    A/B); per-generator par vanishing is dead and is
    asserted nowhere here. The remaining content of the
    13a part is the EVALUATION of that sum (the reduction
    S ≡ v_𝔭(Norm_{M/L} s) (mod 2), proved in this module
    below). -/
theorem BSD_Bplus_par_13a_iff_sum_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0)
    (h𝔮 : BSD_contractToL_Q 𝔮
      = Ideal.span {BSD_SchaeferPi13aO_Q})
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
    Even (BSD_valuationParity_Q (Ideal.span {BSD_SchaeferPi13aO_Q})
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




/-- The `𝔭₁₃ₐ` prime on the `Lfield` side: the
    transport of `span {pi13aO}` along the ring-of-
    integers equivalence. -/
@[reducible]
noncomputable def BSD_G2Par13a_primeL_Q : Ideal (BSD_OLOf_Q BSD_Lfield_Q) :=
  Ideal.map (NumberField.RingOfIntegers.mapRingEquiv
      BSD_LfieldEquiv_Q.toRingEquiv).toRingHom
    (Ideal.span {BSD_SchaeferPi13aO_Q})

open Classical in
/-- The adjoin field `M = L⟮z⟯` of the readout
    element `z = ((readout unit : compositum) : Kbar)`. -/
@[reducible]
noncomputable def BSD_G2Par13a_M_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0) :
    IntermediateField ↥BSD_Lfield_Q BSD_KbarQ :=
  IntermediateField.adjoin ↥BSD_Lfield_Q
    {((BSD_readoutCompUnitLocal_Q 𝔮 P hP2 :
        ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ)}

open Classical in
/-- The readout element as a unit of its adjoin
    field `M`. -/
@[reducible]
noncomputable def BSD_G2Par13a_zU_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0) :
    (↥(BSD_G2Par13a_M_Q 𝔮 P hP2))ˣ :=
  Units.mk0
    ⟨((BSD_readoutCompUnitLocal_Q 𝔮 P hP2 :
        ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ),
      IntermediateField.mem_adjoin_simple_self ↥BSD_Lfield_Q _⟩
    (by
      intro h
      apply Units.ne_zero (BSD_readoutCompUnitLocal_Q 𝔮 P hP2)
      apply Subtype.ext
      have h2 := congrArg
        (fun x : ↥(BSD_G2Par13a_M_Q 𝔮 P hP2) =>
          (x : BSD_KbarQ)) h
      exact h2)

open Classical in
/-- **(G2-τ), the 13a consumer target in norm form**:
    the parity of the transfer class at
    `span {pi13aO}` is the parity of the `𝔭L`-adic
    valuation of `Norm_{M/L}(z)`, `M = L⟮z⟯` — the
    consumer target of the 13a stop site
    (READOUT-RECORD §J.7-CONT), in identity form:
    no evenness is asserted. -/
theorem BSD_Bplus_par_13a_iff_normVal_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0)
    (h𝔮 : BSD_contractToL_Q 𝔮
      = Ideal.span {BSD_SchaeferPi13aO_Q})
    [NumberField ↥BSD_Lfield_Q]
    [NumberField ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)]
    [FiniteDimensional ↥BSD_Lfield_Q
      ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)]
    [(Ideal.map (NumberField.RingOfIntegers.mapRingEquiv
        BSD_LfieldEquiv_Q.toRingEquiv).toRingHom
        (BSD_contractToL_Q 𝔮)).IsMaximal]
    [FiniteDimensional ℚ
      ↥((BSD_G2Par13a_M_Q 𝔮 P hP2).restrictScalars ℚ)] :
    Even (BSD_valuationParity_Q (Ideal.span {BSD_SchaeferPi13aO_Q})
        (BSD_SchaeferClassOf_Q (BSD_transferComp_Q 𝔮
          (BSD_readoutCompUnitLocal_Q 𝔮 P hP2))))
      ↔ Even (BSD_valuationFracOf_Q BSD_Lfield_Q
          BSD_G2Par13a_primeL_Q
          (Units.mk0
            (BSD_normOf_Q (BSD_G2Par13a_M_Q 𝔮 P hP2)
              ↑(BSD_G2Par13a_zU_Q 𝔮 P hP2))
            (BSD_normOf_ne_zero_Q (BSD_G2Par13a_M_Q 𝔮 P hP2)
              ↑(BSD_G2Par13a_zU_Q 𝔮 P hP2)
              (Units.ne_zero _)))) := by
  classical
  have h1 := BSD_Bplus_par_13a_iff_sum_Q 𝔮 P hP2 h𝔮
  haveI : (Ideal.span {BSD_SchaeferPi13aO_Q}).IsPrime :=
    BSD_SchaeferPi13aO_prime_Q
  have hprime : (Ideal.map
        (NumberField.RingOfIntegers.mapRingEquiv
          BSD_LfieldEquiv_Q.toRingEquiv).toRingHom
        (BSD_contractToL_Q 𝔮)).IsPrime := by
    rw [h𝔮]
    exact Ideal.map_isPrime_of_equiv
      (NumberField.RingOfIntegers.mapRingEquiv
        BSD_LfieldEquiv_Q.toRingEquiv)
  have hne : Ideal.map
        (NumberField.RingOfIntegers.mapRingEquiv
          BSD_LfieldEquiv_Q.toRingEquiv).toRingHom
        (BSD_contractToL_Q 𝔮) ≠ ⊥ := by
    have h0 : Ideal.span {BSD_SchaeferPi13aO_Q} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact BSD_SchaeferPi13aO_ne_zero_Q
    have h2 := (Ideal.map_eq_bot_iff_of_injective
      (NumberField.RingOfIntegers.mapRingEquiv
        BSD_LfieldEquiv_Q.toRingEquiv).injective).not.mpr h0
    rw [h𝔮]
    exact h2
  haveI : FiniteDimensional ℚ ↥BSD_Lfield_Q := inferInstance
  haveI : Algebra.IsAlgebraic ℚ BSD_KbarQ :=
    AlgebraicClosure.isAlgebraic ℚ
  haveI : FiniteDimensional ↥BSD_Lfield_Q
      ↥(BSD_G2Par13a_M_Q 𝔮 P hP2) := by
    have h1' : IsAlgebraic ℚ
        ((BSD_readoutCompUnitLocal_Q 𝔮 P hP2 :
            ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ) :=
      Algebra.IsAlgebraic.isAlgebraic _
    have h2 : IsAlgebraic ↥BSD_Lfield_Q
        ((BSD_readoutCompUnitLocal_Q 𝔮 P hP2 :
            ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ) :=
      h1'.tower_top (L := ↥BSD_Lfield_Q)
    exact IntermediateField.adjoin.finiteDimensional
      h2.isIntegral
  have hcore := BSD_valuationFracOf_normOf_subtype_Q
    (M := BSD_G2Par13a_M_Q 𝔮 P hP2)
    (Ideal.map (NumberField.RingOfIntegers.mapRingEquiv
        BSD_LfieldEquiv_Q.toRingEquiv).toRingHom
      (BSD_contractToL_Q 𝔮)) hprime hne
    (BSD_G2Par13a_zU_Q 𝔮 P hP2)
  have hval : BSD_valuationFracOf_Q BSD_Lfield_Q
        BSD_G2Par13a_primeL_Q
        (Units.mk0
          (BSD_normOf_Q (BSD_G2Par13a_M_Q 𝔮 P hP2)
            ↑(BSD_G2Par13a_zU_Q 𝔮 P hP2))
          (BSD_normOf_ne_zero_Q (BSD_G2Par13a_M_Q 𝔮 P hP2)
            ↑(BSD_G2Par13a_zU_Q 𝔮 P hP2)
            (Units.ne_zero _)))
      = BSD_valuationFracOf_Q BSD_Lfield_Q
        (Ideal.map (NumberField.RingOfIntegers.mapRingEquiv
            BSD_LfieldEquiv_Q.toRingEquiv).toRingHom
          (BSD_contractToL_Q 𝔮))
        (Units.mk0
          (BSD_normOf_Q (BSD_G2Par13a_M_Q 𝔮 P hP2)
            ↑(BSD_G2Par13a_zU_Q 𝔮 P hP2))
          (BSD_normOf_ne_zero_Q (BSD_G2Par13a_M_Q 𝔮 P hP2)
            ↑(BSD_G2Par13a_zU_Q 𝔮 P hP2)
            (Units.ne_zero _))) := by
    show BSD_valuationFracOf_Q BSD_Lfield_Q
        (Ideal.map (NumberField.RingOfIntegers.mapRingEquiv
            BSD_LfieldEquiv_Q.toRingEquiv).toRingHom
          (Ideal.span {BSD_SchaeferPi13aO_Q})) _
      = _
    rw [← h𝔮]
  rw [hval, hcore]
  exact h1


/-- The embedded `θ` as an element of `Lfield`. -/
@[reducible]
noncomputable def BSD_G2Par13a_thetaL_Q : ↥BSD_Lfield_Q :=
  ⟨BSD_schaeferEmb0_Q BSD_SchaeferTheta_Q,
    AlgHom.mem_fieldRange.mpr
      ⟨BSD_SchaeferTheta_Q, rfl⟩⟩

open Classical in
/-- The embedded `θ` as an element of the adjoin
    field `M`: the algebra map of `thetaL`. -/
@[reducible]
noncomputable def BSD_G2Par13a_thetaM_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0) :
    ↥(BSD_G2Par13a_M_Q 𝔮 P hP2) :=
  algebraMap ↥BSD_Lfield_Q _
    BSD_G2Par13a_thetaL_Q

open Classical in
/-- The point's `x`-coordinate as an element of
    `M`: `(z + θ)/4`. -/
@[reducible]
noncomputable def BSD_G2Par13a_xM_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0) :
    ↥(BSD_G2Par13a_M_Q 𝔮 P hP2) :=
  (↑(BSD_G2Par13a_zU_Q 𝔮 P hP2)
    + BSD_G2Par13a_thetaM_Q 𝔮 P hP2) / 4

open Classical in
/-- The quadratic factor at `4x` as an element of
    `M`: `q(4x)` for `q(T) = T² + (θ−4)T + (θ²−4θ−16)`,
    the quadratic factor of the Schaefer cubic at
    `θ` (`f = (T − θ)·q`). -/
@[reducible]
noncomputable def BSD_G2Par13a_qM_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0) :
    ↥(BSD_G2Par13a_M_Q 𝔮 P hP2) :=
  (4 * BSD_G2Par13a_xM_Q 𝔮 P hP2) ^ 2
    + (BSD_G2Par13a_thetaM_Q 𝔮 P hP2 - 4)
      * (4 * BSD_G2Par13a_xM_Q 𝔮 P hP2)
    + (BSD_G2Par13a_thetaM_Q 𝔮 P hP2 ^ 2
      - 4 * BSD_G2Par13a_thetaM_Q 𝔮 P hP2 - 16)

open Classical in
/-- The transfer representative as an element of
    `M`: `s = z·q(4x)/16` (`= (2y+1)²` in `ℚ̄` by the
    star identity). -/
@[reducible]
noncomputable def BSD_G2Par13a_sM_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0) :
    ↥(BSD_G2Par13a_M_Q 𝔮 P hP2) :=
  ↑(BSD_G2Par13a_zU_Q 𝔮 P hP2)
    * BSD_G2Par13a_qM_Q 𝔮 P hP2 / 16

open Classical in
/-- The value of the readout unit `zU` in `ℚ̄`. -/
theorem BSD_G2Par13a_zU_val_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0) :
    ((BSD_G2Par13a_zU_Q 𝔮 P hP2 :
        ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)) : BSD_KbarQ)
      = 4 * BSD_pointX_Q P.1
        - BSD_schaeferEmb0_Q BSD_SchaeferTheta_Q :=
  rfl

open Classical in
/-- The value of `θM` in `ℚ̄`. -/
theorem BSD_G2Par13a_thetaM_val_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0) :
    ((BSD_G2Par13a_thetaM_Q 𝔮 P hP2 :
        ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)) : BSD_KbarQ)
      = BSD_schaeferEmb0_Q BSD_SchaeferTheta_Q :=
  rfl

open Classical in
/-- The value of `xM` in `ℚ̄` is the point's
    `x`-coordinate. -/
theorem BSD_G2Par13a_xM_val_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0) :
    ((BSD_G2Par13a_xM_Q 𝔮 P hP2 :
        ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)) : BSD_KbarQ)
      = BSD_pointX_Q P.1 := by
  have hz := BSD_G2Par13a_zU_val_Q 𝔮 P hP2
  have hθ := BSD_G2Par13a_thetaM_val_Q 𝔮 P hP2
  show (((↑(BSD_G2Par13a_zU_Q 𝔮 P hP2)
      + BSD_G2Par13a_thetaM_Q 𝔮 P hP2) / 4 :
      ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)) : BSD_KbarQ) = _
  rw [IntermediateField.coe_div, IntermediateField.coe_add,
    hz, hθ]
  show (4 * BSD_pointX_Q P.1
      - BSD_schaeferEmb0_Q BSD_SchaeferTheta_Q
      + BSD_schaeferEmb0_Q BSD_SchaeferTheta_Q) / 4
    = BSD_pointX_Q P.1
  field_simp
  ring


open Classical in
/-- The value of `qM` in `ℚ̄`: the product of the
    two sibling-root factors at `4x` (Vieta for the
    Schaefer cubic at the embedded root). -/
theorem BSD_G2Par13a_qM_val_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0)
    (s t : BSD_SchaeferRootSet_Q)
    (hs : s ≠ BSD_root0OfEmb_Q)
    (htr : t ≠ BSD_root0OfEmb_Q) (hts : t ≠ s)
    (hfin : BSD_cubicK_Q.roots.toFinset
      = {(BSD_root0OfEmb_Q).1, s.1, t.1}) :
    ((BSD_G2Par13a_qM_Q 𝔮 P hP2 :
        ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)) : BSD_KbarQ)
      = (4 * BSD_pointX_Q P.1 - s.1)
        * (4 * BSD_pointX_Q P.1 - t.1) := by
  classical
  have hset := BSD_rootSet_eq_three_set_Q hfin
  have hab : (BSD_root0OfEmb_Q).1 ≠ s.1 :=
    fun h => hs (Subtype.ext h.symm)
  have hac : (BSD_root0OfEmb_Q).1 ≠ t.1 :=
    fun h => htr (Subtype.ext h.symm)
  have hbc : s.1 ≠ t.1 :=
    fun h => hts (Subtype.ext h.symm)
  obtain ⟨e1, e2, -⟩ := BSD_vieta_Q (BSD_root0OfEmb_Q).1
    s.1 t.1 hab hac hbc hset
  have hsum : s.1 + t.1 = 4 - (BSD_root0OfEmb_Q).1 := by
    linear_combination e1
  have hprod : s.1 * t.1
      = (BSD_root0OfEmb_Q).1 ^ 2
        - 4 * (BSD_root0OfEmb_Q).1 - 16 := by
    linear_combination e2 - (BSD_root0OfEmb_Q).1 * e1
  have h4 : ((4 : ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)) :
      BSD_KbarQ) = 4 := rfl
  have h16 : ((16 : ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)) :
      BSD_KbarQ) = 16 := rfl
  have hx := BSD_G2Par13a_xM_val_Q 𝔮 P hP2
  have hθ := BSD_G2Par13a_thetaM_val_Q 𝔮 P hP2
  simp only [BSD_G2Par13a_qM_Q, sub_eq_add_neg,
    IntermediateField.coe_add, IntermediateField.coe_neg,
    IntermediateField.coe_mul, IntermediateField.coe_pow,
    hx, hθ, h4, h16]
  rw [← BSD_root0OfEmb_val_Q]
  linear_combination
    (4 * BSD_pointX_Q P.1) * hsum - hprod

open Classical in
/-- The root finset of the subtype is the triple
    `{root0, s, t}`. -/
theorem BSD_G2Par13a_univ_eq_Q
    (s t : BSD_SchaeferRootSet_Q)
    (hs : s ≠ BSD_root0OfEmb_Q)
    (htr : t ≠ BSD_root0OfEmb_Q) (hts : t ≠ s)
    (hfin : BSD_cubicK_Q.roots.toFinset
      = {(BSD_root0OfEmb_Q).1, s.1, t.1}) :
    (Finset.univ : Finset BSD_SchaeferRootSet_Q)
      = {BSD_root0OfEmb_Q, s, t} := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro x _
    have hx1 : x.1 ∈ BSD_cubicK_Q.roots.toFinset :=
      (BSD_root_mem_toFinset_Q x).mpr x.2
    rw [hfin] at hx1
    simp only [Finset.mem_insert, Finset.mem_singleton]
      at hx1
    rcases hx1 with h | h | h
    · rw [show x = BSD_root0OfEmb_Q from Subtype.ext h]
      exact Finset.mem_insert_self _ _
    · rw [show x = s from Subtype.ext h]
      exact Finset.mem_insert_of_mem
        (Finset.mem_insert_self _ _)
    · rw [show x = t from Subtype.ext h]
      exact Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem
          (Finset.mem_singleton_self _))
  · have hc1 : BSD_root0OfEmb_Q
        ∉ ({s, t} : Finset BSD_SchaeferRootSet_Q) := by
      simp only [Finset.mem_insert,
        Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hs, Ne.symm htr⟩
    have hc2 : s
        ∉ ({t} : Finset BSD_SchaeferRootSet_Q) := by
      simp only [Finset.mem_singleton]
      exact Ne.symm hts
    rw [Finset.card_insert_of_notMem hc1,
      Finset.card_insert_of_notMem hc2,
      Finset.card_singleton, Finset.card_univ,
      BSD_rootSet_card_Q]

open Classical in
/-- The value of `sM` in `ℚ̄` is `(2y+1)²`: the
    star identity, with the root product split as
    `z · q(4x)`. -/
theorem BSD_G2Par13a_sM_val_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0)
    (s t : BSD_SchaeferRootSet_Q)
    (hs : s ≠ BSD_root0OfEmb_Q)
    (htr : t ≠ BSD_root0OfEmb_Q) (hts : t ≠ s)
    (hfin : BSD_cubicK_Q.roots.toFinset
      = {(BSD_root0OfEmb_Q).1, s.1, t.1}) :
    ((BSD_G2Par13a_sM_Q 𝔮 P hP2 :
        ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)) : BSD_KbarQ)
      = (2 * BSD_pointY_Q P.1 + 1) ^ 2 := by
  classical
  have hprod3 : ∏ r : BSD_SchaeferRootSet_Q,
        (4 * BSD_pointX_Q P.1 - r.1)
      = (4 * BSD_pointX_Q P.1 - (BSD_root0OfEmb_Q).1)
        * ((4 * BSD_pointX_Q P.1 - s.1)
          * (4 * BSD_pointX_Q P.1 - t.1)) := by
    rw [BSD_G2Par13a_univ_eq_Q s t hs htr hts hfin]
    rw [Finset.prod_insert (by
      simp only [Finset.mem_insert,
        Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hs, Ne.symm htr⟩),
      Finset.prod_insert (by
        simp only [Finset.mem_singleton]
        exact Ne.symm hts),
      Finset.prod_singleton]
  have hP1 : P.1 ≠ 0 := fun h =>
    hP2 (by rw [h, two_nsmul, add_zero])
  have hstar := BSD_star_identity_Q P.1 hP1
  rw [hprod3, BSD_root0OfEmb_val_Q] at hstar
  have hq := BSD_G2Par13a_qM_val_Q 𝔮 P hP2 s t hs htr
    hts hfin
  have hz := BSD_G2Par13a_zU_val_Q 𝔮 P hP2
  have h16 : ((16 : ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)) :
      BSD_KbarQ) = 16 := rfl
  show ((↑(BSD_G2Par13a_zU_Q 𝔮 P hP2)
      * BSD_G2Par13a_qM_Q 𝔮 P hP2 / 16 :
      ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)) : BSD_KbarQ) = _
  rw [IntermediateField.coe_div,
    IntermediateField.coe_mul, hz, hq, h16]
  field_simp
  linear_combination hstar

open Classical in
/-- `qM ≠ 0`: if `q(4x) = 0` then the star identity
    forces `(2y+1)² = 0`, so `P.1` is `2`-torsion,
    against the Kummer domain hypothesis `hP2`. -/
theorem BSD_G2Par13a_qM_ne_zero_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0)
    (s t : BSD_SchaeferRootSet_Q)
    (hs : s ≠ BSD_root0OfEmb_Q)
    (htr : t ≠ BSD_root0OfEmb_Q) (hts : t ≠ s)
    (hfin : BSD_cubicK_Q.roots.toFinset
      = {(BSD_root0OfEmb_Q).1, s.1, t.1}) :
    BSD_G2Par13a_qM_Q 𝔮 P hP2 ≠ 0 := by
  classical
  intro hq0
  have hs0 : (2 * BSD_pointY_Q P.1 + 1) ^ 2 = 0 := by
    have h1 := BSD_G2Par13a_sM_val_Q 𝔮 P hP2 s t hs
      htr hts hfin
    have h2 : BSD_G2Par13a_sM_Q 𝔮 P hP2 = 0 := by
      show ↑(BSD_G2Par13a_zU_Q 𝔮 P hP2)
          * BSD_G2Par13a_qM_Q 𝔮 P hP2 / 16 = 0
      rw [hq0, mul_zero, zero_div]
    rw [h2] at h1
    have h3 : ((0 : ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)) :
        BSD_KbarQ) = 0 := rfl
    rw [h3] at h1
    exact h1.symm
  have h2y : 2 * BSD_pointY_Q P.1 + 1 = 0 :=
    (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp hs0
  cases hPc : P.1 with
  | zero =>
    have hy0 : BSD_pointY_Q P.1 = 0 := by
      rw [hPc]
      exact BSD_pointY_zero_Q
    rw [hy0] at h2y
    norm_num at h2y
  | some x y h =>
    have hy : BSD_pointY_Q P.1 = y := by
      rw [hPc]
      exact BSD_pointY_some_Q h
    rw [hy] at h2y
    have htor : (2 : ℕ) • P.1 = 0 := by
      rw [two_nsmul, hPc,
        WeierstrassCurve.Affine.Point.add_self_of_Y_eq]
      show y = WeierstrassCurve.Affine.negY
        (BSD_E143.baseChange BSD_KbarQ) x y
      simp only [WeierstrassCurve.Affine.negY,
        WeierstrassCurve.baseChange,
        WeierstrassCurve.map, BSD_E143, map_zero,
        map_one, map_neg, map_ofNat]
      linear_combination h2y
    exact hP2 htor

open Classical in
/-- `sM ≠ 0`, as a product of nonzero factors. -/
theorem BSD_G2Par13a_sM_ne_zero_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0)
    (s t : BSD_SchaeferRootSet_Q)
    (hs : s ≠ BSD_root0OfEmb_Q)
    (htr : t ≠ BSD_root0OfEmb_Q) (hts : t ≠ s)
    (hfin : BSD_cubicK_Q.roots.toFinset
      = {(BSD_root0OfEmb_Q).1, s.1, t.1}) :
    BSD_G2Par13a_sM_Q 𝔮 P hP2 ≠ 0 := by
  classical
  have hq := BSD_G2Par13a_qM_ne_zero_Q 𝔮 P hP2 s t hs
    htr hts hfin
  show ↑(BSD_G2Par13a_zU_Q 𝔮 P hP2)
      * BSD_G2Par13a_qM_Q 𝔮 P hP2 / 16 ≠ 0
  refine div_ne_zero
    (mul_ne_zero (Units.ne_zero _) hq) ?_
  intro h
  have h2 := congrArg
    (fun a : ↥(BSD_G2Par13a_M_Q 𝔮 P hP2) =>
      (a : BSD_KbarQ)) h
  have h3 : ((16 : ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)) :
      BSD_KbarQ) = 16 := rfl
  have h4 : ((0 : ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)) :
      BSD_KbarQ) = 0 := rfl
  rw [h3, h4] at h2
  norm_num at h2


open Classical in
/-- The unit `16` of the adjoin field `M`. -/
@[reducible]
noncomputable def BSD_G2Par13a_16U_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0) :
    (↥(BSD_G2Par13a_M_Q 𝔮 P hP2))ˣ :=
  Units.mk0 16 (by
    intro h
    have h2 := congrArg
      (fun a : ↥(BSD_G2Par13a_M_Q 𝔮 P hP2) =>
        (a : BSD_KbarQ)) h
    have h3 : ((16 : ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)) :
        BSD_KbarQ) = 16 := rfl
    have h4 : ((0 : ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)) :
        BSD_KbarQ) = 0 := rfl
    rw [h3, h4] at h2
    norm_num at h2)

open Classical in
/-- `qM` as a unit of `M`. -/
@[reducible]
noncomputable def BSD_G2Par13a_qU_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0)
    (hq : BSD_G2Par13a_qM_Q 𝔮 P hP2 ≠ 0) :
    (↥(BSD_G2Par13a_M_Q 𝔮 P hP2))ˣ :=
  Units.mk0 _ hq

open Classical in
/-- `sM` as a unit of `M`. -/
@[reducible]
noncomputable def BSD_G2Par13a_sU_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0)
    (hsm : BSD_G2Par13a_sM_Q 𝔮 P hP2 ≠ 0) :
    (↥(BSD_G2Par13a_M_Q 𝔮 P hP2))ˣ :=
  Units.mk0 _ hsm

open Classical in
/-- The norm of `z` down to `L`, as a unit of
    `L`. -/
@[reducible]
noncomputable def BSD_G2Par13a_nz_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0)
    [FiniteDimensional ↥BSD_Lfield_Q
      ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)] :
    (↥BSD_Lfield_Q)ˣ :=
  Units.mk0
    (BSD_normOf_Q (BSD_G2Par13a_M_Q 𝔮 P hP2)
      ↑(BSD_G2Par13a_zU_Q 𝔮 P hP2))
    (BSD_normOf_ne_zero_Q (BSD_G2Par13a_M_Q 𝔮 P hP2)
      ↑(BSD_G2Par13a_zU_Q 𝔮 P hP2) (Units.ne_zero _))

open Classical in
/-- The norm of `qM` down to `L`, as a unit of
    `L`. -/
@[reducible]
noncomputable def BSD_G2Par13a_nq_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0)
    (hq : BSD_G2Par13a_qM_Q 𝔮 P hP2 ≠ 0)
    [FiniteDimensional ↥BSD_Lfield_Q
      ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)] :
    (↥BSD_Lfield_Q)ˣ :=
  Units.mk0
    (BSD_normOf_Q (BSD_G2Par13a_M_Q 𝔮 P hP2)
      ↑(BSD_G2Par13a_qU_Q 𝔮 P hP2 hq))
    (BSD_normOf_ne_zero_Q (BSD_G2Par13a_M_Q 𝔮 P hP2)
      ↑(BSD_G2Par13a_qU_Q 𝔮 P hP2 hq) (Units.ne_zero _))

open Classical in
/-- The norm of `sM` down to `L`, as a unit of
    `L`. -/
@[reducible]
noncomputable def BSD_G2Par13a_ns_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0)
    (hsm : BSD_G2Par13a_sM_Q 𝔮 P hP2 ≠ 0)
    [FiniteDimensional ↥BSD_Lfield_Q
      ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)] :
    (↥BSD_Lfield_Q)ˣ :=
  Units.mk0
    (BSD_normOf_Q (BSD_G2Par13a_M_Q 𝔮 P hP2)
      ↑(BSD_G2Par13a_sU_Q 𝔮 P hP2 hsm))
    (BSD_normOf_ne_zero_Q (BSD_G2Par13a_M_Q 𝔮 P hP2)
      ↑(BSD_G2Par13a_sU_Q 𝔮 P hP2 hsm) (Units.ne_zero _))

open Classical in
/-- The norm of `16` down to `L`, as a unit of
    `L`. -/
@[reducible]
noncomputable def BSD_G2Par13a_n16_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0)
    [FiniteDimensional ↥BSD_Lfield_Q
      ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)] :
    (↥BSD_Lfield_Q)ˣ :=
  Units.mk0
    (BSD_normOf_Q (BSD_G2Par13a_M_Q 𝔮 P hP2)
      ↑(BSD_G2Par13a_16U_Q 𝔮 P hP2))
    (BSD_normOf_ne_zero_Q (BSD_G2Par13a_M_Q 𝔮 P hP2)
      ↑(BSD_G2Par13a_16U_Q 𝔮 P hP2) (Units.ne_zero _))

open Classical in
/-- The unit relation in `L`:
    `Norm(s) = Norm(z) · Norm(q) · Norm(16)⁻¹`. -/
theorem BSD_G2Par13a_norm_units_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0)
    (hq : BSD_G2Par13a_qM_Q 𝔮 P hP2 ≠ 0)
    (hsm : BSD_G2Par13a_sM_Q 𝔮 P hP2 ≠ 0)
    [FiniteDimensional ↥BSD_Lfield_Q
      ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)] :
    BSD_G2Par13a_ns_Q 𝔮 P hP2 hsm
      = BSD_G2Par13a_nz_Q 𝔮 P hP2
        * BSD_G2Par13a_nq_Q 𝔮 P hP2 hq
        * (BSD_G2Par13a_n16_Q 𝔮 P hP2)⁻¹ := by
  classical
  apply Units.ext
  simp only [Units.val_mul, Units.val_inv_eq_inv_val]
  show BSD_normOf_Q (BSD_G2Par13a_M_Q 𝔮 P hP2)
        ↑(BSD_G2Par13a_sU_Q 𝔮 P hP2 hsm)
      = BSD_normOf_Q (BSD_G2Par13a_M_Q 𝔮 P hP2)
          ↑(BSD_G2Par13a_zU_Q 𝔮 P hP2)
        * BSD_normOf_Q (BSD_G2Par13a_M_Q 𝔮 P hP2)
            ↑(BSD_G2Par13a_qU_Q 𝔮 P hP2 hq)
        * (BSD_normOf_Q (BSD_G2Par13a_M_Q 𝔮 P hP2)
            ↑(BSD_G2Par13a_16U_Q 𝔮 P hP2))⁻¹
  have hqU : (↑(BSD_G2Par13a_qU_Q 𝔮 P hP2 hq) :
        ↥(BSD_G2Par13a_M_Q 𝔮 P hP2))
      = BSD_G2Par13a_qM_Q 𝔮 P hP2 := rfl
  have h16U : (↑(BSD_G2Par13a_16U_Q 𝔮 P hP2) :
        ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)) = 16 := rfl
  have hsmv : (↑(BSD_G2Par13a_sU_Q 𝔮 P hP2 hsm) :
        ↥(BSD_G2Par13a_M_Q 𝔮 P hP2))
      = ↑(BSD_G2Par13a_zU_Q 𝔮 P hP2)
        * ↑(BSD_G2Par13a_qU_Q 𝔮 P hP2 hq)
        * (↑(BSD_G2Par13a_16U_Q 𝔮 P hP2))⁻¹ := by
    show ↑(BSD_G2Par13a_zU_Q 𝔮 P hP2)
        * BSD_G2Par13a_qM_Q 𝔮 P hP2 / 16
      = ↑(BSD_G2Par13a_zU_Q 𝔮 P hP2)
        * ↑(BSD_G2Par13a_qU_Q 𝔮 P hP2 hq)
        * (↑(BSD_G2Par13a_16U_Q 𝔮 P hP2))⁻¹
    rw [div_eq_mul_inv, hqU, h16U]
  rw [hsmv, BSD_normOf_mul_Q, BSD_normOf_mul_Q,
    BSD_normOf_inv_Q]


open Classical in
/-- The norm of `16` from `M` to `L` is the
    `finrank`-th power of `16` in `L`. -/
theorem BSD_G2Par13a_normOf_16_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0)
    [FiniteDimensional ↥BSD_Lfield_Q
      ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)] :
    BSD_normOf_Q (BSD_G2Par13a_M_Q 𝔮 P hP2)
        ↑(BSD_G2Par13a_16U_Q 𝔮 P hP2)
      = (16 : ↥BSD_Lfield_Q)
        ^ Module.finrank ↥BSD_Lfield_Q
          ↥(BSD_G2Par13a_M_Q 𝔮 P hP2) := by
  classical
  show Algebra.norm ↥BSD_Lfield_Q
      (16 : ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)) = _
  rw [show (16 : ↥(BSD_G2Par13a_M_Q 𝔮 P hP2))
      = algebraMap ↥BSD_Lfield_Q
          ↥(BSD_G2Par13a_M_Q 𝔮 P hP2) 16 from
    (map_ofNat (algebraMap ↥BSD_Lfield_Q
      ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)) 16).symm]
  exact Algebra.norm_algebraMap 16

open Classical in
/-- `(16 : L) ≠ 0`. -/
theorem BSD_G2Par13a_sixteen_ne_zero_L_Q :
    (16 : ↥BSD_Lfield_Q) ≠ 0 := by
  intro h
  have h2 := congrArg
    (fun a : ↥BSD_Lfield_Q => (a : BSD_KbarQ)) h
  have h3 : ((16 : ↥BSD_Lfield_Q) : BSD_KbarQ)
      = 16 := rfl
  have h4 : ((0 : ↥BSD_Lfield_Q) : BSD_KbarQ)
      = 0 := rfl
  rw [h3, h4] at h2
  norm_num at h2

open Classical in
/-- **The `16`-power has even `𝔭L`-valuation**:
    `v_{𝔭L}(Norm_{M/L} 16) = v_{𝔭L}((16:L)^d)` is
    divisible by `4` (as `16 = 2⁴`), hence even —
    the `16` in the star identity never affects the
    parity at `𝔭₁₃ₐ`. -/
theorem BSD_G2Par13a_n16_val_even_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0)
    [NumberField ↥BSD_Lfield_Q]
    [FiniteDimensional ↥BSD_Lfield_Q
      ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)] :
    Even (BSD_valuationFracOf_Q BSD_Lfield_Q
      BSD_G2Par13a_primeL_Q
      (BSD_G2Par13a_n16_Q 𝔮 P hP2)) := by
  classical
  set d := Module.finrank ↥BSD_Lfield_Q
    ↥(BSD_G2Par13a_M_Q 𝔮 P hP2) with hd
  have hn16U : BSD_G2Par13a_n16_Q 𝔮 P hP2
      = Units.mk0 ((16 : ↥BSD_Lfield_Q) ^ d)
        (pow_ne_zero d
          BSD_G2Par13a_sixteen_ne_zero_L_Q) :=
    Units.ext (BSD_G2Par13a_normOf_16_Q 𝔮 P hP2)
  have hpres : ((Units.mk0 ((16 : ↥BSD_Lfield_Q) ^ d)
        (pow_ne_zero d
          BSD_G2Par13a_sixteen_ne_zero_L_Q) :
        (↥BSD_Lfield_Q)ˣ) : ↥BSD_Lfield_Q)
      = (((16 : ℕ) : BSD_OLOf_Q BSD_Lfield_Q) ^ d :
          BSD_OLOf_Q BSD_Lfield_Q)
        / ((1 : BSD_OLOf_Q BSD_Lfield_Q)) := by
    simp only [Units.val_mk0, map_pow, map_natCast,
      Nat.cast_ofNat, map_ofNat, map_one, div_one]
  have hspec := BSD_valuationFracOf_spec_Q
    (M := BSD_Lfield_Q) BSD_G2Par13a_primeL_Q
    (z₁ := ((16 : ℕ) : BSD_OLOf_Q BSD_Lfield_Q) ^ d)
    (z₂ := (1 : BSD_OLOf_Q BSD_Lfield_Q))
    one_ne_zero hpres
  have hf1 : factorization
        (Ideal.span {(1 : BSD_OLOf_Q BSD_Lfield_Q)})
        BSD_G2Par13a_primeL_Q = 0 := by
    have htop : factorization
          (Ideal.span {(1 : BSD_OLOf_Q BSD_Lfield_Q)})
        = 0 := by
      rw [Ideal.span_singleton_eq_top.mpr isUnit_one,
        ← Ideal.one_eq_top]
      exact factorization_one
    simp only [htop, Finsupp.zero_apply]
  have h16e : ((16 : ℕ) : BSD_OLOf_Q BSD_Lfield_Q)
      = (2 : BSD_OLOf_Q BSD_Lfield_Q) ^ 4 := by
    norm_num
  have hf16 : factorization
        (Ideal.span
          {((16 : ℕ) : BSD_OLOf_Q BSD_Lfield_Q) ^ d})
        BSD_G2Par13a_primeL_Q
      = d * (4 * factorization
          (Ideal.span {(2 : BSD_OLOf_Q BSD_Lfield_Q)})
          BSD_G2Par13a_primeL_Q) := by
    rw [h16e, ← Ideal.span_singleton_pow,
      ← Ideal.span_singleton_pow,
      factorization_pow,
      factorization_pow,
      Finsupp.smul_apply, Finsupp.smul_apply,
      smul_eq_mul, smul_eq_mul]
  have hval : BSD_valuationFracOf_Q BSD_Lfield_Q
        BSD_G2Par13a_primeL_Q
        (BSD_G2Par13a_n16_Q 𝔮 P hP2)
      = ((d * (4 * factorization
          (Ideal.span {(2 : BSD_OLOf_Q BSD_Lfield_Q)})
          BSD_G2Par13a_primeL_Q) : ℕ) : ℤ) := by
    rw [hn16U, hspec, hf1, hf16]
    simp
  rw [hval]
  exact ⟨(2 * d * factorization
      (Ideal.span {(2 : BSD_OLOf_Q BSD_Lfield_Q)})
      BSD_G2Par13a_primeL_Q : ℕ), by push_cast; ring⟩

open Classical in
/-- **(G2-τ) the reduction, parity form**: the
    `𝔭L`-valuation of `Norm_{M/L}(s)` agrees mod `2`
    with the sum of the `𝔭L`-valuations of
    `Norm_{M/L}(z)` and `Norm_{M/L}(q(4x))` — the
    identity `s = z·q(4x)/16` at the level of
    valuations, the `16` contributing an even
    valuation. No evenness of either summand is
    asserted. -/
theorem BSD_G2Par13a_norm_factor_parity_Q
    (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0)
    (hq : BSD_G2Par13a_qM_Q 𝔮 P hP2 ≠ 0)
    (hsm : BSD_G2Par13a_sM_Q 𝔮 P hP2 ≠ 0)
    [NumberField ↥BSD_Lfield_Q]
    [FiniteDimensional ↥BSD_Lfield_Q
      ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)] :
    (BSD_valuationFracOf_Q BSD_Lfield_Q
        BSD_G2Par13a_primeL_Q
        (BSD_G2Par13a_ns_Q 𝔮 P hP2 hsm) : ZMod 2)
      = (BSD_valuationFracOf_Q BSD_Lfield_Q
          BSD_G2Par13a_primeL_Q
          (BSD_G2Par13a_nz_Q 𝔮 P hP2) : ZMod 2)
        + (BSD_valuationFracOf_Q BSD_Lfield_Q
            BSD_G2Par13a_primeL_Q
            (BSD_G2Par13a_nq_Q 𝔮 P hP2 hq) : ZMod 2) := by
  classical
  have hrel := BSD_G2Par13a_norm_units_Q 𝔮 P hP2 hq hsm
  have hev := BSD_G2Par13a_n16_val_even_Q 𝔮 P hP2
  have hval : BSD_valuationFracOf_Q BSD_Lfield_Q
        BSD_G2Par13a_primeL_Q
        (BSD_G2Par13a_ns_Q 𝔮 P hP2 hsm)
      = BSD_valuationFracOf_Q BSD_Lfield_Q
          BSD_G2Par13a_primeL_Q
          (BSD_G2Par13a_nz_Q 𝔮 P hP2)
        + BSD_valuationFracOf_Q BSD_Lfield_Q
            BSD_G2Par13a_primeL_Q
            (BSD_G2Par13a_nq_Q 𝔮 P hP2 hq)
        - BSD_valuationFracOf_Q BSD_Lfield_Q
            BSD_G2Par13a_primeL_Q
            (BSD_G2Par13a_n16_Q 𝔮 P hP2) := by
    rw [hrel, BSD_valuationFracOf_mul_Q,
      BSD_valuationFracOf_mul_Q,
      BSD_valuationFracOf_inv_Q]
    ring
  have hcast : (BSD_valuationFracOf_Q BSD_Lfield_Q
        BSD_G2Par13a_primeL_Q
        (BSD_G2Par13a_n16_Q 𝔮 P hP2) : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr
      (even_iff_two_dvd.mp hev)
  calc (BSD_valuationFracOf_Q BSD_Lfield_Q
          BSD_G2Par13a_primeL_Q
          (BSD_G2Par13a_ns_Q 𝔮 P hP2 hsm) : ZMod 2)
      = ((BSD_valuationFracOf_Q BSD_Lfield_Q
            BSD_G2Par13a_primeL_Q
            (BSD_G2Par13a_nz_Q 𝔮 P hP2)
          + BSD_valuationFracOf_Q BSD_Lfield_Q
              BSD_G2Par13a_primeL_Q
              (BSD_G2Par13a_nq_Q 𝔮 P hP2 hq)
          - BSD_valuationFracOf_Q BSD_Lfield_Q
              BSD_G2Par13a_primeL_Q
              (BSD_G2Par13a_n16_Q 𝔮 P hP2) : ℤ)
          : ZMod 2) := by
        rw [hval]
    _ = (BSD_valuationFracOf_Q BSD_Lfield_Q
            BSD_G2Par13a_primeL_Q
            (BSD_G2Par13a_nz_Q 𝔮 P hP2) : ZMod 2)
          + (BSD_valuationFracOf_Q BSD_Lfield_Q
              BSD_G2Par13a_primeL_Q
              (BSD_G2Par13a_nq_Q 𝔮 P hP2 hq)
              : ZMod 2) := by
        rw [Int.cast_sub, Int.cast_add, hcast, sub_zero]

end Towers.BSD
