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


open Classical in
/-- The quadratic factor identity in `ℚ̄`, for any
    `w`: `q(4w) = (4w − s)(4w − t)` where `s, t` are
    the two sibling roots (Vieta). -/
theorem BSD_G2Par13a_quad_factor_Q
    (s t : BSD_SchaeferRootSet_Q)
    (hs : s ≠ BSD_root0OfEmb_Q)
    (htr : t ≠ BSD_root0OfEmb_Q) (hts : t ≠ s)
    (hfin : BSD_cubicK_Q.roots.toFinset
      = {(BSD_root0OfEmb_Q).1, s.1, t.1})
    (w : BSD_KbarQ) :
    (4 * w) ^ 2
        + (BSD_schaeferEmb0_Q BSD_SchaeferTheta_Q - 4)
          * (4 * w)
        + (BSD_schaeferEmb0_Q BSD_SchaeferTheta_Q ^ 2
          - 4 * BSD_schaeferEmb0_Q BSD_SchaeferTheta_Q
          - 16)
      = (4 * w - s.1) * (4 * w - t.1) := by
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
  rw [← BSD_root0OfEmb_val_Q]
  linear_combination (4 * w) * hsum - hprod

open Classical in
/-- The value of `σ (qM)` for an `L`-embedding `σ`
    of `M`: the quadratic factor at `4 σ(x)`. -/
theorem BSD_G2Par13a_sigma_qM_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0)
    (s t : BSD_SchaeferRootSet_Q)
    (hs : s ≠ BSD_root0OfEmb_Q)
    (htr : t ≠ BSD_root0OfEmb_Q) (hts : t ≠ s)
    (hfin : BSD_cubicK_Q.roots.toFinset
      = {(BSD_root0OfEmb_Q).1, s.1, t.1})
    (σ : ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)
      →ₐ[↥BSD_Lfield_Q] BSD_KbarQ) :
    σ (BSD_G2Par13a_qM_Q 𝔮 P hP2)
      = (4 * σ (BSD_G2Par13a_xM_Q 𝔮 P hP2) - s.1)
        * (4 * σ (BSD_G2Par13a_xM_Q 𝔮 P hP2) - t.1) := by
  classical
  have hσ : σ (BSD_G2Par13a_qM_Q 𝔮 P hP2)
      = (4 * σ (BSD_G2Par13a_xM_Q 𝔮 P hP2)) ^ 2
        + (BSD_schaeferEmb0_Q BSD_SchaeferTheta_Q - 4)
          * (4 * σ (BSD_G2Par13a_xM_Q 𝔮 P hP2))
        + (BSD_schaeferEmb0_Q BSD_SchaeferTheta_Q ^ 2
          - 4 * BSD_schaeferEmb0_Q BSD_SchaeferTheta_Q
          - 16) := by
    show σ (BSD_G2Par13a_qM_Q 𝔮 P hP2) = _
    simp only [BSD_G2Par13a_qM_Q, map_add, map_sub,
      map_mul, map_pow, map_ofNat, AlgHom.commutes,
      BSD_G2Par13a_thetaM_Q, BSD_G2Par13a_thetaL_Q,
      IntermediateField.algebraMap_apply]
  rw [hσ]
  exact BSD_G2Par13a_quad_factor_Q s t hs htr hts hfin _

open Classical in
/-- The norm of `qM`, as a product over the
    `L`-embeddings of `M`, split at the two sibling
    roots. -/
theorem BSD_G2Par13a_norm_qM_prod_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0)
    (s t : BSD_SchaeferRootSet_Q)
    (hs : s ≠ BSD_root0OfEmb_Q)
    (htr : t ≠ BSD_root0OfEmb_Q) (hts : t ≠ s)
    (hfin : BSD_cubicK_Q.roots.toFinset
      = {(BSD_root0OfEmb_Q).1, s.1, t.1})
    [FiniteDimensional ↥BSD_Lfield_Q
      ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)] :
    algebraMap ↥BSD_Lfield_Q BSD_KbarQ
        (BSD_normOf_Q (BSD_G2Par13a_M_Q 𝔮 P hP2)
          (BSD_G2Par13a_qM_Q 𝔮 P hP2))
      = (∏ σ : ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)
            →ₐ[↥BSD_Lfield_Q] BSD_KbarQ,
          (4 * σ (BSD_G2Par13a_xM_Q 𝔮 P hP2) - s.1))
        * (∏ σ : ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)
            →ₐ[↥BSD_Lfield_Q] BSD_KbarQ,
          (4 * σ (BSD_G2Par13a_xM_Q 𝔮 P hP2) - t.1)) := by
  classical
  have h := Algebra.norm_eq_prod_embeddings
    ↥BSD_Lfield_Q BSD_KbarQ
    (BSD_G2Par13a_qM_Q 𝔮 P hP2)
  rw [← Finset.prod_mul_distrib]
  refine h.trans (Finset.prod_congr rfl fun σ _ => ?_)
  exact BSD_G2Par13a_sigma_qM_Q 𝔮 P hP2 s t hs htr hts
    hfin σ

open Classical in
/-- Integrality of the readout value `z` over `L`. -/
theorem BSD_G2Par13a_zK_isIntegral_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0) :
    IsIntegral ↥BSD_Lfield_Q
      ((BSD_readoutCompUnitLocal_Q 𝔮 P hP2 :
          ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ) := by
  haveI : Algebra.IsAlgebraic ℚ BSD_KbarQ :=
    AlgebraicClosure.isAlgebraic ℚ
  have h1 : IsAlgebraic ℚ
      ((BSD_readoutCompUnitLocal_Q 𝔮 P hP2 :
          ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ) :=
    Algebra.IsAlgebraic.isAlgebraic _
  have h2 : IsAlgebraic ↥BSD_Lfield_Q
      ((BSD_readoutCompUnitLocal_Q 𝔮 P hP2 :
          ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ) :=
    h1.tower_top (L := ↥BSD_Lfield_Q)
  exact h2.isIntegral

/-- Integrality of the point `x`-coordinate over `L`. -/
theorem BSD_G2Par13a_xK_isIntegral_Q
    (P : BSD_E143Points BSD_KbarQ) :
    IsIntegral ↥BSD_Lfield_Q (BSD_pointX_Q P) := by
  haveI : Algebra.IsAlgebraic ℚ BSD_KbarQ :=
    AlgebraicClosure.isAlgebraic ℚ
  have h1 : IsAlgebraic ℚ (BSD_pointX_Q P) :=
    Algebra.IsAlgebraic.isAlgebraic _
  have h2 : IsAlgebraic ↥BSD_Lfield_Q
      (BSD_pointX_Q P) :=
    h1.tower_top (L := ↥BSD_Lfield_Q)
  exact h2.isIntegral

open Classical in
/-- The adjoin of `x` is the same field as `M`:
    `z = 4x − θ` and `x = (z + θ)/4`. -/
theorem BSD_G2Par13a_adjoin_xK_eq_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0) :
    IntermediateField.adjoin ↥BSD_Lfield_Q
        {BSD_pointX_Q P.1}
      = BSD_G2Par13a_M_Q 𝔮 P hP2 := by
  classical
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    rw [hx, ← BSD_G2Par13a_xM_val_Q 𝔮 P hP2]
    exact (BSD_G2Par13a_xM_Q 𝔮 P hP2).2
  · show IntermediateField.adjoin ↥BSD_Lfield_Q
        {((BSD_readoutCompUnitLocal_Q 𝔮 P hP2 :
            ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ)}
      ≤ IntermediateField.adjoin ↥BSD_Lfield_Q
        {BSD_pointX_Q P.1}
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    rw [hx]
    have hzval : ((BSD_readoutCompUnitLocal_Q 𝔮 P hP2 :
            ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ)
        = 4 * BSD_pointX_Q P.1
          - BSD_schaeferEmb0_Q BSD_SchaeferTheta_Q :=
      BSD_G2Par13a_zU_val_Q 𝔮 P hP2
    rw [hzval]
    have hxK : BSD_pointX_Q P.1
        ∈ IntermediateField.adjoin ↥BSD_Lfield_Q
          {BSD_pointX_Q P.1} :=
      IntermediateField.mem_adjoin_simple_self
        ↥BSD_Lfield_Q (BSD_pointX_Q P.1)
    have hθ : BSD_schaeferEmb0_Q BSD_SchaeferTheta_Q
        ∈ IntermediateField.adjoin ↥BSD_Lfield_Q
          {BSD_pointX_Q P.1} :=
      IntermediateField.algebraMap_mem
        (IntermediateField.adjoin ↥BSD_Lfield_Q
          {BSD_pointX_Q P.1}) BSD_G2Par13a_thetaL_Q
    have h4 : (4 : BSD_KbarQ) * BSD_pointX_Q P.1
        ∈ IntermediateField.adjoin ↥BSD_Lfield_Q
          {BSD_pointX_Q P.1} := by
      have e : (4 : BSD_KbarQ) * BSD_pointX_Q P.1
          = BSD_pointX_Q P.1 + BSD_pointX_Q P.1
            + BSD_pointX_Q P.1 + BSD_pointX_Q P.1 := by
        ring
      rw [e]
      exact add_mem (add_mem (add_mem hxK hxK) hxK) hxK
    exact sub_mem h4 hθ

open Classical in
/-- `natDegree` of the minimal polynomial of `z` is
    the degree `d = [M : L]`. -/
theorem BSD_G2Par13a_minpoly_zK_natDegree_Q
    (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0) :
    (minpoly ↥BSD_Lfield_Q
      ((BSD_readoutCompUnitLocal_Q 𝔮 P hP2 :
          ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ)).natDegree
      = Module.finrank ↥BSD_Lfield_Q
          ↥(BSD_G2Par13a_M_Q 𝔮 P hP2) :=
  (IntermediateField.adjoin.finrank
    (BSD_G2Par13a_zK_isIntegral_Q 𝔮 P hP2)).symm

open Classical in
/-- `natDegree` of the minimal polynomial of `x` is
    also `d = [M : L]`. -/
theorem BSD_G2Par13a_minpoly_xK_natDegree_Q
    (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0) :
    (minpoly ↥BSD_Lfield_Q
      (BSD_pointX_Q P.1)).natDegree
      = Module.finrank ↥BSD_Lfield_Q
          ↥(BSD_G2Par13a_M_Q 𝔮 P hP2) := by
  classical
  have h := IntermediateField.adjoin.finrank
    (BSD_G2Par13a_xK_isIntegral_Q P.1)
  rw [BSD_G2Par13a_adjoin_xK_eq_Q 𝔮 P hP2] at h
  exact h.symm

open Classical in
/-- The product of `a − 4σ(x)` over the embeddings of
    `M`, transported along the adjoin-integral
    bijection to the roots of the minimal polynomial
    of `z`. -/
theorem BSD_G2Par13a_prod_sub_gen_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0) (a : BSD_KbarQ) :
    (∏ σ : ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)
        →ₐ[↥BSD_Lfield_Q] BSD_KbarQ,
      (a - 4 * σ (BSD_G2Par13a_xM_Q 𝔮 P hP2)))
      = ∏ r ∈ ((minpoly ↥BSD_Lfield_Q
          ((BSD_readoutCompUnitLocal_Q 𝔮 P hP2 :
              ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ)).aroots
          BSD_KbarQ).toFinset,
        (a - BSD_schaeferEmb0_Q BSD_SchaeferTheta_Q
          - r) := by
  classical
  have hz := BSD_G2Par13a_zK_isIntegral_Q 𝔮 P hP2
  haveI : Fintype {x // x ∈ (minpoly ↥BSD_Lfield_Q
      ((BSD_readoutCompUnitLocal_Q 𝔮 P hP2 :
          ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ)).aroots
      BSD_KbarQ} :=
    Fintype.ofEquiv _
      (show (↥(IntermediateField.adjoin ↥BSD_Lfield_Q
            {((BSD_readoutCompUnitLocal_Q 𝔮 P hP2 :
                ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ)})
          →ₐ[↥BSD_Lfield_Q] BSD_KbarQ)
        ≃ {x // x ∈ (minpoly ↥BSD_Lfield_Q
            ((BSD_readoutCompUnitLocal_Q 𝔮 P hP2 :
                ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ)).aroots
            BSD_KbarQ} from
        IntermediateField.algHomAdjoinIntegralEquiv
          ↥BSD_Lfield_Q hz)
  set e : {x // x ∈ (minpoly ↥BSD_Lfield_Q
        ((BSD_readoutCompUnitLocal_Q 𝔮 P hP2 :
            ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ)).aroots
        BSD_KbarQ}
      ≃ (↥(BSD_G2Par13a_M_Q 𝔮 P hP2)
        →ₐ[↥BSD_Lfield_Q] BSD_KbarQ)
    := (IntermediateField.algHomAdjoinIntegralEquiv
      ↥BSD_Lfield_Q hz).symm with he
  rw [Finset.prod_subtype
    (((minpoly ↥BSD_Lfield_Q
        ((BSD_readoutCompUnitLocal_Q 𝔮 P hP2 :
            ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ)).aroots
      BSD_KbarQ).toFinset)
    (fun x => Multiset.mem_toFinset)]
  refine (Fintype.prod_equiv e
    (fun r : {x // x ∈ (minpoly ↥BSD_Lfield_Q
        ((BSD_readoutCompUnitLocal_Q 𝔮 P hP2 :
            ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ)).aroots
        BSD_KbarQ} =>
      a - BSD_schaeferEmb0_Q BSD_SchaeferTheta_Q - r.1)
    (fun σ : ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)
        →ₐ[↥BSD_Lfield_Q] BSD_KbarQ =>
      a - 4 * σ (BSD_G2Par13a_xM_Q 𝔮 P hP2)) ?_).symm
  intro r
  have hgen : (e r)
      (IntermediateField.AdjoinSimple.gen
        ↥BSD_Lfield_Q
        ((BSD_readoutCompUnitLocal_Q 𝔮 P hP2 :
            ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ))
      = r.1 :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen
      ↥BSD_Lfield_Q hz r
  have h1 : (e r) (↑(BSD_G2Par13a_zU_Q 𝔮 P hP2))
      = r.1 := by
    have hbridge : (↑(BSD_G2Par13a_zU_Q 𝔮 P hP2)
        : ↥(BSD_G2Par13a_M_Q 𝔮 P hP2))
        = IntermediateField.AdjoinSimple.gen
          ↥BSD_Lfield_Q
          ((BSD_readoutCompUnitLocal_Q 𝔮 P hP2 :
              ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ) :=
      rfl
    rw [hbridge]
    exact hgen
  have h2 : (e r) (BSD_G2Par13a_thetaM_Q 𝔮 P hP2)
      = BSD_schaeferEmb0_Q BSD_SchaeferTheta_Q := by
    simp only [BSD_G2Par13a_thetaM_Q,
      AlgHom.commutes,
      IntermediateField.algebraMap_apply,
      BSD_G2Par13a_thetaL_Q]
  have hx : (e r) (BSD_G2Par13a_xM_Q 𝔮 P hP2)
      = (r.1 + BSD_schaeferEmb0_Q
          BSD_SchaeferTheta_Q) / 4 := by
    simp only [BSD_G2Par13a_xM_Q, map_div₀,
      map_add, h1, h2, map_ofNat]
  rw [hx]
  ring

open Classical in
/-- The product over the roots of the minimal
    polynomial of `z` is its evaluation. -/
theorem BSD_G2Par13a_eval_minpoly_zK_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0) (a : BSD_KbarQ) :
    (∏ r ∈ ((minpoly ↥BSD_Lfield_Q
        ((BSD_readoutCompUnitLocal_Q 𝔮 P hP2 :
            ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ)).aroots
        BSD_KbarQ).toFinset,
      (a - BSD_schaeferEmb0_Q BSD_SchaeferTheta_Q - r))
      = ((minpoly ↥BSD_Lfield_Q
          ((BSD_readoutCompUnitLocal_Q 𝔮 P hP2 :
              ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ)).map
          (algebraMap ↥BSD_Lfield_Q BSD_KbarQ)).eval
          (a - BSD_schaeferEmb0_Q BSD_SchaeferTheta_Q) := by
  classical
  have hz := BSD_G2Par13a_zK_isIntegral_Q 𝔮 P hP2
  set q := (minpoly ↥BSD_Lfield_Q
      ((BSD_readoutCompUnitLocal_Q 𝔮 P hP2 :
          ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ)).map
      (algebraMap ↥BSD_Lfield_Q BSD_KbarQ) with hq
  have hsep0 : (minpoly ↥BSD_Lfield_Q
      ((BSD_readoutCompUnitLocal_Q 𝔮 P hP2 :
          ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ)).Separable :=
    Algebra.IsSeparable.isSeparable ↥BSD_Lfield_Q _
  have hsep : q.Separable := hsep0.map
  have hnod : q.roots.Nodup :=
    Polynomial.nodup_roots hsep
  have hev := (IsAlgClosed.splits q).eval_eq_prod_roots_of_monic
    ((minpoly.monic hz).map _) (a
      - BSD_schaeferEmb0_Q BSD_SchaeferTheta_Q)
  rw [hev]
  show (∏ r ∈ q.roots.toFinset,
      (a - BSD_schaeferEmb0_Q BSD_SchaeferTheta_Q - r))
    = (q.roots.map
        ((a - BSD_schaeferEmb0_Q BSD_SchaeferTheta_Q)
          - ·)).prod
  show (q.roots.toFinset.val.map
      (fun r => a - BSD_schaeferEmb0_Q
        BSD_SchaeferTheta_Q - r)).prod
    = (q.roots.map
        ((a - BSD_schaeferEmb0_Q BSD_SchaeferTheta_Q)
          - ·)).prod
  rw [Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr hnod]

open Classical in
/-- The comparison polynomial: `4^d · m_x(T/4 + θ/4)`
    in `L[T]`, where `m_x` is the minimal polynomial
    of `x` and `d = [M : L]`. -/
noncomputable def BSD_G2Par13a_cpoly_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0) :
    Polynomial ↥BSD_Lfield_Q :=
  Polynomial.C ((4 : ↥BSD_Lfield_Q)
      ^ (Module.finrank ↥BSD_Lfield_Q
          ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)))
    * (minpoly ↥BSD_Lfield_Q
        (BSD_pointX_Q P.1)).comp
      (Polynomial.C (4 : ↥BSD_Lfield_Q)⁻¹ * Polynomial.X
        + Polynomial.C (BSD_G2Par13a_thetaL_Q
          * (4 : ↥BSD_Lfield_Q)⁻¹))

open Classical in
/-- The mapped comparison polynomial evaluated. -/
theorem BSD_G2Par13a_cpoly_map_eval_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0) (a : BSD_KbarQ) :
    ((BSD_G2Par13a_cpoly_Q 𝔮 P hP2).map
        (algebraMap ↥BSD_Lfield_Q BSD_KbarQ)).eval a
      = (4 : BSD_KbarQ) ^ (Module.finrank ↥BSD_Lfield_Q
          ↥(BSD_G2Par13a_M_Q 𝔮 P hP2))
        * ((minpoly ↥BSD_Lfield_Q
            (BSD_pointX_Q P.1)).map
            (algebraMap ↥BSD_Lfield_Q BSD_KbarQ)).eval
          ((4 : BSD_KbarQ)⁻¹ * a
            + BSD_schaeferEmb0_Q BSD_SchaeferTheta_Q
              * (4 : BSD_KbarQ)⁻¹) := by
  classical
  have hgmap : ((Polynomial.C (4 : ↥BSD_Lfield_Q)⁻¹
        * Polynomial.X
        + Polynomial.C (BSD_G2Par13a_thetaL_Q
          * (4 : ↥BSD_Lfield_Q)⁻¹)).map
        (algebraMap ↥BSD_Lfield_Q BSD_KbarQ))
      = Polynomial.C (4 : BSD_KbarQ)⁻¹ * Polynomial.X
        + Polynomial.C (BSD_schaeferEmb0_Q
            BSD_SchaeferTheta_Q
            * (4 : BSD_KbarQ)⁻¹) := by
    simp only [Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, map_inv₀,
      map_ofNat, map_mul,
      IntermediateField.algebraMap_apply,
      BSD_G2Par13a_thetaL_Q]
  rw [BSD_G2Par13a_cpoly_Q, Polynomial.map_mul,
    Polynomial.map_C, map_pow, map_ofNat,
    Polynomial.map_comp, hgmap, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_comp]
  congr 1
  simp [Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]

open Classical in
/-- The comparison polynomial is monic. -/
theorem BSD_G2Par13a_cpoly_monic_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0) :
    (BSD_G2Par13a_cpoly_Q 𝔮 P hP2).Monic := by
  classical
  have h4 : (4 : ↥BSD_Lfield_Q) ≠ 0 := by norm_num
  have hgdeg : (Polynomial.C (4 : ↥BSD_Lfield_Q)⁻¹
      * Polynomial.X
      + Polynomial.C (BSD_G2Par13a_thetaL_Q
        * (4 : ↥BSD_Lfield_Q)⁻¹)).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_C_mul_X _
        (inv_ne_zero h4)
    · rw [Polynomial.natDegree_C,
        Polynomial.natDegree_C_mul_X _
          (inv_ne_zero h4)]
      exact Nat.zero_lt_one
  have hlc : (BSD_G2Par13a_cpoly_Q 𝔮 P hP2).leadingCoeff
      = (4 : ↥BSD_Lfield_Q) ^ (Module.finrank ↥BSD_Lfield_Q
          ↥(BSD_G2Par13a_M_Q 𝔮 P hP2))
        * ((4 : ↥BSD_Lfield_Q)⁻¹)
          ^ (Module.finrank ↥BSD_Lfield_Q
              ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)) := by
    have key : ∀ (a : ↥BSD_Lfield_Q), a ≠ 0 →
        ∀ (h : Polynomial ↥BSD_Lfield_Q),
        (Polynomial.C a * h).leadingCoeff
          = a * h.leadingCoeff := by
      intro a ha h
      show (Polynomial.C a * h).coeff
          (Polynomial.C a * h).natDegree
        = a * h.coeff h.natDegree
      rw [Polynomial.natDegree_C_mul ha,
        Polynomial.coeff_C_mul]
    have hglc : (Polynomial.C (4 : ↥BSD_Lfield_Q)⁻¹
        * Polynomial.X
        + Polynomial.C (BSD_G2Par13a_thetaL_Q
          * (4 : ↥BSD_Lfield_Q)⁻¹)).leadingCoeff
        = (4 : ↥BSD_Lfield_Q)⁻¹ := by
      rw [Polynomial.leadingCoeff, hgdeg]
      simp [Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C]
    rw [BSD_G2Par13a_cpoly_Q, key _ (pow_ne_zero _ h4),
      Polynomial.leadingCoeff_comp (by
        rw [hgdeg]; exact one_ne_zero),
      (minpoly.monic (BSD_G2Par13a_xK_isIntegral_Q
        P.1)).leadingCoeff, one_mul, hglc,
      BSD_G2Par13a_minpoly_xK_natDegree_Q 𝔮 P hP2]
  rw [Polynomial.Monic, hlc, ← mul_pow,
    mul_inv_cancel₀ h4, one_pow]

open Classical in
/-- The degree of the comparison polynomial is `d`. -/
theorem BSD_G2Par13a_cpoly_natDegree_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0) :
    (BSD_G2Par13a_cpoly_Q 𝔮 P hP2).natDegree
      = Module.finrank ↥BSD_Lfield_Q
          ↥(BSD_G2Par13a_M_Q 𝔮 P hP2) := by
  classical
  have h4 : (4 : ↥BSD_Lfield_Q) ≠ 0 := by norm_num
  have hgdeg : (Polynomial.C (4 : ↥BSD_Lfield_Q)⁻¹
      * Polynomial.X
      + Polynomial.C (BSD_G2Par13a_thetaL_Q
        * (4 : ↥BSD_Lfield_Q)⁻¹)).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_C_mul_X _
        (inv_ne_zero h4)
    · rw [Polynomial.natDegree_C,
        Polynomial.natDegree_C_mul_X _
          (inv_ne_zero h4)]
      exact Nat.zero_lt_one
  rw [BSD_G2Par13a_cpoly_Q,
    Polynomial.natDegree_C_mul (pow_ne_zero _ h4),
    Polynomial.natDegree_comp, hgdeg, mul_one,
    BSD_G2Par13a_minpoly_xK_natDegree_Q 𝔮 P hP2]

open Classical in
/-- The minimal polynomial of `z` is the comparison
    polynomial. -/
theorem BSD_G2Par13a_minpoly_zK_eq_cpoly_Q
    (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0) :
    minpoly ↥BSD_Lfield_Q
        ((BSD_readoutCompUnitLocal_Q 𝔮 P hP2 :
            ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ)
      = BSD_G2Par13a_cpoly_Q 𝔮 P hP2 := by
  classical
  have hz := BSD_G2Par13a_zK_isIntegral_Q 𝔮 P hP2
  have haeval : Polynomial.aeval
      ((BSD_readoutCompUnitLocal_Q 𝔮 P hP2 :
          ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ)
      (BSD_G2Par13a_cpoly_Q 𝔮 P hP2) = 0 := by
    have h0 : ((minpoly ↥BSD_Lfield_Q
        (BSD_pointX_Q P.1)).map
        (algebraMap ↥BSD_Lfield_Q BSD_KbarQ)).eval
        (BSD_pointX_Q P.1) = 0 := by
      have h := minpoly.aeval ↥BSD_Lfield_Q
        (BSD_pointX_Q P.1)
      rwa [Polynomial.aeval_def, ← Polynomial.eval_map]
        at h
    have hgx : (4 : BSD_KbarQ)⁻¹
        * ((BSD_readoutCompUnitLocal_Q 𝔮 P hP2 :
            ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ)
        + BSD_schaeferEmb0_Q BSD_SchaeferTheta_Q
          * (4 : BSD_KbarQ)⁻¹
        = BSD_pointX_Q P.1 := by
      have hzval : ((BSD_readoutCompUnitLocal_Q 𝔮 P hP2 :
            ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ)
          = 4 * BSD_pointX_Q P.1
            - BSD_schaeferEmb0_Q BSD_SchaeferTheta_Q :=
        BSD_G2Par13a_zU_val_Q 𝔮 P hP2
      linear_combination (4 : BSD_KbarQ)⁻¹ * hzval
    rw [Polynomial.aeval_def, ← Polynomial.eval_map,
      BSD_G2Par13a_cpoly_map_eval_Q 𝔮 P hP2, hgx, h0,
      mul_zero]
  have hdiv : minpoly ↥BSD_Lfield_Q
        ((BSD_readoutCompUnitLocal_Q 𝔮 P hP2 :
            ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ)
      ∣ BSD_G2Par13a_cpoly_Q 𝔮 P hP2 :=
    minpoly.dvd ↥BSD_Lfield_Q _ haeval
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic hz) (BSD_G2Par13a_cpoly_monic_Q
      𝔮 P hP2) hdiv
    ((BSD_G2Par13a_cpoly_natDegree_Q 𝔮 P hP2).trans
      (BSD_G2Par13a_minpoly_zK_natDegree_Q
        𝔮 P hP2).symm).le).symm

open Classical in
/-- The evaluation of the minimal polynomial of `z`
    at `a − θ`, in terms of the minimal polynomial of
    `x` at `a/4`. -/
theorem BSD_G2Par13a_eval_minpoly_zK_comp_Q
    (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0) (a : BSD_KbarQ) :
    ((minpoly ↥BSD_Lfield_Q
        ((BSD_readoutCompUnitLocal_Q 𝔮 P hP2 :
            ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ)).map
        (algebraMap ↥BSD_Lfield_Q BSD_KbarQ)).eval
        (a - BSD_schaeferEmb0_Q BSD_SchaeferTheta_Q)
      = (4 : BSD_KbarQ) ^ (Module.finrank ↥BSD_Lfield_Q
          ↥(BSD_G2Par13a_M_Q 𝔮 P hP2))
        * ((minpoly ↥BSD_Lfield_Q
            (BSD_pointX_Q P.1)).map
            (algebraMap ↥BSD_Lfield_Q BSD_KbarQ)).eval
          (a / 4) := by
  classical
  rw [BSD_G2Par13a_minpoly_zK_eq_cpoly_Q 𝔮 P hP2,
    BSD_G2Par13a_cpoly_map_eval_Q 𝔮 P hP2]
  congr 2
  field_simp
  ring

/-- The field `S = L(θ₂)`: the adjoin of one sibling
    root. -/
@[reducible] noncomputable def BSD_G2Par13a_S_Q
    (s : BSD_SchaeferRootSet_Q) :
    IntermediateField ↥BSD_Lfield_Q BSD_KbarQ :=
  IntermediateField.adjoin ↥BSD_Lfield_Q {s.1}

/-- The generator of `S` as an element of `S`. -/
noncomputable def BSD_G2Par13a_genS_Q
    (s : BSD_SchaeferRootSet_Q) :
    ↥(BSD_G2Par13a_S_Q s) :=
  ⟨s.1, IntermediateField.mem_adjoin_simple_self
    ↥BSD_Lfield_Q s.1⟩

/-- The quadratic `q(T) = T² + (θ−4)T + (θ²−4θ−16)`
    in `L[T]`: the minimal polynomial of a sibling
    root over `L`. -/
noncomputable def BSD_G2Par13a_qpoly_Q :
    Polynomial ↥BSD_Lfield_Q :=
  Polynomial.X ^ 2
    + Polynomial.C (BSD_G2Par13a_thetaL_Q - 4)
      * Polynomial.X
    + Polynomial.C (BSD_G2Par13a_thetaL_Q ^ 2
      - 4 * BSD_G2Par13a_thetaL_Q - 16)

open Classical in
/-- The mapped quadratic factors over the two
    sibling roots. -/
theorem BSD_G2Par13a_qpoly_map_Q
    (s t : BSD_SchaeferRootSet_Q)
    (hs : s ≠ BSD_root0OfEmb_Q)
    (htr : t ≠ BSD_root0OfEmb_Q) (hts : t ≠ s)
    (hfin : BSD_cubicK_Q.roots.toFinset
      = {(BSD_root0OfEmb_Q).1, s.1, t.1}) :
    (BSD_G2Par13a_qpoly_Q).map
        (algebraMap ↥BSD_Lfield_Q BSD_KbarQ)
      = (Polynomial.X - Polynomial.C s.1)
        * (Polynomial.X - Polynomial.C t.1) := by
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
  have hfac : (Polynomial.X - Polynomial.C s.1)
        * (Polynomial.X - Polynomial.C t.1)
      = Polynomial.X ^ 2
        + Polynomial.C (-(s.1 + t.1)) * Polynomial.X
        + Polynomial.C (s.1 * t.1) := by
    rw [show Polynomial.C (-(s.1 + t.1))
        = -(Polynomial.C s.1 + Polynomial.C t.1) by
      rw [map_neg, Polynomial.C_add],
      show Polynomial.C (s.1 * t.1)
        = Polynomial.C s.1 * Polynomial.C t.1 by
      rw [Polynomial.C_mul]]
    ring
  have hθL : (algebraMap ↥BSD_Lfield_Q BSD_KbarQ)
        BSD_G2Par13a_thetaL_Q = (BSD_root0OfEmb_Q).1 :=
    rfl
  have hexp : (BSD_G2Par13a_qpoly_Q).map
        (algebraMap ↥BSD_Lfield_Q BSD_KbarQ)
      = Polynomial.X ^ 2
        + Polynomial.C ((BSD_root0OfEmb_Q).1 - 4)
          * Polynomial.X
        + Polynomial.C ((BSD_root0OfEmb_Q).1 ^ 2
          - 4 * (BSD_root0OfEmb_Q).1 - 16) := by
    simp only [BSD_G2Par13a_qpoly_Q, Polynomial.map_add,
      Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_mul, Polynomial.map_C]
    simp only [map_sub, map_pow, map_mul, map_ofNat, hθL]
  rw [hexp, hfac,
    show (-(s.1 + t.1)) = (BSD_root0OfEmb_Q).1 - 4 by
      rw [hsum]; ring, hprod]

/-- The degree of the quadratic is `2`. -/
theorem BSD_G2Par13a_qpoly_natDegree_Q :
    (BSD_G2Par13a_qpoly_Q).natDegree = 2 := by
  classical
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · apply Polynomial.natDegree_le_of_degree_le
    have e1 : (Polynomial.X ^ 2 :
        Polynomial ↥BSD_Lfield_Q).degree ≤ 2 :=
      Polynomial.degree_X_pow_le _
    have e2 : (Polynomial.C (BSD_G2Par13a_thetaL_Q - 4)
        * Polynomial.X).degree ≤ 2 :=
      (Polynomial.degree_C_mul_X_le _).trans (by
        exact_mod_cast (show (1 : ℕ) ≤ 2 by norm_num))
    have e3 : (Polynomial.C (BSD_G2Par13a_thetaL_Q ^ 2
        - 4 * BSD_G2Par13a_thetaL_Q - 16)).degree ≤ 2 :=
      Polynomial.degree_C_le.trans (by
        exact_mod_cast (show (0 : ℕ) ≤ 2 by norm_num))
    exact (Polynomial.degree_add_le _ _).trans
      (max_le ((Polynomial.degree_add_le _ _).trans
        (max_le e1 e2)) e3)
  · simp only [BSD_G2Par13a_qpoly_Q, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C]
    simp

/-- The quadratic is monic. -/
theorem BSD_G2Par13a_qpoly_monic_Q :
    (BSD_G2Par13a_qpoly_Q).Monic := by
  classical
  rw [Polynomial.Monic, Polynomial.leadingCoeff,
    BSD_G2Par13a_qpoly_natDegree_Q]
  simp only [BSD_G2Par13a_qpoly_Q, Polynomial.coeff_add,
    Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
    Polynomial.coeff_X, Polynomial.coeff_C]
  simp

open Classical in
/-- The quadratic has no root in `L`: a root would
    equal a sibling root in `ℚ̄`, and sibling roots
    are not in `L`. -/
theorem BSD_G2Par13a_qpoly_no_root_Q
    (s t : BSD_SchaeferRootSet_Q)
    (hs : s ≠ BSD_root0OfEmb_Q)
    (htr : t ≠ BSD_root0OfEmb_Q) (hts : t ≠ s)
    (hfin : BSD_cubicK_Q.roots.toFinset
      = {(BSD_root0OfEmb_Q).1, s.1, t.1}) :
    ∀ x : ↥BSD_Lfield_Q,
      (BSD_G2Par13a_qpoly_Q).eval x ≠ 0 := by
  classical
  intro x hx
  have hmap : (BSD_G2Par13a_qpoly_Q).eval₂
        (algebraMap ↥BSD_Lfield_Q BSD_KbarQ)
        ((algebraMap ↥BSD_Lfield_Q BSD_KbarQ) x) = 0 := by
    rw [Polynomial.eval₂_at_apply, hx, map_zero]
  rw [← Polynomial.eval_map,
    BSD_G2Par13a_qpoly_map_Q s t hs htr hts hfin,
    Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_C] at hmap
  rcases mul_eq_zero.mp hmap with h | h
  · have hxs : (x : BSD_KbarQ) = s.1 :=
      sub_eq_zero.mp h
    have hmem : s.1 ∈ BSD_Lfield_Q := hxs ▸ x.2
    exact BSD_root_not_mem_Lfield_Q s hs hmem
  · have hxt : (x : BSD_KbarQ) = t.1 :=
      sub_eq_zero.mp h
    have hmem : t.1 ∈ BSD_Lfield_Q := hxt ▸ x.2
    exact BSD_root_not_mem_Lfield_Q t htr hmem

open Classical in
/-- The quadratic is irreducible over `L`
    (degree `2`, no root in `L`). -/
theorem BSD_G2Par13a_qpoly_irreducible_Q
    (s t : BSD_SchaeferRootSet_Q)
    (hs : s ≠ BSD_root0OfEmb_Q)
    (htr : t ≠ BSD_root0OfEmb_Q) (hts : t ≠ s)
    (hfin : BSD_cubicK_Q.roots.toFinset
      = {(BSD_root0OfEmb_Q).1, s.1, t.1}) :
    Irreducible BSD_G2Par13a_qpoly_Q := by
  classical
  have hroot := BSD_G2Par13a_qpoly_no_root_Q s t hs htr
    hts hfin
  have hdeg := BSD_G2Par13a_qpoly_natDegree_Q
  have hne : BSD_G2Par13a_qpoly_Q ≠ 0 :=
    (BSD_G2Par13a_qpoly_monic_Q).ne_zero
  constructor
  · intro hu
    obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.mp hu
    have h0 : (BSD_G2Par13a_qpoly_Q).natDegree = 0 := by
      rw [← hr]
      exact Polynomial.natDegree_C r
    rw [hdeg] at h0
    exact (by norm_num : (2 : ℕ) ≠ 0) h0
  · intro a b hab
    have ha0 : a ≠ 0 := fun h => by
      rw [h, zero_mul] at hab; exact hne hab
    have hb0 : b ≠ 0 := fun h => by
      rw [h, mul_zero] at hab; exact hne hab
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab,
        hdeg]
    have hroot_of_deg1 : ∀ u v :
        Polynomial ↥BSD_Lfield_Q, u.natDegree = 1 →
        BSD_G2Par13a_qpoly_Q = u * v → False := by
      intro u v hu huv
      obtain ⟨c1, hc1, c0, hform⟩ :=
        Polynomial.natDegree_eq_one.mp hu
      have hev : u.eval (-c0 / c1) = 0 := by
        rw [← hform]
        simp only [Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        field_simp
        ring
      have hq0 : (BSD_G2Par13a_qpoly_Q).eval
          (-c0 / c1) = 0 := by
        rw [huv, Polynomial.eval_mul, hev, zero_mul]
      exact hroot _ hq0
    rcases (by omega : a.natDegree = 0 ∨ a.natDegree = 1
        ∨ a.natDegree = 2) with h0 | h1 | h2
    · left
      have haC : a = Polynomial.C (a.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero h0
      have hc0 : a.coeff 0 ≠ 0 := fun h => by
        rw [haC, h] at ha0; simp at ha0
      rw [haC]
      exact Polynomial.isUnit_C.mpr
        (isUnit_iff_ne_zero.mpr hc0)
    · exact (hroot_of_deg1 a b h1 hab).elim
    · right
      have hb1 : b.natDegree = 0 := by omega
      have hbC : b = Polynomial.C (b.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero hb1
      have hc0 : b.coeff 0 ≠ 0 := fun h => by
        rw [hbC, h] at hb0; simp at hb0
      rw [hbC]
      exact Polynomial.isUnit_C.mpr
        (isUnit_iff_ne_zero.mpr hc0)

open Classical in
/-- The minimal polynomial of a sibling root over
    `L` is the quadratic. -/
theorem BSD_G2Par13a_minpoly_s_Q
    (s t : BSD_SchaeferRootSet_Q)
    (hs : s ≠ BSD_root0OfEmb_Q)
    (htr : t ≠ BSD_root0OfEmb_Q) (hts : t ≠ s)
    (hfin : BSD_cubicK_Q.roots.toFinset
      = {(BSD_root0OfEmb_Q).1, s.1, t.1}) :
    minpoly ↥BSD_Lfield_Q s.1
      = BSD_G2Par13a_qpoly_Q := by
  classical
  refine (minpoly.eq_of_irreducible_of_monic
    (BSD_G2Par13a_qpoly_irreducible_Q s t hs htr hts
      hfin) ?_ BSD_G2Par13a_qpoly_monic_Q).symm
  rw [Polynomial.aeval_def, ← Polynomial.eval_map,
    BSD_G2Par13a_qpoly_map_Q s t hs htr hts hfin,
    Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, sub_self,
    zero_mul]

/-- Integrality of a sibling root over `L`. -/
theorem BSD_G2Par13a_s_isIntegral_Q
    (s : BSD_SchaeferRootSet_Q) :
    IsIntegral ↥BSD_Lfield_Q s.1 := by
  haveI : Algebra.IsAlgebraic ℚ BSD_KbarQ :=
    AlgebraicClosure.isAlgebraic ℚ
  have h1 : IsAlgebraic ℚ s.1 :=
    Algebra.IsAlgebraic.isAlgebraic _
  have h2 : IsAlgebraic ↥BSD_Lfield_Q s.1 :=
    h1.tower_top (L := ↥BSD_Lfield_Q)
  exact h2.isIntegral

open Classical in
/-- The degree `[S : L]` is `2`. -/
theorem BSD_G2Par13a_S_finrank_Q
    (s t : BSD_SchaeferRootSet_Q)
    (hs : s ≠ BSD_root0OfEmb_Q)
    (htr : t ≠ BSD_root0OfEmb_Q) (hts : t ≠ s)
    (hfin : BSD_cubicK_Q.roots.toFinset
      = {(BSD_root0OfEmb_Q).1, s.1, t.1}) :
    Module.finrank ↥BSD_Lfield_Q
        ↥(BSD_G2Par13a_S_Q s) = 2 := by
  classical
  have h := IntermediateField.adjoin.finrank
    (BSD_G2Par13a_s_isIntegral_Q s)
  rw [BSD_G2Par13a_minpoly_s_Q s t hs htr hts hfin,
    BSD_G2Par13a_qpoly_natDegree_Q] at h
  exact h

/-- The element `w_S := m_x(θ₂/4)` of `S`, where
    `m_x` is the minimal polynomial of `x` over
    `L`. -/
noncomputable def BSD_G2Par13a_wS_Q
    (P : BSD_E143Points BSD_KbarQ)
    (s : BSD_SchaeferRootSet_Q) :
    ↥(BSD_G2Par13a_S_Q s) :=
  Polynomial.aeval (BSD_G2Par13a_genS_Q s / 4)
    (minpoly ↥BSD_Lfield_Q (BSD_pointX_Q P))

open Classical in
/-- The norm of `w_S` from `S`, evaluated in `ℚ̄`:
    the product of `m_x` at the two sibling roots
    over `4`. -/
theorem BSD_G2Par13a_norm_wS_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0)
    (s t : BSD_SchaeferRootSet_Q)
    (hs : s ≠ BSD_root0OfEmb_Q)
    (htr : t ≠ BSD_root0OfEmb_Q) (hts : t ≠ s)
    (hfin : BSD_cubicK_Q.roots.toFinset
      = {(BSD_root0OfEmb_Q).1, s.1, t.1}) :
    algebraMap ↥BSD_Lfield_Q BSD_KbarQ
        (BSD_normOf_Q (BSD_G2Par13a_S_Q s)
          (BSD_G2Par13a_wS_Q P.1 s))
      = ((minpoly ↥BSD_Lfield_Q
            (BSD_pointX_Q P.1)).map
            (algebraMap ↥BSD_Lfield_Q BSD_KbarQ)).eval
          (s.1 / 4)
        * ((minpoly ↥BSD_Lfield_Q
            (BSD_pointX_Q P.1)).map
            (algebraMap ↥BSD_Lfield_Q BSD_KbarQ)).eval
          (t.1 / 4) := by
  classical
  have hbc : s.1 ≠ t.1 :=
    fun h => hts (Subtype.ext h.symm)
  have hsi := BSD_G2Par13a_s_isIntegral_Q s
  haveI : Fintype {x // x ∈ (minpoly ↥BSD_Lfield_Q
      s.1).aroots BSD_KbarQ} :=
    Fintype.ofEquiv _
      (show (↥(IntermediateField.adjoin ↥BSD_Lfield_Q
            {s.1})
          →ₐ[↥BSD_Lfield_Q] BSD_KbarQ)
        ≃ {x // x ∈ (minpoly ↥BSD_Lfield_Q s.1).aroots
            BSD_KbarQ} from
        IntermediateField.algHomAdjoinIntegralEquiv
          ↥BSD_Lfield_Q hsi)
  set e : {x // x ∈ (minpoly ↥BSD_Lfield_Q s.1).aroots
        BSD_KbarQ}
      ≃ (↥(BSD_G2Par13a_S_Q s)
        →ₐ[↥BSD_Lfield_Q] BSD_KbarQ)
    := (IntermediateField.algHomAdjoinIntegralEquiv
      ↥BSD_Lfield_Q hsi).symm with he
  have hnorm : algebraMap ↥BSD_Lfield_Q BSD_KbarQ
        (BSD_normOf_Q (BSD_G2Par13a_S_Q s)
          (BSD_G2Par13a_wS_Q P.1 s))
      = ∏ τ : ↥(BSD_G2Par13a_S_Q s)
          →ₐ[↥BSD_Lfield_Q] BSD_KbarQ,
        τ (BSD_G2Par13a_wS_Q P.1 s) :=
    Algebra.norm_eq_prod_embeddings ↥BSD_Lfield_Q
      BSD_KbarQ (BSD_G2Par13a_wS_Q P.1 s)
  rw [hnorm]
  have hstep : ∀ τ : ↥(BSD_G2Par13a_S_Q s)
        →ₐ[↥BSD_Lfield_Q] BSD_KbarQ,
      τ (BSD_G2Par13a_wS_Q P.1 s)
        = ((minpoly ↥BSD_Lfield_Q
            (BSD_pointX_Q P.1)).map
            (algebraMap ↥BSD_Lfield_Q BSD_KbarQ)).eval
          (τ (BSD_G2Par13a_genS_Q s) / 4) := by
    intro τ
    rw [BSD_G2Par13a_wS_Q,
      ← Polynomial.aeval_algHom_apply]
    simp only [map_div₀, map_ofNat]
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
  rw [Finset.prod_congr rfl (fun τ _ => hstep τ)]
  have hprod := Fintype.prod_equiv e
    (fun y : {x // x ∈ (minpoly ↥BSD_Lfield_Q s.1).aroots
        BSD_KbarQ} =>
      ((minpoly ↥BSD_Lfield_Q
          (BSD_pointX_Q P.1)).map
          (algebraMap ↥BSD_Lfield_Q BSD_KbarQ)).eval
        (y.1 / 4))
    (fun τ : ↥(BSD_G2Par13a_S_Q s)
        →ₐ[↥BSD_Lfield_Q] BSD_KbarQ =>
      ((minpoly ↥BSD_Lfield_Q
          (BSD_pointX_Q P.1)).map
          (algebraMap ↥BSD_Lfield_Q BSD_KbarQ)).eval
        (τ (BSD_G2Par13a_genS_Q s) / 4)) (by
      intro y
      have hgen : (e y)
          (IntermediateField.AdjoinSimple.gen
            ↥BSD_Lfield_Q s.1) = y.1 :=
        IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen
          ↥BSD_Lfield_Q hsi y
      have hbridge : BSD_G2Par13a_genS_Q s
          = IntermediateField.AdjoinSimple.gen
            ↥BSD_Lfield_Q s.1 := rfl
      rw [hbridge, hgen])
  rw [← hprod]
  rw [← Finset.prod_subtype
    (((minpoly ↥BSD_Lfield_Q s.1).aroots
      BSD_KbarQ).toFinset)
    (fun x => Multiset.mem_toFinset)
    (fun r => ((minpoly ↥BSD_Lfield_Q
        (BSD_pointX_Q P.1)).map
        (algebraMap ↥BSD_Lfield_Q BSD_KbarQ)).eval
      (r / 4))]
  rw [BSD_G2Par13a_minpoly_s_Q s t hs htr hts hfin]
  have hroots : ((BSD_G2Par13a_qpoly_Q).aroots
        BSD_KbarQ).toFinset
      = ({s.1, t.1} : Finset BSD_KbarQ) := by
    show ((BSD_G2Par13a_qpoly_Q).map
        (algebraMap ↥BSD_Lfield_Q BSD_KbarQ)).roots.toFinset
      = {s.1, t.1}
    have hne : (Polynomial.X - Polynomial.C s.1)
        * (Polynomial.X - Polynomial.C t.1) ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero s.1)
        (Polynomial.X_sub_C_ne_zero t.1)
    rw [BSD_G2Par13a_qpoly_map_Q s t hs htr hts hfin,
      Polynomial.roots_mul hne,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    ext x
    simp [Multiset.mem_toFinset]
  rw [hroots, Finset.prod_pair hbc]

open Classical in
/-- The number of `L`-embeddings of `M` into `ℚ̄` is
    `d = [M : L]`. -/
theorem BSD_G2Par13a_card_embeddings_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0) :
    Fintype.card (↥(BSD_G2Par13a_M_Q 𝔮 P hP2)
        →ₐ[↥BSD_Lfield_Q] BSD_KbarQ)
      = Module.finrank ↥BSD_Lfield_Q
          ↥(BSD_G2Par13a_M_Q 𝔮 P hP2) := by
  classical
  rw [← Nat.card_eq_fintype_card]
  show Nat.card (↥(IntermediateField.adjoin
        ↥BSD_Lfield_Q
        {((BSD_readoutCompUnitLocal_Q 𝔮 P hP2 :
            ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ)})
      →ₐ[↥BSD_Lfield_Q] BSD_KbarQ) = _
  rw [IntermediateField.card_algHom_adjoin_integral
    ↥BSD_Lfield_Q
    (BSD_G2Par13a_zK_isIntegral_Q 𝔮 P hP2)
    (Algebra.IsSeparable.isSeparable ↥BSD_Lfield_Q _)
    (IsAlgClosed.splits _),
    BSD_G2Par13a_minpoly_zK_natDegree_Q 𝔮 P hP2]

open Classical in
/-- One factor of the norm product: `∏σ (4σ(x) − a)`
    evaluated through the roots of the minimal
    polynomial of `z`. -/
theorem BSD_G2Par13a_prod_factor_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0) (a : BSD_KbarQ) :
    (∏ σ : ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)
        →ₐ[↥BSD_Lfield_Q] BSD_KbarQ,
      (4 * σ (BSD_G2Par13a_xM_Q 𝔮 P hP2) - a))
      = (-1) ^ (Module.finrank ↥BSD_Lfield_Q
          ↥(BSD_G2Par13a_M_Q 𝔮 P hP2))
        * ((4 : BSD_KbarQ) ^ (Module.finrank
            ↥BSD_Lfield_Q
            ↥(BSD_G2Par13a_M_Q 𝔮 P hP2))
          * ((minpoly ↥BSD_Lfield_Q
              (BSD_pointX_Q P.1)).map
              (algebraMap ↥BSD_Lfield_Q
                BSD_KbarQ)).eval (a / 4)) := by
  classical
  have hstep1 : (∏ σ : ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)
        →ₐ[↥BSD_Lfield_Q] BSD_KbarQ,
      (4 * σ (BSD_G2Par13a_xM_Q 𝔮 P hP2) - a))
      = ∏ σ : ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)
          →ₐ[↥BSD_Lfield_Q] BSD_KbarQ,
        (-(a - 4 * σ (BSD_G2Par13a_xM_Q 𝔮 P hP2))) :=
    Finset.prod_congr rfl (fun σ _ => by ring)
  have hstep2 : (∏ σ : ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)
        →ₐ[↥BSD_Lfield_Q] BSD_KbarQ,
      (-(a - 4 * σ (BSD_G2Par13a_xM_Q 𝔮 P hP2))))
      = (-1) ^ (Fintype.card
          (↥(BSD_G2Par13a_M_Q 𝔮 P hP2)
            →ₐ[↥BSD_Lfield_Q] BSD_KbarQ))
        * ∏ σ : ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)
            →ₐ[↥BSD_Lfield_Q] BSD_KbarQ,
          (a - 4 * σ (BSD_G2Par13a_xM_Q 𝔮 P hP2)) := by
    rw [show (∏ σ : ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)
          →ₐ[↥BSD_Lfield_Q] BSD_KbarQ,
        (-(a - 4 * σ (BSD_G2Par13a_xM_Q 𝔮 P hP2))))
        = ∏ σ : ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)
            →ₐ[↥BSD_Lfield_Q] BSD_KbarQ,
          ((-1 : BSD_KbarQ)
            * (a - 4 * σ (BSD_G2Par13a_xM_Q 𝔮 P hP2)))
      from Finset.prod_congr rfl
        (fun σ _ => (neg_one_mul _).symm),
      Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ]
  rw [hstep1, hstep2, BSD_G2Par13a_card_embeddings_Q
    𝔮 P hP2, BSD_G2Par13a_prod_sub_gen_Q 𝔮 P hP2,
    BSD_G2Par13a_eval_minpoly_zK_Q 𝔮 P hP2,
    BSD_G2Par13a_eval_minpoly_zK_comp_Q 𝔮 P hP2]

open Classical in
/-- **Piece 3 assembly.** The norm of `qM` from `M`
    is `16^d` times the norm of `w_S` from `S`, as
    elements of `L`. -/
theorem BSD_G2Par13a_norm_qM_eq_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0)
    (s t : BSD_SchaeferRootSet_Q)
    (hs : s ≠ BSD_root0OfEmb_Q)
    (htr : t ≠ BSD_root0OfEmb_Q) (hts : t ≠ s)
    (hfin : BSD_cubicK_Q.roots.toFinset
      = {(BSD_root0OfEmb_Q).1, s.1, t.1}) :
    BSD_normOf_Q (BSD_G2Par13a_M_Q 𝔮 P hP2)
        (BSD_G2Par13a_qM_Q 𝔮 P hP2)
      = (16 : ↥BSD_Lfield_Q) ^ (Module.finrank
          ↥BSD_Lfield_Q
          ↥(BSD_G2Par13a_M_Q 𝔮 P hP2))
        * BSD_normOf_Q (BSD_G2Par13a_S_Q s)
          (BSD_G2Par13a_wS_Q P.1 s) := by
  classical
  haveI : FiniteDimensional ↥BSD_Lfield_Q
      ↥(BSD_G2Par13a_M_Q 𝔮 P hP2) :=
    IntermediateField.adjoin.finiteDimensional
      (BSD_G2Par13a_zK_isIntegral_Q 𝔮 P hP2)
  have hinj : Function.Injective
      (algebraMap ↥BSD_Lfield_Q BSD_KbarQ) :=
    fun a b h => Subtype.ext h
  apply hinj
  rw [BSD_G2Par13a_norm_qM_prod_Q 𝔮 P hP2 s t hs htr
    hts hfin, BSD_G2Par13a_prod_factor_Q 𝔮 P hP2 s.1,
    BSD_G2Par13a_prod_factor_Q 𝔮 P hP2 t.1, map_mul,
    map_pow, map_ofNat, BSD_G2Par13a_norm_wS_Q 𝔮 P hP2
    s t hs htr hts hfin]
  set d := Module.finrank ↥BSD_Lfield_Q
    ↥(BSD_G2Par13a_M_Q 𝔮 P hP2) with hd
  set E1 := ((minpoly ↥BSD_Lfield_Q
      (BSD_pointX_Q P.1)).map
      (algebraMap ↥BSD_Lfield_Q BSD_KbarQ)).eval
      (s.1 / 4) with hE1
  set E2 := ((minpoly ↥BSD_Lfield_Q
      (BSD_pointX_Q P.1)).map
      (algebraMap ↥BSD_Lfield_Q BSD_KbarQ)).eval
      (t.1 / 4) with hE2
  have hsign : ((-1 : BSD_KbarQ) ^ d) ^ 2 = 1 := by
    calc ((-1 : BSD_KbarQ) ^ d) ^ 2
        = (-1) ^ (2 * d) := by
          rw [← pow_mul, mul_comm d 2]
    _ = ((-1) ^ 2) ^ d := by rw [pow_mul]
    _ = 1 := by norm_num
  have h16 : (16 : BSD_KbarQ) ^ d
      = (4 : BSD_KbarQ) ^ d * (4 : BSD_KbarQ) ^ d := by
    conv_lhs => rw [show (16 : BSD_KbarQ) = 4 ^ 2 by
      norm_num, ← pow_mul, two_mul, pow_add]
  have hcomb : ((-1 : BSD_KbarQ) ^ d
        * ((4 : BSD_KbarQ) ^ d * E1))
      * ((-1 : BSD_KbarQ) ^ d
        * ((4 : BSD_KbarQ) ^ d * E2))
      = (((-1 : BSD_KbarQ) ^ d) ^ 2)
        * (((4 : BSD_KbarQ) ^ d * (4 : BSD_KbarQ) ^ d)
          * (E1 * E2)) := by
    ring
  rw [h16, hcomb, hsign, one_mul]

open Classical in
/-- Helper: equal parities give equal casts in
    `ZMod 2`. -/
theorem BSD_G2Par13a_cast_eq_of_even_iff {a b : ℤ}
    (h : Even a ↔ Even b) :
    (a : ZMod 2) = (b : ZMod 2) := by
  rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd,
    Nat.cast_ofNat, ← even_iff_two_dvd]
  exact Int.even_sub.mpr h.symm

open Classical in
/-- `wS ≠ 0`: its `S`-norm is the `M`-norm of `qM`
    up to the nonzero factor `16 ^ d`, and `qM ≠ 0`. -/
theorem BSD_G2Par13a_wS_ne_zero_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0)
    (s t : BSD_SchaeferRootSet_Q)
    (hs : s ≠ BSD_root0OfEmb_Q)
    (htr : t ≠ BSD_root0OfEmb_Q) (hts : t ≠ s)
    (hfin : BSD_cubicK_Q.roots.toFinset
      = {(BSD_root0OfEmb_Q).1, s.1, t.1})
    [FiniteDimensional ↥BSD_Lfield_Q
      ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)]
    [FiniteDimensional ↥BSD_Lfield_Q
      ↥(BSD_G2Par13a_S_Q s)] :
    BSD_G2Par13a_wS_Q P.1 s ≠ 0 := by
  intro hw
  have hnorm : BSD_normOf_Q (BSD_G2Par13a_S_Q s)
      (BSD_G2Par13a_wS_Q P.1 s) = 0 := by
    rw [hw]
    exact Algebra.norm_zero
  have h2 : BSD_normOf_Q (BSD_G2Par13a_M_Q 𝔮 P hP2)
      (BSD_G2Par13a_qM_Q 𝔮 P hP2) = 0 := by
    rw [BSD_G2Par13a_norm_qM_eq_Q 𝔮 P hP2 s t hs htr
      hts hfin, hnorm, mul_zero]
  exact (BSD_normOf_ne_zero_Q
    (BSD_G2Par13a_M_Q 𝔮 P hP2)
    (BSD_G2Par13a_qM_Q 𝔮 P hP2)
    (BSD_G2Par13a_qM_ne_zero_Q 𝔮 P hP2 s t hs htr
      hts hfin)) h2

open Classical in
/-- **Piece 4 hypothesis form, consumed here**: if every
    prime of `S` above `𝔭L` has even inertia degree, the
    `𝔭L`-valuation of `Norm_{S/L}(wS)` is even — by
    (b2-core) at `S`, each summand carries the inertia
    degree as a factor. The hypothesis is the named
    remaining gap of the 13a part (the `√5` residue
    argument: `κ(𝔭L) = 𝔽₁₃`, `5` a nonsquare there,
    `w̄² = 5̄` at each `𝔓`); it is carried, not
    discharged. -/
theorem BSD_G2Par13a_normS_val_cast_zero_Q
    (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0)
    (s t : BSD_SchaeferRootSet_Q)
    (hs : s ≠ BSD_root0OfEmb_Q)
    (htr : t ≠ BSD_root0OfEmb_Q) (hts : t ≠ s)
    (hfin : BSD_cubicK_Q.roots.toFinset
      = {(BSD_root0OfEmb_Q).1, s.1, t.1})
    [FiniteDimensional ↥BSD_Lfield_Q
      ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)]
    [FiniteDimensional ↥BSD_Lfield_Q
      ↥(BSD_G2Par13a_S_Q s)]
    [FiniteDimensional ℚ
      ↥((BSD_G2Par13a_S_Q s).restrictScalars ℚ)]
    [NumberField ↥(BSD_G2Par13a_S_Q s)]
    [FiniteDimensional ℚ ↥BSD_Lfield_Q]
    (hSpar : ∀ 𝔓 : BSD_G2Par13a_primeL_Q.primesOver
        (NumberField.RingOfIntegers
          ↥(BSD_G2Par13a_S_Q s)),
      Even (𝔓.1.inertiaDeg
        (BSD_OLOf_Q BSD_Lfield_Q))) :
    (BSD_valuationFracOf_Q BSD_Lfield_Q
        BSD_G2Par13a_primeL_Q
        (Units.mk0
          (BSD_normOf_Q (BSD_G2Par13a_S_Q s)
            ↑(Units.mk0 (BSD_G2Par13a_wS_Q P.1 s)
              (BSD_G2Par13a_wS_ne_zero_Q 𝔮 P hP2 s t
                hs htr hts hfin)))
          (BSD_normOf_ne_zero_Q
            (BSD_G2Par13a_S_Q s)
            ↑(Units.mk0 (BSD_G2Par13a_wS_Q P.1 s)
              (BSD_G2Par13a_wS_ne_zero_Q 𝔮 P hP2 s t
                hs htr hts hfin))
            (Units.ne_zero _))) : ZMod 2) = 0 := by
  haveI : FiniteDimensional ℚ ↥BSD_Lfield_Q :=
    BSD_LfieldEquiv_Q.toLinearEquiv.finiteDimensional
  haveI : (Ideal.span
      {BSD_SchaeferPi13aO_Q}).IsPrime :=
    BSD_SchaeferPi13aO_prime_Q
  have h𝔭 : BSD_G2Par13a_primeL_Q.IsPrime :=
    Ideal.map_isPrime_of_equiv
      (NumberField.RingOfIntegers.mapRingEquiv
        BSD_LfieldEquiv_Q.toRingEquiv)
  have h𝔭0 : BSD_G2Par13a_primeL_Q ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective
      (NumberField.RingOfIntegers.mapRingEquiv
        BSD_LfieldEquiv_Q.toRingEquiv).injective).not.mpr
      (by
        rw [Ideal.span_singleton_eq_bot]
        exact BSD_SchaeferPi13aO_ne_zero_Q)
  haveI : BSD_G2Par13a_primeL_Q.IsMaximal :=
    h𝔭.isMaximal h𝔭0
  have h := BSD_valuationFracOf_normOf_subtype_Q
    (M := BSD_G2Par13a_S_Q s) BSD_G2Par13a_primeL_Q
    h𝔭 h𝔭0
    (Units.mk0 (BSD_G2Par13a_wS_Q P.1 s)
      (BSD_G2Par13a_wS_ne_zero_Q 𝔮 P hP2 s t hs htr
        hts hfin))
  rw [h, Int.cast_sum]
  apply Finset.sum_eq_zero
  intro 𝔓 _
  rw [Int.cast_mul]
  have hf : ((𝔓.1.inertiaDeg
      (BSD_OLOf_Q BSD_Lfield_Q) : ℤ) : ZMod 2) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.ofNat_dvd.mpr
      (even_iff_two_dvd.mp (hSpar 𝔓))
  rw [hf, zero_mul]

open Classical in
/-- **Piece 5, the 13a evaluation (identity form).**
    The parity value of the transfer class at `𝔭₁₃ₐ`
    equals, in `ZMod 2`, the valuation of
    `Norm_{M/L} s` — the odd value at the refuter is
    carried as a value, not forced to zero. Carried
    under the named Piece-4 hypothesis `hSpar` (even
    inertia degrees above `𝔭₁₃ₐ` in `S`); `(hγ)` is
    not touched. -/
theorem BSD_G2Par13a_evaluation_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0)
    (h𝔮 : BSD_contractToL_Q 𝔮
      = Ideal.span {BSD_SchaeferPi13aO_Q})
    (s t : BSD_SchaeferRootSet_Q)
    (hs : s ≠ BSD_root0OfEmb_Q)
    (htr : t ≠ BSD_root0OfEmb_Q) (hts : t ≠ s)
    (hfin : BSD_cubicK_Q.roots.toFinset
      = {(BSD_root0OfEmb_Q).1, s.1, t.1})
    [NumberField ↥BSD_Lfield_Q]
    [NumberField ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)]
    [FiniteDimensional ↥BSD_Lfield_Q
      ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)]
    [FiniteDimensional ℚ
      ↥((BSD_G2Par13a_M_Q 𝔮 P hP2).restrictScalars ℚ)]
    [(Ideal.map
      (NumberField.RingOfIntegers.mapRingEquiv
        BSD_LfieldEquiv_Q.toRingEquiv).toRingHom
      (BSD_contractToL_Q 𝔮)).IsMaximal]
    [FiniteDimensional ↥BSD_Lfield_Q
      ↥(BSD_G2Par13a_S_Q s)]
    [FiniteDimensional ℚ
      ↥((BSD_G2Par13a_S_Q s).restrictScalars ℚ)]
    [NumberField ↥(BSD_G2Par13a_S_Q s)]
    [FiniteDimensional ℚ ↥BSD_Lfield_Q]
    (hSpar : ∀ 𝔓 : BSD_G2Par13a_primeL_Q.primesOver
        (NumberField.RingOfIntegers
          ↥(BSD_G2Par13a_S_Q s)),
      Even (𝔓.1.inertiaDeg
        (BSD_OLOf_Q BSD_Lfield_Q))) :
    (BSD_valuationParity_Q
        (Ideal.span {BSD_SchaeferPi13aO_Q})
        (BSD_SchaeferClassOf_Q
          (BSD_transferComp_Q 𝔮
            (BSD_readoutCompUnitLocal_Q 𝔮 P
              hP2))) : ZMod 2)
      = (BSD_valuationFracOf_Q BSD_Lfield_Q
          BSD_G2Par13a_primeL_Q
          (BSD_G2Par13a_ns_Q 𝔮 P hP2
            (BSD_G2Par13a_sM_ne_zero_Q 𝔮 P hP2 s t
              hs htr hts hfin)) : ZMod 2) := by
  haveI : FiniteDimensional ℚ ↥BSD_Lfield_Q :=
    BSD_LfieldEquiv_Q.toLinearEquiv.finiteDimensional
  have hq := BSD_G2Par13a_qM_ne_zero_Q 𝔮 P hP2 s t hs
    htr hts hfin
  have hsm := BSD_G2Par13a_sM_ne_zero_Q 𝔮 P hP2 s t hs
    htr hts hfin
  have step1 : (BSD_valuationParity_Q
        (Ideal.span {BSD_SchaeferPi13aO_Q})
        (BSD_SchaeferClassOf_Q
          (BSD_transferComp_Q 𝔮
            (BSD_readoutCompUnitLocal_Q 𝔮 P
              hP2))) : ZMod 2)
      = (BSD_valuationFracOf_Q BSD_Lfield_Q
          BSD_G2Par13a_primeL_Q
          (BSD_G2Par13a_nz_Q 𝔮 P hP2) : ZMod 2) :=
    BSD_G2Par13a_cast_eq_of_even_iff
      (BSD_Bplus_par_13a_iff_normVal_Q 𝔮 P hP2 h𝔮)
  have step3 : (BSD_valuationFracOf_Q BSD_Lfield_Q
        BSD_G2Par13a_primeL_Q
        (BSD_G2Par13a_nq_Q 𝔮 P hP2 hq) : ZMod 2) = 0 := by
    have hunit : BSD_G2Par13a_nq_Q 𝔮 P hP2 hq
        = Units.mk0
            ((16 : ↥BSD_Lfield_Q)
              ^ Module.finrank ↥BSD_Lfield_Q
                ↥(BSD_G2Par13a_M_Q 𝔮 P hP2))
            (pow_ne_zero _
              BSD_G2Par13a_sixteen_ne_zero_L_Q)
          * Units.mk0
            (BSD_normOf_Q (BSD_G2Par13a_S_Q s)
              ↑(Units.mk0 (BSD_G2Par13a_wS_Q P.1 s)
                (BSD_G2Par13a_wS_ne_zero_Q 𝔮 P hP2 s
                  t hs htr hts hfin)))
            (BSD_normOf_ne_zero_Q
              (BSD_G2Par13a_S_Q s)
              ↑(Units.mk0 (BSD_G2Par13a_wS_Q P.1 s)
                (BSD_G2Par13a_wS_ne_zero_Q 𝔮 P hP2 s
                  t hs htr hts hfin))
              (Units.ne_zero _)) := by
      apply Units.ext
      show BSD_normOf_Q (BSD_G2Par13a_M_Q 𝔮 P hP2)
          (BSD_G2Par13a_qM_Q 𝔮 P hP2)
        = (16 : ↥BSD_Lfield_Q)
            ^ Module.finrank ↥BSD_Lfield_Q
              ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)
          * BSD_normOf_Q (BSD_G2Par13a_S_Q s)
            (BSD_G2Par13a_wS_Q P.1 s)
      exact BSD_G2Par13a_norm_qM_eq_Q 𝔮 P hP2 s t hs
        htr hts hfin
    rw [hunit, BSD_valuationFracOf_mul_Q, Int.cast_add]
    have h16 : (BSD_valuationFracOf_Q BSD_Lfield_Q
          BSD_G2Par13a_primeL_Q
          (Units.mk0
            ((16 : ↥BSD_Lfield_Q)
              ^ Module.finrank ↥BSD_Lfield_Q
                ↥(BSD_G2Par13a_M_Q 𝔮 P hP2))
            (pow_ne_zero _
              BSD_G2Par13a_sixteen_ne_zero_L_Q)) :
          ZMod 2) = 0 := by
      have hu : (Units.mk0
            ((16 : ↥BSD_Lfield_Q)
              ^ Module.finrank ↥BSD_Lfield_Q
                ↥(BSD_G2Par13a_M_Q 𝔮 P hP2))
            (pow_ne_zero _
              BSD_G2Par13a_sixteen_ne_zero_L_Q) :
            (↥BSD_Lfield_Q)ˣ)
          = BSD_G2Par13a_n16_Q 𝔮 P hP2 :=
        (Units.ext
          (BSD_G2Par13a_normOf_16_Q 𝔮 P hP2)).symm
      rw [hu]
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      rw [show ((2 : ℕ) : ℤ) = (2 : ℤ) from rfl]
      exact even_iff_two_dvd.mp
        (BSD_G2Par13a_n16_val_even_Q 𝔮 P hP2)
    rw [h16,
      BSD_G2Par13a_normS_val_cast_zero_Q 𝔮 P hP2 s t
        hs htr hts hfin hSpar, add_zero]
  rw [step1,
    BSD_G2Par13a_norm_factor_parity_Q 𝔮 P hP2 hq hsm,
    step3, add_zero]

open Classical in
/-- **Piece 5, the degree-1 case.** If `s` is a square
    in `M` — `s = (2y + 1)²`, the `[M⁺ : M] = 1` case —
    then `Norm_{M/L} s` is a square in `L` and its
    `𝔭L`-valuation is even: the 13a value is `0`. -/
theorem BSD_G2Par13a_degree_one_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0)
    (s t : BSD_SchaeferRootSet_Q)
    (hs : s ≠ BSD_root0OfEmb_Q)
    (htr : t ≠ BSD_root0OfEmb_Q) (hts : t ≠ s)
    (hfin : BSD_cubicK_Q.roots.toFinset
      = {(BSD_root0OfEmb_Q).1, s.1, t.1})
    [FiniteDimensional ↥BSD_Lfield_Q
      ↥(BSD_G2Par13a_M_Q 𝔮 P hP2)]
    [FiniteDimensional ℚ ↥BSD_Lfield_Q]
    (yM : ↥(BSD_G2Par13a_M_Q 𝔮 P hP2))
    (hsq : BSD_G2Par13a_sM_Q 𝔮 P hP2
      = (2 * yM + 1) ^ 2) :
    (BSD_valuationFracOf_Q BSD_Lfield_Q
        BSD_G2Par13a_primeL_Q
        (BSD_G2Par13a_ns_Q 𝔮 P hP2
          (BSD_G2Par13a_sM_ne_zero_Q 𝔮 P hP2 s t hs
            htr hts hfin)) : ZMod 2) = 0 := by
  haveI : FiniteDimensional ℚ ↥BSD_Lfield_Q :=
    BSD_LfieldEquiv_Q.toLinearEquiv.finiteDimensional
  have hsm := BSD_G2Par13a_sM_ne_zero_Q 𝔮 P hP2 s t hs
    htr hts hfin
  have hw : (2 * yM + 1) ≠ 0 := by
    intro h
    apply hsm
    rw [hsq, h]
    simp
  have hunit : BSD_G2Par13a_ns_Q 𝔮 P hP2 hsm
      = (Units.mk0
          (BSD_normOf_Q (BSD_G2Par13a_M_Q 𝔮 P hP2)
            (2 * yM + 1))
          (BSD_normOf_ne_zero_Q
            (BSD_G2Par13a_M_Q 𝔮 P hP2) _ hw)) ^ 2 := by
    apply Units.ext
    show BSD_normOf_Q (BSD_G2Par13a_M_Q 𝔮 P hP2)
        (BSD_G2Par13a_sM_Q 𝔮 P hP2)
      = (BSD_normOf_Q (BSD_G2Par13a_M_Q 𝔮 P hP2)
          (2 * yM + 1)) ^ 2
    rw [hsq]
    simp only [pow_two, BSD_normOf_mul_Q]
  rw [hunit, pow_two, BSD_valuationFracOf_mul_Q,
    Int.cast_add]
  exact CharTwo.add_self_eq_zero _
end Towers.BSD
