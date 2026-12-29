/- BSD_SchaeferTransferParity.lean — (c): the transfer /
   valuation identity. For a place 𝔮 of ℚ̄ and a unit u of
   the compositum at 𝔮, the parity of the Schaefer class
   of the transferred unit at the contracted prime of 𝔮
   equals the parity of the (b2-core) norm sum at the
   adjoin field L⟮z⟯ of the unit's underlying element z:

     Even (v_{𝔭(𝔮)} [transfer u])
       ↔ Even (∑ 𝔓|𝔭ᵀ f(𝔓/𝔭ᵀ) · v_𝔓(z))

   (BSD_transferComp_parity_normSum_unit_Q), and its
   instance at the local compositum readout unit
   (BSD_transferComp_parity_normSum_Q). Proof: the class
   parity is computed by any representative
   (BSD_even_valuationParity_iff_Q); the transfer's value
   is the norm down (BSD_transferComp_val); prime
   transport along the L-model equivalence (T1); the
   fixed-extension norm is the adjoin norm (a4); (b2-core)
   closes. What (c) does NOT supply: the row evaluation
   of the sum, and the H¹(Fix⊓D)-readout conversion of
   the channel identity into the parity of Φ c — both
   named, neither smuggled (NORMDOWN-RECORD). -/

import Towers.BSD.BSD_SchaeferNormFormula
import Towers.BSD.BSD_SchaeferGammaTransfer
import Towers.BSD.BSD_SchaeferKummerEval
import Towers.BSD.BSD_SchaeferSUnitGen
import Towers.BSD.BSD_SchaeferPlaceId
import Towers.BSD.BSD_SchaeferSplitCriterion

namespace Towers.BSD

open scoped NumberField

/-- **(c), general unit form**: the parity of the Schaefer
    class of the transfer of a compositum unit `u` at the
    contracted prime of `𝔮` is the parity of the (b2-core)
    norm sum at the adjoin field of the unit's underlying
    element. -/
theorem BSD_transferComp_parity_normSum_unit_Q (𝔮 : BSD_PlaceQ)
    (u : (↥(BSD_compositum_Q 𝔮))ˣ)
    [NumberField ↥BSD_Lfield_Q]
    [NumberField ↥(IntermediateField.adjoin ↥BSD_Lfield_Q
      {((u : ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ)})]
    [(Ideal.map (NumberField.RingOfIntegers.mapRingEquiv
        BSD_LfieldEquiv_Q.toRingEquiv).toRingHom
        (BSD_contractToL_Q 𝔮)).IsMaximal]
    [FiniteDimensional ℚ ↥((IntermediateField.adjoin
        ↥BSD_Lfield_Q
        {((u : ↥(BSD_compositum_Q 𝔮)) :
          BSD_KbarQ)}).restrictScalars ℚ)] :
    Even (BSD_valuationParity_Q (BSD_contractToL_Q 𝔮)
        (BSD_SchaeferClassOf_Q (BSD_transferComp_Q 𝔮 u)))
      ↔ Even (∑ 𝔓 : (Ideal.map
            (NumberField.RingOfIntegers.mapRingEquiv
              BSD_LfieldEquiv_Q.toRingEquiv).toRingHom
            (BSD_contractToL_Q 𝔮)).primesOver
          (𝓞 ↥(IntermediateField.adjoin ↥BSD_Lfield_Q
            {((u : ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ)})),
        (𝔓.1.inertiaDeg (𝓞 ↥BSD_Lfield_Q) : ℤ)
          * BSD_valuationFracOf_Q
              ((IntermediateField.adjoin ↥BSD_Lfield_Q
                {((u : ↥(BSD_compositum_Q 𝔮)) :
                  BSD_KbarQ)}).restrictScalars ℚ)
              𝔓.1
              (BSD_unitRestrictScalars_Q (Units.mk0
                ⟨((u : ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ),
                  IntermediateField.mem_adjoin_simple_self
                    ↥BSD_Lfield_Q _⟩
                (by
                  intro h
                  apply Units.ne_zero u
                  apply Subtype.ext
                  have h2 := congrArg
                    (fun x : ↥(IntermediateField.adjoin
                        ↥BSD_Lfield_Q
                        {((u : ↥(BSD_compositum_Q 𝔮)) :
                          BSD_KbarQ)}) =>
                      (x : BSD_KbarQ)) h
                  exact h2)))) := by
  classical
  set z : BSD_KbarQ :=
    ((u : ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ) with hzdef
  set M : IntermediateField ↥BSD_Lfield_Q BSD_KbarQ :=
    IntermediateField.adjoin ↥BSD_Lfield_Q {z} with hMdef
  haveI : FiniteDimensional ℚ ↥BSD_Lfield_Q := inferInstance
  haveI : Algebra.IsAlgebraic ℚ BSD_KbarQ :=
    AlgebraicClosure.isAlgebraic ℚ
  haveI : FiniteDimensional ↥BSD_Lfield_Q ↥M := by
    have h1 : IsAlgebraic ℚ z :=
      Algebra.IsAlgebraic.isAlgebraic z
    have h2 : IsAlgebraic ↥BSD_Lfield_Q z :=
      h1.tower_top (L := ↥BSD_Lfield_Q)
    exact IntermediateField.adjoin.finiteDimensional
      h2.isIntegral
  haveI : (BSD_contractToL_Q 𝔮).IsPrime :=
    BSD_contractToL_isPrime_Q 𝔮
  have h𝔭S0 : BSD_contractToL_Q 𝔮 ≠ ⊥ := by
    intro h
    have hmem : BSD_uniformizer_Q 𝔮 ∈ BSD_contractToL_Q 𝔮 :=
      BSD_uniformizer_mem_Q 𝔮
    rw [h] at hmem
    exact BSD_uniformizer_ne_zero_Q 𝔮 (Ideal.mem_bot.mp hmem)
  have h𝔭Tprime : (Ideal.map
        (NumberField.RingOfIntegers.mapRingEquiv
          BSD_LfieldEquiv_Q.toRingEquiv).toRingHom
        (BSD_contractToL_Q 𝔮)).IsPrime :=
    Ideal.map_isPrime_of_equiv
      (NumberField.RingOfIntegers.mapRingEquiv
        BSD_LfieldEquiv_Q.toRingEquiv)
  have h𝔭T0 : Ideal.map
        (NumberField.RingOfIntegers.mapRingEquiv
          BSD_LfieldEquiv_Q.toRingEquiv).toRingHom
        (BSD_contractToL_Q 𝔮) ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective
      (NumberField.RingOfIntegers.mapRingEquiv
        BSD_LfieldEquiv_Q.toRingEquiv).injective).not.mpr h𝔭S0
  have hmap : Ideal.map
        (NumberField.RingOfIntegers.mapRingEquiv
          BSD_LfieldEquiv_Q.toRingEquiv).symm.toRingHom
        (Ideal.map
          (NumberField.RingOfIntegers.mapRingEquiv
            BSD_LfieldEquiv_Q.toRingEquiv).toRingHom
          (BSD_contractToL_Q 𝔮))
      = BSD_contractToL_Q 𝔮 := by
    rw [Ideal.map_map]
    have hcomp : (NumberField.RingOfIntegers.mapRingEquiv
          BSD_LfieldEquiv_Q.toRingEquiv).symm.toRingHom.comp
        (NumberField.RingOfIntegers.mapRingEquiv
          BSD_LfieldEquiv_Q.toRingEquiv).toRingHom
        = RingHom.id _ := by
      ext x
      simp
    rw [hcomp, Ideal.map_id]
  have hunit : Units.map
        BSD_LfieldEquiv_Q.toRingEquiv.toMonoidHom
        (BSD_transferComp_Q 𝔮 u)
      = Units.mk0 (BSD_normDown_Q z)
          (BSD_normDown_ne_zero _
            (BSD_compUnit_val_ne_zero 𝔮 u)) := by
    apply Units.ext
    show BSD_LfieldEquiv_Q
        ((BSD_transferComp_Q 𝔮 u : BSD_SchaeferL_Qˣ) :
          BSD_SchaeferL_Q)
        = BSD_normDown_Q z
    rw [BSD_transferComp_val]
    exact BSD_LfieldEquiv_Q.apply_symm_apply _
  have hval : BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮)
        (BSD_transferComp_Q 𝔮 u)
      = BSD_valuationFracOf_Q BSD_Lfield_Q
          (Ideal.map
            (NumberField.RingOfIntegers.mapRingEquiv
              BSD_LfieldEquiv_Q.toRingEquiv).toRingHom
            (BSD_contractToL_Q 𝔮))
          (Units.mk0 (BSD_normDown_Q z)
            (BSD_normDown_ne_zero _
              (BSD_compUnit_val_ne_zero 𝔮 u))) := by
    have h1 := BSD_valuationFrac_transport_Q
      (𝔭 := Ideal.map
        (NumberField.RingOfIntegers.mapRingEquiv
          BSD_LfieldEquiv_Q.toRingEquiv).toRingHom
        (BSD_contractToL_Q 𝔮))
      (u := BSD_transferComp_Q 𝔮 u)
    rw [hmap, hunit] at h1
    exact h1
  have hgen0 : (⟨z, IntermediateField.mem_adjoin_simple_self
        ↥BSD_Lfield_Q z⟩ : ↥M) ≠ 0 := by
    intro h
    apply Units.ne_zero u
    apply Subtype.ext
    have h2 := congrArg
      (fun x : ↥M => (x : BSD_KbarQ)) h
    exact h2
  have hcore : BSD_valuationFracOf_Q BSD_Lfield_Q
        (Ideal.map
          (NumberField.RingOfIntegers.mapRingEquiv
            BSD_LfieldEquiv_Q.toRingEquiv).toRingHom
          (BSD_contractToL_Q 𝔮))
        (Units.mk0 (BSD_normDown_Q z)
          (BSD_normDown_ne_zero _
            (BSD_compUnit_val_ne_zero 𝔮 u)))
      = ∑ 𝔓 : (Ideal.map
            (NumberField.RingOfIntegers.mapRingEquiv
              BSD_LfieldEquiv_Q.toRingEquiv).toRingHom
            (BSD_contractToL_Q 𝔮)).primesOver (𝓞 ↥M),
        (𝔓.1.inertiaDeg (𝓞 ↥BSD_Lfield_Q) : ℤ)
          * BSD_valuationFracOf_Q (M.restrictScalars ℚ) 𝔓.1
              (BSD_unitRestrictScalars_Q
                (Units.mk0
                  ⟨z, IntermediateField.mem_adjoin_simple_self
                    ↥BSD_Lfield_Q z⟩ hgen0)) :=
    BSD_valuationFracOf_normOf_subtype_Q
      (Ideal.map
        (NumberField.RingOfIntegers.mapRingEquiv
          BSD_LfieldEquiv_Q.toRingEquiv).toRingHom
        (BSD_contractToL_Q 𝔮)) h𝔭Tprime h𝔭T0
      (Units.mk0
        ⟨z, IntermediateField.mem_adjoin_simple_self
          ↥BSD_Lfield_Q z⟩ hgen0)
  rw [BSD_even_valuationParity_iff_Q, hval, hcore]

open Classical in
/-- **(c)**: the transfer/valuation identity at the local
    compositum readout unit. For a place `𝔮` and a local
    point `P` at the decomposition group of `𝔮` with
    `2 • P.1 ≠ 0`, the parity of the Schaefer class of the
    transferred readout unit at the contracted prime equals
    the parity of the (b2-core) norm sum at the adjoin
    field of the readout element. (What (c) does NOT
    supply: the row evaluation of the sum, and the
    H¹(Fix⊓D)-readout conversion — see NORMDOWN-RECORD.) -/
theorem BSD_transferComp_parity_normSum_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0)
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
    Even (BSD_valuationParity_Q (BSD_contractToL_Q 𝔮)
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
                  exact h2)))) :=
  BSD_transferComp_parity_normSum_unit_Q 𝔮
    (BSD_readoutCompUnitLocal_Q 𝔮 P hP2)

end Towers.BSD
