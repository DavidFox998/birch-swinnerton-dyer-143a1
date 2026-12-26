/- BSD_SchaeferG2Assembly.lean — **G2 ASSEMBLY at the
   identity joint** (David's T-MEP 2026-12-26 01:15 PST;
   READOUT-RECORD §J.7-CONT, G2 assembly entry).

   Composes the 13a identity-complete part
   (`BSD_SchaeferG2Par13a`, hSpar discharged) with the
   11a identity form ALONE: the (B+) par rows land in
   tree in IDENTITY FORM — par values carried as
   values at both primes, vanishing nowhere asserted,
   (PARITY-13a) FALSE unretracted, the 11a
   sibling-prime values explicit in the (c) sum.

   Contents:
   * `BSD_Bplus_par_Q` / `BSD_Bplus_par_E2_Q` — the
     identity-form par rows in tree. Each is term-
     identical to (c) as landed (`bfc9a8c`):
     `BSD_transferComp_parity_normSum_Q` resp. its
     unit form at the E2 readout unit; the proofs are
     (c) applied. (They were the scratch-bplus
     targets, restated to identity form under David's
     ruling (i), T-MEP 2026-12-25 16:45 PST; the
     predecessor per-generator vanishing form is
     DEAD — refuted at 𝔭₁₃ₐ by Audit B and at 𝔭₁₁ₐ by
     Lane 2 — and is never restated here.)
   * VALUE FORMS — the same identities read as
     `ZMod 2` values: at 11a the par value of the
     transfer class IS the (c) sum over all primes of
     `M = adjoin {z}` above 𝔭₁₁ₐ (sibling primes
     explicit, no term dropped); at 13a the par
     value IS `v_{𝔭₁₃ₐ}(Norm_{M/L} s)` (Lane 1's
     evaluation, cited) — at the Audit-B refuter
     that value is `1`, carried, not forced to `0`.

   SITE-(b) TRACE (exact; full text in the record):
   this assembly supplies per-generator par VALUES at
   both primes. The (A)-core kernel's value-carrying
   β chain consumes them for the (SQ-δ) discrepancy
   bookkeeping; the α side is NOT reached by any
   identity chain through decompositions (par does
   not factor through the Kummer class — Lane 2 +
   (iii) probe), so (A-SIGNED-α)/(hα)-mem remains
   the named open site, carried in the trace, not
   built here.

   Model-internal. No S-vanishing, no per-generator
   resSq, no (A-gen), no (iii) decomposition-sum
   vanishing is used or restated. No finiteness /
   Sel² = 0 / Ш[2] = 0 claim. (BRIDGE) is not
   consumed. (A10)-at-cut is not consumed (site 1
   scope). (hγ) state, exact: held at (★), carried
   as a named hypothesis in {SUnitGen, (hγ),
   (A10)-at-cut}, NOT discharged, untouched by this
   module. -/

import Towers.BSD.BSD_SchaeferG2Node
import Towers.BSD.BSD_SchaeferG2Par13a

namespace Towers.BSD

open scoped NumberField

/-- Cast helper: two integers with the same
    evenness have the same cast in `ZMod 2`. -/
theorem BSD_G2Assembly_cast_eq_of_even_iff_Q
    {a b : ℤ} (h : Even a ↔ Even b) :
    (a : ZMod 2) = (b : ZMod 2) := by
  have hsub : Even (a - b) := by
    rcases Int.even_or_odd a with ha | ha <;>
      rcases Int.even_or_odd b with hb | hb
    · obtain ⟨r, hr⟩ := ha
      obtain ⟨s, hs⟩ := hb
      exact ⟨r - s, by rw [hr, hs]; ring⟩
    · exact absurd (h.mp ha)
        (Int.not_even_iff_odd.mpr hb)
    · exact absurd (h.mpr hb)
        (Int.not_even_iff_odd.mpr ha)
    · obtain ⟨r, hr⟩ := ha
      obtain ⟨s, hs⟩ := hb
      exact ⟨r - s, by rw [hr, hs]; ring⟩
  obtain ⟨r, hr⟩ := hsub
  have hcast : ((a - b : ℤ) : ZMod 2) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨r, by rw [hr]; ring⟩
  rwa [Int.cast_sub, sub_eq_zero] at hcast

open Classical in
/-- **(B+-par)**, generic readout — **IDENTITY FORM**
    (David's ruling (i), T-MEP 2026-12-25 16:45 PST):
    the parity row at `𝔮₁₁ₐ` and `𝔮₁₃ₐ` is (c)
    `BSD_transferComp_parity_normSum_Q` (`bfc9a8c`)
    itself, at this consumer's scope — the parity of
    the transfer class EQUALS the parity of the (c)
    norm sum; no vanishing is asserted. The predecessor
    per-generator vanishing form of this target is
    DEAD: refuted at `𝔭₁₃ₐ` (READOUT-RECORD §J.7-CONT,
    Audit B — the in-scope point `x = 1 + 2√3` of
    `L(√3)` has transfer representative `θ² − 8θ − 176`
    with `v_{𝔭₁₃ₐ} = 1`). It is never restated as a
    target. Before/after banked in READOUT-RECORD
    §J.7-CONT (identity-form restatement entry). -/
theorem BSD_Bplus_par_Q (𝔮 : BSD_PlaceQ)
    (h𝔮 : BSD_contractToL_Q 𝔮
        = Ideal.span {BSD_SchaeferPi11aO_Q}
      ∨ BSD_contractToL_Q 𝔮
        = Ideal.span {BSD_SchaeferPi13aO_Q})
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP : P ≠ 0) (hP2 : 2 • P.1 ≠ 0)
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
                  exact h2)))) := by
  exact BSD_transferComp_parity_normSum_Q 𝔮 P hP2

open Classical in
/-- **(B+-par), E[2]-regularized readout — IDENTITY
    FORM** (David's ruling (i), T-MEP 2026-12-25
    16:45 PST): the E2 parity row is (c)'s unit form
    `BSD_transferComp_parity_normSum_unit_Q` (`bfc9a8c`)
    at the E2 readout unit — the parity of the E2
    transfer class EQUALS the parity of the (c) norm
    sum at the E2 readout element; no vanishing is
    asserted. (The E2 predecessor form was not itself
    touched by Audit B's refuter, which has
    `2 • P.1 ≠ 0`; it is restated under the same
    ruling. The predecessor per-generator vanishing
    form is DEAD at `𝔭₁₃ₐ` — READOUT-RECORD §J.7-CONT,
    Audit B — and is never restated as a target.
    Before/after banked in READOUT-RECORD §J.7-CONT
    (identity-form restatement entry).) -/
theorem BSD_Bplus_par_E2_Q (𝔮 : BSD_PlaceQ)
    (h𝔮 : BSD_contractToL_Q 𝔮
        = Ideal.span {BSD_SchaeferPi11aO_Q}
      ∨ BSD_contractToL_Q 𝔮
        = Ideal.span {BSD_SchaeferPi13aO_Q})
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP : P ≠ 0) (hP2 : 2 • P.1 = 0)
    [NumberField ↥BSD_Lfield_Q]
    [NumberField ↥(IntermediateField.adjoin ↥BSD_Lfield_Q
      {((BSD_readoutCompUnitLocalE2_Q 𝔮 P hP hP2 :
          ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ)})]
    [(Ideal.map (NumberField.RingOfIntegers.mapRingEquiv
        BSD_LfieldEquiv_Q.toRingEquiv).toRingHom
        (BSD_contractToL_Q 𝔮)).IsMaximal]
    [FiniteDimensional ℚ ↥((IntermediateField.adjoin
        ↥BSD_Lfield_Q
        {((BSD_readoutCompUnitLocalE2_Q 𝔮 P hP hP2 :
            ↥(BSD_compositum_Q 𝔮)) :
          BSD_KbarQ)}).restrictScalars ℚ)] :
    Even (BSD_valuationParity_Q (BSD_contractToL_Q 𝔮)
        (BSD_SchaeferClassOf_Q (BSD_transferComp_Q 𝔮
          (BSD_readoutCompUnitLocalE2_Q 𝔮 P hP hP2))))
      ↔ Even (∑ 𝔓 : (Ideal.map
            (NumberField.RingOfIntegers.mapRingEquiv
              BSD_LfieldEquiv_Q.toRingEquiv).toRingHom
            (BSD_contractToL_Q 𝔮)).primesOver
          (𝓞 ↥(IntermediateField.adjoin ↥BSD_Lfield_Q
            {((BSD_readoutCompUnitLocalE2_Q 𝔮 P hP hP2 :
                ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ)})),
        (𝔓.1.inertiaDeg (𝓞 ↥BSD_Lfield_Q) : ℤ)
          * BSD_valuationFracOf_Q
              ((IntermediateField.adjoin ↥BSD_Lfield_Q
                {((BSD_readoutCompUnitLocalE2_Q 𝔮 P hP hP2 :
                    ↥(BSD_compositum_Q 𝔮)) :
                  BSD_KbarQ)}).restrictScalars ℚ)
              𝔓.1
              (BSD_unitRestrictScalars_Q (Units.mk0
                ⟨((BSD_readoutCompUnitLocalE2_Q 𝔮 P hP hP2 :
                    ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ),
                  IntermediateField.mem_adjoin_simple_self
                    ↥BSD_Lfield_Q _⟩
                (by
                  intro h
                  apply Units.ne_zero
                    (BSD_readoutCompUnitLocalE2_Q 𝔮 P hP hP2)
                  apply Subtype.ext
                  have h2 := congrArg
                    (fun x : ↥(IntermediateField.adjoin
                        ↥BSD_Lfield_Q
                        {((BSD_readoutCompUnitLocalE2_Q 𝔮 P hP hP2 :
                            ↥(BSD_compositum_Q 𝔮)) :
                          BSD_KbarQ)}) =>
                      (x : BSD_KbarQ)) h
                  exact h2)))) := by
  exact BSD_transferComp_parity_normSum_unit_Q 𝔮 _

open Classical in
/-- **The par VALUE at the contracted prime**
    (identity form): the `ZMod 2` value of the
    transfer class's parity IS the `ZMod 2` cast of
    the (c) norm sum — every prime of `M` above
    the contracted prime appears in the sum,
    siblings explicit. No vanishing asserted. -/
theorem BSD_G2_par_value_Q (𝔮 : BSD_PlaceQ)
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
    ((BSD_valuationParity_Q (BSD_contractToL_Q 𝔮)
        (BSD_SchaeferClassOf_Q (BSD_transferComp_Q 𝔮
          (BSD_readoutCompUnitLocal_Q 𝔮 P hP2)))) : ZMod 2)
      = ((∑ 𝔓 : (Ideal.map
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
                  exact h2))) : ℤ) : ZMod 2) := by
  exact BSD_G2Assembly_cast_eq_of_even_iff_Q
    (BSD_transferComp_parity_normSum_Q 𝔮 P hP2)

open Classical in
/-- **The par VALUE at `𝔭₁₁ₐ`** (identity
    form): the `ZMod 2` value of the transfer
    class's parity at `span {pi11aO}` IS the cast
    of the (c) sum over ALL primes of `M` above
    `𝔭₁₁ₐ` — the distinguished prime and its
    siblings each appear with their inertia-degree
    weight; the value is carried, not asserted
    even (Lane 2: it is `1` for genuine in-domain
    generators). -/
theorem BSD_G2_par_value_11a_Q (𝔮 : BSD_PlaceQ)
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

    ((BSD_valuationParity_Q (Ideal.span {BSD_SchaeferPi11aO_Q})
        (BSD_SchaeferClassOf_Q (BSD_transferComp_Q 𝔮
          (BSD_readoutCompUnitLocal_Q 𝔮 P hP2)))) : ZMod 2)
      = ((∑ 𝔓 : (Ideal.map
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
                  exact h2))) : ℤ) : ZMod 2) := by
  exact BSD_G2Assembly_cast_eq_of_even_iff_Q
    (BSD_Bplus_par_11a_iff_sum_Q 𝔮 P hP2 h𝔮)

open Classical in
/-- **The E2 par VALUE at the contracted
    prime** (identity form): the `ZMod 2` value of
    the E2 transfer class's parity IS the cast of
    the (c) unit-form sum. No vanishing asserted. -/
theorem BSD_G2_par_value_E2_Q (𝔮 : BSD_PlaceQ)
    (h𝔮 : BSD_contractToL_Q 𝔮
        = Ideal.span {BSD_SchaeferPi11aO_Q}
      ∨ BSD_contractToL_Q 𝔮
        = Ideal.span {BSD_SchaeferPi13aO_Q})
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP : P ≠ 0) (hP2 : 2 • P.1 = 0)
    [NumberField ↥BSD_Lfield_Q]
    [NumberField ↥(IntermediateField.adjoin ↥BSD_Lfield_Q
      {((BSD_readoutCompUnitLocalE2_Q 𝔮 P hP hP2 :
          ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ)})]
    [(Ideal.map (NumberField.RingOfIntegers.mapRingEquiv
        BSD_LfieldEquiv_Q.toRingEquiv).toRingHom
        (BSD_contractToL_Q 𝔮)).IsMaximal]
    [FiniteDimensional ℚ ↥((IntermediateField.adjoin
        ↥BSD_Lfield_Q
        {((BSD_readoutCompUnitLocalE2_Q 𝔮 P hP hP2 :
            ↥(BSD_compositum_Q 𝔮)) :
          BSD_KbarQ)}).restrictScalars ℚ)] :
    ((BSD_valuationParity_Q (BSD_contractToL_Q 𝔮)
        (BSD_SchaeferClassOf_Q (BSD_transferComp_Q 𝔮
          (BSD_readoutCompUnitLocalE2_Q 𝔮 P hP hP2)))) : ZMod 2)
      = ((∑ 𝔓 : (Ideal.map
            (NumberField.RingOfIntegers.mapRingEquiv
              BSD_LfieldEquiv_Q.toRingEquiv).toRingHom
            (BSD_contractToL_Q 𝔮)).primesOver
          (𝓞 ↥(IntermediateField.adjoin ↥BSD_Lfield_Q
            {((BSD_readoutCompUnitLocalE2_Q 𝔮 P hP hP2 :
                ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ)})),
        (𝔓.1.inertiaDeg (𝓞 ↥BSD_Lfield_Q) : ℤ)
          * BSD_valuationFracOf_Q
              ((IntermediateField.adjoin ↥BSD_Lfield_Q
                {((BSD_readoutCompUnitLocalE2_Q 𝔮 P hP hP2 :
                    ↥(BSD_compositum_Q 𝔮)) :
                  BSD_KbarQ)}).restrictScalars ℚ)
              𝔓.1
              (BSD_unitRestrictScalars_Q (Units.mk0
                ⟨((BSD_readoutCompUnitLocalE2_Q 𝔮 P hP hP2 :
                    ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ),
                  IntermediateField.mem_adjoin_simple_self
                    ↥BSD_Lfield_Q _⟩
                (by
                  intro h
                  apply Units.ne_zero
                    (BSD_readoutCompUnitLocalE2_Q 𝔮 P hP hP2)
                  apply Subtype.ext
                  have h2 := congrArg
                    (fun x : ↥(IntermediateField.adjoin
                        ↥BSD_Lfield_Q
                        {((BSD_readoutCompUnitLocalE2_Q 𝔮 P hP hP2 :
                            ↥(BSD_compositum_Q 𝔮)) :
                          BSD_KbarQ)}) =>
                      (x : BSD_KbarQ)) h
                  exact h2))) : ℤ) : ZMod 2) := by
  exact BSD_G2Assembly_cast_eq_of_even_iff_Q
    (BSD_Bplus_par_E2_Q 𝔮 h𝔮 P hP hP2)

open Classical in
/-- **G2 ASSEMBLY, prime-general headline**:
    the identity-form par row at `𝔮` over
    `𝔭₁₁ₐ`/`𝔭₁₃ₐ`, as an evenness identity AND as
    a `ZMod 2` value identity. -/
theorem BSD_G2Assembly_par_Q (𝔮 : BSD_PlaceQ)
    (h𝔮 : BSD_contractToL_Q 𝔮
        = Ideal.span {BSD_SchaeferPi11aO_Q}
      ∨ BSD_contractToL_Q 𝔮
        = Ideal.span {BSD_SchaeferPi13aO_Q})
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP : P ≠ 0) (hP2 : 2 • P.1 ≠ 0)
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
    (Even (BSD_valuationParity_Q (BSD_contractToL_Q 𝔮)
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
                  exact h2)))))
    ∧ ((BSD_valuationParity_Q (BSD_contractToL_Q 𝔮)
        (BSD_SchaeferClassOf_Q (BSD_transferComp_Q 𝔮
          (BSD_readoutCompUnitLocal_Q 𝔮 P hP2)))) : ZMod 2)
      = ((∑ 𝔓 : (Ideal.map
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
                  exact h2))) : ℤ) : ZMod 2) := by
  exact ⟨BSD_Bplus_par_Q 𝔮 h𝔮 P hP hP2,
    BSD_G2_par_value_Q 𝔮 P hP2⟩

open Classical in
/-- **G2 ASSEMBLY at `𝔭₁₁ₐ`**: the consumer
    reduction (identity form) at the prime itself,
    AND the par value as the (c)-sum cast with
    sibling primes explicit. The 11a value is NOT
    asserted even: the sum evaluation in vanishing
    form is FALSE (Lane 2), and the node package's
    (n3) has no consumer in identity form. -/
theorem BSD_G2Assembly_par_11a_Q (𝔮 : BSD_PlaceQ)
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

    (Even (BSD_valuationParity_Q (Ideal.span {BSD_SchaeferPi11aO_Q})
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
                  exact h2)))))
    ∧ ((BSD_valuationParity_Q (Ideal.span {BSD_SchaeferPi11aO_Q})
        (BSD_SchaeferClassOf_Q (BSD_transferComp_Q 𝔮
          (BSD_readoutCompUnitLocal_Q 𝔮 P hP2)))) : ZMod 2)
      = ((∑ 𝔓 : (Ideal.map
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
                  exact h2))) : ℤ) : ZMod 2) := by
  exact ⟨BSD_Bplus_par_11a_iff_sum_Q 𝔮 P hP2 h𝔮,
    BSD_G2_par_value_11a_Q 𝔮 P hP2 h𝔮⟩

open Classical in
/-- **G2 ASSEMBLY at `𝔭₁₃ₐ`**: the consumer
    reduction (identity form) at the prime itself,
    AND the EVALUATED par value: `v_{𝔭₁₃ₐ}` of
    `Norm_{M/L} s` as a `ZMod 2` value (Lane 1's
    evaluation, hSpar discharged). At the Audit-B
    refuter the value is `1` — carried as a value;
    (PARITY-13a) FALSE stands unretracted. -/
theorem BSD_G2Assembly_par_13a_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP2 : 2 • P.1 ≠ 0)
    (h𝔮 : BSD_contractToL_Q 𝔮
      = Ideal.span {BSD_SchaeferPi13aO_Q})
    (s t : BSD_SchaeferRootSet_Q)
    (hs : s ≠ BSD_root0OfEmb_Q)
    (htr : t ≠ BSD_root0OfEmb_Q) (hts : t ≠ s)
    (hfin : BSD_cubicK_Q.roots.toFinset
      = {(BSD_root0OfEmb_Q).1, s.1, t.1})
    (hP : P ≠ 0)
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
    [NumberField ↥(IntermediateField.adjoin ↥BSD_Lfield_Q
          {((BSD_readoutCompUnitLocal_Q 𝔮 P hP2 :
              ↥(BSD_compositum_Q 𝔮)) : BSD_KbarQ)})]
    [FiniteDimensional ℚ ↥((IntermediateField.adjoin
            ↥BSD_Lfield_Q
            {((BSD_readoutCompUnitLocal_Q 𝔮 P hP2 :
                ↥(BSD_compositum_Q 𝔮)) :
              BSD_KbarQ)}).restrictScalars ℚ)] :
    (Even (BSD_valuationParity_Q (Ideal.span {BSD_SchaeferPi13aO_Q})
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
                  exact h2)))))
    ∧     (BSD_valuationParity_Q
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
  exact ⟨BSD_Bplus_par_13a_iff_sum_Q 𝔮 P hP2 h𝔮,
    BSD_G2Par13a_evaluation_Q 𝔮 P hP2 h𝔮 s t hs htr hts hfin⟩

end Towers.BSD
