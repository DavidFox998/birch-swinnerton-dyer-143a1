import Towers.BSD.BSD_SchaeferGammaTransfer

namespace Towers.BSD

/-! # (MISSING-3)′ Track B (b1): valuation theory on
finite intermediate fields

The tree's fractional-valuation / valuation-parity
API (`BSD_valuationFrac_Q`, `BSD_valuationParity_Q`)
is built for the cubic field `L` only, from
`Ideal.factorization` in `𝓞_L`. This module is the
same construction transported to a general finite
intermediate field `M` of `ℚ̄` over `ℚ`: presentations
of units by elements of `𝓞_M`, the fractional
valuation at a prime of `𝓞_M` (independent of the
presentation), additivity, evenness on squares, and
the parity on the square-class group
`BSD_SqClassesOf_Q M`. It serves (MISSING-3)′
component (ii): valuations at the primes of the
finite fields the compositum readout generates.

Model-internal. No finiteness / Sel² = 0 / Ш[2] = 0
claim. The S-unit generation hypothesis is not used
here in any form. -/

/-- A finite intermediate field of `ℚ̄` over `ℚ` is
    a number field. -/
instance BSD_numberField_intermediate_Q
    (M : IntermediateField ℚ BSD_KbarQ)
    [FiniteDimensional ℚ ↥M] : NumberField ↥M := ⟨⟩

/-- The ring of integers of a finite intermediate
    field `M` of `ℚ̄`. -/
abbrev BSD_OLOf_Q (M : IntermediateField ℚ BSD_KbarQ) :
    Type :=
  NumberField.RingOfIntegers ↥M

/-- The coercion `𝓞_M → M` preserves nonzero
    elements. -/
theorem BSD_OLOf_coe_ne_zero_Q
    (M : IntermediateField ℚ BSD_KbarQ)
    [FiniteDimensional ℚ ↥M] {z : BSD_OLOf_Q M}
    (hz : z ≠ 0) : (z : ↥M) ≠ 0 :=
  fun h => hz (NumberField.RingOfIntegers.coe_injective
    (by simpa using h))

/-- The algebra map `𝓞_M → M` is the coercion. -/
theorem BSD_algebraMap_coeOf_Q
    (M : IntermediateField ℚ BSD_KbarQ)
    [FiniteDimensional ℚ ↥M] (z : BSD_OLOf_Q M) :
    algebraMap (BSD_OLOf_Q M) ↥M z = (z : ↥M) := rfl

/-- Every unit of `M` has a presentation as a
    quotient of two elements of `𝓞_M` with nonzero
    denominator. -/
theorem BSD_exists_presentationOf_Q
    (M : IntermediateField ℚ BSD_KbarQ)
    [FiniteDimensional ℚ ↥M] (u : (↥M)ˣ) :
    ∃ p : BSD_OLOf_Q M × BSD_OLOf_Q M, p.2 ≠ 0
      ∧ (u : ↥M) = p.1 / p.2 := by
  obtain ⟨b, hb⟩ := IsLocalization.exists_integer_multiple
    (nonZeroDivisors (BSD_OLOf_Q M)) (u : ↥M)
  obtain ⟨z₁, hz₁⟩ := hb
  have hb0 : (b : BSD_OLOf_Q M) ≠ 0 :=
    nonZeroDivisors.ne_zero b.2
  have hbL : ((b : BSD_OLOf_Q M) : ↥M) ≠ 0 :=
    BSD_OLOf_coe_ne_zero_Q M hb0
  refine ⟨(z₁, (b : BSD_OLOf_Q M)), hb0, ?_⟩
  rw [eq_div_iff hbL, mul_comm]
  show ((b : BSD_OLOf_Q M) : ↥M) * (u : ↥M) = (z₁ : ↥M)
  have hz₁' : (z₁ : ↥M)
      = ((b : BSD_OLOf_Q M) : ↥M) * (u : ↥M) := hz₁
  exact hz₁'.symm

/-- The chosen presentation of a unit of `M`. -/
noncomputable def BSD_presentationOf_Q
    (M : IntermediateField ℚ BSD_KbarQ)
    [FiniteDimensional ℚ ↥M] (u : (↥M)ˣ) :
    BSD_OLOf_Q M × BSD_OLOf_Q M :=
  Classical.choose (BSD_exists_presentationOf_Q M u)

theorem BSD_presentationOf_spec_Q
    (M : IntermediateField ℚ BSD_KbarQ)
    [FiniteDimensional ℚ ↥M] (u : (↥M)ˣ) :
    (BSD_presentationOf_Q M u).2 ≠ 0
      ∧ (u : ↥M) = (BSD_presentationOf_Q M u).1
        / (BSD_presentationOf_Q M u).2 :=
  Classical.choose_spec (BSD_exists_presentationOf_Q M u)

theorem BSD_presentationOf_fst_ne_zero_Q
    (M : IntermediateField ℚ BSD_KbarQ)
    [FiniteDimensional ℚ ↥M] (u : (↥M)ˣ) :
    (BSD_presentationOf_Q M u).1 ≠ 0 := by
  obtain ⟨hp₂, hp⟩ := BSD_presentationOf_spec_Q M u
  intro h0
  have : (u : ↥M) = 0 := by
    rw [hp, h0]; simp
  exact (Units.ne_zero u) this

/-- The `𝔓`-adic valuation of a unit of `M`, as an
    integer: the valuation of any numerator minus
    the valuation of any denominator in a
    presentation. Independent of the presentation
    (`BSD_valuationFracOf_spec_Q`). -/
noncomputable def BSD_valuationFracOf_Q
    (M : IntermediateField ℚ BSD_KbarQ)
    [FiniteDimensional ℚ ↥M] (𝔓 : Ideal (BSD_OLOf_Q M))
    (u : (↥M)ˣ) : ℤ :=
  (factorization
      (Ideal.span {(BSD_presentationOf_Q M u).1}) 𝔓 : ℤ)
    - (factorization
        (Ideal.span {(BSD_presentationOf_Q M u).2}) 𝔓
        : ℤ)

/-- Factorization of a principal ideal of a product
    splits. -/
theorem BSD_factorization_span_mulOf_Q
    (M : IntermediateField ℚ BSD_KbarQ)
    [FiniteDimensional ℚ ↥M] {a b : BSD_OLOf_Q M}
    (ha : a ≠ 0) (hb : b ≠ 0) (𝔓 : Ideal (BSD_OLOf_Q M)) :
    factorization
        (Ideal.span {a * b}) 𝔓
      = factorization
          (Ideal.span {a}) 𝔓
        + factorization
            (Ideal.span {b}) 𝔓 := by
  have haI : Ideal.span {a} ≠ 0 := by
    have h : Ideal.span {a} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact ha
    exact h
  have hbI : Ideal.span {b} ≠ 0 := by
    have h : Ideal.span {b} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact hb
    exact h
  rw [← Ideal.span_singleton_mul_span_singleton,
    factorization_mul haI hbI,
    Finsupp.add_apply]

/-- Any presentation computes the fractional
    valuation. -/
theorem BSD_valuationFracOf_spec_Q
    (M : IntermediateField ℚ BSD_KbarQ)
    [FiniteDimensional ℚ ↥M] (𝔓 : Ideal (BSD_OLOf_Q M))
    {u : (↥M)ˣ} {z₁ z₂ : BSD_OLOf_Q M}
    (h₂ : z₂ ≠ 0) (h : (u : ↥M) = z₁ / z₂) :
    BSD_valuationFracOf_Q M 𝔓 u
      = (factorization
          (Ideal.span {z₁}) 𝔓 : ℤ)
        - (factorization
            (Ideal.span {z₂}) 𝔓 : ℤ) := by
  obtain ⟨hp₂, hp⟩ := BSD_presentationOf_spec_Q M u
  have hp₁ : (BSD_presentationOf_Q M u).1 ≠ 0 :=
    BSD_presentationOf_fst_ne_zero_Q M u
  have hcross : z₁ * (BSD_presentationOf_Q M u).2
      = (BSD_presentationOf_Q M u).1 * z₂ := by
    apply NumberField.RingOfIntegers.coe_injective
    simp only [map_mul, BSD_algebraMap_coeOf_Q]
    have h2L : (z₂ : ↥M) ≠ 0 :=
      BSD_OLOf_coe_ne_zero_Q M h₂
    have hp2L : ((BSD_presentationOf_Q M u).2 : ↥M) ≠ 0 :=
      BSD_OLOf_coe_ne_zero_Q M hp₂
    have hp' : ((BSD_presentationOf_Q M u).1 : ↥M)
        = (u : ↥M) * (BSD_presentationOf_Q M u).2 := by
      rw [hp]; field_simp
    have hz' : (z₁ : ↥M) = (u : ↥M) * z₂ := by
      rw [h]; field_simp
    rw [hz', hp']; ring
  have hz₁ : z₁ ≠ 0 := by
    intro h0
    have : (u : ↥M) = 0 := by rw [h, h0]; simp
    exact (Units.ne_zero u) this
  have e1 := BSD_factorization_span_mulOf_Q M hz₁ hp₂ 𝔓
  have e2 := BSD_factorization_span_mulOf_Q M hp₁ h₂ 𝔓
  rw [hcross] at e1
  unfold BSD_valuationFracOf_Q
  have hcast : (factorization
          (Ideal.span {z₁}) 𝔓 : ℤ)
        + (factorization
            (Ideal.span {(BSD_presentationOf_Q M u).2}) 𝔓
            : ℤ)
      = (factorization
          (Ideal.span {(BSD_presentationOf_Q M u).1}) 𝔓
          : ℤ)
        + (factorization
            (Ideal.span {z₂}) 𝔓 : ℤ) := by
    exact_mod_cast e1.symm.trans e2
  linarith

/-- The fractional valuation is additive. -/
theorem BSD_valuationFracOf_mul_Q
    (M : IntermediateField ℚ BSD_KbarQ)
    [FiniteDimensional ℚ ↥M] (𝔓 : Ideal (BSD_OLOf_Q M))
    (u v : (↥M)ˣ) :
    BSD_valuationFracOf_Q M 𝔓 (u * v)
      = BSD_valuationFracOf_Q M 𝔓 u
        + BSD_valuationFracOf_Q M 𝔓 v := by
  obtain ⟨hp₂, hp⟩ := BSD_presentationOf_spec_Q M u
  obtain ⟨hq₂, hq⟩ := BSD_presentationOf_spec_Q M v
  have hp2L : ((BSD_presentationOf_Q M u).2 : ↥M) ≠ 0 :=
    BSD_OLOf_coe_ne_zero_Q M hp₂
  have hq2L : ((BSD_presentationOf_Q M v).2 : ↥M) ≠ 0 :=
    BSD_OLOf_coe_ne_zero_Q M hq₂
  have hpres : ((u * v : (↥M)ˣ) : ↥M)
      = (((BSD_presentationOf_Q M u).1
            * (BSD_presentationOf_Q M v).1
          : BSD_OLOf_Q M) : ↥M)
        / (((BSD_presentationOf_Q M u).2
            * (BSD_presentationOf_Q M v).2
          : BSD_OLOf_Q M) : ↥M) := by
    have e1 : (((BSD_presentationOf_Q M u).1
            * (BSD_presentationOf_Q M v).1
          : BSD_OLOf_Q M) : ↥M)
        = ((BSD_presentationOf_Q M u).1 : ↥M)
          * (BSD_presentationOf_Q M v).1 := rfl
    have e2 : (((BSD_presentationOf_Q M u).2
            * (BSD_presentationOf_Q M v).2
          : BSD_OLOf_Q M) : ↥M)
        = ((BSD_presentationOf_Q M u).2 : ↥M)
          * (BSD_presentationOf_Q M v).2 := rfl
    have hfrac : (u : ↥M) * (v : ↥M)
        = ((BSD_presentationOf_Q M u).1 : ↥M)
            * (BSD_presentationOf_Q M v).1
          / (((BSD_presentationOf_Q M u).2 : ↥M)
            * (BSD_presentationOf_Q M v).2) := by
      rw [hp, hq]; field_simp
    rw [e1, e2, ← hfrac]
    exact (Units.val_mul u v).symm
  rw [BSD_valuationFracOf_spec_Q M 𝔓 (mul_ne_zero hp₂ hq₂)
      hpres,
    BSD_valuationFracOf_spec_Q M 𝔓 hp₂ hp,
    BSD_valuationFracOf_spec_Q M 𝔓 hq₂ hq,
    BSD_factorization_span_mulOf_Q M hp₂ hq₂ 𝔓,
    BSD_factorization_span_mulOf_Q M
      (BSD_presentationOf_fst_ne_zero_Q M u)
      (BSD_presentationOf_fst_ne_zero_Q M v) 𝔓]
  push_cast
  ring

/-- The fractional valuation of a square is even. -/
theorem BSD_even_valuationFracOf_sq_Q
    (M : IntermediateField ℚ BSD_KbarQ)
    [FiniteDimensional ℚ ↥M] (𝔓 : Ideal (BSD_OLOf_Q M))
    (u : (↥M)ˣ) :
    Even (BSD_valuationFracOf_Q M 𝔓 (u * u)) := by
  rw [BSD_valuationFracOf_mul_Q]
  exact ⟨BSD_valuationFracOf_Q M 𝔓 u, by ring⟩

/-- Membership in the square subgroup of a general
    field is being a square: the subgroup generated
    by the squares is the set of squares, the unit
    group being commutative. -/
theorem BSD_SqSubOf_mem_iff_Q
    (F : IntermediateField ℚ BSD_KbarQ) (u : (↥F)ˣ) :
    u ∈ BSD_SqSubOf_Q F ↔ ∃ w : (↥F)ˣ, w * w = u := by
  constructor
  · intro hu
    induction hu using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨v, rfl⟩ := hx
      exact ⟨v, rfl⟩
    | one => exact ⟨1, mul_one 1⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a * b, mul_mul_mul_comm a b a b⟩
    | inv x _ hx =>
      obtain ⟨a, rfl⟩ := hx
      exact ⟨a⁻¹, by rw [← mul_inv_rev, mul_comm]⟩
  · rintro ⟨w, hw⟩
    rw [← hw]
    exact BSD_SqSubOf_mem_Q F w

/-- A chosen representative of a square class of
    `M`. -/
noncomputable def BSD_classRepOf_Q
    (M : IntermediateField ℚ BSD_KbarQ)
    (a : BSD_SqClassesOf_Q M) : (↥M)ˣ :=
  Classical.choose (Quotient.exists_rep a)

theorem BSD_classOf_classRepOf_Q
    (M : IntermediateField ℚ BSD_KbarQ)
    (a : BSD_SqClassesOf_Q M) :
    BSD_classOfOf_Q M (BSD_classRepOf_Q M a) = a :=
  Classical.choose_spec (Quotient.exists_rep a)

/-- The valuation parity of a square class of `M`
    at a prime ideal of `𝓞_M`: the fractional
    valuation of any representative; its evenness is
    independent of the representative
    (`BSD_even_valuationParityOf_iff_Q`). -/
noncomputable def BSD_valuationParityOf_Q
    (M : IntermediateField ℚ BSD_KbarQ)
    [FiniteDimensional ℚ ↥M] (𝔓 : Ideal (BSD_OLOf_Q M))
    (a : BSD_SqClassesOf_Q M) : ℤ :=
  BSD_valuationFracOf_Q M 𝔓 (BSD_classRepOf_Q M a)

/-- Evenness of the class parity is computed by any
    representative. -/
theorem BSD_even_valuationParityOf_iff_Q
    (M : IntermediateField ℚ BSD_KbarQ)
    [FiniteDimensional ℚ ↥M] (𝔓 : Ideal (BSD_OLOf_Q M))
    (u : (↥M)ˣ) :
    Even (BSD_valuationParityOf_Q M 𝔓
        (BSD_classOfOf_Q M u))
      ↔ Even (BSD_valuationFracOf_Q M 𝔓 u) := by
  have hrep : BSD_classOfOf_Q M
        (BSD_classRepOf_Q M (BSD_classOfOf_Q M u))
      = BSD_classOfOf_Q M u :=
    BSD_classOf_classRepOf_Q M _
  have hmem : (BSD_classRepOf_Q M
        (BSD_classOfOf_Q M u))⁻¹ * u
      ∈ BSD_SqSubOf_Q M :=
    (QuotientGroup.eq).mp hrep
  obtain ⟨w, hw⟩ := (BSD_SqSubOf_mem_iff_Q M _).mp hmem
  have hval : BSD_valuationFracOf_Q M 𝔓 u
      = BSD_valuationFracOf_Q M 𝔓
          (BSD_classRepOf_Q M (BSD_classOfOf_Q M u))
        + 2 * BSD_valuationFracOf_Q M 𝔓 w := by
    have h1 : u = BSD_classRepOf_Q M
          (BSD_classOfOf_Q M u) * (w * w) := by
      rw [hw]
      exact (mul_inv_cancel_left _ _).symm
    conv_lhs => rw [h1]
    rw [BSD_valuationFracOf_mul_Q, BSD_valuationFracOf_mul_Q]
    ring
  unfold BSD_valuationParityOf_Q
  rw [hval]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k + BSD_valuationFracOf_Q M 𝔓 w, by linarith⟩
  · rintro ⟨k, hk⟩
    exact ⟨k - BSD_valuationFracOf_Q M 𝔓 w, by linarith⟩

end Towers.BSD
