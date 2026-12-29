/-
# B-C1c3 (RE-FIRE, fallback (ii)) — S-unit generation hypothesis,
  even parities outside `S`, data-injectivity, and the rational-point
  assembly `δ_alg(P) ∈ LC-I`

Banked: `referee-audit-2026-12-19/landing-B-C1c3/`.  Base head:
B-C1c2 (`e90e565a…`).  Socket (iii) is DEAD (record
`STOPPED-B-C1C3-RECORD-2026-12-22.md`, sha256 `774dcd35…`): step (a)
as scoped is false — the divisor of `4x(P) − θ` is not `S`-supported;
its parities outside `S` are even, and span placement from that alone
is equivalent to `Cl(L)[2] = 0`.  This brick is the re-fire under
fallback (ii), ruled by David Fox 2026-12-22, with `(γ)` severed.

Content:
* (§1) The valuation-parity API on square classes and the named
  hypothesis `BSD_SchaeferSUnitGen_Q`, carried as a hypothesis
  ARGUMENT on every consuming theorem — never an axiom, never an
  instance.  Its content is `h(L) = 1` / `Cl(L)[2] = 0`: PARI
  `bnfcertify` data (the `Descent2Cert` precedent), NOT a Lean proof.
* (§2) Even parities outside `S` for `δ_alg(P)`, elementary:
  the conjugates of `4x(P) − θ` are pairwise coprime outside the
  different and `N(4x(P) − θ) = 16(2y(P)+1)²` is an exact square.
* (§3) Data-injectivity on `S`-unit classes, as probed GREEN
  (`PROBE-DATAINJ-2026-12-22.md`, sha256 `a6897e18…`).
* (§4) The local theorem at `2`, `11`, `13` for `δ_alg(P)` and the
  transfer to the `W₀ e` / `UPart` forms consumed by B-C1c1/c2.
* (§5) Assembly: under `BSD_SchaeferSUnitGen_Q`,
  `δ_alg(P) ∈ BSD_localCondAlg_Q` for every `P : BSD_kummerDomain_Q ⊤`,
  hence `δ_alg(P)` lies in the algebra Selmer at LC-I.

Honesty lines:
- Model-internal, continuous part, global classes.  B-I1 OPEN
  including `(γ)` and the span-cut identification.
- `(KLG)`/`(GEN₂)` OPEN both directions; bypassed.
- `(γ)` is NOT stated and NOT claimed here: `LC-T = LC-I` is owed
  at B-I1(γ), after the B-L3 transport layer exists.
- S-unit generation rests on `h(L) = 1`, PARI data, NOT a Lean
  proof.  Every end-state consumer carries it visibly.
- A3a closes only at B-C1d.  End state only at B-L5.
-/

import Towers.BSD.BSD_SchaeferLocalCond2
import Towers.BSD.BSD_SchaeferPhiCont
import Towers.BSD.BSD_SchaeferLocalCondT
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.Algebra.Module.NatInt


namespace Towers.BSD

open Polynomial

/-! ## §1. The S-prime set, presentations, and the parity API -/

/-- The five `S`-prime ideals of `𝓞_L`: the primes above `2`, `11`
    (two) and `13` (two) occurring in the descent certificate. -/
noncomputable def BSD_SchaeferSFive_Q : Finset (Ideal BSD_SchaeferOL_Q) :=
  {Ideal.span {BSD_SchaeferPi2O_Q}, Ideal.span {BSD_SchaeferPi11aO_Q},
    Ideal.span {BSD_SchaeferPi11bO_Q}, Ideal.span {BSD_SchaeferPi13aO_Q},
    Ideal.span {BSD_SchaeferPi13bO_Q}}

/-- A prime ideal of `𝓞_L` outside `S`: prime, nonzero, and not one
    of the five `S`-primes. -/
def BSD_SchaeferPrimeOutsideS_Q : Type :=
  {𝔭 : Ideal BSD_SchaeferOL_Q // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥
    ∧ 𝔭 ∉ BSD_SchaeferSFive_Q}

/-- The coercion `𝓞_L → L` preserves nonzero elements. -/
theorem BSD_OL_coe_ne_zero_Q {z : BSD_SchaeferOL_Q} (hz : z ≠ 0) :
    (z : BSD_SchaeferL_Q) ≠ 0 :=
  fun h => hz (NumberField.RingOfIntegers.coe_injective
    (by simpa using h))

/-- The algebra map `𝓞_L → L` is the coercion. -/
theorem BSD_algebraMap_coe_Q (z : BSD_SchaeferOL_Q) :
    algebraMap BSD_SchaeferOL_Q BSD_SchaeferL_Q z
      = (z : BSD_SchaeferL_Q) := rfl

/-- Every unit of `L` has a presentation as a quotient of two elements
    of `𝓞_L` with nonzero denominator. -/
theorem BSD_exists_presentation_Q (u : BSD_SchaeferL_Qˣ) :
    ∃ p : BSD_SchaeferOL_Q × BSD_SchaeferOL_Q, p.2 ≠ 0
      ∧ (u : BSD_SchaeferL_Q) = p.1 / p.2 := by
  obtain ⟨b, hb⟩ := IsLocalization.exists_integer_multiple
    (nonZeroDivisors BSD_SchaeferOL_Q) (u : BSD_SchaeferL_Q)
  obtain ⟨z₁, hz₁⟩ := hb
  have hb0 : (b : BSD_SchaeferOL_Q) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hbL : ((b : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q) ≠ 0 :=
    BSD_OL_coe_ne_zero_Q hb0
  refine ⟨(z₁, (b : BSD_SchaeferOL_Q)), hb0, ?_⟩
  rw [eq_div_iff hbL, mul_comm]
  show ((b : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q)
      * (u : BSD_SchaeferL_Q) = (z₁ : BSD_SchaeferL_Q)
  have hz₁' : (z₁ : BSD_SchaeferL_Q)
      = ((b : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q)
        * (u : BSD_SchaeferL_Q) := hz₁
  exact hz₁'.symm

/-- The chosen presentation of a unit of `L`. -/
noncomputable def BSD_presentation_Q (u : BSD_SchaeferL_Qˣ) :
    BSD_SchaeferOL_Q × BSD_SchaeferOL_Q :=
  Classical.choose (BSD_exists_presentation_Q u)

theorem BSD_presentation_spec_Q (u : BSD_SchaeferL_Qˣ) :
    (BSD_presentation_Q u).2 ≠ 0
      ∧ (u : BSD_SchaeferL_Q)
        = (BSD_presentation_Q u).1 / (BSD_presentation_Q u).2 :=
  Classical.choose_spec (BSD_exists_presentation_Q u)

theorem BSD_presentation_fst_ne_zero_Q (u : BSD_SchaeferL_Qˣ) :
    (BSD_presentation_Q u).1 ≠ 0 := by
  obtain ⟨hp₂, hp⟩ := BSD_presentation_spec_Q u
  intro h0
  have : (u : BSD_SchaeferL_Q) = 0 := by
    rw [hp, h0]; simp
  exact (Units.ne_zero u) this

/-- The `𝔭`-adic valuation of a unit of `L`, as an integer: the
    valuation of any numerator minus the valuation of any
    denominator in a presentation.  Independent of the presentation
    (`BSD_valuationFrac_spec_Q`). -/
noncomputable def BSD_valuationFrac_Q (𝔭 : Ideal BSD_SchaeferOL_Q)
    (u : BSD_SchaeferL_Qˣ) : ℤ :=
  (factorization (Ideal.span {(BSD_presentation_Q u).1}) 𝔭 : ℤ)
    - (factorization (Ideal.span {(BSD_presentation_Q u).2}) 𝔭 : ℤ)

/-- Factorization of a principal ideal of a product splits. -/
theorem BSD_factorization_span_mul_Q {a b : BSD_SchaeferOL_Q}
    (ha : a ≠ 0) (hb : b ≠ 0) (𝔭 : Ideal BSD_SchaeferOL_Q) :
    factorization (Ideal.span {a * b}) 𝔭
      = factorization (Ideal.span {a}) 𝔭
        + factorization (Ideal.span {b}) 𝔭 := by
  have haI : Ideal.span {a} ≠ 0 := by
    have h : Ideal.span {a} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact ha
    exact h
  have hbI : Ideal.span {b} ≠ 0 := by
    have h : Ideal.span {b} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact hb
    exact h
  rw [← Ideal.span_singleton_mul_span_singleton,
    factorization_mul haI hbI, Finsupp.add_apply]

/-- Any presentation computes the fractional valuation. -/
theorem BSD_valuationFrac_spec_Q (𝔭 : Ideal BSD_SchaeferOL_Q)
    {u : BSD_SchaeferL_Qˣ} {z₁ z₂ : BSD_SchaeferOL_Q}
    (h₂ : z₂ ≠ 0) (h : (u : BSD_SchaeferL_Q) = z₁ / z₂) :
    BSD_valuationFrac_Q 𝔭 u
      = (factorization (Ideal.span {z₁}) 𝔭 : ℤ)
        - (factorization (Ideal.span {z₂}) 𝔭 : ℤ) := by
  obtain ⟨hp₂, hp⟩ := BSD_presentation_spec_Q u
  have hp₁ : (BSD_presentation_Q u).1 ≠ 0 :=
    BSD_presentation_fst_ne_zero_Q u
  have hcross : z₁ * (BSD_presentation_Q u).2
      = (BSD_presentation_Q u).1 * z₂ := by
    apply NumberField.RingOfIntegers.coe_injective
    simp only [map_mul, BSD_algebraMap_coe_Q]
    have h2L : (z₂ : BSD_SchaeferL_Q) ≠ 0 := BSD_OL_coe_ne_zero_Q h₂
    have hp2L : ((BSD_presentation_Q u).2 : BSD_SchaeferL_Q) ≠ 0 :=
      BSD_OL_coe_ne_zero_Q hp₂
    have hp' : ((BSD_presentation_Q u).1 : BSD_SchaeferL_Q)
        = (u : BSD_SchaeferL_Q) * (BSD_presentation_Q u).2 := by
      rw [hp]; field_simp
    have hz' : (z₁ : BSD_SchaeferL_Q)
        = (u : BSD_SchaeferL_Q) * z₂ := by
      rw [h]; field_simp
    rw [hz', hp']; ring
  have hz₁ : z₁ ≠ 0 := by
    intro h0
    have : (u : BSD_SchaeferL_Q) = 0 := by rw [h, h0]; simp
    exact (Units.ne_zero u) this
  have e1 := BSD_factorization_span_mul_Q hz₁ hp₂ 𝔭
  have e2 := BSD_factorization_span_mul_Q hp₁ h₂ 𝔭
  rw [hcross] at e1
  unfold BSD_valuationFrac_Q
  have hcast : (factorization (Ideal.span {z₁}) 𝔭 : ℤ)
        + (factorization (Ideal.span {(BSD_presentation_Q u).2}) 𝔭 : ℤ)
      = (factorization (Ideal.span {(BSD_presentation_Q u).1}) 𝔭 : ℤ)
        + (factorization (Ideal.span {z₂}) 𝔭 : ℤ) := by
    exact_mod_cast e1.symm.trans e2
  linarith

/-- The fractional valuation is additive. -/
theorem BSD_valuationFrac_mul_Q (𝔭 : Ideal BSD_SchaeferOL_Q)
    (u v : BSD_SchaeferL_Qˣ) :
    BSD_valuationFrac_Q 𝔭 (u * v)
      = BSD_valuationFrac_Q 𝔭 u + BSD_valuationFrac_Q 𝔭 v := by
  obtain ⟨hp₂, hp⟩ := BSD_presentation_spec_Q u
  obtain ⟨hq₂, hq⟩ := BSD_presentation_spec_Q v
  have hp2L : ((BSD_presentation_Q u).2 : BSD_SchaeferL_Q) ≠ 0 :=
    BSD_OL_coe_ne_zero_Q hp₂
  have hq2L : ((BSD_presentation_Q v).2 : BSD_SchaeferL_Q) ≠ 0 :=
    BSD_OL_coe_ne_zero_Q hq₂
  have hpres : ((u * v : BSD_SchaeferL_Qˣ) : BSD_SchaeferL_Q)
      = (((BSD_presentation_Q u).1 * (BSD_presentation_Q v).1
          : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q)
        / (((BSD_presentation_Q u).2 * (BSD_presentation_Q v).2
          : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q) := by
    have e1 : (((BSD_presentation_Q u).1 * (BSD_presentation_Q v).1
          : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q)
        = ((BSD_presentation_Q u).1 : BSD_SchaeferL_Q)
          * (BSD_presentation_Q v).1 := rfl
    have e2 : (((BSD_presentation_Q u).2 * (BSD_presentation_Q v).2
          : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q)
        = ((BSD_presentation_Q u).2 : BSD_SchaeferL_Q)
          * (BSD_presentation_Q v).2 := rfl
    have hfrac : (u : BSD_SchaeferL_Q) * (v : BSD_SchaeferL_Q)
        = ((BSD_presentation_Q u).1 : BSD_SchaeferL_Q)
            * (BSD_presentation_Q v).1
          / (((BSD_presentation_Q u).2 : BSD_SchaeferL_Q)
            * (BSD_presentation_Q v).2) := by
      rw [hp, hq]; field_simp
    rw [e1, e2, ← hfrac]
    exact (Units.val_mul u v).symm
  rw [BSD_valuationFrac_spec_Q 𝔭 (mul_ne_zero hp₂ hq₂) hpres,
    BSD_valuationFrac_spec_Q 𝔭 hp₂ hp, BSD_valuationFrac_spec_Q 𝔭 hq₂ hq,
    BSD_factorization_span_mul_Q hp₂ hq₂ 𝔭,
    BSD_factorization_span_mul_Q
      (BSD_presentation_fst_ne_zero_Q u)
      (BSD_presentation_fst_ne_zero_Q v) 𝔭]
  push_cast
  ring

/-- The fractional valuation of a square is even. -/
theorem BSD_even_valuationFrac_sq_Q (𝔭 : Ideal BSD_SchaeferOL_Q)
    (u : BSD_SchaeferL_Qˣ) :
    Even (BSD_valuationFrac_Q 𝔭 (u * u)) := by
  rw [BSD_valuationFrac_mul_Q]
  exact ⟨BSD_valuationFrac_Q 𝔭 u, by ring⟩

/-- A chosen representative of a square class. -/
noncomputable def BSD_classRep_Q (a : BSD_SchaeferSqClasses_Q) :
    BSD_SchaeferL_Qˣ :=
  Classical.choose (Quotient.exists_rep a)

theorem BSD_classOf_classRep_Q (a : BSD_SchaeferSqClasses_Q) :
    BSD_SchaeferClassOf_Q (BSD_classRep_Q a) = a :=
  Classical.choose_spec (Quotient.exists_rep a)

/-- The valuation parity of a square class at a prime ideal: the
    fractional valuation of any representative; its evenness is
    independent of the representative
    (`BSD_even_valuationParity_iff_Q`). -/
noncomputable def BSD_valuationParity_Q (𝔭 : Ideal BSD_SchaeferOL_Q)
    (a : BSD_SchaeferSqClasses_Q) : ℤ :=
  BSD_valuationFrac_Q 𝔭 (BSD_classRep_Q a)

/-- Evenness of the class parity is computed by any representative. -/
theorem BSD_even_valuationParity_iff_Q (𝔭 : Ideal BSD_SchaeferOL_Q)
    (u : BSD_SchaeferL_Qˣ) :
    Even (BSD_valuationParity_Q 𝔭 (BSD_SchaeferClassOf_Q u))
      ↔ Even (BSD_valuationFrac_Q 𝔭 u) := by
  have hrep : BSD_SchaeferClassOf_Q
        (BSD_classRep_Q (BSD_SchaeferClassOf_Q u))
      = BSD_SchaeferClassOf_Q u :=
    BSD_classOf_classRep_Q _
  have hmem : (BSD_classRep_Q (BSD_SchaeferClassOf_Q u))⁻¹ * u
      ∈ BSD_SchaeferSqSub_Q :=
    (QuotientGroup.eq).mp hrep
  obtain ⟨w, hw⟩ := (BSD_SchaeferSqSub_mem_Q _).mp hmem
  have hval : BSD_valuationFrac_Q 𝔭 u
      = BSD_valuationFrac_Q 𝔭
          (BSD_classRep_Q (BSD_SchaeferClassOf_Q u))
        + 2 * BSD_valuationFrac_Q 𝔭 w := by
    have h1 : u = BSD_classRep_Q (BSD_SchaeferClassOf_Q u)
        * (w * w) := by
      rw [hw]
      exact (mul_inv_cancel_left _ _).symm
    conv_lhs => rw [h1]
    rw [BSD_valuationFrac_mul_Q, BSD_valuationFrac_mul_Q]
    ring
  unfold BSD_valuationParity_Q
  rw [hval]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k + BSD_valuationFrac_Q 𝔭 w, by linarith⟩
  · rintro ⟨k, hk⟩
    exact ⟨k - BSD_valuationFrac_Q 𝔭 w, by linarith⟩

/-! ## §2.1. The numerator and denominator elements of `δ_alg(P)` -/

theorem BSD_SchaeferThetaO_coe_Q :
    ((BSD_SchaeferThetaO_Q : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q)
      = BSD_SchaeferTheta_Q := rfl

theorem BSD_SchaeferIntEltO_coe_Q (a b c : ℤ) :
    (BSD_SchaeferIntEltO_Q a b c : BSD_SchaeferL_Q)
      = (a : BSD_SchaeferL_Q) + (b : BSD_SchaeferL_Q)
          * BSD_SchaeferTheta_Q
        + (c : BSD_SchaeferL_Q) * BSD_SchaeferTheta_Q ^ 2 := by
  have hθ : algebraMap BSD_SchaeferOL_Q BSD_SchaeferL_Q
        BSD_SchaeferThetaO_Q = BSD_SchaeferTheta_Q := rfl
  simp [BSD_SchaeferIntEltO_Q, BSD_algebraMap_coe_Q, hθ]

/-- The numerator element of the descent element at `P`:
    `A − nθ ∈ 𝓞_L`, where `4x(P) = A/n` in lowest terms. -/
noncomputable def BSD_SchaeferNumO_Q (P : BSD_kummerDomain_Q ⊤) :
    BSD_SchaeferOL_Q :=
  BSD_SchaeferIntEltO_Q (4 * BSD_pointXrat_Q P).num
    (-((4 * BSD_pointXrat_Q P).den : ℤ)) 0

/-- The denominator element of the descent element at `P`:
    `(n : 𝓞_L)`, where `4x(P) = A/n` in lowest terms. -/
noncomputable def BSD_SchaeferDenO_Q (P : BSD_kummerDomain_Q ⊤) :
    BSD_SchaeferOL_Q :=
  ((4 * BSD_pointXrat_Q P).den : BSD_SchaeferOL_Q)

theorem BSD_SchaeferDenO_coe_Q (P : BSD_kummerDomain_Q ⊤) :
    (BSD_SchaeferDenO_Q P : BSD_SchaeferL_Q)
      = ((4 * BSD_pointXrat_Q P).den : BSD_SchaeferL_Q) := by
  simp [BSD_SchaeferDenO_Q, BSD_algebraMap_coe_Q]

theorem BSD_SchaeferDenO_ne_zero_Q (P : BSD_kummerDomain_Q ⊤) :
    BSD_SchaeferDenO_Q P ≠ 0 := by
  unfold BSD_SchaeferDenO_Q
  have hden : (4 * BSD_pointXrat_Q P).den ≠ 0 :=
    (4 * BSD_pointXrat_Q P).den_nz
  exact_mod_cast (Nat.cast_ne_zero.mpr hden :
    ((4 * BSD_pointXrat_Q P).den : BSD_SchaeferOL_Q) ≠ 0)

theorem BSD_SchaeferNumO_coe_Q (P : BSD_kummerDomain_Q ⊤) :
    (BSD_SchaeferNumO_Q P : BSD_SchaeferL_Q)
      = (BSD_SchaeferDenO_Q P : BSD_SchaeferL_Q)
        * BSD_SchaeferDescentElt_Q (4 * BSD_pointXrat_Q P) := by
  have hmul : ((4 * BSD_pointXrat_Q P).den : ℚ)
        * (4 * BSD_pointXrat_Q P)
      = ((4 * BSD_pointXrat_Q P).num : ℚ) :=
    Rat.den_mul_eq_num _
  rw [BSD_SchaeferDenO_coe_Q]
  unfold BSD_SchaeferNumO_Q BSD_SchaeferDescentElt_Q
  rw [BSD_SchaeferIntEltO_coe_Q]
  have e : ((4 * BSD_pointXrat_Q P).num : BSD_SchaeferL_Q)
      = ((4 * BSD_pointXrat_Q P).den : BSD_SchaeferL_Q)
        * algebraMap ℚ BSD_SchaeferL_Q (4 * BSD_pointXrat_Q P) := by
    have e0 : algebraMap ℚ BSD_SchaeferL_Q
          ((4 * BSD_pointXrat_Q P).num : ℚ)
        = algebraMap ℚ BSD_SchaeferL_Q
          (((4 * BSD_pointXrat_Q P).den : ℚ)
            * (4 * BSD_pointXrat_Q P)) := by rw [hmul]
    rwa [map_mul, map_natCast, map_intCast] at e0
  simp only [Int.cast_neg, Int.cast_natCast, Int.cast_zero, zero_mul,
    add_zero]
  linear_combination e

theorem BSD_SchaeferNumO_ne_zero_Q (P : BSD_kummerDomain_Q ⊤) :
    BSD_SchaeferNumO_Q P ≠ 0 := by
  intro h0
  have h := BSD_SchaeferNumO_coe_Q P
  rw [h0] at h
  have h0' : ((0 : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q) = 0 := by
    simp [BSD_algebraMap_coe_Q]
  rw [h0'] at h
  exact (mul_ne_zero (BSD_OL_coe_ne_zero_Q
    (BSD_SchaeferDenO_ne_zero_Q P)) (BSD_descentElt_ne_zero_Q _)) h.symm

/-- For `P ≠ 0`, the descent unit has the `NumO / DenO`
    presentation. -/
theorem BSD_deltaAlgUnit_presentation_Q (P : BSD_kummerDomain_Q ⊤)
    (hP : P ≠ 0) :
    (BSD_deltaAlgUnit_Q P : BSD_SchaeferL_Q)
      = (BSD_SchaeferNumO_Q P : BSD_SchaeferL_Q)
        / (BSD_SchaeferDenO_Q P : BSD_SchaeferL_Q) := by
  have hden : (BSD_SchaeferDenO_Q P : BSD_SchaeferL_Q) ≠ 0 :=
    BSD_OL_coe_ne_zero_Q (BSD_SchaeferDenO_ne_zero_Q P)
  rw [eq_div_iff hden, BSD_SchaeferNumO_coe_Q, mul_comm]
  congr 1
  unfold BSD_deltaAlgUnit_Q
  rw [if_neg hP]
  rfl

/-- The parity question for `δ_alg(P)` is the parity of the
    difference of the two principal-ideal factorizations. -/
theorem BSD_even_deltaAlg_parity_iff_Q (P : BSD_kummerDomain_Q ⊤)
    (hP : P ≠ 0) (𝔭 : Ideal BSD_SchaeferOL_Q) :
    Even (BSD_valuationParity_Q 𝔭
        (BSD_SchaeferClassOf_Q (BSD_deltaAlgUnit_Q P)))
      ↔ Even ((factorization (Ideal.span {BSD_SchaeferNumO_Q P}) 𝔭 : ℤ)
        - (factorization (Ideal.span {BSD_SchaeferDenO_Q P}) 𝔭 : ℤ)) := by
  rw [BSD_even_valuationParity_iff_Q,
    BSD_valuationFrac_spec_Q 𝔭 (BSD_SchaeferDenO_ne_zero_Q P)
      (BSD_deltaAlgUnit_presentation_Q P hP)]

/-! ## §2.2. The rational prime below an outside-`S` prime -/

/-- The rational prime below a prime ideal of `𝓞_L`: the
    characteristic of its residue field. -/
noncomputable abbrev BSD_primeBelow_Q (𝔭 : Ideal BSD_SchaeferOL_Q) : ℕ :=
  ringChar (BSD_SchaeferOL_Q ⧸ 𝔭)

theorem BSD_finite_quotient_Q {𝔭 : Ideal BSD_SchaeferOL_Q}
    (h𝔭0 : 𝔭 ≠ ⊥) : Finite (BSD_SchaeferOL_Q ⧸ 𝔭) := by
  have hpos : 0 < Ideal.absNorm 𝔭 := by
    rw [Ideal.absNorm_apply]
    exact Ring.HasFiniteQuotients.cardQuot_pos 𝔭 h𝔭0
  rw [Ideal.absNorm_eq_natCard] at hpos
  exact (Nat.card_pos_iff.mp hpos).2

theorem BSD_primeBelow_prime_Q {𝔭 : Ideal BSD_SchaeferOL_Q}
    (h𝔭 : 𝔭.IsPrime) (h𝔭0 : 𝔭 ≠ ⊥) :
    (BSD_primeBelow_Q 𝔭).Prime := by
  haveI : Finite (BSD_SchaeferOL_Q ⧸ 𝔭) :=
    BSD_finite_quotient_Q h𝔭0
  haveI := h𝔭
  show Nat.Prime (ringChar (BSD_SchaeferOL_Q ⧸ 𝔭))
  exact CharP.prime_ringChar _

theorem BSD_primeBelow_mem_Q {𝔭 : Ideal BSD_SchaeferOL_Q} :
    ((BSD_primeBelow_Q 𝔭 : ℕ) : BSD_SchaeferOL_Q) ∈ 𝔭 := by
  have h0 : ((BSD_primeBelow_Q 𝔭 : ℕ)
      : BSD_SchaeferOL_Q ⧸ 𝔭) = 0 :=
    CharP.cast_eq_zero _ _
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hmk : (Ideal.Quotient.mk 𝔭)
        ((BSD_primeBelow_Q 𝔭 : ℕ) : BSD_SchaeferOL_Q)
      = ((BSD_primeBelow_Q 𝔭 : ℕ)
        : BSD_SchaeferOL_Q ⧸ 𝔭) := map_natCast _ _
  rw [hmk] at *
  exact h0

theorem BSD_primeBelow_dvd_Q {𝔭 : Ideal BSD_SchaeferOL_Q}
    {n : ℕ} (hn : (n : BSD_SchaeferOL_Q) ∈ 𝔭) :
    BSD_primeBelow_Q 𝔭 ∣ n := by
  haveI : CharP (BSD_SchaeferOL_Q ⧸ 𝔭) (BSD_primeBelow_Q 𝔭) :=
    ringChar.charP _
  have h0 : (n : BSD_SchaeferOL_Q ⧸ 𝔭) = 0 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem] at hn
    have hmk : (Ideal.Quotient.mk 𝔭) (n : BSD_SchaeferOL_Q)
        = (n : BSD_SchaeferOL_Q ⧸ 𝔭) := map_natCast _ _
    rw [hmk] at hn
    exact hn
  exact (CharP.cast_eq_zero_iff _ _ _).mp h0

theorem BSD_mem_of_primeBelow_dvd_Q {𝔭 : Ideal BSD_SchaeferOL_Q}
    {n : ℕ} (hn : BSD_primeBelow_Q 𝔭 ∣ n) :
    (n : BSD_SchaeferOL_Q) ∈ 𝔭 := by
  obtain ⟨k, hk⟩ := hn
  rw [hk, Nat.cast_mul, mul_comm]
  exact 𝔭.mul_mem_left _ BSD_primeBelow_mem_Q

/-- The prime below is unchanged by passing to another prime over
    the same rational prime. -/
theorem BSD_primeBelow_eq_of_mem_Q {𝔭' : Ideal BSD_SchaeferOL_Q}
    (h𝔭' : 𝔭'.IsPrime) (h𝔭'0 : 𝔭' ≠ ⊥) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hmem : (ℓ : BSD_SchaeferOL_Q) ∈ 𝔭') :
    BSD_primeBelow_Q 𝔭' = ℓ := by
  have hdvd : BSD_primeBelow_Q 𝔭' ∣ ℓ :=
    BSD_primeBelow_dvd_Q hmem
  have hℓ' : (BSD_primeBelow_Q 𝔭').Prime :=
    BSD_primeBelow_prime_Q h𝔭' h𝔭'0
  exact (Nat.prime_dvd_prime_iff_eq hℓ' hℓ).mp hdvd

/-- An integer lies in `𝔭` iff the prime below divides it. -/
theorem BSD_intCast_mem_iff_Q {𝔭 : Ideal BSD_SchaeferOL_Q}
    (m : ℤ) :
    (m : BSD_SchaeferOL_Q) ∈ 𝔭
      ↔ (BSD_primeBelow_Q 𝔭 : ℤ) ∣ m := by
  haveI : CharP (BSD_SchaeferOL_Q ⧸ 𝔭) (BSD_primeBelow_Q 𝔭) :=
    ringChar.charP _
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hmk : (Ideal.Quotient.mk 𝔭) (m : BSD_SchaeferOL_Q)
      = (m : BSD_SchaeferOL_Q ⧸ 𝔭) := map_intCast _ _
  rw [hmk]
  exact CharP.intCast_eq_zero_iff _ _ _

/-- A natural number lies in `𝔭` iff the prime below divides it. -/
theorem BSD_natCast_mem_iff_Q {𝔭 : Ideal BSD_SchaeferOL_Q}
    (n : ℕ) :
    (n : BSD_SchaeferOL_Q) ∈ 𝔭 ↔ BSD_primeBelow_Q 𝔭 ∣ n := by
  constructor
  · exact BSD_primeBelow_dvd_Q
  · exact BSD_mem_of_primeBelow_dvd_Q

/-! ## §2.3. Factorization of integer ideals; the norm identity -/

/-- An irreducible ideal dividing a nonzero ideal occurs in its
    factorization. -/
theorem BSD_factorization_pos_of_dvd_Q {I 𝔭 : Ideal BSD_SchaeferOL_Q}
    (hI : I ≠ 0) (h𝔭 : Irreducible 𝔭) (hdvd : 𝔭 ∣ I) :
    factorization I 𝔭 ≠ 0 := by
  obtain ⟨q, hq, hqp⟩ :=
    UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
      hI h𝔭 hdvd
  have hqp' : q = 𝔭 := by
    obtain ⟨u, hu⟩ := hqp
    have hu1 : (u : Ideal BSD_SchaeferOL_Q) = ⊤ := by
      have hle : (⊤ : Ideal BSD_SchaeferOL_Q)
          ≤ (u : Ideal BSD_SchaeferOL_Q) := by
        calc (⊤ : Ideal BSD_SchaeferOL_Q)
            = ((u * u⁻¹ : (Ideal BSD_SchaeferOL_Q)ˣ)
                : Ideal BSD_SchaeferOL_Q) := by
              rw [mul_inv_cancel, Units.val_one, Ideal.one_eq_top]
          _ = (u : Ideal BSD_SchaeferOL_Q)
              * ((u⁻¹ : (Ideal BSD_SchaeferOL_Q)ˣ)
                : Ideal BSD_SchaeferOL_Q) :=
              Units.val_mul u u⁻¹
          _ ≤ (u : Ideal BSD_SchaeferOL_Q) := by
              apply Ideal.mul_le.mpr
              intro a ha b _
              exact Ideal.mul_mem_right _ _ ha
      exact eq_top_iff.mpr hle
    rw [hu1, ← Ideal.one_eq_top, mul_one] at hu
    exact hu.symm
  rw [factorization_eq_count]
  intro hzero
  rw [Multiset.count_eq_zero] at hzero
  exact hzero (hqp' ▸ hq)

/-- An ideal occurring in a factorization divides the ideal and is
    irreducible. -/
theorem BSD_dvd_of_factorization_pos_Q {I 𝔭 : Ideal BSD_SchaeferOL_Q}
    (hI : I ≠ 0) (h : factorization I 𝔭 ≠ 0) :
    𝔭 ∣ I ∧ Irreducible 𝔭 := by
  rw [factorization_eq_count] at h
  have hmem : 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors I :=
    Multiset.count_pos.mp (Nat.pos_of_ne_zero h)
  exact ⟨UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem,
    UniqueFactorizationMonoid.irreducible_of_normalized_factor 𝔭 hmem⟩

/-- Factorization of a finite product of nonzero ideals. -/
theorem BSD_factorization_prod_Q {ι : Type*} (f : ι → Ideal
    BSD_SchaeferOL_Q) (𝔭 : Ideal BSD_SchaeferOL_Q) :
    ∀ s : Finset ι, (∀ i ∈ s, f i ≠ 0) →
      factorization (∏ i ∈ s, f i) 𝔭
        = ∑ i ∈ s, factorization (f i) 𝔭 := by
  classical
  intro s
  induction s using Finset.induction with
  | empty => intro _; simp [factorization_one, ← Ideal.one_eq_top]
  | insert a s has ih =>
    intro hf
    rw [Finset.prod_insert has, Finset.sum_insert has,
      factorization_mul (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr
          (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      Finsupp.add_apply,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- The factorization of the principal ideal of a natural number
    splits over its prime factorization. -/
theorem BSD_factorization_natCast_Q (n : ℕ) (hn : n ≠ 0)
    (𝔭 : Ideal BSD_SchaeferOL_Q) :
    factorization (Ideal.span {(n : BSD_SchaeferOL_Q)}) 𝔭
      = ∑ q ∈ n.factorization.support, (n.factorization q)
          * factorization (Ideal.span {(q : BSD_SchaeferOL_Q)}) 𝔭 := by
  have hprod : (n : BSD_SchaeferOL_Q)
      = ∏ q ∈ n.factorization.support,
        (q : BSD_SchaeferOL_Q) ^ (n.factorization q) := by
    have h := Nat.prod_factorization_pow_eq_self hn
    have h3 : (n : BSD_SchaeferOL_Q)
        = ((n.factorization.prod fun p k => p ^ k : ℕ)
          : BSD_SchaeferOL_Q) := by rw [h]
    have h2 : ((n.factorization.prod fun p k => p ^ k : ℕ)
          : BSD_SchaeferOL_Q)
        = ∏ q ∈ n.factorization.support,
          (q : BSD_SchaeferOL_Q) ^ (n.factorization q) := by
      rw [Finsupp.prod, Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro q hq
      exact Nat.cast_pow q _
    exact h3.trans h2
  have hne : ∀ q ∈ n.factorization.support,
      Ideal.span {(q : BSD_SchaeferOL_Q) ^ (n.factorization q)} ≠ 0 := by
    intro q hq
    have hqprime : q.Prime :=
      Nat.prime_of_mem_primeFactors
        (by rwa [Nat.support_factorization] at hq)
    have hq0 : (q : BSD_SchaeferOL_Q) ≠ 0 := by
      exact_mod_cast (Nat.cast_ne_zero.mpr hqprime.ne_zero :
        (q : BSD_SchaeferOL_Q) ≠ 0)
    exact fun hh => (pow_ne_zero _ hq0)
      (Ideal.span_singleton_eq_bot.mp hh)
  rw [hprod, ← Ideal.prod_span_singleton, BSD_factorization_prod_Q]
  apply Finset.sum_congr rfl
  intro q hq
  rw [← Ideal.span_singleton_pow, factorization_pow, Finsupp.smul_apply]
  simp [smul_eq_mul]
  exact hne

/-- The absolute norm of a prime ideal is the prime below, raised
    to the residue degree; the residue degree is the `ℓ`-adic
    factorization exponent of the absolute norm. -/
theorem BSD_absNorm_primeBelow_Q {𝔭 : Ideal BSD_SchaeferOL_Q}
    (h𝔭 : 𝔭.IsPrime) (h𝔭0 : 𝔭 ≠ ⊥) :
    ∃ f : ℕ, Ideal.absNorm 𝔭 = (BSD_primeBelow_Q 𝔭) ^ f
      ∧ (Nat.factorization (Ideal.absNorm 𝔭))
        (BSD_primeBelow_Q 𝔭) = f := by
  haveI : Finite (BSD_SchaeferOL_Q ⧸ 𝔭) :=
    BSD_finite_quotient_Q h𝔭0
  haveI := h𝔭
  haveI : CharP (BSD_SchaeferOL_Q ⧸ 𝔭) (BSD_primeBelow_Q 𝔭) :=
    ringChar.charP _
  have hℓ : (BSD_primeBelow_Q 𝔭).Prime :=
    BSD_primeBelow_prime_Q h𝔭 h𝔭0
  haveI : NeZero (BSD_primeBelow_Q 𝔭) := ⟨by
    have := hℓ.two_le; omega⟩
  haveI : Fact (BSD_primeBelow_Q 𝔭).Prime := ⟨hℓ⟩
  letI : Algebra (ZMod (BSD_primeBelow_Q 𝔭))
      (BSD_SchaeferOL_Q ⧸ 𝔭) :=
    ZMod.algebra (R := BSD_SchaeferOL_Q ⧸ 𝔭) (BSD_primeBelow_Q 𝔭)
  refine ⟨Module.finrank (ZMod (BSD_primeBelow_Q 𝔭))
    (BSD_SchaeferOL_Q ⧸ 𝔭), ?_, ?_⟩
  · rw [Ideal.absNorm_eq_natCard,
      Module.natCard_eq_pow_finrank
        (K := ZMod (BSD_primeBelow_Q 𝔭)),
      Nat.card_zmod]
  · rw [Ideal.absNorm_eq_natCard,
      Module.natCard_eq_pow_finrank
        (K := ZMod (BSD_primeBelow_Q 𝔭)),
      Nat.card_zmod, Nat.factorization_pow, hℓ.factorization]
    simp

/-- Application of a finite sum of `ℕ`-valued finsupp functions. -/
theorem BSD_finsupp_sum_apply_Q {ι α : Type*} (s : Finset ι)
    (F : ι → α →₀ ℕ) (a : α) :
    (∑ i ∈ s, F i) a = ∑ i ∈ s, (F i) a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply,
      ih]

/-- The `ℓ`-part of the norm of `z` is the sum over the primes
    above `ℓ` of the valuation of `z` times the `ℓ`-part of the
    residue degree contribution. -/
theorem BSD_factorization_norm_Q {z : BSD_SchaeferOL_Q}
    (hz : z ≠ 0) {ℓ : ℕ} (hℓ : ℓ.Prime) :
    (Nat.factorization (Algebra.norm ℤ z).natAbs) ℓ
      = ∑ 𝔭 ∈ (factorization
          (Ideal.span {(ℓ : BSD_SchaeferOL_Q)})).support,
        factorization (Ideal.span {z}) 𝔭
          * (Nat.factorization (Ideal.absNorm 𝔭)) ℓ := by
  classical
  set I := Ideal.span {z} with hIdef
  have hI : I ≠ 0 := by
    have h : Ideal.span {z} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact hz
    exact h
  -- Step 1: `|N z|` as a product of prime-ideal absolute norms.
  have habs : (Algebra.norm ℤ z).natAbs
      = ∏ 𝔭 ∈ (factorization I).support,
        (Ideal.absNorm 𝔭) ^ (factorization I 𝔭) := by
    have hprod : (UniqueFactorizationMonoid.normalizedFactors I).prod
        = I := by
      rw [UniqueFactorizationMonoid.prod_normalizedFactors_eq hI,
        normalize_eq]
    have hnorm : (Algebra.norm ℤ z).natAbs = Ideal.absNorm I := by
      rw [hIdef, Ideal.absNorm_span_singleton]
    calc (Algebra.norm ℤ z).natAbs = Ideal.absNorm I := hnorm
      _ = Ideal.absNorm
            (UniqueFactorizationMonoid.normalizedFactors I).prod := by
            rw [hprod]
      _ = ((UniqueFactorizationMonoid.normalizedFactors I).map
            Ideal.absNorm).prod := (Multiset.prod_hom _ _).symm
      _ = ∏ 𝔭 ∈ (UniqueFactorizationMonoid.normalizedFactors
              I).toFinset, (Ideal.absNorm 𝔭)
            ^ (UniqueFactorizationMonoid.normalizedFactors I).count
              𝔭 := Finset.prod_multiset_map_count _ _
      _ = ∏ 𝔭 ∈ (factorization I).support,
            (Ideal.absNorm 𝔭) ^ (factorization I 𝔭) := by
            rw [support_factorization]
            apply Finset.prod_congr rfl
            intro 𝔭 _
            rw [factorization_eq_count]
  -- Step 2: apply `Nat.factorization` at `ℓ`.
  have hstep : (Nat.factorization (Algebra.norm ℤ z).natAbs) ℓ
      = ∑ 𝔭 ∈ (factorization I).support,
        factorization I 𝔭
          * (Nat.factorization (Ideal.absNorm 𝔭)) ℓ := by
    rw [habs, Nat.factorization_prod, BSD_finsupp_sum_apply_Q]
    · apply Finset.sum_congr rfl
      intro 𝔭 _
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    · intro 𝔭 h𝔭
      have hpos : factorization I 𝔭 ≠ 0 :=
        (Finsupp.mem_support_iff).mp h𝔭
      have hirr : Irreducible 𝔭 :=
        (BSD_dvd_of_factorization_pos_Q hI hpos).2
      have h𝔭0 : 𝔭 ≠ ⊥ := hirr.ne_zero
      have hpos' : 0 < Ideal.absNorm 𝔭 := by
        rw [Ideal.absNorm_apply]
        exact Ring.HasFiniteQuotients.cardQuot_pos 𝔭 h𝔭0
      positivity
  rw [hstep]
  -- Step 3: collapse the sum to the primes above `ℓ`.
  have hℓI : Ideal.span {(ℓ : BSD_SchaeferOL_Q)} ≠ 0 := by
    have h : Ideal.span {(ℓ : BSD_SchaeferOL_Q)} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact_mod_cast (Nat.cast_ne_zero.mpr hℓ.ne_zero :
        (ℓ : BSD_SchaeferOL_Q) ≠ 0)
    exact h
  -- Every prime in the `ℓ`-support lies above `ℓ`.
  have hbelow : ∀ 𝔭 ∈ (factorization
        (Ideal.span {(ℓ : BSD_SchaeferOL_Q)})).support,
      BSD_primeBelow_Q 𝔭 = ℓ := by
    intro 𝔭 h𝔭
    have hpos : factorization (Ideal.span {(ℓ : BSD_SchaeferOL_Q)}) 𝔭
        ≠ 0 := (Finsupp.mem_support_iff).mp h𝔭
    obtain ⟨hdvd, hirr⟩ :=
      BSD_dvd_of_factorization_pos_Q hℓI hpos
    have h𝔭0 : 𝔭 ≠ ⊥ := hirr.ne_zero
    have h𝔭prime : 𝔭.IsPrime := Ideal.isPrime_of_prime hirr.prime
    obtain ⟨C, hC⟩ := hdvd
    have hmem : (ℓ : BSD_SchaeferOL_Q) ∈ 𝔭 := by
      have h1 : (ℓ : BSD_SchaeferOL_Q)
          ∈ Ideal.span {(ℓ : BSD_SchaeferOL_Q)} :=
        Ideal.subset_span (Set.mem_singleton _)
      rw [hC] at h1
      exact Ideal.mul_le_left h1
    exact BSD_primeBelow_eq_of_mem_Q h𝔭prime h𝔭0 hℓ hmem
  -- The filtered sum over the `z`-support.
  set T := (factorization I).support.filter
    (fun 𝔭 => BSD_primeBelow_Q 𝔭 = ℓ) with hTdef
  have hsum1 : ∑ 𝔭 ∈ (factorization I).support,
        factorization I 𝔭
          * (Nat.factorization (Ideal.absNorm 𝔭)) ℓ
      = ∑ 𝔭 ∈ T, factorization I 𝔭
          * (Nat.factorization (Ideal.absNorm 𝔭)) ℓ := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro 𝔭 h𝔭 h𝔭T
    have hpos : factorization I 𝔭 ≠ 0 :=
      (Finsupp.mem_support_iff).mp h𝔭
    have hirr : Irreducible 𝔭 :=
      (BSD_dvd_of_factorization_pos_Q hI hpos).2
    have h𝔭0 : 𝔭 ≠ ⊥ := hirr.ne_zero
    have h𝔭prime : 𝔭.IsPrime := Ideal.isPrime_of_prime hirr.prime
    have hne : BSD_primeBelow_Q 𝔭 ≠ ℓ := by
      have hnin : 𝔭 ∉ T := h𝔭T
      rw [hTdef, Finset.mem_filter] at hnin
      push_neg at hnin
      exact hnin h𝔭
    obtain ⟨f, hf, -⟩ := BSD_absNorm_primeBelow_Q h𝔭prime h𝔭0
    have hℓ' : (BSD_primeBelow_Q 𝔭).Prime :=
      BSD_primeBelow_prime_Q h𝔭prime h𝔭0
    rw [hf]
    simp [Nat.factorization_pow, hℓ'.factorization, hne]
  have hsum2 : ∑ 𝔭 ∈ (factorization
          (Ideal.span {(ℓ : BSD_SchaeferOL_Q)})).support,
        factorization I 𝔭
          * (Nat.factorization (Ideal.absNorm 𝔭)) ℓ
      = ∑ 𝔭 ∈ T, factorization I 𝔭
          * (Nat.factorization (Ideal.absNorm 𝔭)) ℓ := by
    symm
    apply Finset.sum_subset
    · intro 𝔭 h𝔭
      rw [hTdef, Finset.mem_filter] at h𝔭
      obtain ⟨h𝔭z, hbelow𝔭⟩ := h𝔭
      have hpos : factorization I 𝔭 ≠ 0 :=
        (Finsupp.mem_support_iff).mp h𝔭z
      have hirr : Irreducible 𝔭 :=
        (BSD_dvd_of_factorization_pos_Q hI hpos).2
      have hmem : (ℓ : BSD_SchaeferOL_Q) ∈ 𝔭 := by
        rw [← hbelow𝔭]
        exact BSD_primeBelow_mem_Q
      have hdvd : 𝔭 ∣ Ideal.span {(ℓ : BSD_SchaeferOL_Q)} :=
        Ideal.dvd_iff_le.mpr
          (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
      have hpos2 : factorization
          (Ideal.span {(ℓ : BSD_SchaeferOL_Q)}) 𝔭 ≠ 0 :=
        BSD_factorization_pos_of_dvd_Q hℓI hirr hdvd
      exact (Finsupp.mem_support_iff).mpr hpos2
    · intro 𝔭 h𝔭 h𝔭T
      have hbelow𝔭 : BSD_primeBelow_Q 𝔭 = ℓ := hbelow 𝔭 h𝔭
      have hnotin : 𝔭 ∉ (factorization I).support := by
        intro hmem
        apply h𝔭T
        rw [hTdef, Finset.mem_filter]
        exact ⟨hmem, hbelow𝔭⟩
      have hzero : factorization I 𝔭 = 0 :=
        (Finsupp.notMem_support_iff).mp hnotin
      rw [hzero, zero_mul]
  rw [hsum1, hsum2]

/-- The prime below an outside-`S` prime is not `2`, `11` or `13`:
    the primes above those rationals are exactly the `S`-primes. -/
theorem BSD_primeBelow_not_mem_Q {𝔭 : Ideal BSD_SchaeferOL_Q}
    (h𝔭 : 𝔭.IsPrime) (h𝔭0 : 𝔭 ≠ ⊥)
    (hS : 𝔭 ∉ BSD_SchaeferSFive_Q) :
    BSD_primeBelow_Q 𝔭 ∉ ({2, 11, 13} : Finset ℕ) := by
  have h𝔭irr : Irreducible 𝔭 :=
    (Ideal.prime_of_isPrime h𝔭0 h𝔭).irreducible
  have key : ∀ (m : ℕ) (X : Ideal BSD_SchaeferOL_Q),
      factorization (Ideal.span {(m : BSD_SchaeferOL_Q)}) = 
        Finsupp.single X (1 : ℕ) →
      BSD_primeBelow_Q 𝔭 = m → 𝔭 = X := by
    intro m X htab hm
    have hmem : (m : BSD_SchaeferOL_Q) ∈ 𝔭 := by
      rw [← hm]
      exact BSD_primeBelow_mem_Q
    have hdvd : 𝔭 ∣ Ideal.span {(m : BSD_SchaeferOL_Q)} :=
      Ideal.dvd_iff_le.mpr
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
    have hne : Ideal.span {(m : BSD_SchaeferOL_Q)} ≠ 0 := by
      have h : Ideal.span {(m : BSD_SchaeferOL_Q)} ≠ ⊥ := by
        rw [Ne, Ideal.span_singleton_eq_bot]
        have hmpos : m ≠ 0 := by
          have hℓ := BSD_primeBelow_prime_Q h𝔭 h𝔭0
          rw [hm] at hℓ
          exact hℓ.ne_zero
        exact_mod_cast (Nat.cast_ne_zero.mpr hmpos :
          (m : BSD_SchaeferOL_Q) ≠ 0)
      exact h
    have hpos : factorization
        (Ideal.span {(m : BSD_SchaeferOL_Q)}) 𝔭 ≠ 0 :=
      BSD_factorization_pos_of_dvd_Q hne h𝔭irr hdvd
    rw [htab] at hpos
    by_contra hne2
    exact hpos (Finsupp.single_eq_of_ne hne2)
  intro hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h
  · have hpos : factorization
        (Ideal.span {(2 : BSD_SchaeferOL_Q)}) 𝔭 ≠ 0 := by
      have hmem2 : ((2 : ℕ) : BSD_SchaeferOL_Q) ∈ 𝔭 := by
        rw [← h]; exact BSD_primeBelow_mem_Q
      have hdvd : 𝔭 ∣ Ideal.span {((2 : ℕ) : BSD_SchaeferOL_Q)} :=
        Ideal.dvd_iff_le.mpr
          (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem2))
      have hne : Ideal.span {((2 : ℕ) : BSD_SchaeferOL_Q)} ≠ 0 := by
        have hh : Ideal.span {((2 : ℕ) : BSD_SchaeferOL_Q)} ≠ ⊥ := by
          rw [Ne, Ideal.span_singleton_eq_bot]
          exact_mod_cast (by norm_num :
            ((2 : ℕ) : BSD_SchaeferOL_Q) ≠ 0)
        exact hh
      exact BSD_factorization_pos_of_dvd_Q hne h𝔭irr hdvd
    rw [BSD_SchaeferFactorization_two_Q] at hpos
    have hX : 𝔭 = Ideal.span {BSD_SchaeferPi2O_Q} := by
      by_contra hne2
      exact hpos (Finsupp.single_eq_of_ne hne2)
    exact hS (by rw [hX]; simp [BSD_SchaeferSFive_Q])
  · have hpos : factorization
        (Ideal.span {(11 : BSD_SchaeferOL_Q)}) 𝔭 ≠ 0 := by
      have hmem2 : ((11 : ℕ) : BSD_SchaeferOL_Q) ∈ 𝔭 := by
        rw [← h]; exact BSD_primeBelow_mem_Q
      have hdvd : 𝔭 ∣ Ideal.span {((11 : ℕ) : BSD_SchaeferOL_Q)} :=
        Ideal.dvd_iff_le.mpr
          (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem2))
      have hne : Ideal.span {((11 : ℕ) : BSD_SchaeferOL_Q)} ≠ 0 := by
        have hh : Ideal.span {((11 : ℕ) : BSD_SchaeferOL_Q)} ≠ ⊥ := by
          rw [Ne, Ideal.span_singleton_eq_bot]
          exact_mod_cast (by norm_num :
            ((11 : ℕ) : BSD_SchaeferOL_Q) ≠ 0)
        exact hh
      exact BSD_factorization_pos_of_dvd_Q hne h𝔭irr hdvd
    rw [BSD_SchaeferFactorization_eleven_Q, Finsupp.add_apply] at hpos
    have hcase : (Finsupp.single (Ideal.span {BSD_SchaeferPi11aO_Q})
        (1 : ℕ)) 𝔭 ≠ 0
        ∨ (Finsupp.single (Ideal.span {BSD_SchaeferPi11bO_Q})
          (2 : ℕ)) 𝔭 ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hpos (by rw [hc.1, hc.2, add_zero])
    rcases hcase with hc | hc
    · have hX : 𝔭 = Ideal.span {BSD_SchaeferPi11aO_Q} := by
        by_contra hne2
        exact hc (Finsupp.single_eq_of_ne hne2)
      exact hS (by rw [hX]; simp [BSD_SchaeferSFive_Q])
    · have hX : 𝔭 = Ideal.span {BSD_SchaeferPi11bO_Q} := by
        by_contra hne2
        exact hc (Finsupp.single_eq_of_ne hne2)
      exact hS (by rw [hX]; simp [BSD_SchaeferSFive_Q])
  · have hpos : factorization
        (Ideal.span {(13 : BSD_SchaeferOL_Q)}) 𝔭 ≠ 0 := by
      have hmem2 : ((13 : ℕ) : BSD_SchaeferOL_Q) ∈ 𝔭 := by
        rw [← h]; exact BSD_primeBelow_mem_Q
      have hdvd : 𝔭 ∣ Ideal.span {((13 : ℕ) : BSD_SchaeferOL_Q)} :=
        Ideal.dvd_iff_le.mpr
          (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem2))
      have hne : Ideal.span {((13 : ℕ) : BSD_SchaeferOL_Q)} ≠ 0 := by
        have hh : Ideal.span {((13 : ℕ) : BSD_SchaeferOL_Q)} ≠ ⊥ := by
          rw [Ne, Ideal.span_singleton_eq_bot]
          exact_mod_cast (by norm_num :
            ((13 : ℕ) : BSD_SchaeferOL_Q) ≠ 0)
        exact hh
      exact BSD_factorization_pos_of_dvd_Q hne h𝔭irr hdvd
    rw [BSD_SchaeferFactorization_thirteen_Q, Finsupp.add_apply] at hpos
    have hcase : (Finsupp.single (Ideal.span {BSD_SchaeferPi13aO_Q})
        (1 : ℕ)) 𝔭 ≠ 0
        ∨ (Finsupp.single (Ideal.span {BSD_SchaeferPi13bO_Q})
          (1 : ℕ)) 𝔭 ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hpos (by rw [hc.1, hc.2, add_zero])
    rcases hcase with hc | hc
    · have hX : 𝔭 = Ideal.span {BSD_SchaeferPi13aO_Q} := by
        by_contra hne2
        exact hc (Finsupp.single_eq_of_ne hne2)
      exact hS (by rw [hX]; simp [BSD_SchaeferSFive_Q])
    · have hX : 𝔭 = Ideal.span {BSD_SchaeferPi13bO_Q} := by
        by_contra hne2
        exact hc (Finsupp.single_eq_of_ne hne2)
      exact hS (by rw [hX]; simp [BSD_SchaeferSFive_Q])

/-! ## §2.4. Traces: values, the `elt` formula, integrality -/

theorem BSD_minpoly_theta_Q :
    minpoly ℚ BSD_SchaeferTheta_Q = BSD_SchaeferCubic_Q :=
  (minpoly.eq_of_irreducible_of_monic
    BSD_SchaeferCubic_irreducible_Q BSD_SchaeferTheta_aeval_Q
    BSD_SchaeferCubic_monic_Q).symm

theorem BSD_cubic_natDegree_Q :
    BSD_SchaeferCubic_Q.natDegree = 3 := by
  rw [BSD_SchaeferCubic_Q]; compute_degree!

theorem BSD_cubic_nextCoeff_Q :
    BSD_SchaeferCubic_Q.nextCoeff = -4 := by
  rw [Polynomial.nextCoeff, BSD_cubic_natDegree_Q,
    if_neg (by norm_num : ¬((3 : ℕ) = 0))]
  show BSD_SchaeferCubic_Q.coeff 2 = -4
  rw [BSD_SchaeferCubic_Q]
  norm_num [coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]

theorem BSD_trace_theta_Q :
    Algebra.trace ℚ BSD_SchaeferL_Q BSD_SchaeferTheta_Q = 4 := by
  have h := PowerBasis.trace_gen_eq_nextCoeff_minpoly
    (AdjoinRoot.powerBasis (f := BSD_SchaeferCubic_Q)
      BSD_SchaeferCubic_monic_Q.ne_zero)
  have hgen : (AdjoinRoot.powerBasis (f := BSD_SchaeferCubic_Q)
      BSD_SchaeferCubic_monic_Q.ne_zero).gen
      = BSD_SchaeferTheta_Q := rfl
  rw [hgen] at h
  have h' : Algebra.trace ℚ BSD_SchaeferL_Q BSD_SchaeferTheta_Q
      = -(minpoly ℚ BSD_SchaeferTheta_Q).nextCoeff := h
  rw [BSD_minpoly_theta_Q, BSD_cubic_nextCoeff_Q] at h'
  exact h'

/-- The minimal polynomial of `θ²` over `ℚ`. -/
noncomputable def BSD_SchaeferThetaSqPoly_Q : Polynomial ℚ :=
  X ^ 3 - 48 * X ^ 2 - 640 * X - 12544

theorem BSD_thetaSqPoly_monic_Q :
    BSD_SchaeferThetaSqPoly_Q.Monic := by
  unfold BSD_SchaeferThetaSqPoly_Q
  monicity!

theorem BSD_thetaSqPoly_natDegree_Q :
    BSD_SchaeferThetaSqPoly_Q.natDegree = 3 := by
  unfold BSD_SchaeferThetaSqPoly_Q
  compute_degree!

theorem BSD_thetaSqPoly_nextCoeff_Q :
    BSD_SchaeferThetaSqPoly_Q.nextCoeff = -48 := by
  rw [Polynomial.nextCoeff, BSD_thetaSqPoly_natDegree_Q,
    if_neg (by norm_num : ¬((3 : ℕ) = 0))]
  show BSD_SchaeferThetaSqPoly_Q.coeff 2 = -48
  rw [BSD_SchaeferThetaSqPoly_Q]
  norm_num [coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]

theorem BSD_aeval_thetaSq_Q :
    Polynomial.aeval (BSD_SchaeferTheta_Q ^ 2)
      BSD_SchaeferThetaSqPoly_Q = 0 := by
  have h : Polynomial.aeval (BSD_SchaeferTheta_Q ^ 2)
        BSD_SchaeferThetaSqPoly_Q
      = BSD_SchaeferTheta_Q ^ 6 - 48 * BSD_SchaeferTheta_Q ^ 4
        - 640 * BSD_SchaeferTheta_Q ^ 2 - 12544 := by
    rw [BSD_SchaeferThetaSqPoly_Q, Polynomial.aeval_def]
    simp only [eval₂_sub, eval₂_add, eval₂_pow, eval₂_X, eval₂_ofNat,
      eval₂_C, eval₂_mul, map_ofNat]
    ring_nf
  rw [h]
  linear_combination (BSD_SchaeferTheta_Q ^ 3
    + 4 * BSD_SchaeferTheta_Q ^ 2 - 16 * BSD_SchaeferTheta_Q + 112)
    * BSD_SchaeferTheta_rel_Q

/-- `θ²` is not rational: it is not in the range of `algebraMap`. -/
theorem BSD_thetaSq_not_rat_Q :
    BSD_SchaeferTheta_Q ^ 2 ∉
      Set.range (algebraMap ℚ BSD_SchaeferL_Q) := by
  rintro ⟨r, hr⟩
  have hmk1 : BSD_SchaeferTheta_Q ^ 2
      = AdjoinRoot.mk BSD_SchaeferCubic_Q (X ^ 2) := by
    show (AdjoinRoot.root BSD_SchaeferCubic_Q) ^ 2
      = AdjoinRoot.mk BSD_SchaeferCubic_Q (X ^ 2)
    rw [← AdjoinRoot.aeval_eq, map_pow, Polynomial.aeval_X]
  have hmk2 : algebraMap ℚ BSD_SchaeferL_Q r
      = AdjoinRoot.mk BSD_SchaeferCubic_Q (C r) := by
    rw [← Polynomial.aeval_C (x := BSD_SchaeferTheta_Q)]
    show (Polynomial.aeval (AdjoinRoot.root BSD_SchaeferCubic_Q))
        (C r) = AdjoinRoot.mk BSD_SchaeferCubic_Q (C r)
    exact AdjoinRoot.aeval_eq _
  rw [hmk1, hmk2] at hr
  obtain ⟨q, hq⟩ := (AdjoinRoot.mk_eq_mk).mp hr
  have hdeg : (C r - X ^ 2 : Polynomial ℚ).natDegree
      < BSD_SchaeferCubic_Q.natDegree := by
    have h1 : (C r - X ^ 2 : Polynomial ℚ).natDegree ≤ 2 :=
      le_trans (Polynomial.natDegree_sub_le _ _)
        (max_le (by simpa using Polynomial.natDegree_C_le (a := r))
          (by simp))
    rw [BSD_cubic_natDegree_Q] at *
    omega
  have hzero : (C r - X ^ 2 : Polynomial ℚ) = 0 :=
    Polynomial.eq_zero_of_dvd_of_natDegree_lt ⟨q, hq⟩ hdeg
  have hc := congrArg (fun p : Polynomial ℚ => p.coeff 2) hzero
  simp at hc

theorem BSD_minpoly_thetaSq_natDegree_Q :
    (minpoly ℚ (BSD_SchaeferTheta_Q ^ 2)).natDegree = 3 := by
  have hint : IsIntegral ℚ (BSD_SchaeferTheta_Q ^ 2) :=
    (show IsIntegral ℚ BSD_SchaeferTheta_Q from
      ⟨BSD_SchaeferCubic_Q, BSD_SchaeferCubic_monic_Q,
        BSD_SchaeferTheta_aeval_Q⟩).pow 2
  have hfin : Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {BSD_SchaeferTheta_Q ^ 2})
      = (minpoly ℚ (BSD_SchaeferTheta_Q ^ 2)).natDegree :=
    IntermediateField.adjoin.finrank hint
  have htower : Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {BSD_SchaeferTheta_Q ^ 2})
      * Module.finrank ↥(IntermediateField.adjoin ℚ {BSD_SchaeferTheta_Q ^ 2})
        BSD_SchaeferL_Q = 3 := by
    rw [Module.finrank_mul_finrank,
      BSD_SchaeferL_finrank_Q]
  rw [hfin] at htower
  have hdvd : (minpoly ℚ (BSD_SchaeferTheta_Q ^ 2)).natDegree ∣ 3 :=
    ⟨Module.finrank ↥(IntermediateField.adjoin ℚ {BSD_SchaeferTheta_Q ^ 2})
      BSD_SchaeferL_Q, htower.symm⟩
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hdvd
    with h1 | h3
  · exfalso
    have hmem : BSD_SchaeferTheta_Q ^ 2 ∈
        IntermediateField.adjoin ℚ {BSD_SchaeferTheta_Q ^ 2} :=
      IntermediateField.subset_adjoin ℚ _
        (Set.mem_singleton _)
    have hbot : IntermediateField.adjoin ℚ {BSD_SchaeferTheta_Q ^ 2}
        = (⊥ : IntermediateField ℚ BSD_SchaeferL_Q) := by
      rw [← IntermediateField.finrank_eq_one_iff, hfin, h1]
    rw [hbot] at hmem
    rw [IntermediateField.mem_bot] at hmem
    obtain ⟨r, hr⟩ := hmem
    exact BSD_thetaSq_not_rat_Q ⟨r, hr⟩
  · exact h3

theorem BSD_minpoly_thetaSq_Q :
    minpoly ℚ (BSD_SchaeferTheta_Q ^ 2)
      = BSD_SchaeferThetaSqPoly_Q := by
  have hint : IsIntegral ℚ (BSD_SchaeferTheta_Q ^ 2) :=
    (show IsIntegral ℚ BSD_SchaeferTheta_Q from
      ⟨BSD_SchaeferCubic_Q, BSD_SchaeferCubic_monic_Q,
        BSD_SchaeferTheta_aeval_Q⟩).pow 2
  have hdvd : minpoly ℚ (BSD_SchaeferTheta_Q ^ 2)
      ∣ BSD_SchaeferThetaSqPoly_Q :=
    minpoly.dvd ℚ _ BSD_aeval_thetaSq_Q
  have h : BSD_SchaeferThetaSqPoly_Q
      = minpoly ℚ (BSD_SchaeferTheta_Q ^ 2) :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic hint) BSD_thetaSqPoly_monic_Q hdvd
      (by rw [BSD_minpoly_thetaSq_natDegree_Q,
        BSD_thetaSqPoly_natDegree_Q])
  exact h.symm

theorem BSD_trace_thetaSq_Q :
    Algebra.trace ℚ BSD_SchaeferL_Q (BSD_SchaeferTheta_Q ^ 2)
      = 48 := by
  have h := trace_eq_finrank_mul_minpoly_nextCoeff ℚ
    (BSD_SchaeferTheta_Q ^ 2)
  rw [BSD_minpoly_thetaSq_Q, BSD_thetaSqPoly_nextCoeff_Q] at h
  have hfin : Module.finrank ↥(IntermediateField.adjoin ℚ {BSD_SchaeferTheta_Q ^ 2})
      BSD_SchaeferL_Q = 1 := by
    have hint : IsIntegral ℚ (BSD_SchaeferTheta_Q ^ 2) :=
      (show IsIntegral ℚ BSD_SchaeferTheta_Q from
        ⟨BSD_SchaeferCubic_Q, BSD_SchaeferCubic_monic_Q,
          BSD_SchaeferTheta_aeval_Q⟩).pow 2
    have hfin1 : Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {BSD_SchaeferTheta_Q ^ 2})
        = (minpoly ℚ (BSD_SchaeferTheta_Q ^ 2)).natDegree :=
      IntermediateField.adjoin.finrank hint
    have htower : Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {BSD_SchaeferTheta_Q ^ 2})
        * Module.finrank ↥(IntermediateField.adjoin ℚ {BSD_SchaeferTheta_Q ^ 2})
          BSD_SchaeferL_Q = 3 := by
      rw [Module.finrank_mul_finrank,
        BSD_SchaeferL_finrank_Q]
    rw [hfin1, BSD_minpoly_thetaSq_natDegree_Q] at htower
    omega
  rw [hfin] at h
  norm_num at h
  exact h

/-- The trace of `a + bθ + cθ²` is `3a + 4b + 48c`. -/
theorem BSD_trace_elt_Q (a b c : ℚ) :
    Algebra.trace ℚ BSD_SchaeferL_Q (BSD_SchaeferElt_Q a b c)
      = 3 * a + 4 * b + 48 * c := by
  have e1 : Algebra.trace ℚ BSD_SchaeferL_Q
        (algebraMap ℚ BSD_SchaeferL_Q a) = 3 * a := by
    rw [Algebra.trace_algebraMap, BSD_SchaeferL_finrank_Q]
    simp
  have e2 : Algebra.trace ℚ BSD_SchaeferL_Q
        (algebraMap ℚ BSD_SchaeferL_Q b * BSD_SchaeferTheta_Q)
      = 4 * b := by
    rw [← Algebra.smul_def, map_smul, BSD_trace_theta_Q, smul_eq_mul]
    ring
  have e3 : Algebra.trace ℚ BSD_SchaeferL_Q
        (algebraMap ℚ BSD_SchaeferL_Q c * BSD_SchaeferTheta_Q ^ 2)
      = 48 * c := by
    rw [← Algebra.smul_def, map_smul, BSD_trace_thetaSq_Q,
      smul_eq_mul]
    ring
  unfold BSD_SchaeferElt_Q
  rw [map_add, map_add, e1, e2, e3]

/-- The trace of an integral element is an integer. -/
theorem BSD_trace_int_Q (w : BSD_SchaeferOL_Q) :
    ∃ t : ℤ, Algebra.trace ℚ BSD_SchaeferL_Q (w : BSD_SchaeferL_Q)
      = (t : ℚ) := by
  have hint : IsIntegral ℤ (w : BSD_SchaeferL_Q) :=
    (mem_integralClosure_iff ℤ BSD_SchaeferL_Q).mp w.2
  have htr : IsIntegral ℤ (Algebra.trace ℚ BSD_SchaeferL_Q
      (w : BSD_SchaeferL_Q)) :=
    Algebra.isIntegral_trace hint
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp htr
  exact ⟨t, by rw [← ht, eq_intCast]⟩

/-! ## §2.5. Power-basis coordinates, `elt` multiplication, Cramer -/

theorem BSD_powerBasis_dim_Q :
    BSD_SchaeferPowerBasis_Q.dim = 3 :=
  (PowerBasis.finrank BSD_SchaeferPowerBasis_Q).symm.trans
    BSD_SchaeferL_finrank_Q

/-- The `i`-th power-basis coordinate of `z` (for `i < 3`). -/
noncomputable def BSD_SchaeferCoord_Q (z : BSD_SchaeferL_Q)
    (i : Fin 3) : ℚ :=
  BSD_SchaeferPowerBasis_Q.basis.repr z
    ⟨i.1, by have h := BSD_powerBasis_dim_Q; omega⟩

theorem BSD_powerBasis_gen_Q :
    BSD_SchaeferPowerBasis_Q.gen = BSD_SchaeferTheta_Q := rfl

/-- Every element of `L` is the `elt` of its power-basis
    coordinates. -/
theorem BSD_elt_coord_Q (z : BSD_SchaeferL_Q) :
    z = BSD_SchaeferElt_Q (BSD_SchaeferCoord_Q z 0)
      (BSD_SchaeferCoord_Q z 1) (BSD_SchaeferCoord_Q z 2) := by
  have hsum := Module.Basis.sum_repr
    BSD_SchaeferPowerBasis_Q.basis z
  have hsum2 : (∑ i, BSD_SchaeferPowerBasis_Q.basis.repr z i
        • BSD_SchaeferPowerBasis_Q.basis i)
      = BSD_SchaeferElt_Q (BSD_SchaeferCoord_Q z 0)
        (BSD_SchaeferCoord_Q z 1) (BSD_SchaeferCoord_Q z 2) := by
    rw [Fintype.sum_equiv (finCongr BSD_powerBasis_dim_Q)
      (fun i => BSD_SchaeferPowerBasis_Q.basis.repr z i
        • BSD_SchaeferPowerBasis_Q.basis i)
      (fun j : Fin 3 => BSD_SchaeferCoord_Q z j
        • BSD_SchaeferTheta_Q ^ (j : ℕ))]
    · rw [Fin.sum_univ_three]
      simp [BSD_SchaeferElt_Q, Algebra.smul_def, BSD_SchaeferCoord_Q]
    · intro j
      have e1 : BSD_SchaeferCoord_Q z
            (finCongr BSD_powerBasis_dim_Q j)
          = BSD_SchaeferPowerBasis_Q.basis.repr z j := rfl
      have e2 : BSD_SchaeferPowerBasis_Q.basis j
          = BSD_SchaeferTheta_Q ^ (j : ℕ) := by
        rw [PowerBasis.coe_basis, BSD_powerBasis_gen_Q]
      rw [e1, e2]
      exact rfl
  rw [hsum2] at hsum
  exact hsum.symm

/-- Multiplication of an `elt` by `θ`. -/
theorem BSD_elt_mul_theta_Q (a b c : ℚ) :
    BSD_SchaeferElt_Q a b c * BSD_SchaeferTheta_Q
      = BSD_SchaeferElt_Q (112 * c) (a + 16 * c) (b + 4 * c) := by
  simp only [BSD_SchaeferElt_Q, map_add, map_mul, map_ofNat]
  linear_combination (algebraMap ℚ BSD_SchaeferL_Q c)
    * BSD_SchaeferTheta_rel_Q

/-- Multiplication of an `elt` by `θ²`. -/
theorem BSD_elt_mul_thetaSq_Q (a b c : ℚ) :
    BSD_SchaeferElt_Q a b c * BSD_SchaeferTheta_Q ^ 2
      = BSD_SchaeferElt_Q (112 * b + 448 * c) (16 * b + 176 * c)
        (a + 4 * b + 32 * c) := by
  have h : BSD_SchaeferElt_Q a b c * BSD_SchaeferTheta_Q ^ 2
      = (BSD_SchaeferElt_Q a b c * BSD_SchaeferTheta_Q)
        * BSD_SchaeferTheta_Q := by
    rw [pow_two]; ring
  rw [h, BSD_elt_mul_theta_Q, BSD_elt_mul_theta_Q]
  congr 1 <;> ring

/-- The trace vector of `z` in power-basis coordinates:
    `Tr(z·θʲ)` is the `j`-th Gram row applied to the coordinates. -/
theorem BSD_trace_coord_Q (z : BSD_SchaeferL_Q) :
    Algebra.trace ℚ BSD_SchaeferL_Q z
        = 3 * BSD_SchaeferCoord_Q z 0 + 4 * BSD_SchaeferCoord_Q z 1
          + 48 * BSD_SchaeferCoord_Q z 2
      ∧ Algebra.trace ℚ BSD_SchaeferL_Q
          (z * BSD_SchaeferTheta_Q)
        = 4 * BSD_SchaeferCoord_Q z 0
          + 48 * BSD_SchaeferCoord_Q z 1
          + 592 * BSD_SchaeferCoord_Q z 2
      ∧ Algebra.trace ℚ BSD_SchaeferL_Q
          (z * BSD_SchaeferTheta_Q ^ 2)
        = 48 * BSD_SchaeferCoord_Q z 0
          + 592 * BSD_SchaeferCoord_Q z 1
          + 3584 * BSD_SchaeferCoord_Q z 2 := by
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [BSD_elt_coord_Q z]
    rw [BSD_trace_elt_Q]
  · conv_lhs => rw [BSD_elt_coord_Q z, BSD_elt_mul_theta_Q]
    rw [BSD_trace_elt_Q]; ring
  · conv_lhs => rw [BSD_elt_coord_Q z, BSD_elt_mul_thetaSq_Q]
    rw [BSD_trace_elt_Q]; ring

/-- **Cramer bound**: `475904 · z ∈ ℤ[θ]` for every `z ∈ 𝓞_L`,
    where `475904 = 2⁸·11·13²` is the Gram determinant of the
    power basis. -/
theorem BSD_cramer_Q (z : BSD_SchaeferOL_Q) :
    ∃ c₀ c₁ c₂ : ℤ, (475904 : BSD_SchaeferOL_Q) * z
      = BSD_SchaeferIntEltO_Q c₀ c₁ c₂ := by
  obtain ⟨t₀, ht₀⟩ := BSD_trace_int_Q z
  obtain ⟨t₁, ht₁⟩ := BSD_trace_int_Q (z * BSD_SchaeferThetaO_Q)
  obtain ⟨t₂, ht₂⟩ := BSD_trace_int_Q
    (z * BSD_SchaeferThetaO_Q ^ 2)
  have hcoe1 : ((z * BSD_SchaeferThetaO_Q : BSD_SchaeferOL_Q)
      : BSD_SchaeferL_Q)
      = (z : BSD_SchaeferL_Q) * BSD_SchaeferTheta_Q := by
    have e : ((z * BSD_SchaeferThetaO_Q : BSD_SchaeferOL_Q)
        : BSD_SchaeferL_Q)
        = (z : BSD_SchaeferL_Q)
          * ((BSD_SchaeferThetaO_Q : BSD_SchaeferOL_Q)
            : BSD_SchaeferL_Q) := rfl
    rw [e, BSD_SchaeferThetaO_coe_Q]
  have hcoe2 : ((z * BSD_SchaeferThetaO_Q ^ 2
      : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q)
      = (z : BSD_SchaeferL_Q) * BSD_SchaeferTheta_Q ^ 2 := by
    have e : ((z * BSD_SchaeferThetaO_Q ^ 2 : BSD_SchaeferOL_Q)
        : BSD_SchaeferL_Q)
        = (z : BSD_SchaeferL_Q)
          * ((BSD_SchaeferThetaO_Q ^ 2 : BSD_SchaeferOL_Q)
            : BSD_SchaeferL_Q) := rfl
    have e2 : ((BSD_SchaeferThetaO_Q ^ 2 : BSD_SchaeferOL_Q)
        : BSD_SchaeferL_Q)
        = ((BSD_SchaeferThetaO_Q : BSD_SchaeferOL_Q)
          : BSD_SchaeferL_Q) ^ 2 := rfl
    rw [e, e2, BSD_SchaeferThetaO_coe_Q]
  rw [hcoe1] at ht₁
  rw [hcoe2] at ht₂
  obtain ⟨hT0, hT1, hT2⟩ := BSD_trace_coord_Q (z : BSD_SchaeferL_Q)
  have T0 : (t₀ : ℚ) = 3 * BSD_SchaeferCoord_Q (z : BSD_SchaeferL_Q) 0
      + 4 * BSD_SchaeferCoord_Q (z : BSD_SchaeferL_Q) 1
      + 48 * BSD_SchaeferCoord_Q (z : BSD_SchaeferL_Q) 2 :=
    ht₀.symm.trans hT0
  have T1 : (t₁ : ℚ) = 4 * BSD_SchaeferCoord_Q (z : BSD_SchaeferL_Q) 0
      + 48 * BSD_SchaeferCoord_Q (z : BSD_SchaeferL_Q) 1
      + 592 * BSD_SchaeferCoord_Q (z : BSD_SchaeferL_Q) 2 :=
    ht₁.symm.trans hT1
  have T2 : (t₂ : ℚ) = 48 * BSD_SchaeferCoord_Q (z : BSD_SchaeferL_Q) 0
      + 592 * BSD_SchaeferCoord_Q (z : BSD_SchaeferL_Q) 1
      + 3584 * BSD_SchaeferCoord_Q (z : BSD_SchaeferL_Q) 2 :=
    ht₂.symm.trans hT2
  have hc0 : (475904 : ℚ) * BSD_SchaeferCoord_Q (z : BSD_SchaeferL_Q) 0
      = ((178432 * t₀ - 14080 * t₁ - 64 * t₂ : ℤ) : ℚ) := by
    push_cast
    linear_combination 178432 * T0.symm - 14080 * T1.symm
      - 64 * T2.symm
  have hc1 : (475904 : ℚ) * BSD_SchaeferCoord_Q (z : BSD_SchaeferL_Q) 1
      = ((-14080 * t₀ - 8448 * t₁ + 1584 * t₂ : ℤ) : ℚ) := by
    push_cast
    linear_combination -14080 * T0.symm - 8448 * T1.symm
      + 1584 * T2.symm
  have hc2 : (475904 : ℚ) * BSD_SchaeferCoord_Q (z : BSD_SchaeferL_Q) 2
      = ((-64 * t₀ + 1584 * t₁ - 128 * t₂ : ℤ) : ℚ) := by
    push_cast
    linear_combination -64 * T0.symm + 1584 * T1.symm
      - 128 * T2.symm
  refine ⟨178432 * t₀ - 14080 * t₁ - 64 * t₂,
    -14080 * t₀ - 8448 * t₁ + 1584 * t₂,
    -64 * t₀ + 1584 * t₁ - 128 * t₂, ?_⟩
  apply NumberField.RingOfIntegers.coe_injective
  simp only [BSD_algebraMap_coe_Q]
  have hLHS : (((475904 : BSD_SchaeferOL_Q) * z
        : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q)
      = (475904 : BSD_SchaeferL_Q) * (z : BSD_SchaeferL_Q) := rfl
  have hs0 : (475904 : BSD_SchaeferL_Q)
        * algebraMap ℚ BSD_SchaeferL_Q
          (BSD_SchaeferCoord_Q (z : BSD_SchaeferL_Q) 0)
      = ((178432 * t₀ - 14080 * t₁ - 64 * t₂ : ℤ)
        : BSD_SchaeferL_Q) := by
    rw [← map_ofNat (algebraMap ℚ BSD_SchaeferL_Q) 475904,
      ← map_mul, hc0, map_intCast]
  have hs1 : (475904 : BSD_SchaeferL_Q)
        * algebraMap ℚ BSD_SchaeferL_Q
          (BSD_SchaeferCoord_Q (z : BSD_SchaeferL_Q) 1)
      = ((-14080 * t₀ - 8448 * t₁ + 1584 * t₂ : ℤ)
        : BSD_SchaeferL_Q) := by
    rw [← map_ofNat (algebraMap ℚ BSD_SchaeferL_Q) 475904,
      ← map_mul, hc1, map_intCast]
  have hs2 : (475904 : BSD_SchaeferL_Q)
        * algebraMap ℚ BSD_SchaeferL_Q
          (BSD_SchaeferCoord_Q (z : BSD_SchaeferL_Q) 2)
      = ((-64 * t₀ + 1584 * t₁ - 128 * t₂ : ℤ)
        : BSD_SchaeferL_Q) := by
    rw [← map_ofNat (algebraMap ℚ BSD_SchaeferL_Q) 475904,
      ← map_mul, hc2, map_intCast]
  rw [hLHS, BSD_SchaeferIntEltO_coe_Q,
    BSD_elt_coord_Q ((z : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q)]
  simp only [BSD_SchaeferElt_Q]
  rw [mul_add, mul_add, hs0]
  congr 1
  · congr 1
    rw [← mul_assoc, hs1]
  · rw [← mul_assoc, hs2]

/-- A prime in the support of the factorization of `(ℓ)` lies
    above `ℓ`. -/
theorem BSD_primeBelow_of_support_Q {ℓ : ℕ} (hℓ : ℓ.Prime)
    {𝔭 : Ideal BSD_SchaeferOL_Q}
    (h𝔭 : 𝔭 ∈ (factorization
      (Ideal.span {(ℓ : BSD_SchaeferOL_Q)})).support) :
    BSD_primeBelow_Q 𝔭 = ℓ := by
  have hℓI : Ideal.span {(ℓ : BSD_SchaeferOL_Q)} ≠ 0 := by
    have h : Ideal.span {(ℓ : BSD_SchaeferOL_Q)} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact_mod_cast (Nat.cast_ne_zero.mpr hℓ.ne_zero :
        (ℓ : BSD_SchaeferOL_Q) ≠ 0)
    exact h
  have hpos : factorization (Ideal.span {(ℓ : BSD_SchaeferOL_Q)}) 𝔭
      ≠ 0 := (Finsupp.mem_support_iff).mp h𝔭
  obtain ⟨hdvd, hirr⟩ :=
    BSD_dvd_of_factorization_pos_Q hℓI hpos
  have h𝔭0 : 𝔭 ≠ ⊥ := hirr.ne_zero
  have h𝔭prime : 𝔭.IsPrime := Ideal.isPrime_of_prime hirr.prime
  obtain ⟨C, hC⟩ := hdvd
  have hmem : (ℓ : BSD_SchaeferOL_Q) ∈ 𝔭 := by
    have h1 : (ℓ : BSD_SchaeferOL_Q)
        ∈ Ideal.span {(ℓ : BSD_SchaeferOL_Q)} :=
      Ideal.subset_span (Set.mem_singleton _)
    rw [hC] at h1
    exact Ideal.mul_le_left h1
  exact BSD_primeBelow_eq_of_mem_Q h𝔭prime h𝔭0 hℓ hmem

/-- The norm of `NumO P`, as a factorization identity: with
    `w = 2(2y+1)`, `(w.den)² · N(NumO) = n³ · 4 · (w.num)²` in `ℤ`,
    read at every rational prime `ℓ`. -/
theorem BSD_norm_NumO_factorization_Q (P : BSD_kummerDomain_Q ⊤)
    (hP : P ≠ 0) (ℓ : ℕ) :
    2 * ((2 * (2 * BSD_pointYrat_Q P + 1)).den.factorization ℓ)
      + (Nat.factorization
        (Algebra.norm ℤ (BSD_SchaeferNumO_Q P)).natAbs) ℓ
    = 3 * ((4 * BSD_pointXrat_Q P).den.factorization ℓ)
      + (Nat.factorization 4) ℓ
      + 2 * (Nat.factorization
        (2 * (2 * BSD_pointYrat_Q P + 1)).num.natAbs) ℓ := by
  set n := (4 * BSD_pointXrat_Q P).den with hn
  set w := 2 * (2 * BSD_pointYrat_Q P + 1) with hw
  have hn0 : n ≠ 0 := (4 * BSD_pointXrat_Q P).den_nz
  have hw0 : w ≠ 0 := by
    have hne := BSD_descentElt_ne_zero_Q (4 * BSD_pointXrat_Q P)
    have hnorm := BSD_norm_descentElt_Q P hP
    intro hwz
    apply hne
    have : BSD_SchaeferDescentElt_Q (4 * BSD_pointXrat_Q P) = 0 := by
      by_contra hcon
      have hnorm0 : Algebra.norm ℚ
          (BSD_SchaeferDescentElt_Q (4 * BSD_pointXrat_Q P)) ≠ 0 :=
        (Algebra.norm_ne_zero_iff.mpr hcon)
      rw [hnorm] at hnorm0
      apply hnorm0
      rw [hw] at hwz
      have : (2 * BSD_pointYrat_Q P + 1) = 0 := by
        have h2 : (2 : ℚ) ≠ 0 := by norm_num
        exact (mul_eq_zero.mp hwz).resolve_left h2
      rw [this]; norm_num
    exact this
  have hnormL : (Algebra.norm ℤ (BSD_SchaeferNumO_Q P) : ℚ)
      = (n : ℚ) ^ 3 * 4 * w ^ 2 := by
    have hbridge : (Algebra.norm ℤ (BSD_SchaeferNumO_Q P) : ℚ)
        = Algebra.norm ℚ (BSD_SchaeferNumO_Q P
          : BSD_SchaeferL_Q) := by
      have h : Algebra.norm ℚ (algebraMap BSD_SchaeferOL_Q
            BSD_SchaeferL_Q (BSD_SchaeferNumO_Q P))
          = algebraMap ℤ ℚ
            (Algebra.norm ℤ (BSD_SchaeferNumO_Q P)) :=
        Algebra.norm_localization (Sₘ := BSD_SchaeferL_Q) ℤ
          (nonZeroDivisors ℤ) (BSD_SchaeferNumO_Q P)
      rw [BSD_algebraMap_coe_Q] at h
      exact h.symm
    rw [hbridge, BSD_SchaeferNumO_coe_Q,
      map_mul (Algebra.norm ℚ),
      BSD_norm_descentElt_Q P hP]
    have hden : (BSD_SchaeferDenO_Q P : BSD_SchaeferL_Q)
        = algebraMap ℚ BSD_SchaeferL_Q (n : ℚ) := by
      rw [BSD_SchaeferDenO_coe_Q]
      simp [hn]
    rw [show (BSD_SchaeferDenO_Q P : BSD_SchaeferL_Q)
        = algebraMap ℚ BSD_SchaeferL_Q (n : ℚ) from hden,
      Algebra.norm_algebraMap, BSD_SchaeferL_finrank_Q]
    rw [hw]
    ring
  have hZ : ((w.den : ℤ)) ^ 2
        * Algebra.norm ℤ (BSD_SchaeferNumO_Q P)
      = (n : ℤ) ^ 3 * 4 * (w.num : ℤ) ^ 2 := by
    have hden0 : (w.den : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.cast_ne_zero.mpr (Rat.den_nz w) :
        (w.den : ℚ) ≠ 0)
    have hnum : (w.num : ℚ) = w * (w.den : ℚ) := by
      rw [mul_comm]
      exact (Rat.den_mul_eq_num w).symm
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hnormL, hnum]
    ring
  have hN0 : Algebra.norm ℤ (BSD_SchaeferNumO_Q P) ≠ 0 := by
    intro h0
    have : (Algebra.norm ℤ (BSD_SchaeferNumO_Q P) : ℚ) = 0 := by
      rw [h0]; simp
    rw [hnormL] at this
    have hn0' : (n : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.cast_ne_zero.mpr hn0 : (n : ℚ) ≠ 0)
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hn0')
      (by norm_num)) (pow_ne_zero 2 hw0)) this
  have hnat : (w.den) ^ 2
        * (Algebra.norm ℤ (BSD_SchaeferNumO_Q P)).natAbs
      = n ^ 3 * 4 * (w.num.natAbs) ^ 2 := by
    have h := congrArg Int.natAbs hZ
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      at h
    norm_num at h
    exact h
  have hfact : Nat.factorization ((w.den) ^ 2
        * (Algebra.norm ℤ (BSD_SchaeferNumO_Q P)).natAbs)
      = Nat.factorization (n ^ 3 * 4 * (w.num.natAbs) ^ 2) := by
    rw [hnat]
  have hwnum : w.num.natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr
      (fun h => hw0 (Rat.num_eq_zero.mp h))
  have happly := congrFun (congrArg DFunLike.coe hfact) ℓ
  rw [Nat.factorization_mul (pow_ne_zero 2 (Rat.den_nz w))
      (Int.natAbs_ne_zero.mpr hN0),
    Nat.factorization_mul (by positivity) (pow_ne_zero 2 hwnum),
    Nat.factorization_mul (pow_ne_zero 3 hn0) (by norm_num),
    Nat.factorization_pow, Nat.factorization_pow,
    Nat.factorization_pow] at happly
  simpa only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    using happly

/-! ## §2.6. Bézout decomposition and the quotient bound -/

/-- Coprimality of the Cramer determinant with `ℓ ∉ {2, 11, 13}`. -/
theorem BSD_coprime_cramer_Q {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓ13 : ℓ ∉ ({2, 11, 13} : Finset ℕ)) :
    Nat.Coprime 475904 ℓ := by
  by_contra hg
  have hdvd : ℓ ∣ 475904 := by
    have h1 : Nat.gcd 475904 ℓ ∣ 475904 := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd 475904 ℓ ∣ ℓ := Nat.gcd_dvd_right _ _
    rcases (Nat.dvd_prime hℓ).mp h2 with h | h
    · exact (hg h).elim
    · rw [← h]; exact h1
  have hfact : (475904 : ℕ) = 2 ^ 8 * (11 * 13 ^ 2) := by norm_num
  rw [hfact] at hdvd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ13
  rcases (Nat.Prime.dvd_mul hℓ).mp hdvd with hd | hd
  · have hd2 : ℓ ∣ 2 := hℓ.dvd_of_dvd_pow hd
    have : ℓ = 2 :=
      (Nat.prime_dvd_prime_iff_eq hℓ (by norm_num)).mp hd2
    exact hℓ13 (Or.inl this)
  · rcases (Nat.Prime.dvd_mul hℓ).mp hd with hd1 | hd2
    · have : ℓ = 11 :=
        (Nat.prime_dvd_prime_iff_eq hℓ (by norm_num)).mp hd1
      exact hℓ13 (Or.inr (Or.inl this))
    · have hd13 : ℓ ∣ 13 := hℓ.dvd_of_dvd_pow hd2
      have : ℓ = 13 :=
        (Nat.prime_dvd_prime_iff_eq hℓ (by norm_num)).mp hd13
      exact hℓ13 (Or.inr (Or.inr this))

/-- Scaling a `ℤ[θ]`-element by an integer. -/
theorem BSD_IntEltO_smul_Q (u : ℤ) (c₀ c₁ c₂ : ℤ) :
    (u : BSD_SchaeferOL_Q) * BSD_SchaeferIntEltO_Q c₀ c₁ c₂
      = BSD_SchaeferIntEltO_Q (u * c₀) (u * c₁) (u * c₂) := by
  unfold BSD_SchaeferIntEltO_Q
  rw [← eq_intCast (algebraMap ℤ BSD_SchaeferOL_Q) u]
  simp only [map_add, map_mul]
  ring

/-- **Bézout decomposition**: every `z ∈ 𝓞_L` is a `ℤ[θ]`-element
    plus a multiple of `ℓ`, for `ℓ ∉ {2, 11, 13}` prime. -/
theorem BSD_bezout_decomp_Q (z : BSD_SchaeferOL_Q) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hℓ13 : ℓ ∉ ({2, 11, 13} : Finset ℕ)) :
    ∃ a b c : ℤ, ∃ w : BSD_SchaeferOL_Q,
      z = BSD_SchaeferIntEltO_Q a b c + (ℓ : BSD_SchaeferOL_Q) * w := by
  have hcop : Nat.Coprime 475904 ℓ :=
    BSD_coprime_cramer_Q hℓ hℓ13
  obtain ⟨u, v, hBez⟩ : IsCoprime (475904 : ℤ) (ℓ : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa using hcop
  obtain ⟨c₀, c₁, c₂, hc⟩ := BSD_cramer_Q z
  refine ⟨u * c₀, u * c₁, u * c₂, (v : BSD_SchaeferOL_Q) * z, ?_⟩
  calc z = (((u * 475904 + v * (ℓ : ℤ) : ℤ))
        : BSD_SchaeferOL_Q) * z := by
        rw [hBez]; simp
    _ = (u : BSD_SchaeferOL_Q) * ((475904 : BSD_SchaeferOL_Q) * z)
        + (ℓ : BSD_SchaeferOL_Q)
          * ((v : BSD_SchaeferOL_Q) * z) := by
        push_cast; ring
    _ = BSD_SchaeferIntEltO_Q (u * c₀) (u * c₁) (u * c₂)
        + (ℓ : BSD_SchaeferOL_Q)
          * ((v : BSD_SchaeferOL_Q) * z) := by
        rw [hc, BSD_IntEltO_smul_Q]

/-- **The quotient bound**: `|𝓞_L / (ℓ, A − nθ)| ≤ ℓ` for `ℓ`
    prime outside `{2, 11, 13}` with `ℓ ∤ n`. -/
theorem BSD_absNorm_add_le_Q {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓ13 : ℓ ∉ ({2, 11, 13} : Finset ℕ)) {A : ℤ} {n : ℕ}
    (hn : ¬ (ℓ ∣ n)) :
    Ideal.absNorm (Ideal.span {(ℓ : BSD_SchaeferOL_Q)}
      ⊔ Ideal.span {BSD_SchaeferIntEltO_Q A (-(n : ℤ)) 0}) ≤ ℓ := by
  classical
  set 𝔞 := Ideal.span {(ℓ : BSD_SchaeferOL_Q)}
    ⊔ Ideal.span {BSD_SchaeferIntEltO_Q A (-(n : ℤ)) 0} with h𝔞def
  have hℓmem : (ℓ : BSD_SchaeferOL_Q) ∈ 𝔞 :=
    Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))
  have hmOmem : BSD_SchaeferIntEltO_Q A (-(n : ℤ)) 0 ∈ 𝔞 :=
    Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
  have h𝔞0 : 𝔞 ≠ ⊥ := by
    intro hbot
    have : Ideal.span {(ℓ : BSD_SchaeferOL_Q)} = ⊥ :=
      le_antisymm (hbot ▸ le_sup_left) bot_le
    rw [Ideal.span_singleton_eq_bot] at this
    exact (Nat.cast_ne_zero.mpr hℓ.ne_zero) this
  haveI : Finite (BSD_SchaeferOL_Q ⧸ 𝔞) :=
    BSD_finite_quotient_Q h𝔞0
  by_cases htop : 𝔞 = ⊤
  · rw [htop, Ideal.absNorm_top]
    exact hℓ.pos
  · -- The characteristic of `𝓞_L ⧸ 𝔞` is `ℓ`.
    have hring : ringChar (BSD_SchaeferOL_Q ⧸ 𝔞) = ℓ := by
      have h0 : ((ℓ : ℕ) : BSD_SchaeferOL_Q ⧸ 𝔞) = 0 := by
        have h1 : (Ideal.Quotient.mk 𝔞) (ℓ : BSD_SchaeferOL_Q)
            = ((ℓ : ℕ) : BSD_SchaeferOL_Q ⧸ 𝔞) :=
          map_natCast _ _
        rw [← h1, Ideal.Quotient.eq_zero_iff_mem]
        exact hℓmem
      have hdvd : ringChar (BSD_SchaeferOL_Q ⧸ 𝔞) ∣ ℓ :=
        (CharP.cast_eq_zero_iff _ _ _).mp h0
      have hne1 : ringChar (BSD_SchaeferOL_Q ⧸ 𝔞) ≠ 1 := by
        intro h1
        have h2 : ((1 : ℕ) : BSD_SchaeferOL_Q ⧸ 𝔞) = 0 := by
          have := CharP.cast_eq_zero
            (BSD_SchaeferOL_Q ⧸ 𝔞) (ringChar
              (BSD_SchaeferOL_Q ⧸ 𝔞))
          rwa [h1] at this
        have h3 : (Ideal.Quotient.mk 𝔞) (1 : BSD_SchaeferOL_Q)
            = ((1 : ℕ) : BSD_SchaeferOL_Q ⧸ 𝔞) :=
          map_natCast _ _
        rw [← h3, Ideal.Quotient.eq_zero_iff_mem] at h2
        exact htop ((Ideal.eq_top_iff_one 𝔞).mpr h2)
      rcases (Nat.dvd_prime hℓ).mp hdvd with h | h
      · exact absurd h hne1
      · exact h
    haveI : CharP (BSD_SchaeferOL_Q ⧸ 𝔞) ℓ :=
      hring ▸ ringChar.charP _
    -- Every class mod `𝔞` is represented by an integer.
    have hrep : ∀ x : BSD_SchaeferOL_Q, ∃ m : ℤ,
        (Ideal.Quotient.mk 𝔞) x = ((m : ℤ)
          : BSD_SchaeferOL_Q ⧸ 𝔞) := by
      intro x
      obtain ⟨a, b, c, w, hx⟩ := BSD_bezout_decomp_Q x hℓ hℓ13
      -- The `n²`-multiple of `x` is congruent to an integer mod `𝔞`.
      have hdmem : ((n : ℤ) : BSD_SchaeferOL_Q)
            * BSD_SchaeferThetaO_Q
          - (A : BSD_SchaeferOL_Q) ∈ 𝔞 := by
        have hneg : BSD_SchaeferIntEltO_Q A (-(n : ℤ)) 0
            = -(((n : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferThetaO_Q
              - (A : BSD_SchaeferOL_Q)) := by
          unfold BSD_SchaeferIntEltO_Q
          simp only [eq_intCast]
          push_cast
          ring
        rw [hneg] at hmOmem
        exact (Ideal.neg_mem_iff 𝔞).mp hmOmem
      have hid : BSD_SchaeferIntEltO_Q ((n : ℤ) ^ 2 * a)
            ((n : ℤ) ^ 2 * b) ((n : ℤ) ^ 2 * c)
          - (((n : ℤ) ^ 2 * a + (n : ℤ) * b * A + c * A ^ 2 : ℤ)
            : BSD_SchaeferOL_Q)
          = (((n : ℤ) * b : ℤ) : BSD_SchaeferOL_Q)
              * (((n : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferThetaO_Q
                - (A : BSD_SchaeferOL_Q))
            + (c : BSD_SchaeferOL_Q)
              * (((n : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferThetaO_Q
                - (A : BSD_SchaeferOL_Q))
              * (((n : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferThetaO_Q
                + (A : BSD_SchaeferOL_Q)) := by
        unfold BSD_SchaeferIntEltO_Q
        simp only [eq_intCast]
        push_cast
        ring
      have hkey : (((n : ℤ) ^ 2 : ℤ) : BSD_SchaeferOL_Q) * x
          - (((n : ℤ) ^ 2 * a + (n : ℤ) * b * A + c * A ^ 2 : ℤ)
            : BSD_SchaeferOL_Q) ∈ 𝔞 := by
        have e : (((n : ℤ) ^ 2 : ℤ) : BSD_SchaeferOL_Q) * x
            - (((n : ℤ) ^ 2 * a + (n : ℤ) * b * A + c * A ^ 2 : ℤ)
              : BSD_SchaeferOL_Q)
            = (BSD_SchaeferIntEltO_Q ((n : ℤ) ^ 2 * a)
                ((n : ℤ) ^ 2 * b) ((n : ℤ) ^ 2 * c)
              - (((n : ℤ) ^ 2 * a + (n : ℤ) * b * A + c * A ^ 2
                  : ℤ) : BSD_SchaeferOL_Q))
              + (((n : ℤ) ^ 2 : ℤ) : BSD_SchaeferOL_Q)
                * ((ℓ : BSD_SchaeferOL_Q) * w) := by
          rw [hx, mul_add, BSD_IntEltO_smul_Q]
          ring
        rw [e]
        apply Ideal.add_mem
        · rw [hid]
          have hmem1 : (((n : ℤ) * b : ℤ) : BSD_SchaeferOL_Q)
                * (((n : ℤ) : BSD_SchaeferOL_Q)
                  * BSD_SchaeferThetaO_Q
                  - (A : BSD_SchaeferOL_Q)) ∈ 𝔞 :=
            𝔞.mul_mem_left _ hdmem
          have hmem2 : (c : BSD_SchaeferOL_Q)
                * (((n : ℤ) : BSD_SchaeferOL_Q)
                  * BSD_SchaeferThetaO_Q
                  - (A : BSD_SchaeferOL_Q))
                * (((n : ℤ) : BSD_SchaeferOL_Q)
                  * BSD_SchaeferThetaO_Q
                  + (A : BSD_SchaeferOL_Q)) ∈ 𝔞 :=
            Ideal.mul_mem_right _ _ (𝔞.mul_mem_left _ hdmem)
          exact 𝔞.add_mem hmem1 hmem2
        · exact 𝔞.mul_mem_left _
            (Ideal.mul_mem_right _ _ hℓmem)
      -- Bézout for `(n², ℓ)` in `ℤ`.
      have hcop2 : Nat.Coprime (n ^ 2) ℓ := by
        have h1 : Nat.Coprime ℓ (n ^ 2) := by
          rw [Nat.Prime.coprime_iff_not_dvd hℓ]
          intro hd
          exact hn (hℓ.dvd_of_dvd_pow hd)
        exact h1.symm
      obtain ⟨u₂, v₂, hBez₂⟩ :
          IsCoprime ((n : ℤ) ^ 2) (ℓ : ℤ) := by
        rw [Int.isCoprime_iff_nat_coprime]
        simpa using hcop2
      refine ⟨u₂ * ((n : ℤ) ^ 2 * a + (n : ℤ) * b * A + c * A ^ 2),
        ?_⟩
      have hmk : (Ideal.Quotient.mk 𝔞)
            ((((n : ℤ) ^ 2 : ℤ) : BSD_SchaeferOL_Q) * x)
          = (Ideal.Quotient.mk 𝔞)
            (((n : ℤ) ^ 2 * a + (n : ℤ) * b * A + c * A ^ 2 : ℤ)
              : BSD_SchaeferOL_Q) :=
        (Ideal.Quotient.eq).mpr hkey
      have hcast : ∀ m : ℤ, (Ideal.Quotient.mk 𝔞)
            ((m : BSD_SchaeferOL_Q))
          = ((m : ℤ) : BSD_SchaeferOL_Q ⧸ 𝔞) :=
        fun m => map_intCast _ _
      have hℓQ : ((ℓ : ℤ) : BSD_SchaeferOL_Q ⧸ 𝔞) = 0 := by
        rw [← hcast]
        rw [show ((ℓ : ℤ) : BSD_SchaeferOL_Q)
            = ((ℓ : ℕ) : BSD_SchaeferOL_Q) by simp,
          Ideal.Quotient.eq_zero_iff_mem]
        exact hℓmem
      calc (Ideal.Quotient.mk 𝔞) x
          = (((u₂ * (n : ℤ) ^ 2 + v₂ * (ℓ : ℤ) : ℤ))
              : BSD_SchaeferOL_Q ⧸ 𝔞)
            * (Ideal.Quotient.mk 𝔞) x := by
            rw [hBez₂]; simp
        _ = ((u₂ : ℤ) : BSD_SchaeferOL_Q ⧸ 𝔞)
            * (((n : ℤ) ^ 2 : ℤ)
              : BSD_SchaeferOL_Q ⧸ 𝔞)
            * (Ideal.Quotient.mk 𝔞) x
            + ((v₂ : ℤ) : BSD_SchaeferOL_Q ⧸ 𝔞)
            * (((ℓ : ℤ)) : BSD_SchaeferOL_Q ⧸ 𝔞)
            * (Ideal.Quotient.mk 𝔞) x := by
            push_cast; ring
        _ = ((u₂ : ℤ) : BSD_SchaeferOL_Q ⧸ 𝔞)
            * (Ideal.Quotient.mk 𝔞)
              ((((n : ℤ) ^ 2 : ℤ) : BSD_SchaeferOL_Q) * x) := by
            rw [hℓQ]
            simp only [mul_zero, zero_mul, add_zero]
            rw [← hcast ((n : ℤ) ^ 2), mul_assoc, ← map_mul]
        _ = ((u₂ * ((n : ℤ) ^ 2 * a + (n : ℤ) * b * A
              + c * A ^ 2) : ℤ)
              : BSD_SchaeferOL_Q ⧸ 𝔞) := by
            rw [hmk, ← hcast, ← map_mul]
            simp only [map_mul, map_add, hcast]
            rw [Int.cast_mul]
    -- Surjectivity of `ZMod.castHom`, and the card bound.
    have hsurj : Function.Surjective
        (ZMod.castHom (dvd_refl ℓ) (BSD_SchaeferOL_Q ⧸ 𝔞)) := by
      intro q
      obtain ⟨x, hx⟩ := Quotient.exists_rep q
      obtain ⟨m, hm⟩ := hrep x
      have hcastm : (ZMod.castHom (dvd_refl ℓ)
            (BSD_SchaeferOL_Q ⧸ 𝔞)) (m : ZMod ℓ)
          = ((m : ℤ) : BSD_SchaeferOL_Q ⧸ 𝔞) := by
        rw [ZMod.castHom_apply]
        by_cases hm0 : 0 ≤ m
        · have e1 : (m : ZMod ℓ)
              = ((m.natAbs : ℕ) : ZMod ℓ) := by
            rw [← Int.cast_natCast, Int.natAbs_of_nonneg hm0]
          rw [e1, ZMod.cast_natCast (dvd_refl ℓ), ← Int.cast_natCast,
            Int.natAbs_of_nonneg hm0]
        · have hm0' : m < 0 := lt_of_not_ge hm0
          have e1 : (m : ZMod ℓ)
              = -((m.natAbs : ℕ) : ZMod ℓ) := by
            rw [← Int.cast_natCast, ← Int.cast_neg,
              Int.ofNat_natAbs_of_nonpos (le_of_lt hm0')]
            simp
          rw [e1, ZMod.cast_neg (dvd_refl ℓ),
            ZMod.cast_natCast (dvd_refl ℓ), ← Int.cast_natCast,
            ← Int.cast_neg, Int.ofNat_natAbs_of_nonpos (le_of_lt hm0')]
          simp
      refine ⟨(m : ZMod ℓ), ?_⟩
      rw [hcastm, ← hm, ← hx]
      rfl
    haveI : Fintype (BSD_SchaeferOL_Q ⧸ 𝔞) := Fintype.ofFinite _
    haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
    have hcard : Fintype.card (BSD_SchaeferOL_Q ⧸ 𝔞) ≤ ℓ := by
      have h1 := Fintype.card_le_of_surjective
        (ZMod.castHom (dvd_refl ℓ) (BSD_SchaeferOL_Q ⧸ 𝔞)) hsurj
      rwa [ZMod.card ℓ] at h1
    rw [Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card]
    exact hcard

/-! ## §2.7. Even parities outside `S`: the case analysis -/

/-- The residue degree at a prime above `ℓ` is positive, and the
    absolute norm is at least `ℓ`. -/
theorem BSD_absNorm_ge_Q {𝔭 : Ideal BSD_SchaeferOL_Q}
    (h𝔭 : 𝔭.IsPrime) (h𝔭0 : 𝔭 ≠ ⊥) :
    BSD_primeBelow_Q 𝔭 ≤ Ideal.absNorm 𝔭 := by
  obtain ⟨f, hfabs, -⟩ := BSD_absNorm_primeBelow_Q h𝔭 h𝔭0
  have hf : 1 ≤ f := by
    by_contra hc
    push Not at hc
    interval_cases f
    · simp at hfabs
      exact h𝔭.ne_top hfabs
  calc BSD_primeBelow_Q 𝔭 = (BSD_primeBelow_Q 𝔭) ^ 1 :=
        (pow_one _).symm
    _ ≤ (BSD_primeBelow_Q 𝔭) ^ f :=
        pow_le_pow_right₀
          (BSD_primeBelow_prime_Q h𝔭 h𝔭0).one_le hf
    _ = Ideal.absNorm 𝔭 := hfabs.symm

/-- **Even parities outside `S` (step (a′))**: for a rational point
    `P ≠ 0`, the valuation parities of `δ_alg(P)` at every prime
    outside `S` are even.  Elementary: the conjugates of `4x(P) − θ`
    are pairwise coprime outside the different, and
    `N(4x(P) − θ) = 16(2y(P)+1)²` is an exact square. -/
theorem BSD_even_parity_outside_S_Q (P : BSD_kummerDomain_Q ⊤)
    (hP : P ≠ 0) (𝔭 : BSD_SchaeferPrimeOutsideS_Q) :
    Even (BSD_valuationParity_Q 𝔭.1
      (BSD_SchaeferClassOf_Q (BSD_deltaAlgUnit_Q P))) := by
  classical
  obtain ⟨h𝔭prime, h𝔭0, h𝔭S⟩ := 𝔭.2
  set ℓ := BSD_primeBelow_Q 𝔭.1 with hℓdef
  have hℓ : ℓ.Prime := BSD_primeBelow_prime_Q h𝔭prime h𝔭0
  have hℓ13 : ℓ ∉ ({2, 11, 13} : Finset ℕ) :=
    BSD_primeBelow_not_mem_Q h𝔭prime h𝔭0 h𝔭S
  set n := (4 * BSD_pointXrat_Q P).den with hn
  set A := (4 * BSD_pointXrat_Q P).num with hA
  have hn0 : n ≠ 0 := (4 * BSD_pointXrat_Q P).den_nz
  rw [BSD_even_deltaAlg_parity_iff_Q P hP 𝔭.1]
  -- Vanishing of factorizations of `(q)` at `𝔭.1` for `q ≠ ℓ`.
  have hFq0 : ∀ q : ℕ, q.Prime → q ≠ ℓ →
      factorization (Ideal.span {(q : BSD_SchaeferOL_Q)}) 𝔭.1
        = 0 := by
    intro q hq hqℓ
    by_contra hne
    obtain ⟨hdvd, -⟩ := BSD_dvd_of_factorization_pos_Q
      (by
        have h : Ideal.span {(q : BSD_SchaeferOL_Q)} ≠ ⊥ := by
          rw [Ne, Ideal.span_singleton_eq_bot]
          exact_mod_cast (Nat.cast_ne_zero.mpr hq.ne_zero :
            (q : BSD_SchaeferOL_Q) ≠ 0)
        exact h) hne
    obtain ⟨C, hC⟩ := hdvd
    have hmem : (q : BSD_SchaeferOL_Q) ∈ 𝔭.1 := by
      have h1 : (q : BSD_SchaeferOL_Q)
          ∈ Ideal.span {(q : BSD_SchaeferOL_Q)} :=
        Ideal.subset_span (Set.mem_singleton _)
      rw [hC] at h1
      exact Ideal.mul_le_left h1
    have hdvdℓ : ℓ ∣ q := BSD_primeBelow_dvd_Q hmem
    exact hqℓ ((Nat.prime_dvd_prime_iff_eq hℓ hq).mp hdvdℓ).symm
  -- The factorization of the denominator element.
  have hDenO : factorization
        (Ideal.span {BSD_SchaeferDenO_Q P}) 𝔭.1
      = (n.factorization ℓ)
        * (factorization (Ideal.span {(ℓ : BSD_SchaeferOL_Q)})
          𝔭.1) := by
    unfold BSD_SchaeferDenO_Q
    rw [← hn, BSD_factorization_natCast_Q _ hn0]
    rw [Finset.sum_eq_single ℓ]
    · intro q hq hqℓ
      have hqprime : q.Prime := Nat.prime_of_mem_primeFactors
        (by rwa [Nat.support_factorization] at hq)
      rw [hFq0 q hqprime hqℓ, mul_zero]
    · intro hℓsupp
      rw [Finsupp.notMem_support_iff.mp hℓsupp, zero_mul]
  -- `𝔭.1` lies above `ℓ`.
  have h𝔭mem : 𝔭.1 ∈ (factorization
      (Ideal.span {(ℓ : BSD_SchaeferOL_Q)})).support := by
    have hirr : Irreducible 𝔭.1 :=
      (Ideal.prime_of_isPrime h𝔭0 h𝔭prime).irreducible
    have hdvd : 𝔭.1 ∣ Ideal.span {(ℓ : BSD_SchaeferOL_Q)} :=
      Ideal.dvd_iff_le.mpr
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
          BSD_primeBelow_mem_Q))
    have hne : Ideal.span {(ℓ : BSD_SchaeferOL_Q)} ≠ 0 := by
      have h : Ideal.span {(ℓ : BSD_SchaeferOL_Q)} ≠ ⊥ := by
        rw [Ne, Ideal.span_singleton_eq_bot]
        exact_mod_cast (Nat.cast_ne_zero.mpr hℓ.ne_zero :
          (ℓ : BSD_SchaeferOL_Q) ≠ 0)
      exact h
    exact (Finsupp.mem_support_iff).mpr
      (BSD_factorization_pos_of_dvd_Q hne hirr hdvd)
  have hNumOne : Ideal.span {BSD_SchaeferNumO_Q P} ≠ 0 := by
    have h : Ideal.span {BSD_SchaeferNumO_Q P} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact BSD_SchaeferNumO_ne_zero_Q P
    exact h
  have hNorm := BSD_factorization_norm_Q
    (BSD_SchaeferNumO_ne_zero_Q P) hℓ
  have hNormEq : 2 * (Nat.factorization
        (2 * (2 * BSD_pointYrat_Q P + 1)).den) ℓ
      + (Nat.factorization
        (Algebra.norm ℤ (BSD_SchaeferNumO_Q P)).natAbs) ℓ
      = 3 * (n.factorization ℓ) + (Nat.factorization 4) ℓ
      + 2 * (Nat.factorization
        (2 * (2 * BSD_pointYrat_Q P + 1)).num.natAbs) ℓ :=
    BSD_norm_NumO_factorization_Q P hP ℓ
  have h4 : (Nat.factorization 4) ℓ = 0 := by
    have hℓ2 : ℓ ≠ 2 := by
      intro hcon
      apply hℓ13
      rw [hcon]; simp
    have h2 : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [h2, Nat.factorization_pow,
      (by norm_num : Nat.Prime 2).factorization, Finsupp.smul_apply,
      Finsupp.single_apply, if_neg (Ne.symm hℓ2), smul_eq_mul,
      mul_zero]
  by_cases hcase : ℓ ∣ n
  · -- Pole case: `NumO` is a unit at every prime above `ℓ`, and
    -- the norm identity forces `v_ℓ(n)` even.
    have hFNum0 : ∀ 𝔭' ∈ (factorization
          (Ideal.span {(ℓ : BSD_SchaeferOL_Q)})).support,
        factorization (Ideal.span {BSD_SchaeferNumO_Q P}) 𝔭'
          = 0 := by
      intro 𝔭' h𝔭'
      have hbelow : BSD_primeBelow_Q 𝔭' = ℓ :=
        BSD_primeBelow_of_support_Q hℓ h𝔭'
      have hℓmem' : (ℓ : BSD_SchaeferOL_Q) ∈ 𝔭' := by
        rw [← hbelow]; exact BSD_primeBelow_mem_Q
      have hnmem' : ((n : ℕ) : BSD_SchaeferOL_Q) ∈ 𝔭' := by
        obtain ⟨k, hk⟩ := hcase
        rw [hk]
        simp only [Nat.cast_mul]
        exact Ideal.mul_mem_right _ _ hℓmem'
      by_contra hne
      obtain ⟨hdvd, -⟩ :=
        BSD_dvd_of_factorization_pos_Q hNumOne hne
      obtain ⟨C, hC⟩ := hdvd
      have hNumMem : BSD_SchaeferNumO_Q P ∈ 𝔭' := by
        have h1 : BSD_SchaeferNumO_Q P
            ∈ Ideal.span {BSD_SchaeferNumO_Q P} :=
          Ideal.subset_span (Set.mem_singleton _)
        rw [hC] at h1
        exact Ideal.mul_le_left h1
      have hAmem : (A : BSD_SchaeferOL_Q) ∈ 𝔭' := by
        have hid : (A : BSD_SchaeferOL_Q)
            = BSD_SchaeferNumO_Q P
              + ((n : ℤ) : BSD_SchaeferOL_Q)
                * BSD_SchaeferThetaO_Q := by
          unfold BSD_SchaeferNumO_Q BSD_SchaeferIntEltO_Q
          simp only [eq_intCast]
          push_cast
          ring
        rw [hid]
        refine Ideal.add_mem _ hNumMem ?_
        have e : ((n : ℤ) : BSD_SchaeferOL_Q)
            = ((n : ℕ) : BSD_SchaeferOL_Q) := by simp
        rw [e]
        exact Ideal.mul_mem_right _ _ hnmem'
      have hdvdA : ℓ ∣ A.natAbs := by
        have h := (BSD_intCast_mem_iff_Q A).mp hAmem
        rw [hbelow] at h
        have h2 : (ℓ : ℤ) ∣ (A.natAbs : ℤ) :=
          (Int.dvd_natAbs).mpr h
        exact Int.natCast_dvd_natCast.mp h2
      have hdvd1 : ℓ ∣ Nat.gcd A.natAbs n :=
        Nat.dvd_gcd hdvdA hcase
      have hcop : Nat.gcd A.natAbs n = 1 := by
        have h := (4 * BSD_pointXrat_Q P).reduced
        rwa [← hA, ← hn] at h
      rw [hcop] at hdvd1
      exact hℓ.ne_one (Nat.dvd_one.mp hdvd1)
    have hsum0 : (Nat.factorization
        (Algebra.norm ℤ (BSD_SchaeferNumO_Q P)).natAbs) ℓ = 0 := by
      rw [hNorm]
      exact Finset.sum_eq_zero (fun 𝔭' h𝔭' => by
        rw [hFNum0 𝔭' h𝔭', zero_mul])
    have hv : Even (n.factorization ℓ) := by
      have h3 : Even (3 * (n.factorization ℓ)) := by
        have h := hNormEq
        rw [hsum0, h4] at h
        have hZ : (3 : ℤ) * ((n.factorization ℓ : ℕ) : ℤ)
            = 2 * (((Nat.factorization (2 * (2 * BSD_pointYrat_Q P + 1)).den) ℓ : ℤ)
              - ((Nat.factorization (2 * (2 * BSD_pointYrat_Q P + 1)).num.natAbs) ℓ : ℤ)) := by
          have h' : (2 : ℤ)
                * ((Nat.factorization (2 * (2 * BSD_pointYrat_Q P + 1)).den) ℓ : ℤ)
              = (3 : ℤ) * ((n.factorization ℓ : ℕ) : ℤ)
                + 2 * ((Nat.factorization (2 * (2 * BSD_pointYrat_Q P + 1)).num.natAbs) ℓ : ℤ) := by
            exact_mod_cast h
          linarith
        have hE : Even ((3 * (n.factorization ℓ) : ℕ) : ℤ) :=
          ⟨((Nat.factorization (2 * (2 * BSD_pointYrat_Q P + 1)).den) ℓ : ℤ)
            - ((Nat.factorization (2 * (2 * BSD_pointYrat_Q P + 1)).num.natAbs) ℓ : ℤ), by push_cast; rw [hZ]; ring⟩
        exact_mod_cast hE
      have h3' : Even ((3 * (n.factorization ℓ) : ℕ) : ℤ) := by
        exact_mod_cast h3
      have hvv : Even ((n.factorization ℓ : ℕ) : ℤ) := by
        have e : ((n.factorization ℓ : ℕ) : ℤ)
            = ((3 * (n.factorization ℓ) : ℕ) : ℤ)
              - ((2 * (n.factorization ℓ) : ℕ) : ℤ) := by
          push_cast; ring
        rw [e]
        exact Even.sub h3' ⟨(n.factorization ℓ : ℤ), by
          push_cast; ring⟩
      exact_mod_cast hvv
    have hF𝔭 : factorization
          (Ideal.span {BSD_SchaeferNumO_Q P}) 𝔭.1 = 0 :=
      hFNum0 𝔭.1 h𝔭mem
    rw [hF𝔭, hDenO]
    have hv' : Even ((n.factorization ℓ : ℕ) : ℤ) := by
      exact_mod_cast hv
    have he : Even (((n.factorization ℓ)
        * (factorization (Ideal.span {(ℓ : BSD_SchaeferOL_Q)})
          𝔭.1) : ℕ) : ℤ) := by
      rw [Nat.cast_mul]
      exact Even.mul_right hv' _
    simp only [Nat.cast_zero, zero_sub]
    exact Even.neg he
  · -- Non-pole case.
    have hfact0 : (n.factorization) ℓ = 0 := by
      by_contra hne
      have hmem : ℓ ∈ n.factorization.support :=
        (Finsupp.mem_support_iff).mpr hne
      rw [Nat.support_factorization] at hmem
      exact hcase (Nat.dvd_of_mem_primeFactors hmem)
    have hFDen0 : factorization
          (Ideal.span {BSD_SchaeferDenO_Q P}) 𝔭.1 = 0 := by
      rw [hDenO, hfact0, zero_mul]
    by_cases hFpos : factorization
          (Ideal.span {BSD_SchaeferNumO_Q P}) 𝔭.1 = 0
    · rw [hFpos, hFDen0]; simp
    · -- The uniqueness argument.
      obtain ⟨hdvd, -⟩ :=
        BSD_dvd_of_factorization_pos_Q hNumOne hFpos
      obtain ⟨C, hC⟩ := hdvd
      have hNumMem : BSD_SchaeferNumO_Q P ∈ 𝔭.1 := by
        have h1 : BSD_SchaeferNumO_Q P
            ∈ Ideal.span {BSD_SchaeferNumO_Q P} :=
          Ideal.subset_span (Set.mem_singleton _)
        rw [hC] at h1
        exact Ideal.mul_le_left h1
      set 𝔞 := Ideal.span {(ℓ : BSD_SchaeferOL_Q)}
        ⊔ Ideal.span {BSD_SchaeferNumO_Q P} with h𝔞def
      have h𝔞le : 𝔞 ≤ 𝔭.1 :=
        sup_le
          (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
            BSD_primeBelow_mem_Q))
          (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
            hNumMem))
      have hbound : Ideal.absNorm 𝔞 ≤ ℓ :=
        BSD_absNorm_add_le_Q hℓ hℓ13 hcase
      have hdvdabs : Ideal.absNorm 𝔭.1 ∣ Ideal.absNorm 𝔞 :=
        Ideal.absNorm_dvd_absNorm_of_le h𝔞le
      have hge : ℓ ≤ Ideal.absNorm 𝔭.1 :=
        BSD_absNorm_ge_Q h𝔭prime h𝔭0
      have h𝔞0' : 𝔞 ≠ ⊥ := by
        intro hbot
        have hle : Ideal.span {(ℓ : BSD_SchaeferOL_Q)} ≤ 𝔞 :=
          le_sup_left
        rw [hbot] at hle
        have h2 : Ideal.span {(ℓ : BSD_SchaeferOL_Q)} = ⊥ :=
          le_antisymm hle bot_le
        rw [Ideal.span_singleton_eq_bot] at h2
        exact (Nat.cast_ne_zero.mpr hℓ.ne_zero) h2
      have h𝔞pos : 0 < Ideal.absNorm 𝔞 := by
        rw [Ideal.absNorm_apply]
        exact Ring.HasFiniteQuotients.cardQuot_pos 𝔞 h𝔞0'
      obtain ⟨k, hk⟩ := hdvdabs
      have hkpos : 0 < k := by
        by_contra hc
        push Not at hc
        interval_cases k
        · rw [mul_zero] at hk
          exact (ne_of_gt h𝔞pos) hk
      have hdeq : Ideal.absNorm 𝔭.1 = ℓ := by
        have h1 : Ideal.absNorm 𝔭.1 ≤ Ideal.absNorm 𝔭.1 * k :=
          Nat.le_mul_of_pos_right _ hkpos
        omega
      obtain ⟨f, hfabs, hffact⟩ :=
        BSD_absNorm_primeBelow_Q h𝔭prime h𝔭0
      have hf1 : f = 1 := by
        have hfge : 1 ≤ f := by
          by_contra hc
          push Not at hc
          interval_cases f
          · simp at hfabs
            exact h𝔭prime.ne_top hfabs
        by_contra hfne
        have hf2 : 2 ≤ f := by omega
        have hle : ℓ ^ 2 ≤ ℓ ^ f :=
          pow_le_pow_right₀ hℓ.pos hf2
        rw [← hfabs, hdeq] at hle
        nlinarith [hℓ.two_le]
      -- Vanishing at the other primes above `ℓ`.
      have hvanish : ∀ 𝔭' ∈ (factorization
            (Ideal.span {(ℓ : BSD_SchaeferOL_Q)})).support,
          𝔭' ≠ 𝔭.1 →
          factorization (Ideal.span {BSD_SchaeferNumO_Q P}) 𝔭'
            = 0 := by
        intro 𝔭' h𝔭' hne'
        by_contra hne
        obtain ⟨hdvd', hirr'⟩ :=
          BSD_dvd_of_factorization_pos_Q hNumOne hne
        have h𝔭'0 : 𝔭' ≠ ⊥ := hirr'.ne_zero
        have h𝔭'prime : 𝔭'.IsPrime :=
          Ideal.isPrime_of_prime hirr'.prime
        obtain ⟨C', hC'⟩ := hdvd'
        have hNumMem' : BSD_SchaeferNumO_Q P ∈ 𝔭' := by
          have h1 : BSD_SchaeferNumO_Q P
              ∈ Ideal.span {BSD_SchaeferNumO_Q P} :=
            Ideal.subset_span (Set.mem_singleton _)
          rw [hC'] at h1
          exact Ideal.mul_le_left h1
        have hbelow' : BSD_primeBelow_Q 𝔭' = ℓ :=
          BSD_primeBelow_of_support_Q hℓ h𝔭'
        have h𝔞le' : 𝔞 ≤ 𝔭' :=
          sup_le
            (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
              (by rw [← hbelow']; exact BSD_primeBelow_mem_Q)))
            (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
              hNumMem'))
        have hmax : 𝔭.1.IsMaximal :=
          h𝔭prime.isMaximal h𝔭0
        have hmax' : 𝔭'.IsMaximal :=
          h𝔭'prime.isMaximal h𝔭'0
        have hcop : IsCoprime 𝔭.1 𝔭' :=
          Ideal.isCoprime_iff_sup_eq.mpr
            (hmax.coprime_of_ne hmax' (Ne.symm hne'))
        have hle2 : 𝔞 ≤ 𝔭.1 * 𝔭' := by
          rw [Ideal.mul_eq_inf_of_isCoprime hcop]
          exact le_inf h𝔞le h𝔞le'
        have hdvd2 : Ideal.absNorm (𝔭.1 * 𝔭')
            ∣ Ideal.absNorm 𝔞 :=
          Ideal.absNorm_dvd_absNorm_of_le hle2
        rw [map_mul, hdeq] at hdvd2
        have hge' : ℓ ≤ Ideal.absNorm 𝔭' := by
          have h := BSD_absNorm_ge_Q h𝔭'prime h𝔭'0
          rwa [hbelow'] at h
        have hle3 : ℓ * Ideal.absNorm 𝔭' ≤ ℓ :=
          (Nat.le_of_dvd h𝔞pos hdvd2).trans hbound
        have hgt : ℓ * ℓ ≤ ℓ * Ideal.absNorm 𝔭' := by
          gcongr
        nlinarith [hℓ.two_le]
      -- Collapse the norm sum to the single term at `𝔭.1`.
      have hsum1 : (Nat.factorization
          (Algebra.norm ℤ (BSD_SchaeferNumO_Q P)).natAbs) ℓ
          = factorization (Ideal.span {BSD_SchaeferNumO_Q P})
              𝔭.1 := by
        rw [hNorm, Finset.sum_eq_single 𝔭.1]
        · show factorization (Ideal.span {BSD_SchaeferNumO_Q P})
              𝔭.1 * (Nat.factorization (Ideal.absNorm 𝔭.1))
                (BSD_primeBelow_Q 𝔭.1)
            = factorization (Ideal.span {BSD_SchaeferNumO_Q P})
              𝔭.1
          rw [hffact, hf1, mul_one]
        · intro 𝔭' h𝔭' hne'
          rw [hvanish 𝔭' h𝔭' hne', zero_mul]
        · intro hcon
          exact absurd h𝔭mem hcon
      have hFeven : Even (factorization
          (Ideal.span {BSD_SchaeferNumO_Q P}) 𝔭.1) := by
        refine ⟨(Nat.factorization
            (2 * (2 * BSD_pointYrat_Q P + 1)).num.natAbs) ℓ
          - (Nat.factorization
            (2 * (2 * BSD_pointYrat_Q P + 1)).den) ℓ, ?_⟩
        have h := hNormEq
        rw [hsum1, hfact0, h4] at h
        omega
      rw [hFDen0]
      exact Even.sub (by exact_mod_cast hFeven) (by simp)

/-! ## §3. (b) Data-injectivity: the Dirichlet input -/

theorem BSD_theta_cube_Q :
    BSD_SchaeferTheta_Q ^ 3 = BSD_SchaeferElt_Q 112 16 4 := by
  unfold BSD_SchaeferElt_Q
  simp only [map_ofNat]
  linear_combination BSD_SchaeferTheta_rel_Q

theorem BSD_theta_fourth_Q :
    BSD_SchaeferTheta_Q ^ 4 = BSD_SchaeferElt_Q 448 176 32 := by
  have h : BSD_SchaeferTheta_Q ^ 4
      = BSD_SchaeferTheta_Q ^ 3 * BSD_SchaeferTheta_Q := by ring
  rw [h, BSD_theta_cube_Q, BSD_elt_mul_theta_Q]
  congr 1 <;> ring

theorem BSD_trace_one_Q :
    Algebra.trace ℚ BSD_SchaeferL_Q 1 = 3 := by
  rw [← map_one (algebraMap ℚ BSD_SchaeferL_Q),
    Algebra.trace_algebraMap, BSD_SchaeferL_finrank_Q]
  norm_num

theorem BSD_traceMatrix_Q :
    Algebra.traceMatrix ℚ
        (fun i : Fin 3 => BSD_SchaeferTheta_Q ^ (i : ℕ))
      = !![3, 4, 48; 4, 48, 592; 48, 592, 3584] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Algebra.traceMatrix, ← pow_add, BSD_theta_cube_Q,
      BSD_theta_fourth_Q, BSD_trace_elt_Q, BSD_trace_theta_Q,
      BSD_trace_thetaSq_Q, BSD_trace_one_Q] <;> norm_num

theorem BSD_discr_powerBasis_Q :
    Algebra.discr ℚ
        (fun i : Fin 3 => BSD_SchaeferTheta_Q ^ (i : ℕ))
      = -475904 := by
  rw [Algebra.discr_def, BSD_traceMatrix_Q, Matrix.det_fin_three]
  norm_num

/-- The discriminant of `L` is negative: the power-basis Gram
    determinant is negative, and changing the `ℚ`-basis scales the
    discriminant by a square. -/
theorem BSD_discr_neg_Q :
    NumberField.discr BSD_SchaeferL_Q < 0 := by
  classical
  set pb3 := BSD_SchaeferPowerBasis_Q.basis.reindex
    (finCongr BSD_powerBasis_dim_Q) with hpb3
  have hpb3fam : ⇑pb3
      = fun i : Fin 3 => BSD_SchaeferTheta_Q ^ (i : ℕ) := by
    funext j
    rw [hpb3, Module.Basis.coe_reindex, PowerBasis.coe_basis,
      BSD_powerBasis_gen_Q]
    exact rfl
  set ib := NumberField.integralBasis BSD_SchaeferL_Q with hib
  set e := ib.indexEquiv BSD_SchaeferPowerBasis_Q.basis with he
  set e3 := e.trans (finCongr BSD_powerBasis_dim_Q) with he3
  set ib3 := ib.reindex e3 with hib3
  have hfam : ⇑ib3 = Matrix.vecMul ⇑pb3 ((pb3.toMatrix ⇑ib3).map
      (algebraMap ℚ BSD_SchaeferL_Q)) := by
    funext j
    show ib3 j = (∑ i, pb3 i * algebraMap ℚ BSD_SchaeferL_Q
        ((pb3.toMatrix ⇑ib3) i j))
    rw [show (∑ i, pb3 i * algebraMap ℚ BSD_SchaeferL_Q
          ((pb3.toMatrix ⇑ib3) i j))
        = ∑ i, ((pb3.toMatrix ⇑ib3) i j) • pb3 i from
      Finset.sum_congr rfl (fun i _ => by
        rw [Algebra.smul_def]; exact mul_comm _ _)]
    simp only [Module.Basis.toMatrix_apply]
    exact (Module.Basis.sum_repr pb3 (ib3 j)).symm
  have hdet : (pb3.toMatrix ⇑ib3).det ≠ 0 := by
    have hPQ : pb3.toMatrix ⇑ib3 * ib3.toMatrix ⇑pb3 = 1 := by
      rw [Module.Basis.toMatrix_mul_toMatrix,
        Module.Basis.toMatrix_self]
    have h2 : (pb3.toMatrix ⇑ib3).det
        * (ib3.toMatrix ⇑pb3).det = 1 := by
      rw [← Matrix.det_mul, hPQ, Matrix.det_one]
    intro h0
    rw [h0, zero_mul] at h2
    exact one_ne_zero h2.symm
  have hdiscr : (NumberField.discr BSD_SchaeferL_Q : ℚ)
      = (pb3.toMatrix ⇑ib3).det ^ 2 * (-475904) := by
    conv_lhs =>
      rw [NumberField.coe_discr, ← Algebra.discr_reindex ℚ ib e3,
        ← Module.Basis.coe_reindex, ← hib3, hfam,
        Algebra.discr_of_matrix_vecMul, hpb3fam,
        BSD_discr_powerBasis_Q]
  have hpos : (0 : ℚ) < (pb3.toMatrix ⇑ib3).det ^ 2 :=
    sq_pos_of_ne_zero hdet
  have hneg : (NumberField.discr BSD_SchaeferL_Q : ℚ) < 0 := by
    rw [hdiscr]
    nlinarith [hpos]
  exact_mod_cast hneg

/-- `L` has exactly one complex place. -/
theorem BSD_nrComplex_Q :
    NumberField.InfinitePlace.nrComplexPlaces
      BSD_SchaeferL_Q = 1 := by
  set nc := NumberField.InfinitePlace.nrComplexPlaces
    BSD_SchaeferL_Q with hnc
  set nr := NumberField.InfinitePlace.nrRealPlaces
    BSD_SchaeferL_Q with hnr
  have hsign := NumberField.sign_discr
    (K := BSD_SchaeferL_Q)
  have hodd : Odd nc := by
    by_contra hc
    rw [Nat.not_odd_iff_even] at hc
    rw [hc.neg_one_pow] at hsign
    have hs : (NumberField.discr BSD_SchaeferL_Q).sign = -1 :=
      Int.sign_eq_neg_one_of_neg BSD_discr_neg_Q
    omega
  have hfin : nr + 2 * nc = 3 := by
    have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank (K := BSD_SchaeferL_Q)
    rwa [BSD_SchaeferL_finrank_Q] at h
  obtain ⟨k, hk⟩ := hodd
  omega

/-- The unit rank of `L` is `1`. -/
theorem BSD_units_rank_Q :
    NumberField.Units.rank BSD_SchaeferL_Q = 1 := by
  have hcard : Fintype.card
      (NumberField.InfinitePlace BSD_SchaeferL_Q) = 2 := by
    have h := NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces (K := BSD_SchaeferL_Q)
    have hfin : NumberField.InfinitePlace.nrRealPlaces
          BSD_SchaeferL_Q
        + 2 * NumberField.InfinitePlace.nrComplexPlaces
          BSD_SchaeferL_Q = 3 := by
      have h2 := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank (K := BSD_SchaeferL_Q)
      rwa [BSD_SchaeferL_finrank_Q] at h2
    rw [BSD_nrComplex_Q] at h hfin
    omega
  unfold NumberField.Units.rank
  rw [hcard]

/-- The coercion of a unit power to `L`. -/
theorem BSD_unit_coe_pow_Q {ζ : BSD_SchaeferOL_Qˣ} (k : ℕ) :
    ((ζ ^ k : BSD_SchaeferOL_Qˣ) : BSD_SchaeferL_Q)
      = (ζ : BSD_SchaeferL_Q) ^ k := by
  exact map_pow _ _ _

/-- The coercion `𝓞_Lˣ → L` is injective. -/
theorem BSD_unit_coe_injective_Q :
    Function.Injective
      (fun w : BSD_SchaeferOL_Qˣ => (w : BSD_SchaeferL_Q)) := by
  intro a b hab
  apply Units.ext
  exact NumberField.RingOfIntegers.coe_injective hab

/-- `(ζ : L)` is a primitive `orderOf ζ`-th root of unity. -/
theorem BSD_isPrimitiveRoot_Q (ζ : BSD_SchaeferOL_Qˣ)
    (hfin : IsOfFinOrder ζ) :
    IsPrimitiveRoot (ζ : BSD_SchaeferL_Q) (orderOf ζ) := by
  refine ⟨?_, ?_⟩
  · rw [← BSD_unit_coe_pow_Q, pow_orderOf_eq_one]
    simp
  · intro m hm
    rw [← BSD_unit_coe_pow_Q] at hm
    have h1 : ζ ^ m = 1 :=
      BSD_unit_coe_injective_Q (by simpa using hm)
    exact (orderOf_dvd_iff_pow_eq_one).mpr h1

/-- **Torsion units are `±1`**: a root of unity in `L` has
    cyclotomic minimal polynomial of degree `φ(n) ∣ 3`, and
    `φ(n) ≠ 3`. -/
theorem BSD_torsion_eq_Q {ζ : BSD_SchaeferOL_Qˣ}
    (hζ : ζ ∈ NumberField.Units.torsion BSD_SchaeferL_Q) :
    ζ = 1 ∨ ζ = -1 := by
  have hfin : IsOfFinOrder ζ := (CommGroup.mem_torsion ζ).mp hζ
  have hord : 0 < orderOf ζ := by
    obtain ⟨n, hn0, hn⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    obtain ⟨k, hk⟩ := (orderOf_dvd_iff_pow_eq_one).mpr hn
    by_contra hc
    push Not at hc
    interval_cases (orderOf ζ)
    · simp at hk; omega
  have hprim := BSD_isPrimitiveRoot_Q ζ hfin
  haveI : NeZero (orderOf ζ) := ⟨by omega⟩
  have hmin : minpoly ℚ (ζ : BSD_SchaeferL_Q)
      = Polynomial.cyclotomic (orderOf ζ) ℚ :=
    (hprim.minpoly_eq_cyclotomic_of_irreducible
      (Polynomial.cyclotomic.irreducible_rat hord)).symm
  have hdeg : (minpoly ℚ (ζ : BSD_SchaeferL_Q)).natDegree
      = Nat.totient (orderOf ζ) := by
    rw [hmin, Polynomial.natDegree_cyclotomic]
  have hint : IsIntegral ℚ (ζ : BSD_SchaeferL_Q) :=
    ⟨X ^ (orderOf ζ) - 1, by monicity!, by
      simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_one,
        hprim.pow_eq_one, sub_self, eval₂_one]⟩
  have htower : (minpoly ℚ (ζ : BSD_SchaeferL_Q)).natDegree
      * Module.finrank
        ↥(IntermediateField.adjoin ℚ {(ζ : BSD_SchaeferL_Q)})
        BSD_SchaeferL_Q = 3 := by
    have h1 : Module.finrank ℚ
          ↥(IntermediateField.adjoin ℚ {(ζ : BSD_SchaeferL_Q)})
        = (minpoly ℚ (ζ : BSD_SchaeferL_Q)).natDegree :=
      IntermediateField.adjoin.finrank hint
    rw [← h1, Module.finrank_mul_finrank,
      BSD_SchaeferL_finrank_Q]
  have hφdvd : Nat.totient (orderOf ζ) ∣ 3 := by
    rw [← hdeg]
    exact ⟨Module.finrank
      ↥(IntermediateField.adjoin ℚ {(ζ : BSD_SchaeferL_Q)})
      BSD_SchaeferL_Q, htower.symm⟩
  have hφ : Nat.totient (orderOf ζ) = 1 := by
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hφdvd
      with h | h
    · exact h
    · exfalso
      by_cases hle : orderOf ζ ≤ 2
      · have h1 : Nat.totient 1 = 1 := by decide
        have h2 : Nat.totient 2 = 1 := by decide
        interval_cases (orderOf ζ) <;> simp_all
      · have hev : Even (Nat.totient (orderOf ζ)) :=
          Nat.totient_even (by omega)
        obtain ⟨k, hk⟩ := hev
        omega
  have hfin1 : Module.finrank ℚ
      ↥(IntermediateField.adjoin ℚ {(ζ : BSD_SchaeferL_Q)}) = 1 := by
    rw [IntermediateField.adjoin.finrank hint, hdeg, hφ]
  have hbot : IntermediateField.adjoin ℚ {(ζ : BSD_SchaeferL_Q)}
      = ⊥ := by
    rwa [IntermediateField.finrank_eq_one_iff] at hfin1
  have hmem : (ζ : BSD_SchaeferL_Q)
      ∈ (⊥ : IntermediateField ℚ BSD_SchaeferL_Q) := by
    rw [← hbot]
    exact IntermediateField.subset_adjoin ℚ _
      (Set.mem_singleton _)
  rw [IntermediateField.mem_bot] at hmem
  obtain ⟨q, hq⟩ := hmem
  have hqpow : q ^ (orderOf ζ) = 1 := by
    have h1 : (algebraMap ℚ BSD_SchaeferL_Q) (q ^ (orderOf ζ))
        = (algebraMap ℚ BSD_SchaeferL_Q) 1 := by
      rw [map_pow, hq, hprim.pow_eq_one, map_one]
    exact (FaithfulSMul.algebraMap_injective ℚ
      BSD_SchaeferL_Q) h1
  have hord12 : orderOf ζ = 1 ∨ orderOf ζ = 2 :=
    Nat.totient_eq_one_iff.mp hφ
  have hq1 : q = 1 ∨ q = -1 := by
    rcases hord12 with h | h
    · rw [h, pow_one] at hqpow
      exact Or.inl hqpow
    · rw [h] at hqpow
      exact sq_eq_one_iff.mp hqpow
  have hL : (ζ : BSD_SchaeferL_Q) = 1
      ∨ (ζ : BSD_SchaeferL_Q) = -1 := by
    rcases hq1 with h | h
    · left
      rw [← hq, h]
      simp
    · right
      rw [← hq, h]
      simp
  rcases hL with h | h
  · left
    exact BSD_unit_coe_injective_Q (by simpa using h)
  · right
    exact BSD_unit_coe_injective_Q (by simpa using h)

/-- The map `𝓞_Lˣ → Lˣ`. -/
noncomputable def BSD_OLUnitToL_Q :
    BSD_SchaeferOL_Qˣ →* BSD_SchaeferL_Qˣ :=
  Units.map (algebraMap BSD_SchaeferOL_Q
    BSD_SchaeferL_Q).toMonoidHom

theorem BSD_OLUnitToL_coe_Q (w : BSD_SchaeferOL_Qˣ) :
    (BSD_OLUnitToL_Q w : BSD_SchaeferL_Q)
      = (w : BSD_SchaeferL_Q) := by
  simp [BSD_OLUnitToL_Q, Units.coe_map, BSD_algebraMap_coe_Q]

theorem BSD_EpsOLUnit_toL_Q :
    BSD_OLUnitToL_Q BSD_SchaeferEpsO_isUnit_Q.unit
      = BSD_SchaeferEpsUnit_Q := by
  apply Units.ext
  have e : (BSD_OLUnitToL_Q BSD_SchaeferEpsO_isUnit_Q.unit
      : BSD_SchaeferL_Q) = BSD_SchaeferEps_Q := by
    rw [BSD_OLUnitToL_coe_Q,
      show (BSD_SchaeferEpsO_isUnit_Q.unit
          : BSD_SchaeferOL_Q)
        = BSD_SchaeferEpsO_Q from IsUnit.unit_spec BSD_SchaeferEpsO_isUnit_Q]
    exact BSD_SchaeferEpsO_coe_Q
  exact e.trans rfl

theorem BSD_negOne_toL_Q :
    BSD_OLUnitToL_Q (-1 : BSD_SchaeferOL_Qˣ)
      = (-1 : BSD_SchaeferL_Qˣ) := by
  apply Units.ext
  rw [BSD_OLUnitToL_coe_Q]
  simp

/-- Every square class squares to `1`. -/
theorem BSD_class_sq_Q (g : BSD_SchaeferSqClasses_Q) :
    g ^ 2 = 1 := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective
    BSD_SchaeferSqSub_Q g
  have hg : BSD_SchaeferClassOf_Q u = g := hu
  rw [← hg, pow_two, ← BSD_classOf_mul_Q]
  exact (QuotientGroup.eq_one_iff _).mpr
    (Subgroup.subset_closure ⟨u, rfl⟩)

theorem BSD_OLUnitToL_mul_Q (a b : BSD_SchaeferOL_Qˣ) :
    BSD_OLUnitToL_Q (a * b)
      = BSD_OLUnitToL_Q a * BSD_OLUnitToL_Q b :=
  map_mul BSD_OLUnitToL_Q a b

theorem BSD_OLUnitToL_zpow_Q (a : BSD_SchaeferOL_Qˣ) (k : ℤ) :
    BSD_OLUnitToL_Q (a ^ k)
      = (BSD_OLUnitToL_Q a) ^ k :=
  map_zpow BSD_OLUnitToL_Q a k

theorem BSD_classOf_zpow_Q (a : BSD_SchaeferL_Qˣ) (k : ℤ) :
    BSD_SchaeferClassOf_Q (a ^ k)
      = (BSD_SchaeferClassOf_Q a) ^ k := by
  show (QuotientGroup.mk' _) (a ^ k)
    = ((QuotientGroup.mk' _) a) ^ k
  exact map_zpow (QuotientGroup.mk' BSD_SchaeferSqSub_Q) a k

/-- Every square class raised to `(2 : ℤ)` is `1`. -/
theorem BSD_class_sq_zpow_Q (g : BSD_SchaeferSqClasses_Q) :
    g ^ (2 : ℤ) = 1 := by
  show g ^ (((2 : ℕ) : ℤ)) = 1
  rw [zpow_natCast]
  exact BSD_class_sq_Q g

/-- A square class raised to an integer power is `1` or itself. -/
theorem BSD_class_pow_eq_Q (g : BSD_SchaeferSqClasses_Q)
    (k : ℤ) : g ^ k = 1 ∨ g ^ k = g := by
  have hk : k = 2 * (k / 2) + k % 2 := by omega
  rcases Int.emod_two_eq_zero_or_one k with h | h
  · left
    rw [hk, zpow_add, zpow_mul, BSD_class_sq_zpow_Q, one_zpow,
      one_mul, h, zpow_zero]
  · right
    rw [hk, zpow_add, zpow_mul, BSD_class_sq_zpow_Q, one_zpow,
      one_mul, h, zpow_one]

/-- The basis index of the rank-one unit quotient. -/
noncomputable def BSD_unitBasisIndex_Q :
    Fin (NumberField.Units.rank BSD_SchaeferL_Q) :=
  ⟨0, by have h := BSD_units_rank_Q; omega⟩

/-- **Dirichlet, rank one**: there is a unit `β` such that every
    unit of `𝓞_L` is a torsion unit times a power of `β`. -/
theorem BSD_exists_fundamental_Q :
    ∃ β : BSD_SchaeferOL_Qˣ, ∀ w : BSD_SchaeferOL_Qˣ,
      ∃ (ζ : BSD_SchaeferOL_Qˣ) (k : ℤ),
        ζ ∈ NumberField.Units.torsion BSD_SchaeferL_Q
        ∧ w = ζ * β ^ k := by
  classical
  letI := AddCommGroup.toIntModule (Additive
    ((NumberField.RingOfIntegers BSD_SchaeferL_Q)ˣ ⧸
      NumberField.Units.torsion BSD_SchaeferL_Q))
  obtain ⟨β, hβ⟩ := QuotientGroup.mk'_surjective
    (NumberField.Units.torsion BSD_SchaeferL_Q)
    (Additive.toMul (NumberField.Units.basisModTorsion
      (K := BSD_SchaeferL_Q) BSD_unitBasisIndex_Q))
  refine ⟨β, fun w => ?_⟩
  have hsum := Module.Basis.sum_repr
    (NumberField.Units.basisModTorsion
      (K := BSD_SchaeferL_Q))
    (Additive.ofMul (QuotientGroup.mk'
      (NumberField.Units.torsion BSD_SchaeferL_Q) w))
  have hsingle : ∀ i : Fin
      (NumberField.Units.rank BSD_SchaeferL_Q),
      i = BSD_unitBasisIndex_Q := by
    intro i
    have h1 : i.1 = 0 := by
      have h := BSD_units_rank_Q
      have hi := i.2
      omega
    exact Fin.ext h1
  rw [Finset.sum_eq_single BSD_unitBasisIndex_Q
    (fun i _ hi => absurd (hsingle i) hi)
    (fun h => absurd (Finset.mem_univ _) h)] at hsum
  -- Translate the additive relation to the quotient group.
  have hmul : (QuotientGroup.mk'
        (NumberField.Units.torsion BSD_SchaeferL_Q)) w
      = ((QuotientGroup.mk'
          (NumberField.Units.torsion BSD_SchaeferL_Q)) β)
        ^ ((NumberField.Units.basisModTorsion
            (K := BSD_SchaeferL_Q)).repr
            (Additive.ofMul (QuotientGroup.mk'
              (NumberField.Units.torsion BSD_SchaeferL_Q) w))
            BSD_unitBasisIndex_Q) := by
    have h := congrArg Additive.toMul hsum
    rw [toMul_zsmul, toMul_ofMul, ← hβ] at h
    exact h.symm
  set k := (NumberField.Units.basisModTorsion
      (K := BSD_SchaeferL_Q)).repr
      (Additive.ofMul (QuotientGroup.mk'
        (NumberField.Units.torsion BSD_SchaeferL_Q) w))
      BSD_unitBasisIndex_Q with hk
  have hmem : w⁻¹ * β ^ k
      ∈ NumberField.Units.torsion BSD_SchaeferL_Q := by
    have h3 : (QuotientGroup.mk'
          (NumberField.Units.torsion BSD_SchaeferL_Q))
          (w⁻¹ * β ^ k) = 1 := by
      rw [map_mul, map_inv, map_zpow, ← hmul]
      exact inv_mul_cancel _
    have h4 : w⁻¹ * β ^ k ∈ MonoidHom.ker
        (QuotientGroup.mk'
          (NumberField.Units.torsion BSD_SchaeferL_Q)) :=
      MonoidHom.mem_ker.mpr h3
    rwa [QuotientGroup.ker_mk'] at h4
  refine ⟨(w⁻¹ * β ^ k)⁻¹, k, Subgroup.inv_mem _ hmem, ?_⟩
  rw [mul_inv_rev, inv_inv, mul_assoc,
    show w * β ^ k = β ^ k * w from mul_comm _ _,
    ← mul_assoc, inv_mul_cancel, one_mul]

/-- A square class raised to an even integer power is `1`. -/
theorem BSD_class_pow_even_Q (g : BSD_SchaeferSqClasses_Q)
    {k : ℤ} (hk : Even k) : g ^ k = 1 := by
  obtain ⟨t, ht⟩ := hk
  have h2 : g ^ k = (g ^ (2 : ℤ)) ^ t := by
    rw [← zpow_mul]
    congr 1
    omega
  rw [h2, BSD_class_sq_zpow_Q, one_zpow]

/-- A square class raised to an odd integer power is itself. -/
theorem BSD_class_pow_odd_Q (g : BSD_SchaeferSqClasses_Q)
    {k : ℤ} (hk : Odd k) : g ^ k = g := by
  obtain ⟨t, ht⟩ := hk
  rw [ht, zpow_add, zpow_mul, BSD_class_sq_zpow_Q, one_zpow,
    one_mul, zpow_one]

/-- The coordinate parametrization `P` is injective: it is the
    multiplicative form of the landed `CoordHom` injectivity. -/
theorem BSD_P_injective_Q : Function.Injective BSD_SchaeferP_Q := by
  intro e f h
  apply BSD_SchaeferCoordHom_injective_Q
  exact congrArg Additive.ofMul h

/-- The zeroth basis unit is `-1`. -/
theorem BSD_SchaeferU_zero_Q :
    BSD_SchaeferU_Q 0 = (-1 : BSD_SchaeferL_Qˣ) := by
  simp [BSD_SchaeferU_Q]

/-- The first basis unit is `ε`. -/
theorem BSD_SchaeferU_one_Q :
    BSD_SchaeferU_Q 1 = BSD_SchaeferEpsUnit_Q := by
  simp [BSD_SchaeferU_Q]

/-- The class of `-1` is the zeroth coordinate class. -/
theorem BSD_classOf_neg_one_P_Q :
    BSD_SchaeferClassOf_Q (-1 : BSD_SchaeferL_Qˣ)
      = BSD_SchaeferP_Q (Pi.single 0 1) := by
  rw [BSD_SchaeferP_single_Q, BSD_SchaeferU_zero_Q]

/-- The class of `ε` is the first coordinate class. -/
theorem BSD_classOf_eps_P_Q :
    BSD_SchaeferClassOf_Q BSD_SchaeferEpsUnit_Q
      = BSD_SchaeferP_Q (Pi.single 1 1) := by
  rw [BSD_SchaeferP_single_Q, BSD_SchaeferU_one_Q]

/-- The class of `-ε` is the sum of the zeroth and first
    coordinate classes. -/
theorem BSD_classOf_neg_eps_P_Q :
    BSD_SchaeferClassOf_Q
        ((-1 : BSD_SchaeferL_Qˣ) * BSD_SchaeferEpsUnit_Q)
      = BSD_SchaeferP_Q (Pi.single 0 1 + Pi.single 1 1) := by
  rw [BSD_SchaeferP_add_Q, ← BSD_classOf_neg_one_P_Q,
    ← BSD_classOf_eps_P_Q, BSD_classOf_mul_Q]

/-- The norm of the unit `-1` of `L` is `-1` in `ℚ`: the norm of
    a rational scalar is its third power, and `finrank ℚ L = 3`. -/
theorem BSD_normUnit_neg_one_Q :
    (BSD_SchaeferNormUnit_Q (-1 : BSD_SchaeferL_Qˣ) : ℚ)
      = -1 := by
  rw [BSD_SchaeferNormUnit_apply_Q]
  have h1 : ((-1 : BSD_SchaeferL_Qˣ) : BSD_SchaeferL_Q)
      = algebraMap ℚ BSD_SchaeferL_Q (-1) := by simp
  rw [h1, Algebra.norm_algebraMap, BSD_SchaeferL_finrank_Q]
  norm_num

/-- A unit class whose norm is `-1` has nontrivial descended
    norm: `-1` is not a square in `ℚ`. -/
theorem BSD_normSq_ne_one_of_norm_neg_one_Q {u : BSD_SchaeferL_Qˣ}
    (hu : (BSD_SchaeferNormUnit_Q u : ℚ) = -1) :
    BSD_SchaeferNormSq_Q (BSD_SchaeferClassOf_Q u) ≠ 1 := by
  rw [BSD_SchaeferNormSq_mk_Q, Ne, QuotientGroup.eq_one_iff,
    BSD_SchaeferSqSubRat_mem_Q]
  rintro ⟨v, hv⟩
  have h2 := congrArg (Units.coeHom ℚ) hv
  simp only [map_mul, Units.coeHom_apply] at h2
  rw [hu] at h2
  have hnn : (0 : ℚ) ≤ (v : ℚ) * (v : ℚ) := mul_self_nonneg _
  linarith

/-- The descended norm of `[-1]` is nontrivial. -/
theorem BSD_normSq_neg_one_ne_one_Q :
    BSD_SchaeferNormSq_Q
        (BSD_SchaeferClassOf_Q (-1 : BSD_SchaeferL_Qˣ)) ≠ 1 :=
  BSD_normSq_ne_one_of_norm_neg_one_Q BSD_normUnit_neg_one_Q

/-- The descended norm of `[ε]` is nontrivial. -/
theorem BSD_normSq_eps_ne_one_Q :
    BSD_SchaeferNormSq_Q
        (BSD_SchaeferClassOf_Q BSD_SchaeferEpsUnit_Q) ≠ 1 :=
  BSD_normSq_ne_one_of_norm_neg_one_Q
    BSD_SchaeferNormUnit_eps_Q

/-- **The fundamental unit's class.** The generator `β` of the
    free part of `𝓞_Lˣ` mod torsion supplied by
    `BSD_exists_fundamental_Q` has square class `[ε]` or `[-ε]`:
    the exponent of `ε` over `β` is odd, since an even exponent
    would put `[ε] ∈ {1, [-1]}` — excluded by the descended norm
    for `1` and by coordinates for `[-1]`. -/
theorem BSD_exists_fundamental_class_Q :
    ∃ β : BSD_SchaeferOL_Qˣ,
      (∀ w : BSD_SchaeferOL_Qˣ,
        ∃ (ζ : BSD_SchaeferOL_Qˣ) (k : ℤ),
          ζ ∈ NumberField.Units.torsion BSD_SchaeferL_Q
          ∧ w = ζ * β ^ k)
      ∧ (BSD_SchaeferClassOf_Q (BSD_OLUnitToL_Q β)
            = BSD_SchaeferClassOf_Q BSD_SchaeferEpsUnit_Q
          ∨ BSD_SchaeferClassOf_Q (BSD_OLUnitToL_Q β)
            = BSD_SchaeferClassOf_Q
                ((-1 : BSD_SchaeferL_Qˣ)
                  * BSD_SchaeferEpsUnit_Q)) := by
  obtain ⟨β, hβ⟩ := BSD_exists_fundamental_Q
  refine ⟨β, hβ, ?_⟩
  obtain ⟨ζ₀, m, hζ₀, hε⟩ :=
    hβ BSD_SchaeferEpsO_isUnit_Q.unit
  have hζ₀' := BSD_torsion_eq_Q hζ₀
  have hclass : BSD_SchaeferClassOf_Q BSD_SchaeferEpsUnit_Q
      = BSD_SchaeferClassOf_Q (BSD_OLUnitToL_Q ζ₀)
        * (BSD_SchaeferClassOf_Q (BSD_OLUnitToL_Q β)) ^ m := by
    have h1 : BSD_OLUnitToL_Q BSD_SchaeferEpsO_isUnit_Q.unit
        = BSD_OLUnitToL_Q ζ₀
          * (BSD_OLUnitToL_Q β) ^ m := by
      rw [← BSD_OLUnitToL_zpow_Q, ← BSD_OLUnitToL_mul_Q, ← hε]
    rw [BSD_EpsOLUnit_toL_Q] at h1
    rw [h1, BSD_classOf_mul_Q, BSD_classOf_zpow_Q]
  rcases Int.even_or_odd m with hm | hm
  · rw [BSD_class_pow_even_Q _ hm, mul_one] at hclass
    rcases hζ₀' with rfl | rfl
    · rw [map_one, BSD_classOf_one_Q] at hclass
      have hn := congrArg BSD_SchaeferNormSq_Q hclass
      rw [map_one] at hn
      exact absurd hn BSD_normSq_eps_ne_one_Q
    · rw [BSD_negOne_toL_Q] at hclass
      rw [BSD_classOf_eps_P_Q, BSD_classOf_neg_one_P_Q]
        at hclass
      have hsingle := BSD_P_injective_Q hclass
      have hcon := congrFun hsingle (1 : Fin 7)
      rw [Pi.single_eq_same,
        Pi.single_eq_of_ne (show (1 : Fin 7) ≠ 0 by decide)]
        at hcon
      exact absurd hcon one_ne_zero
  · rw [BSD_class_pow_odd_Q _ hm] at hclass
    have hsol : BSD_SchaeferClassOf_Q (BSD_OLUnitToL_Q β)
        = BSD_SchaeferClassOf_Q (BSD_OLUnitToL_Q ζ₀)
          * BSD_SchaeferClassOf_Q BSD_SchaeferEpsUnit_Q := by
      have h2 : BSD_SchaeferClassOf_Q (BSD_OLUnitToL_Q ζ₀)
            * BSD_SchaeferClassOf_Q BSD_SchaeferEpsUnit_Q
          = (BSD_SchaeferClassOf_Q (BSD_OLUnitToL_Q ζ₀)
              * BSD_SchaeferClassOf_Q (BSD_OLUnitToL_Q ζ₀))
            * BSD_SchaeferClassOf_Q (BSD_OLUnitToL_Q β) := by
        rw [hclass, ← mul_assoc]
      rw [← pow_two, BSD_class_sq_Q, one_mul] at h2
      exact h2.symm
    rcases hζ₀' with rfl | rfl
    · left
      rwa [map_one, BSD_classOf_one_Q, one_mul] at hsol
    · right
      rw [BSD_negOne_toL_Q, ← BSD_classOf_mul_Q] at hsol
      exact hsol

/-- **Unit classes are exactly four.** Every unit of `𝓞_L` has
    square class `1`, `[-1]`, `[ε]` or `[-ε]`. -/
theorem BSD_unit_class_cases_Q (u : BSD_SchaeferOL_Qˣ) :
    BSD_SchaeferClassOf_Q (BSD_OLUnitToL_Q u) = 1
    ∨ BSD_SchaeferClassOf_Q (BSD_OLUnitToL_Q u)
        = BSD_SchaeferClassOf_Q (-1 : BSD_SchaeferL_Qˣ)
    ∨ BSD_SchaeferClassOf_Q (BSD_OLUnitToL_Q u)
        = BSD_SchaeferClassOf_Q BSD_SchaeferEpsUnit_Q
    ∨ BSD_SchaeferClassOf_Q (BSD_OLUnitToL_Q u)
        = BSD_SchaeferClassOf_Q
            ((-1 : BSD_SchaeferL_Qˣ)
              * BSD_SchaeferEpsUnit_Q) := by
  obtain ⟨β, hβ, hβclass⟩ := BSD_exists_fundamental_class_Q
  obtain ⟨ζ, k, hζ, hu⟩ := hβ u
  have hζ' := BSD_torsion_eq_Q hζ
  have hcu : BSD_SchaeferClassOf_Q (BSD_OLUnitToL_Q u)
      = BSD_SchaeferClassOf_Q (BSD_OLUnitToL_Q ζ)
        * (BSD_SchaeferClassOf_Q (BSD_OLUnitToL_Q β)) ^ k := by
    rw [hu, BSD_OLUnitToL_mul_Q, BSD_OLUnitToL_zpow_Q,
      BSD_classOf_mul_Q, BSD_classOf_zpow_Q]
  have hζc : BSD_SchaeferClassOf_Q (BSD_OLUnitToL_Q ζ) = 1
      ∨ BSD_SchaeferClassOf_Q (BSD_OLUnitToL_Q ζ)
        = BSD_SchaeferClassOf_Q (-1 : BSD_SchaeferL_Qˣ) := by
    rcases hζ' with rfl | rfl
    · left
      rw [map_one, BSD_classOf_one_Q]
    · right
      rw [BSD_negOne_toL_Q]
  have hk : (BSD_SchaeferClassOf_Q (BSD_OLUnitToL_Q β)) ^ k
        = 1
      ∨ (BSD_SchaeferClassOf_Q (BSD_OLUnitToL_Q β)) ^ k
        = BSD_SchaeferClassOf_Q BSD_SchaeferEpsUnit_Q
      ∨ (BSD_SchaeferClassOf_Q (BSD_OLUnitToL_Q β)) ^ k
        = BSD_SchaeferClassOf_Q
            ((-1 : BSD_SchaeferL_Qˣ)
              * BSD_SchaeferEpsUnit_Q) := by
    rcases BSD_class_pow_eq_Q _ k with h | h
    · left
      exact h
    · rcases hβclass with hb | hb
      · right
        left
        rw [h, hb]
      · right
        right
        rw [h, hb]
  rcases hζc with hζc | hζc <;> rcases hk with hk | hk | hk <;>
    rw [hcu, hζc, hk]
  · left
    exact one_mul _
  · right
    right
    left
    exact one_mul _
  · right
    right
    right
    exact one_mul _
  · right
    left
    exact mul_one _
  · right
    right
    right
    rw [← BSD_classOf_mul_Q]
  · rw [BSD_classOf_mul_Q, ← mul_assoc, ← pow_two,
      BSD_class_sq_Q, one_mul]
    right
    right
    left
    rfl

/-- **Data-injectivity on unit classes (step (b)).** A unit
    class with trivial descended norm and vanishing first
    coordinate (row `2`, the `Δ₂` detector) is trivial: by the
    four-class enumeration, `[-1]` and `[ε]` are excluded by the
    norm and `[-ε]` by the coordinate. -/
theorem BSD_unit_class_eq_one_of_data_Q (u : BSD_SchaeferOL_Qˣ)
    (e : Fin 7 → ZMod 2)
    (he : BSD_SchaeferClassOf_Q (BSD_OLUnitToL_Q u)
      = BSD_SchaeferP_Q e)
    (hnorm : BSD_SchaeferNormSq_Q
      (BSD_SchaeferClassOf_Q (BSD_OLUnitToL_Q u)) = 1)
    (hrow : e 1 = 0) :
    BSD_SchaeferClassOf_Q (BSD_OLUnitToL_Q u) = 1 := by
  rcases BSD_unit_class_cases_Q u with h | h | h | h
  · exact h
  · rw [h] at hnorm
    exact absurd hnorm BSD_normSq_neg_one_ne_one_Q
  · rw [h] at hnorm
    exact absurd hnorm BSD_normSq_eps_ne_one_Q
  · have hPe : BSD_SchaeferP_Q e
        = BSD_SchaeferClassOf_Q
            ((-1 : BSD_SchaeferL_Qˣ)
              * BSD_SchaeferEpsUnit_Q) :=
      he.symm.trans h
    rw [BSD_classOf_neg_eps_P_Q] at hPe
    have heq : e = Pi.single 0 1 + Pi.single 1 1 :=
      BSD_P_injective_Q hPe
    have h11 : e 1 = 1 := by
      rw [heq, Pi.add_apply,
        Pi.single_eq_of_ne (show (1 : Fin 7) ≠ 0 by decide),
        Pi.single_eq_same, zero_add]
    rw [hrow] at h11
    exact absurd h11 zero_ne_one

/-! ## Chunk D1. The factorization rows at the `S` primes -/

/-- The span class `P e` as a unit of `L`: the product of the
    basis units to the coordinate powers. -/
noncomputable def BSD_SchaeferW0Unit_Q (e : Fin 7 → ZMod 2) :
    BSD_SchaeferL_Qˣ :=
  ∏ i, (BSD_SchaeferU_Q i) ^ (e i).val

/-- The W0 unit coerces to the canonical integral representative
    `W0 e`. The one coercion bridge of chunk D, banked once. -/
theorem BSD_W0Unit_coe_Q (e : Fin 7 → ZMod 2) :
    (BSD_SchaeferW0Unit_Q e : BSD_SchaeferL_Q)
      = (BSD_SchaeferW0_Q e : BSD_SchaeferL_Q) := by
  unfold BSD_SchaeferW0Unit_Q BSD_SchaeferW0_Q
  rw [← Units.coeHom_apply, map_prod, ← BSD_algebraMap_coe_Q,
    map_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [map_pow, Units.coeHom_apply, map_pow,
    BSD_algebraMap_coe_Q, BSD_SchaeferUO_coe_Q i]

/-- The class of the W0 unit is the coordinate class `P e`. -/
theorem BSD_classOf_W0Unit_Q (e : Fin 7 → ZMod 2) :
    BSD_SchaeferClassOf_Q (BSD_SchaeferW0Unit_Q e)
      = BSD_SchaeferP_Q e := by
  unfold BSD_SchaeferW0Unit_Q BSD_SchaeferP_Q
  show (QuotientGroup.mk' _) _ = _
  rw [map_prod]
  exact Finset.prod_congr rfl (fun i _ => map_pow _ _ _)

/-- A `ZMod 2` value whose natural cast is even in `ℤ` is `0`. -/
theorem BSD_zmod2_eq_zero_of_even_val_Q {x : ZMod 2}
    (h : Even ((x.val : ℤ))) : x = 0 := by
  have h2 : x.val < 2 := ZMod.val_lt x
  have h0 : x.val = 0 := by
    by_contra hc
    have h1 : x.val = 1 := by omega
    rw [h1] at h
    push_cast at h
    obtain ⟨k, hk⟩ := h
    omega
  exact (BSD_zmod2_val_eq_zero_Q x).mp h0

/-- **Parity transfer.** For a point `P ≠ 0` and coordinates `e`
    of its descent class, the factorization of `W0 e` at any
    prime `𝔭` has the same parity as the `NumO`/`DenO`
    factorization difference at `𝔭`. -/
theorem BSD_W0_factorization_even_iff_Q
    (P : BSD_kummerDomain_Q ⊤) (hP : P ≠ 0)
    (e : Fin 7 → ZMod 2)
    (he : BSD_SchaeferP_Q e
      = BSD_SchaeferClassOf_Q (BSD_deltaAlgUnit_Q P))
    (𝔭 : Ideal BSD_SchaeferOL_Q) :
    Even ((factorization (Ideal.span {BSD_SchaeferW0_Q e}) 𝔭
        : ℤ))
      ↔ Even ((factorization (Ideal.span {BSD_SchaeferNumO_Q P})
            𝔭 : ℤ)
          - (factorization (Ideal.span {BSD_SchaeferDenO_Q P})
              𝔭 : ℤ)) := by
  have hpres : (BSD_SchaeferW0Unit_Q e : BSD_SchaeferL_Q)
      = (BSD_SchaeferW0_Q e : BSD_SchaeferL_Q)
        / ((1 : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q) := by
    rw [BSD_W0Unit_coe_Q]
    simp
  have hfact := BSD_valuationFrac_spec_Q 𝔭
    (z₁ := BSD_SchaeferW0_Q e) (z₂ := 1) one_ne_zero hpres
  rw [Ideal.span_singleton_eq_top.mpr isUnit_one,
    ← Ideal.one_eq_top, factorization_one] at hfact
  simp only [Finsupp.zero_apply, Nat.cast_zero, sub_zero]
    at hfact
  rw [← hfact, ← BSD_even_valuationParity_iff_Q 𝔭
      (BSD_SchaeferW0Unit_Q e), BSD_classOf_W0Unit_Q e, he,
    BSD_even_deltaAlg_parity_iff_Q P hP 𝔭]

/-- A rational prime lies in the span of its own `S` prime:
    membership transported from the associated factorization. -/
theorem BSD_two_mem_span_pi2O_Q :
    (2 : BSD_SchaeferOL_Q)
      ∈ Ideal.span {BSD_SchaeferPi2O_Q} := by
  obtain ⟨u, hu⟩ := BSD_SchaeferAssoc_two_Q
  rw [Ideal.mem_span_singleton]
  refine ⟨BSD_SchaeferPi2O_Q ^ 2 * ((u⁻¹ : BSD_SchaeferOL_Qˣ)
    : BSD_SchaeferOL_Q), ?_⟩
  calc (2 : BSD_SchaeferOL_Q)
      = (2 : BSD_SchaeferOL_Q)
        * ((u : BSD_SchaeferOL_Q)
          * ((u⁻¹ : BSD_SchaeferOL_Qˣ) : BSD_SchaeferOL_Q)) := by
        rw [Units.mul_inv]; ring
    _ = BSD_SchaeferPi2O_Q ^ 3
        * ((u⁻¹ : BSD_SchaeferOL_Qˣ) : BSD_SchaeferOL_Q) := by
        rw [← mul_assoc, hu]
    _ = BSD_SchaeferPi2O_Q * (BSD_SchaeferPi2O_Q ^ 2
        * ((u⁻¹ : BSD_SchaeferOL_Qˣ) : BSD_SchaeferOL_Q)) := by
        ring

/-- The rational prime below `𝔭₂` is `2`. -/
theorem BSD_primeBelow_pi2O_Q :
    BSD_primeBelow_Q (Ideal.span {BSD_SchaeferPi2O_Q}) = 2 :=
  BSD_primeBelow_eq_of_mem_Q BSD_SchaeferPi2O_prime_Q
    (by rw [Ne, Ideal.span_singleton_eq_bot]; exact BSD_SchaeferPi2O_ne_zero_Q) (by norm_num)
    BSD_two_mem_span_pi2O_Q

/-- `11` lies in the span of `𝔭₁₁ᵦ`. -/
theorem BSD_eleven_mem_span_pi11aO_Q :
    (11 : BSD_SchaeferOL_Q)
      ∈ Ideal.span {BSD_SchaeferPi11aO_Q} := by
  obtain ⟨u, hu⟩ := BSD_SchaeferAssoc_eleven_Q
  rw [Ideal.mem_span_singleton]
  refine ⟨BSD_SchaeferPi11bO_Q ^ 2 * ((u⁻¹ : BSD_SchaeferOL_Qˣ)
    : BSD_SchaeferOL_Q), ?_⟩
  calc (11 : BSD_SchaeferOL_Q)
      = (11 : BSD_SchaeferOL_Q)
        * ((u : BSD_SchaeferOL_Q)
          * ((u⁻¹ : BSD_SchaeferOL_Qˣ) : BSD_SchaeferOL_Q)) := by
        rw [Units.mul_inv]; ring
    _ = (BSD_SchaeferPi11aO_Q * BSD_SchaeferPi11bO_Q ^ 2)
        * ((u⁻¹ : BSD_SchaeferOL_Qˣ) : BSD_SchaeferOL_Q) := by
        rw [← mul_assoc, hu]
    _ = BSD_SchaeferPi11aO_Q * (BSD_SchaeferPi11bO_Q ^ 2
        * ((u⁻¹ : BSD_SchaeferOL_Qˣ) : BSD_SchaeferOL_Q)) := by
        ring

/-- The rational prime below `𝔭₁₁ᵦ` is `11`. -/
theorem BSD_primeBelow_pi11aO_Q :
    BSD_primeBelow_Q (Ideal.span {BSD_SchaeferPi11aO_Q}) = 11 :=
  BSD_primeBelow_eq_of_mem_Q BSD_SchaeferPi11aO_prime_Q
    (by rw [Ne, Ideal.span_singleton_eq_bot]; exact BSD_SchaeferPi11aO_ne_zero_Q) (by norm_num)
    BSD_eleven_mem_span_pi11aO_Q

/-- `11` lies in the span of `𝔭₁₁ᵦ`. -/
theorem BSD_eleven_mem_span_pi11bO_Q :
    (11 : BSD_SchaeferOL_Q)
      ∈ Ideal.span {BSD_SchaeferPi11bO_Q} := by
  obtain ⟨u, hu⟩ := BSD_SchaeferAssoc_eleven_Q
  rw [Ideal.mem_span_singleton]
  refine ⟨BSD_SchaeferPi11aO_Q * BSD_SchaeferPi11bO_Q
    * ((u⁻¹ : BSD_SchaeferOL_Qˣ) : BSD_SchaeferOL_Q), ?_⟩
  calc (11 : BSD_SchaeferOL_Q)
      = (11 : BSD_SchaeferOL_Q)
        * ((u : BSD_SchaeferOL_Q)
          * ((u⁻¹ : BSD_SchaeferOL_Qˣ) : BSD_SchaeferOL_Q)) := by
        rw [Units.mul_inv]; ring
    _ = (BSD_SchaeferPi11aO_Q * BSD_SchaeferPi11bO_Q ^ 2)
        * ((u⁻¹ : BSD_SchaeferOL_Qˣ) : BSD_SchaeferOL_Q) := by
        rw [← mul_assoc, hu]
    _ = BSD_SchaeferPi11bO_Q * (BSD_SchaeferPi11aO_Q
        * BSD_SchaeferPi11bO_Q
        * ((u⁻¹ : BSD_SchaeferOL_Qˣ) : BSD_SchaeferOL_Q)) := by
        ring

/-- The rational prime below `𝔭₁₁ᵦ` is `11`. -/
theorem BSD_primeBelow_pi11bO_Q :
    BSD_primeBelow_Q (Ideal.span {BSD_SchaeferPi11bO_Q}) = 11 :=
  BSD_primeBelow_eq_of_mem_Q BSD_SchaeferPi11bO_prime_Q
    (by rw [Ne, Ideal.span_singleton_eq_bot]; exact BSD_SchaeferPi11bO_ne_zero_Q) (by norm_num)
    BSD_eleven_mem_span_pi11bO_Q

/-- `13` lies in the span of `𝔭₁₃ᵦ`. -/
theorem BSD_thirteen_mem_span_pi13aO_Q :
    (13 : BSD_SchaeferOL_Q)
      ∈ Ideal.span {BSD_SchaeferPi13aO_Q} := by
  obtain ⟨u, hu⟩ := BSD_SchaeferAssoc_thirteen_Q
  rw [Ideal.mem_span_singleton]
  refine ⟨BSD_SchaeferPi13bO_Q * ((u⁻¹ : BSD_SchaeferOL_Qˣ)
    : BSD_SchaeferOL_Q), ?_⟩
  calc (13 : BSD_SchaeferOL_Q)
      = (13 : BSD_SchaeferOL_Q)
        * ((u : BSD_SchaeferOL_Q)
          * ((u⁻¹ : BSD_SchaeferOL_Qˣ) : BSD_SchaeferOL_Q)) := by
        rw [Units.mul_inv]; ring
    _ = (BSD_SchaeferPi13aO_Q * BSD_SchaeferPi13bO_Q)
        * ((u⁻¹ : BSD_SchaeferOL_Qˣ) : BSD_SchaeferOL_Q) := by
        rw [← mul_assoc, hu]
    _ = BSD_SchaeferPi13aO_Q * (BSD_SchaeferPi13bO_Q
        * ((u⁻¹ : BSD_SchaeferOL_Qˣ) : BSD_SchaeferOL_Q)) := by
        ring

/-- The rational prime below `𝔭₁₃ᵦ` is `13`. -/
theorem BSD_primeBelow_pi13aO_Q :
    BSD_primeBelow_Q (Ideal.span {BSD_SchaeferPi13aO_Q}) = 13 :=
  BSD_primeBelow_eq_of_mem_Q BSD_SchaeferPi13aO_prime_Q
    (by rw [Ne, Ideal.span_singleton_eq_bot]; exact BSD_SchaeferPi13aO_ne_zero_Q) (by norm_num)
    BSD_thirteen_mem_span_pi13aO_Q

/-- `13` lies in the span of `𝔭₁₃ᵦ`. -/
theorem BSD_thirteen_mem_span_pi13bO_Q :
    (13 : BSD_SchaeferOL_Q)
      ∈ Ideal.span {BSD_SchaeferPi13bO_Q} := by
  obtain ⟨u, hu⟩ := BSD_SchaeferAssoc_thirteen_Q
  rw [Ideal.mem_span_singleton]
  refine ⟨BSD_SchaeferPi13aO_Q * ((u⁻¹ : BSD_SchaeferOL_Qˣ)
    : BSD_SchaeferOL_Q), ?_⟩
  calc (13 : BSD_SchaeferOL_Q)
      = (13 : BSD_SchaeferOL_Q)
        * ((u : BSD_SchaeferOL_Q)
          * ((u⁻¹ : BSD_SchaeferOL_Qˣ) : BSD_SchaeferOL_Q)) := by
        rw [Units.mul_inv]; ring
    _ = (BSD_SchaeferPi13aO_Q * BSD_SchaeferPi13bO_Q)
        * ((u⁻¹ : BSD_SchaeferOL_Qˣ) : BSD_SchaeferOL_Q) := by
        rw [← mul_assoc, hu]
    _ = BSD_SchaeferPi13bO_Q * (BSD_SchaeferPi13aO_Q
        * ((u⁻¹ : BSD_SchaeferOL_Qˣ) : BSD_SchaeferOL_Q)) := by
        ring

/-- The rational prime below `𝔭₁₃ᵦ` is `13`. -/
theorem BSD_primeBelow_pi13bO_Q :
    BSD_primeBelow_Q (Ideal.span {BSD_SchaeferPi13bO_Q}) = 13 :=
  BSD_primeBelow_eq_of_mem_Q BSD_SchaeferPi13bO_prime_Q
    (by rw [Ne, Ideal.span_singleton_eq_bot]; exact BSD_SchaeferPi13bO_ne_zero_Q) (by norm_num)
    BSD_thirteen_mem_span_pi13bO_Q

/-- Vanishing of the factorization of a foreign rational prime
    at a prime with a different rational prime below it. -/
theorem BSD_factorization_natCast_eq_zero_of_primeBelow_ne_Q
    {𝔭 : Ideal BSD_SchaeferOL_Q} (h𝔭 : 𝔭.IsPrime)
    (h𝔭0 : 𝔭 ≠ ⊥) {q ℓ : ℕ} (hq : q.Prime) (hℓ : ℓ.Prime)
    (hpb : BSD_primeBelow_Q 𝔭 = ℓ) (hqℓ : q ≠ ℓ) :
    factorization (Ideal.span {(q : BSD_SchaeferOL_Q)}) 𝔭
      = 0 := by
  by_contra hne
  obtain ⟨hdvd, -⟩ := BSD_dvd_of_factorization_pos_Q
    (by
      have h : Ideal.span {(q : BSD_SchaeferOL_Q)} ≠ ⊥ := by
        rw [Ne, Ideal.span_singleton_eq_bot]
        exact_mod_cast (Nat.cast_ne_zero.mpr hq.ne_zero :
          (q : BSD_SchaeferOL_Q) ≠ 0)
      exact h) hne
  obtain ⟨C, hC⟩ := hdvd
  have hmem : (q : BSD_SchaeferOL_Q) ∈ 𝔭 := by
    have h1 : (q : BSD_SchaeferOL_Q)
        ∈ Ideal.span {(q : BSD_SchaeferOL_Q)} :=
      Ideal.subset_span (Set.mem_singleton _)
    rw [hC] at h1
    exact Ideal.mul_le_left h1
  have hdvdℓ : ℓ ∣ q := hpb ▸ BSD_primeBelow_dvd_Q hmem
  exact hqℓ ((Nat.prime_dvd_prime_iff_eq hℓ hq).mp hdvdℓ).symm

/-- The factorization of a natural number at a prime, from the
    prime-by-prime table at that prime. -/
theorem BSD_factorization_natCast_apply_Q (m : ℕ) (hm : m ≠ 0)
    (𝔭 : Ideal BSD_SchaeferOL_Q) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (c : ℕ)
    (htab : ∀ q : ℕ, q.Prime →
      factorization (Ideal.span {(q : BSD_SchaeferOL_Q)}) 𝔭
        = if q = ℓ then c else 0) :
    factorization (Ideal.span {(m : BSD_SchaeferOL_Q)}) 𝔭
      = c * (Nat.factorization m) ℓ := by
  rw [BSD_factorization_natCast_Q m hm 𝔭]
  by_cases hℓs : ℓ ∈ (Nat.factorization m).support
  · rw [Finset.sum_eq_single ℓ]
    · rw [htab ℓ hℓ, if_pos rfl]
      exact mul_comm _ _
    · intro q hq hqℓ
      have hqprime : q.Prime := Nat.prime_of_mem_primeFactors
        (by rwa [Nat.support_factorization] at hq)
      rw [htab q hqprime, if_neg hqℓ, mul_zero]
    · intro h
      exact absurd hℓs h
  · have h0 : (Nat.factorization m) ℓ = 0 :=
      Finsupp.notMem_support_iff.mp hℓs
    rw [h0, mul_zero]
    refine Finset.sum_eq_zero (fun q hq => ?_)
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors
      (by rwa [Nat.support_factorization] at hq)
    rw [htab q hqprime]
    by_cases hqℓ : q = ℓ
    · subst hqℓ
      rw [if_pos rfl, h0, zero_mul]
    · rw [if_neg hqℓ, mul_zero]

/-- The `F1` certificate at `𝔭₁₁ᵦ` for `π₁₁ᵦ`:
    `π₁₁ᵦ − 5 = π₁₁ᵦ · (ε + w₃)` in `𝓞_L`. -/
theorem BSD_SchaeferPi11bO_sub_five_Q :
    BSD_SchaeferPi11bO_Q - 5
      = BSD_SchaeferPi11aO_Q * BSD_SchaeferBasisO_Q 0 1 1 := by
  apply BSD_SchaeferOL_ext_Q
  show BSD_SchaeferPi11b_Q - 5
      = BSD_SchaeferPi11a_Q * (((0 : ℤ) : BSD_SchaeferL_Q)
        + ((1 : ℤ) : BSD_SchaeferL_Q) * BSD_SchaeferEps_Q
        + ((1 : ℤ) : BSD_SchaeferL_Q)
          * (BSD_SchaeferEps_Q ^ 2 - BSD_SchaeferEps_Q + 1))
  simp only [BSD_SchaeferPi11b_Q, BSD_SchaeferPi11a_Q,
    BSD_SchaeferEps_Q, BSD_SchaeferElt_Q, map_div₀, map_neg,
    map_one, map_ofNat]
  linear_combination ((-(1 : BSD_SchaeferL_Q) / 70304)
        * BSD_SchaeferTheta_Q ^ 3
      + (19 : BSD_SchaeferL_Q) / 35152 * BSD_SchaeferTheta_Q ^ 2
      - (243 : BSD_SchaeferL_Q) / 35152 * BSD_SchaeferTheta_Q
      + (281 : BSD_SchaeferL_Q) / 8788)
    * BSD_SchaeferTheta_rel_Q

/-- `π₁₁ᵦ ∉ 𝔭₁₁ᵦ`: from the `F1` certificate, membership would
    put `5 ∈ 𝔭₁₁ᵦ`, against the prime `11` below it. -/
theorem BSD_SchaeferPi11bO_not_mem_pi11aO_Q :
    BSD_SchaeferPi11bO_Q
      ∉ Ideal.span {BSD_SchaeferPi11aO_Q} := by
  intro hmem
  have h2 : BSD_SchaeferPi11aO_Q * BSD_SchaeferBasisO_Q 0 1 1
      ∈ Ideal.span {BSD_SchaeferPi11aO_Q} :=
    Ideal.mul_mem_right _ _
      (Ideal.subset_span (Set.mem_singleton _))
  rw [← BSD_SchaeferPi11bO_sub_five_Q] at h2
  have h5 : (5 : BSD_SchaeferOL_Q)
      ∈ Ideal.span {BSD_SchaeferPi11aO_Q} := by
    have hsub := sub_mem hmem h2
    have heq : BSD_SchaeferPi11bO_Q - (BSD_SchaeferPi11bO_Q - 5)
        = 5 := by ring
    rwa [heq] at hsub
  have hdvd : (11 : ℕ) ∣ 5 :=
    BSD_primeBelow_pi11aO_Q ▸ BSD_primeBelow_dvd_Q h5
  norm_num at hdvd

/-- The spans of `𝔭₁₁ᵦ` and `𝔭₁₁ᵦ` differ, both ways. -/
theorem BSD_span_pi11bO_ne_pi11aO_Q :
    Ideal.span {BSD_SchaeferPi11bO_Q}
      ≠ Ideal.span {BSD_SchaeferPi11aO_Q} := by
  intro hEq
  have hmem : BSD_SchaeferPi11bO_Q
      ∈ Ideal.span {BSD_SchaeferPi11bO_Q} :=
    Ideal.subset_span (Set.mem_singleton _)
  rw [hEq] at hmem
  exact BSD_SchaeferPi11bO_not_mem_pi11aO_Q hmem

theorem BSD_span_pi11aO_ne_pi11bO_Q :
    Ideal.span {BSD_SchaeferPi11aO_Q}
      ≠ Ideal.span {BSD_SchaeferPi11bO_Q} := by
  intro hEq
  have hmem : BSD_SchaeferPi11aO_Q
      ∈ Ideal.span {BSD_SchaeferPi11aO_Q} :=
    Ideal.subset_span (Set.mem_singleton _)
  rw [hEq] at hmem
  exact BSD_SchaeferPi11aO_not_mem_pi11bO_Q hmem

theorem BSD_span_pi13bO_ne_pi13aO_Q :
    Ideal.span {BSD_SchaeferPi13bO_Q}
      ≠ Ideal.span {BSD_SchaeferPi13aO_Q} := by
  intro hEq
  have hmem : BSD_SchaeferPi13bO_Q
      ∈ Ideal.span {BSD_SchaeferPi13bO_Q} :=
    Ideal.subset_span (Set.mem_singleton _)
  rw [hEq] at hmem
  exact BSD_SchaeferPi13bO_not_mem_pi13aO_Q hmem

theorem BSD_span_pi13aO_ne_pi13bO_Q :
    Ideal.span {BSD_SchaeferPi13aO_Q}
      ≠ Ideal.span {BSD_SchaeferPi13bO_Q} := by
  intro hEq
  have h1 := congrArg Ideal.absNorm hEq
  rw [BSD_SchaeferPi13aO_absNorm_Q, BSD_SchaeferPi13bO_absNorm_Q]
    at h1
  norm_num at h1

/-- The prime table at `𝔭₂` for rational primes. -/
theorem BSD_htab_pi2O_Q : ∀ q : ℕ, q.Prime →
    factorization (Ideal.span {(q : BSD_SchaeferOL_Q)})
        (Ideal.span {BSD_SchaeferPi2O_Q})
      = if q = 2 then 3 else 0 := by
  intro q hq
  by_cases hq2 : q = 2
  · subst hq2
    rw [Nat.cast_ofNat, BSD_SchaeferFactorization_two_Q, Finsupp.single_eq_same,
      if_pos rfl]
  · rw [if_neg hq2]
    exact BSD_factorization_natCast_eq_zero_of_primeBelow_ne_Q
      BSD_SchaeferPi2O_prime_Q
      (by rw [Ne, Ideal.span_singleton_eq_bot]; exact BSD_SchaeferPi2O_ne_zero_Q) hq (by norm_num)
      BSD_primeBelow_pi2O_Q hq2

/-- The prime table at `𝔭₁₁ᵦ` for rational primes. -/
theorem BSD_htab_pi11aO_Q : ∀ q : ℕ, q.Prime →
    factorization (Ideal.span {(q : BSD_SchaeferOL_Q)})
        (Ideal.span {BSD_SchaeferPi11aO_Q})
      = if q = 11 then 1 else 0 := by
  intro q hq
  by_cases hq11 : q = 11
  · subst hq11
    rw [Nat.cast_ofNat, BSD_SchaeferFactorization_eleven_Q, Finsupp.add_apply,
      Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne BSD_span_pi11aO_ne_pi11bO_Q,
      add_zero, if_pos rfl]
  · rw [if_neg hq11]
    exact BSD_factorization_natCast_eq_zero_of_primeBelow_ne_Q
      BSD_SchaeferPi11aO_prime_Q
      (by rw [Ne, Ideal.span_singleton_eq_bot]; exact BSD_SchaeferPi11aO_ne_zero_Q) hq (by norm_num)
      BSD_primeBelow_pi11aO_Q hq11

/-- The prime table at `𝔭₁₁ᵦ` for rational primes. -/
theorem BSD_htab_pi11bO_Q : ∀ q : ℕ, q.Prime →
    factorization (Ideal.span {(q : BSD_SchaeferOL_Q)})
        (Ideal.span {BSD_SchaeferPi11bO_Q})
      = if q = 11 then 2 else 0 := by
  intro q hq
  by_cases hq11 : q = 11
  · subst hq11
    rw [Nat.cast_ofNat, BSD_SchaeferFactorization_eleven_Q, Finsupp.add_apply,
      Finsupp.single_eq_of_ne BSD_span_pi11bO_ne_pi11aO_Q,
      Finsupp.single_eq_same, zero_add, if_pos rfl]
  · rw [if_neg hq11]
    exact BSD_factorization_natCast_eq_zero_of_primeBelow_ne_Q
      BSD_SchaeferPi11bO_prime_Q
      (by rw [Ne, Ideal.span_singleton_eq_bot]; exact BSD_SchaeferPi11bO_ne_zero_Q) hq (by norm_num)
      BSD_primeBelow_pi11bO_Q hq11

/-- The prime table at `𝔭₁₃ᵦ` for rational primes. -/
theorem BSD_htab_pi13aO_Q : ∀ q : ℕ, q.Prime →
    factorization (Ideal.span {(q : BSD_SchaeferOL_Q)})
        (Ideal.span {BSD_SchaeferPi13aO_Q})
      = if q = 13 then 1 else 0 := by
  intro q hq
  by_cases hq13 : q = 13
  · subst hq13
    rw [Nat.cast_ofNat, BSD_SchaeferFactorization_thirteen_Q, Finsupp.add_apply,
      Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne BSD_span_pi13aO_ne_pi13bO_Q,
      add_zero, if_pos rfl]
  · rw [if_neg hq13]
    exact BSD_factorization_natCast_eq_zero_of_primeBelow_ne_Q
      BSD_SchaeferPi13aO_prime_Q
      (by rw [Ne, Ideal.span_singleton_eq_bot]; exact BSD_SchaeferPi13aO_ne_zero_Q) hq (by norm_num)
      BSD_primeBelow_pi13aO_Q hq13

/-- Factorization of a natural cast at `𝔭₂`. -/
theorem BSD_factorization_natCast_pi2O_Q (m : ℕ) (hm : m ≠ 0) :
    factorization (Ideal.span {(m : BSD_SchaeferOL_Q)})
        (Ideal.span {BSD_SchaeferPi2O_Q})
      = 3 * (Nat.factorization m) 2 :=
  BSD_factorization_natCast_apply_Q m hm _ 2 (by norm_num) 3
    BSD_htab_pi2O_Q

/-- Factorization of a natural cast at `𝔭₁₁ᵦ`. -/
theorem BSD_factorization_natCast_pi11aO_Q (m : ℕ) (hm : m ≠ 0) :
    factorization (Ideal.span {(m : BSD_SchaeferOL_Q)})
        (Ideal.span {BSD_SchaeferPi11aO_Q})
      = (Nat.factorization m) 11 :=
  by
    have h := BSD_factorization_natCast_apply_Q m hm _ 11
      (by norm_num) 1 BSD_htab_pi11aO_Q
    simpa using h

/-- Factorization of a natural cast at `𝔭₁₁ᵦ`. -/
theorem BSD_factorization_natCast_pi11bO_Q (m : ℕ) (hm : m ≠ 0) :
    factorization (Ideal.span {(m : BSD_SchaeferOL_Q)})
        (Ideal.span {BSD_SchaeferPi11bO_Q})
      = 2 * (Nat.factorization m) 11 :=
  BSD_factorization_natCast_apply_Q m hm _ 11 (by norm_num) 2
    BSD_htab_pi11bO_Q

/-- Factorization of a natural cast at `𝔭₁₃ᵦ`. -/
theorem BSD_factorization_natCast_pi13aO_Q (m : ℕ) (hm : m ≠ 0) :
    factorization (Ideal.span {(m : BSD_SchaeferOL_Q)})
        (Ideal.span {BSD_SchaeferPi13aO_Q})
      = (Nat.factorization m) 13 :=
  by
    have h := BSD_factorization_natCast_apply_Q m hm _ 13
      (by norm_num) 1 BSD_htab_pi13aO_Q
    simpa using h

/-- **Norm totals.** The `ℓ`-adic factorization of the norm of
    `z` is the sum over the prime factorization of `(z)` of the
    residue-degree-weighted factorizations. -/
theorem BSD_norm_factorization_total_Q (z : BSD_SchaeferOL_Q)
    (hz : z ≠ 0) (ℓ : ℕ) :
    (Nat.factorization (Algebra.norm ℤ z).natAbs) ℓ
      = ∑ 𝔭 ∈ (factorization (Ideal.span {z})).support,
          (Nat.factorization (Ideal.absNorm 𝔭) ℓ)
            * (factorization (Ideal.span {z}) 𝔭) := by
  have hI0 : Ideal.span {z} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hz
  have h2 : ∏ 𝔭 ∈ (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {z})).toFinset,
        𝔭 ^ (Multiset.count 𝔭 (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {z})))
      = (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {z})).prod := by
    rw [Finset.prod_multiset_count]
  have hrec : Ideal.span {z}
      = ∏ 𝔭 ∈ (factorization (Ideal.span {z})).support,
          𝔭 ^ (factorization (Ideal.span {z}) 𝔭) := by
    conv_lhs => rw [← Ideal.prod_normalizedFactors_eq_self hI0]
    rw [← h2, support_factorization]
    refine Finset.prod_congr rfl (fun 𝔭 _ => ?_)
    rw [factorization_eq_count]
  have hsupp : ∀ 𝔭 ∈ (factorization (Ideal.span {z})).support,
      𝔭.IsPrime ∧ 𝔭 ≠ ⊥ := by
    intro 𝔭 h𝔭
    have hfact : factorization (Ideal.span {z}) 𝔭 ≠ 0 :=
      Finsupp.mem_support_iff.mp h𝔭
    obtain ⟨-, h𝔭irr⟩ := BSD_dvd_of_factorization_pos_Q hI0 hfact
    have h𝔭0 : 𝔭 ≠ ⊥ := h𝔭irr.ne_zero
    exact ⟨(Ideal.prime_iff_isPrime h𝔭0).mp
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp h𝔭irr),
      h𝔭0⟩
  have habs : (Algebra.norm ℤ z).natAbs
      = ∏ 𝔭 ∈ (factorization (Ideal.span {z})).support,
          (Ideal.absNorm 𝔭) ^ (factorization (Ideal.span {z}) 𝔭) := by
    have step1 : Ideal.absNorm (Ideal.span {z})
        = Ideal.absNorm
            (∏ 𝔭 ∈ (factorization (Ideal.span {z})).support,
              𝔭 ^ (factorization (Ideal.span {z}) 𝔭)) := by
      conv_lhs => rw [hrec]
    rw [(Ideal.absNorm_span_singleton z).symm, step1, map_prod]
    exact Finset.prod_congr rfl (fun 𝔭 _ => map_pow _ _ _)
  rw [habs, Nat.factorization_prod
      (fun 𝔭 h𝔭 => by
        obtain ⟨f, hf, -⟩ := BSD_absNorm_primeBelow_Q
          (hsupp 𝔭 h𝔭).1 (hsupp 𝔭 h𝔭).2
        rw [hf]
        exact pow_ne_zero _ (pow_ne_zero _
          (BSD_primeBelow_prime_Q (hsupp 𝔭 h𝔭).1
            (hsupp 𝔭 h𝔭).2).pos.ne')),
    Finset.sum_apply']
  refine Finset.sum_congr rfl (fun 𝔭 _ => ?_)
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_comm]

/-- The only primes above `11` are `𝔭₁₁ᵦ` and `𝔭₁₁ᵦ`. -/
theorem BSD_prime_above_eleven_Q {𝔭 : Ideal BSD_SchaeferOL_Q}
    (h𝔭 : 𝔭.IsPrime) (h𝔭0 : 𝔭 ≠ ⊥)
    (hmem : (11 : BSD_SchaeferOL_Q) ∈ 𝔭) :
    𝔭 = Ideal.span {BSD_SchaeferPi11aO_Q}
      ∨ 𝔭 = Ideal.span {BSD_SchaeferPi11bO_Q} := by
  have hdvd : 𝔭 ∣ Ideal.span {(11 : BSD_SchaeferOL_Q)} :=
    Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr
      (Set.singleton_subset_iff.mpr hmem))
  have hpos := BSD_factorization_pos_of_dvd_Q
    (by
      have h : Ideal.span {(11 : BSD_SchaeferOL_Q)} ≠ ⊥ := by
        rw [Ne, Ideal.span_singleton_eq_bot]
        exact_mod_cast (Nat.cast_ne_zero.mpr
          (by norm_num : (11 : ℕ) ≠ 0) :
            ((11 : ℕ) : BSD_SchaeferOL_Q) ≠ 0)
      exact h)
    (Ideal.prime_of_isPrime h𝔭0 h𝔭).irreducible hdvd
  rw [BSD_SchaeferFactorization_eleven_Q,
    Finsupp.add_apply] at hpos
  by_cases ha : 𝔭 = Ideal.span {BSD_SchaeferPi11aO_Q}
  · exact Or.inl ha
  · by_cases hb : 𝔭 = Ideal.span {BSD_SchaeferPi11bO_Q}
    · exact Or.inr hb
    · exfalso
      rw [Finsupp.single_eq_of_ne ha,
        Finsupp.single_eq_of_ne hb, add_zero] at hpos
      exact hpos rfl

/-- The only primes above `13` are `𝔭₁₃ᵦ` and `𝔭₁₃ᵦ`. -/
theorem BSD_prime_above_thirteen_Q {𝔭 : Ideal BSD_SchaeferOL_Q}
    (h𝔭 : 𝔭.IsPrime) (h𝔭0 : 𝔭 ≠ ⊥)
    (hmem : (13 : BSD_SchaeferOL_Q) ∈ 𝔭) :
    𝔭 = Ideal.span {BSD_SchaeferPi13aO_Q}
      ∨ 𝔭 = Ideal.span {BSD_SchaeferPi13bO_Q} := by
  have hdvd : 𝔭 ∣ Ideal.span {(13 : BSD_SchaeferOL_Q)} :=
    Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr
      (Set.singleton_subset_iff.mpr hmem))
  have hpos := BSD_factorization_pos_of_dvd_Q
    (by
      have h : Ideal.span {(13 : BSD_SchaeferOL_Q)} ≠ ⊥ := by
        rw [Ne, Ideal.span_singleton_eq_bot]
        exact_mod_cast (Nat.cast_ne_zero.mpr
          (by norm_num : (13 : ℕ) ≠ 0) :
            ((13 : ℕ) : BSD_SchaeferOL_Q) ≠ 0)
      exact h)
    (Ideal.prime_of_isPrime h𝔭0 h𝔭).irreducible hdvd
  rw [BSD_SchaeferFactorization_thirteen_Q,
    Finsupp.add_apply] at hpos
  by_cases ha : 𝔭 = Ideal.span {BSD_SchaeferPi13aO_Q}
  · exact Or.inl ha
  · by_cases hb : 𝔭 = Ideal.span {BSD_SchaeferPi13bO_Q}
    · exact Or.inr hb
    · exfalso
      rw [Finsupp.single_eq_of_ne ha,
        Finsupp.single_eq_of_ne hb, add_zero] at hpos
      exact hpos rfl

/-- The norm total at `11`: only `𝔭₁₁ᵦ` and `𝔭₁₁ᵦ` contribute,
    each with weight `1`. -/
theorem BSD_norm_factorization_eleven_Q (z : BSD_SchaeferOL_Q)
    (hz : z ≠ 0) :
    (Nat.factorization (Algebra.norm ℤ z).natAbs) 11
      = (factorization (Ideal.span {z})
          (Ideal.span {BSD_SchaeferPi11aO_Q}))
        + (factorization (Ideal.span {z})
          (Ideal.span {BSD_SchaeferPi11bO_Q})) := by
  have hvan : ∀ 𝔭 ∈ (factorization (Ideal.span {z})).support,
      𝔭 ≠ Ideal.span {BSD_SchaeferPi11aO_Q} →
      𝔭 ≠ Ideal.span {BSD_SchaeferPi11bO_Q} →
      (Nat.factorization (Ideal.absNorm 𝔭) 11)
        * (factorization (Ideal.span {z}) 𝔭) = 0 := by
    intro 𝔭 h𝔭 ha hb
    have hfact : factorization (Ideal.span {z}) 𝔭 ≠ 0 :=
      Finsupp.mem_support_iff.mp h𝔭
    obtain ⟨-, h𝔭irr⟩ := BSD_dvd_of_factorization_pos_Q
      (by
        have h : Ideal.span {z} ≠ ⊥ := by
          rw [Ne, Ideal.span_singleton_eq_bot]; exact hz
        exact h) hfact
    have h𝔭0 : 𝔭 ≠ ⊥ := h𝔭irr.ne_zero
    have h𝔭prime : 𝔭.IsPrime := (Ideal.prime_iff_isPrime h𝔭0).mp
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp h𝔭irr)
    obtain ⟨F, hF, -⟩ := BSD_absNorm_primeBelow_Q h𝔭prime h𝔭0
    have hpb : BSD_primeBelow_Q 𝔭 ≠ 11 := by
      intro h11
      have hmem : ((11 : ℕ) : BSD_SchaeferOL_Q) ∈ 𝔭 :=
        h11 ▸ BSD_primeBelow_mem_Q
      rw [Nat.cast_ofNat] at hmem
      rcases BSD_prime_above_eleven_Q h𝔭prime h𝔭0 hmem with h | h
      · exact ha h
      · exact hb h
    rw [hF, Nat.factorization_pow,
      (BSD_primeBelow_prime_Q h𝔭prime h𝔭0).factorization,
      Finsupp.smul_apply, Finsupp.single_eq_of_ne (Ne.symm hpb),
      smul_eq_mul, mul_zero, zero_mul]
  have hstep : ∀ 𝔭 ∈ ({Ideal.span {BSD_SchaeferPi11aO_Q},
        Ideal.span {BSD_SchaeferPi11bO_Q}} :
          Finset (Ideal BSD_SchaeferOL_Q)),
      𝔭 ∉ (factorization (Ideal.span {z})).support →
      (Nat.factorization (Ideal.absNorm 𝔭) 11)
        * (factorization (Ideal.span {z}) 𝔭) = 0 := by
    intro 𝔭 _ h𝔭
    rw [Finsupp.notMem_support_iff.mp h𝔭, mul_zero]
  have e1 : ∑ 𝔭 ∈ (factorization (Ideal.span {z})).support,
        (Nat.factorization (Ideal.absNorm 𝔭) 11)
          * (factorization (Ideal.span {z}) 𝔭)
      = ∑ 𝔭 ∈ (factorization (Ideal.span {z})).support
          ∪ {Ideal.span {BSD_SchaeferPi11aO_Q},
            Ideal.span {BSD_SchaeferPi11bO_Q}},
        (Nat.factorization (Ideal.absNorm 𝔭) 11)
          * (factorization (Ideal.span {z}) 𝔭) :=
    Finset.sum_subset Finset.subset_union_left (fun 𝔭 h𝔭 h𝔭s => by
      rcases Finset.mem_union.mp h𝔭 with h | h
      · exact absurd h h𝔭s
      · exact hstep 𝔭 h h𝔭s)
  have e2 : ∑ 𝔭 ∈ (factorization (Ideal.span {z})).support
          ∪ {Ideal.span {BSD_SchaeferPi11aO_Q},
            Ideal.span {BSD_SchaeferPi11bO_Q}},
        (Nat.factorization (Ideal.absNorm 𝔭) 11)
          * (factorization (Ideal.span {z}) 𝔭)
      = ∑ 𝔭 ∈ {Ideal.span {BSD_SchaeferPi11aO_Q},
          Ideal.span {BSD_SchaeferPi11bO_Q}},
        (Nat.factorization (Ideal.absNorm 𝔭) 11)
          * (factorization (Ideal.span {z}) 𝔭) :=
    (Finset.sum_subset Finset.subset_union_right
      (fun 𝔭 h𝔭 h𝔭s => by
      have ha' : 𝔭 ≠ Ideal.span {BSD_SchaeferPi11aO_Q} :=
        fun h => h𝔭s (Finset.mem_insert.mpr (Or.inl h))
      have hb' : 𝔭 ≠ Ideal.span {BSD_SchaeferPi11bO_Q} :=
        fun h => h𝔭s (Finset.mem_insert.mpr
          (Or.inr (Finset.mem_singleton.mpr h)))
      rcases Finset.mem_union.mp h𝔭 with h | h
      · exact hvan 𝔭 h ha' hb'
      · exact absurd h h𝔭s)).symm
  rw [BSD_norm_factorization_total_Q z hz 11, e1, e2,
    Finset.sum_pair BSD_span_pi11aO_ne_pi11bO_Q,
    BSD_SchaeferPi11aO_absNorm_Q, BSD_SchaeferPi11bO_absNorm_Q,
    (by norm_num : Nat.Prime 11).factorization,
    Finsupp.single_eq_same, one_mul, one_mul]

/-- The norm total at `13`: `𝔭₁₃ᵦ` contributes with weight `1`,
    `𝔭₁₃ᵦ` with weight `2` (its absolute norm is `13²`). -/
theorem BSD_norm_factorization_thirteen_Q (z : BSD_SchaeferOL_Q)
    (hz : z ≠ 0) :
    (Nat.factorization (Algebra.norm ℤ z).natAbs) 13
      = (factorization (Ideal.span {z})
          (Ideal.span {BSD_SchaeferPi13aO_Q}))
        + 2 * (factorization (Ideal.span {z})
          (Ideal.span {BSD_SchaeferPi13bO_Q})) := by
  have hvan : ∀ 𝔭 ∈ (factorization (Ideal.span {z})).support,
      𝔭 ≠ Ideal.span {BSD_SchaeferPi13aO_Q} →
      𝔭 ≠ Ideal.span {BSD_SchaeferPi13bO_Q} →
      (Nat.factorization (Ideal.absNorm 𝔭) 13)
        * (factorization (Ideal.span {z}) 𝔭) = 0 := by
    intro 𝔭 h𝔭 ha hb
    have hfact : factorization (Ideal.span {z}) 𝔭 ≠ 0 :=
      Finsupp.mem_support_iff.mp h𝔭
    obtain ⟨-, h𝔭irr⟩ := BSD_dvd_of_factorization_pos_Q
      (by
        have h : Ideal.span {z} ≠ ⊥ := by
          rw [Ne, Ideal.span_singleton_eq_bot]; exact hz
        exact h) hfact
    have h𝔭0 : 𝔭 ≠ ⊥ := h𝔭irr.ne_zero
    have h𝔭prime : 𝔭.IsPrime := (Ideal.prime_iff_isPrime h𝔭0).mp
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp h𝔭irr)
    obtain ⟨F, hF, -⟩ := BSD_absNorm_primeBelow_Q h𝔭prime h𝔭0
    have hpb : BSD_primeBelow_Q 𝔭 ≠ 13 := by
      intro h13
      have hmem : ((13 : ℕ) : BSD_SchaeferOL_Q) ∈ 𝔭 :=
        h13 ▸ BSD_primeBelow_mem_Q
      rw [Nat.cast_ofNat] at hmem
      rcases BSD_prime_above_thirteen_Q h𝔭prime h𝔭0 hmem with h | h
      · exact ha h
      · exact hb h
    rw [hF, Nat.factorization_pow,
      (BSD_primeBelow_prime_Q h𝔭prime h𝔭0).factorization,
      Finsupp.smul_apply, Finsupp.single_eq_of_ne (Ne.symm hpb),
      smul_eq_mul, mul_zero, zero_mul]
  have hstep : ∀ 𝔭 ∈ ({Ideal.span {BSD_SchaeferPi13aO_Q},
        Ideal.span {BSD_SchaeferPi13bO_Q}} :
          Finset (Ideal BSD_SchaeferOL_Q)),
      𝔭 ∉ (factorization (Ideal.span {z})).support →
      (Nat.factorization (Ideal.absNorm 𝔭) 13)
        * (factorization (Ideal.span {z}) 𝔭) = 0 := by
    intro 𝔭 _ h𝔭
    rw [Finsupp.notMem_support_iff.mp h𝔭, mul_zero]
  have e1 : ∑ 𝔭 ∈ (factorization (Ideal.span {z})).support,
        (Nat.factorization (Ideal.absNorm 𝔭) 13)
          * (factorization (Ideal.span {z}) 𝔭)
      = ∑ 𝔭 ∈ (factorization (Ideal.span {z})).support
          ∪ {Ideal.span {BSD_SchaeferPi13aO_Q},
            Ideal.span {BSD_SchaeferPi13bO_Q}},
        (Nat.factorization (Ideal.absNorm 𝔭) 13)
          * (factorization (Ideal.span {z}) 𝔭) :=
    Finset.sum_subset Finset.subset_union_left (fun 𝔭 h𝔭 h𝔭s => by
      rcases Finset.mem_union.mp h𝔭 with h | h
      · exact absurd h h𝔭s
      · exact hstep 𝔭 h h𝔭s)
  have e2 : ∑ 𝔭 ∈ (factorization (Ideal.span {z})).support
          ∪ {Ideal.span {BSD_SchaeferPi13aO_Q},
            Ideal.span {BSD_SchaeferPi13bO_Q}},
        (Nat.factorization (Ideal.absNorm 𝔭) 13)
          * (factorization (Ideal.span {z}) 𝔭)
      = ∑ 𝔭 ∈ {Ideal.span {BSD_SchaeferPi13aO_Q},
          Ideal.span {BSD_SchaeferPi13bO_Q}},
        (Nat.factorization (Ideal.absNorm 𝔭) 13)
          * (factorization (Ideal.span {z}) 𝔭) :=
    (Finset.sum_subset Finset.subset_union_right
      (fun 𝔭 h𝔭 h𝔭s => by
      have ha' : 𝔭 ≠ Ideal.span {BSD_SchaeferPi13aO_Q} :=
        fun h => h𝔭s (Finset.mem_insert.mpr (Or.inl h))
      have hb' : 𝔭 ≠ Ideal.span {BSD_SchaeferPi13bO_Q} :=
        fun h => h𝔭s (Finset.mem_insert.mpr
          (Or.inr (Finset.mem_singleton.mpr h)))
      rcases Finset.mem_union.mp h𝔭 with h | h
      · exact hvan 𝔭 h ha' hb'
      · exact absurd h h𝔭s)).symm
  have h169 : (Nat.factorization 169) 13 = 2 := by
    have h : (169 : ℕ) = 13 ^ 2 := by norm_num
    rw [h, Nat.factorization_pow,
      (by norm_num : Nat.Prime 13).factorization,
      Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
      mul_one]
  rw [BSD_norm_factorization_total_Q z hz 13, e1, e2,
    Finset.sum_pair BSD_span_pi13aO_ne_pi13bO_Q,
    BSD_SchaeferPi13aO_absNorm_Q, BSD_SchaeferPi13bO_absNorm_Q,
    (by norm_num : Nat.Prime 13).factorization,
    Finsupp.single_eq_same, h169, one_mul]

/-- The residue of `θ` at `𝔭₁₁ᵦ` is `7`:
    `θ − 7 = π₁₁ᵦ · (−3 + 2ε + 2w₃)` in `𝓞_L`. -/
theorem BSD_SchaeferThetaO_sub_seven_Q :
    BSD_SchaeferThetaO_Q - 7
      = BSD_SchaeferPi11aO_Q * BSD_SchaeferBasisO_Q (-3) 2 2 := by
  apply BSD_SchaeferOL_ext_Q
  show BSD_SchaeferTheta_Q - 7
      = BSD_SchaeferPi11a_Q * (((-3 : ℤ) : BSD_SchaeferL_Q)
        + ((2 : ℤ) : BSD_SchaeferL_Q) * BSD_SchaeferEps_Q
        + ((2 : ℤ) : BSD_SchaeferL_Q)
          * (BSD_SchaeferEps_Q ^ 2 - BSD_SchaeferEps_Q + 1))
  simp only [BSD_SchaeferPi11a_Q, BSD_SchaeferEps_Q,
    BSD_SchaeferElt_Q, map_div₀, map_neg, map_one, map_ofNat]
  linear_combination ((-(1 : BSD_SchaeferL_Q) / 35152)
        * BSD_SchaeferTheta_Q ^ 3
      + (19 : BSD_SchaeferL_Q) / 17576 * BSD_SchaeferTheta_Q ^ 2
      - (243 : BSD_SchaeferL_Q) / 17576 * BSD_SchaeferTheta_Q
      + (281 : BSD_SchaeferL_Q) / 4394)
    * BSD_SchaeferTheta_rel_Q

/-- `θ − 7 ∈ 𝔭₁₁ᵦ`. -/
theorem BSD_SchaeferThetaO_sub_seven_mem_Q :
    BSD_SchaeferThetaO_Q - 7
      ∈ Ideal.span {BSD_SchaeferPi11aO_Q} := by
  rw [BSD_SchaeferThetaO_sub_seven_Q]
  exact Ideal.mul_mem_right _ _
    (Ideal.subset_span (Set.mem_singleton _))

/-- The residue of `θ` at `𝔭₁₁ᵦ` is `4`:
    `θ − 4 = π₁₁ᵦ · (−2 + 2w₃)` in `𝓞_L`. -/
theorem BSD_SchaeferThetaO_sub_four_Q :
    BSD_SchaeferThetaO_Q - 4
      = BSD_SchaeferPi11bO_Q * BSD_SchaeferBasisO_Q (-2) 0 2 := by
  apply BSD_SchaeferOL_ext_Q
  show BSD_SchaeferTheta_Q - 4
      = BSD_SchaeferPi11b_Q * (((-2 : ℤ) : BSD_SchaeferL_Q)
        + ((0 : ℤ) : BSD_SchaeferL_Q) * BSD_SchaeferEps_Q
        + ((2 : ℤ) : BSD_SchaeferL_Q)
          * (BSD_SchaeferEps_Q ^ 2 - BSD_SchaeferEps_Q + 1))
  simp only [BSD_SchaeferPi11b_Q, BSD_SchaeferEps_Q,
    BSD_SchaeferElt_Q, map_div₀, map_neg, map_one, map_ofNat]
  linear_combination ((-(3 : BSD_SchaeferL_Q) / 70304)
        * BSD_SchaeferTheta_Q ^ 3
      + (11 : BSD_SchaeferL_Q) / 8788 * BSD_SchaeferTheta_Q ^ 2
      - (189 : BSD_SchaeferL_Q) / 17576 * BSD_SchaeferTheta_Q
      + (271 : BSD_SchaeferL_Q) / 8788)
    * BSD_SchaeferTheta_rel_Q

/-- `θ − 4 ∈ 𝔭₁₁ᵦ`. -/
theorem BSD_SchaeferThetaO_sub_four_mem_Q :
    BSD_SchaeferThetaO_Q - 4
      ∈ Ideal.span {BSD_SchaeferPi11bO_Q} := by
  rw [BSD_SchaeferThetaO_sub_four_Q]
  exact Ideal.mul_mem_right _ _
    (Ideal.subset_span (Set.mem_singleton _))

/-- The only prime above `2` is `𝔭₂`. -/
theorem BSD_prime_above_two_Q {𝔭 : Ideal BSD_SchaeferOL_Q}
    (h𝔭 : 𝔭.IsPrime) (h𝔭0 : 𝔭 ≠ ⊥)
    (hmem : (2 : BSD_SchaeferOL_Q) ∈ 𝔭) :
    𝔭 = Ideal.span {BSD_SchaeferPi2O_Q} := by
  have hdvd : 𝔭 ∣ Ideal.span {(2 : BSD_SchaeferOL_Q)} :=
    Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr
      (Set.singleton_subset_iff.mpr hmem))
  have hpos := BSD_factorization_pos_of_dvd_Q
    (by
      have h : Ideal.span {(2 : BSD_SchaeferOL_Q)} ≠ ⊥ := by
        rw [Ne, Ideal.span_singleton_eq_bot]
        exact_mod_cast (Nat.cast_ne_zero.mpr
          (by norm_num : (2 : ℕ) ≠ 0) :
            ((2 : ℕ) : BSD_SchaeferOL_Q) ≠ 0)
      exact h)
    (Ideal.prime_of_isPrime h𝔭0 h𝔭).irreducible hdvd
  rw [BSD_SchaeferFactorization_two_Q] at hpos
  by_cases ha : 𝔭 = Ideal.span {BSD_SchaeferPi2O_Q}
  · exact ha
  · exfalso
    rw [Finsupp.single_eq_of_ne ha] at hpos
    exact hpos rfl

/-- The norm total at `2`: only `𝔭₂` contributes, with weight
    `1`. -/
theorem BSD_norm_factorization_two_Q (z : BSD_SchaeferOL_Q)
    (hz : z ≠ 0) :
    (Nat.factorization (Algebra.norm ℤ z).natAbs) 2
      = (factorization (Ideal.span {z})
          (Ideal.span {BSD_SchaeferPi2O_Q})) := by
  have hvan : ∀ 𝔭 ∈ (factorization (Ideal.span {z})).support,
      𝔭 ≠ Ideal.span {BSD_SchaeferPi2O_Q} →
      (Nat.factorization (Ideal.absNorm 𝔭) 2)
        * (factorization (Ideal.span {z}) 𝔭) = 0 := by
    intro 𝔭 h𝔭 ha
    have hfact : factorization (Ideal.span {z}) 𝔭 ≠ 0 :=
      Finsupp.mem_support_iff.mp h𝔭
    obtain ⟨-, h𝔭irr⟩ := BSD_dvd_of_factorization_pos_Q
      (by
        have h : Ideal.span {z} ≠ ⊥ := by
          rw [Ne, Ideal.span_singleton_eq_bot]; exact hz
        exact h) hfact
    have h𝔭0 : 𝔭 ≠ ⊥ := h𝔭irr.ne_zero
    have h𝔭prime : 𝔭.IsPrime := (Ideal.prime_iff_isPrime h𝔭0).mp
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp h𝔭irr)
    obtain ⟨F, hF, -⟩ := BSD_absNorm_primeBelow_Q h𝔭prime h𝔭0
    have hpb : BSD_primeBelow_Q 𝔭 ≠ 2 := by
      intro h2
      have hmem : ((2 : ℕ) : BSD_SchaeferOL_Q) ∈ 𝔭 :=
        h2 ▸ BSD_primeBelow_mem_Q
      rw [Nat.cast_ofNat] at hmem
      exact ha (BSD_prime_above_two_Q h𝔭prime h𝔭0 hmem)
    rw [hF, Nat.factorization_pow,
      (BSD_primeBelow_prime_Q h𝔭prime h𝔭0).factorization,
      Finsupp.smul_apply, Finsupp.single_eq_of_ne (Ne.symm hpb),
      smul_eq_mul, mul_zero, zero_mul]
  have hstep : ∀ 𝔭 ∈ ({Ideal.span {BSD_SchaeferPi2O_Q}} :
          Finset (Ideal BSD_SchaeferOL_Q)),
      𝔭 ∉ (factorization (Ideal.span {z})).support →
      (Nat.factorization (Ideal.absNorm 𝔭) 2)
        * (factorization (Ideal.span {z}) 𝔭) = 0 := by
    intro 𝔭 _ h𝔭
    rw [Finsupp.notMem_support_iff.mp h𝔭, mul_zero]
  have e1 : ∑ 𝔭 ∈ (factorization (Ideal.span {z})).support,
        (Nat.factorization (Ideal.absNorm 𝔭) 2)
          * (factorization (Ideal.span {z}) 𝔭)
      = ∑ 𝔭 ∈ (factorization (Ideal.span {z})).support
          ∪ {Ideal.span {BSD_SchaeferPi2O_Q}},
        (Nat.factorization (Ideal.absNorm 𝔭) 2)
          * (factorization (Ideal.span {z}) 𝔭) :=
    Finset.sum_subset Finset.subset_union_left (fun 𝔭 h𝔭 h𝔭s => by
      rcases Finset.mem_union.mp h𝔭 with h | h
      · exact absurd h h𝔭s
      · exact hstep 𝔭 h h𝔭s)
  have e2 : ∑ 𝔭 ∈ (factorization (Ideal.span {z})).support
          ∪ {Ideal.span {BSD_SchaeferPi2O_Q}},
        (Nat.factorization (Ideal.absNorm 𝔭) 2)
          * (factorization (Ideal.span {z}) 𝔭)
      = ∑ 𝔭 ∈ {Ideal.span {BSD_SchaeferPi2O_Q}},
        (Nat.factorization (Ideal.absNorm 𝔭) 2)
          * (factorization (Ideal.span {z}) 𝔭) :=
    (Finset.sum_subset Finset.subset_union_right
      (fun 𝔭 h𝔭 h𝔭s => by
        have ha' : 𝔭 ≠ Ideal.span {BSD_SchaeferPi2O_Q} :=
          fun h => h𝔭s (Finset.mem_singleton.mpr h)
        rcases Finset.mem_union.mp h𝔭 with h | h
        · exact hvan 𝔭 h ha'
        · exact absurd h h𝔭s)).symm
  rw [BSD_norm_factorization_total_Q z hz 2, e1, e2,
    Finset.sum_singleton, BSD_SchaeferPi2O_absNorm_Q,
    (by norm_num : Nat.Prime 2).factorization,
    Finsupp.single_eq_same, one_mul]

/-- Factorization of `DenO P` at `𝔭₂`. -/
theorem BSD_SchaeferDenO_factorization_pi2O_Q
    (P : BSD_kummerDomain_Q ⊤) :
    factorization (Ideal.span {BSD_SchaeferDenO_Q P})
        (Ideal.span {BSD_SchaeferPi2O_Q})
      = 3 * (Nat.factorization (4 * BSD_pointXrat_Q P).den) 2 := by
  unfold BSD_SchaeferDenO_Q
  exact BSD_factorization_natCast_pi2O_Q _
    (4 * BSD_pointXrat_Q P).den_nz

/-- Factorization of `DenO P` at `𝔭₁₁ᵦ`. -/
theorem BSD_SchaeferDenO_factorization_pi11aO_Q
    (P : BSD_kummerDomain_Q ⊤) :
    factorization (Ideal.span {BSD_SchaeferDenO_Q P})
        (Ideal.span {BSD_SchaeferPi11aO_Q})
      = (Nat.factorization (4 * BSD_pointXrat_Q P).den) 11 := by
  unfold BSD_SchaeferDenO_Q
  exact BSD_factorization_natCast_pi11aO_Q _
    (4 * BSD_pointXrat_Q P).den_nz

/-- Factorization of `DenO P` at `𝔭₁₁ᵦ`. -/
theorem BSD_SchaeferDenO_factorization_pi11bO_Q
    (P : BSD_kummerDomain_Q ⊤) :
    factorization (Ideal.span {BSD_SchaeferDenO_Q P})
        (Ideal.span {BSD_SchaeferPi11bO_Q})
      = 2 * (Nat.factorization (4 * BSD_pointXrat_Q P).den) 11 := by
  unfold BSD_SchaeferDenO_Q
  exact BSD_factorization_natCast_pi11bO_Q _
    (4 * BSD_pointXrat_Q P).den_nz

/-- Factorization of `DenO P` at `𝔭₁₃ᵦ`. -/
theorem BSD_SchaeferDenO_factorization_pi13aO_Q
    (P : BSD_kummerDomain_Q ⊤) :
    factorization (Ideal.span {BSD_SchaeferDenO_Q P})
        (Ideal.span {BSD_SchaeferPi13aO_Q})
      = (Nat.factorization (4 * BSD_pointXrat_Q P).den) 13 := by
  unfold BSD_SchaeferDenO_Q
  exact BSD_factorization_natCast_pi13aO_Q _
    (4 * BSD_pointXrat_Q P).den_nz

/-- The `NumO`/`DenO` factorization difference at `𝔭₂` is
    even: the norm identity at `2` and the norm total at `2`. -/
theorem BSD_even_NumDen_pi2O_Q (P : BSD_kummerDomain_Q ⊤)
    (hP : P ≠ 0) :
    Even ((factorization (Ideal.span {BSD_SchaeferNumO_Q P})
        (Ideal.span {BSD_SchaeferPi2O_Q}) : ℤ)
      - (factorization (Ideal.span {BSD_SchaeferDenO_Q P})
        (Ideal.span {BSD_SchaeferPi2O_Q}) : ℤ)) := by
  have htot := BSD_norm_factorization_two_Q _
    (BSD_SchaeferNumO_ne_zero_Q P)
  have hid := BSD_norm_NumO_factorization_Q P hP 2
  have h4 : (Nat.factorization 4) 2 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.factorization_pow,
      (by norm_num : Nat.Prime 2).factorization,
      Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
      mul_one]
  rw [h4] at hid
  have hidZ : (2
        * (((2 * (2 * BSD_pointYrat_Q P + 1)).den.factorization
          2 : ℕ) : ℤ)
      + ((Nat.factorization
          (Algebra.norm ℤ (BSD_SchaeferNumO_Q P)).natAbs) 2 : ℤ)
    = 3 * (((4 * BSD_pointXrat_Q P).den.factorization 2 : ℕ) : ℤ)
      + 2 + 2 * ((Nat.factorization
          (2 * (2 * BSD_pointYrat_Q P + 1)).num.natAbs) 2 : ℤ)) := by
    exact_mod_cast hid
  have htotZ : ((Nat.factorization
        (Algebra.norm ℤ (BSD_SchaeferNumO_Q P)).natAbs) 2 : ℤ)
      = ((factorization (Ideal.span {BSD_SchaeferNumO_Q P})
          (Ideal.span {BSD_SchaeferPi2O_Q}) : ℕ) : ℤ) := by
    exact_mod_cast htot
  have hDenZ : ((factorization (Ideal.span {BSD_SchaeferDenO_Q P})
        (Ideal.span {BSD_SchaeferPi2O_Q}) : ℕ) : ℤ)
      = 3 * (((4 * BSD_pointXrat_Q P).den.factorization 2 : ℕ)
          : ℤ) := by
    exact_mod_cast BSD_SchaeferDenO_factorization_pi2O_Q P
  refine ⟨(1
    + ((Nat.factorization
        (2 * (2 * BSD_pointYrat_Q P + 1)).num.natAbs) 2 : ℤ)
    - (((2 * (2 * BSD_pointYrat_Q P + 1)).den.factorization 2
        : ℕ) : ℤ)), ?_⟩
  rw [hDenZ]
  linarith [hidZ, htotZ]

/-- The `NumO`/`DenO` factorization difference at `𝔭₁₃ᵦ` is
    even: the norm identity at `13` and the norm total at `13`
    (the `𝔭₁₃ᵦ` term carries an even coefficient `2`). -/
theorem BSD_even_NumDen_pi13aO_Q (P : BSD_kummerDomain_Q ⊤)
    (hP : P ≠ 0) :
    Even ((factorization (Ideal.span {BSD_SchaeferNumO_Q P})
        (Ideal.span {BSD_SchaeferPi13aO_Q}) : ℤ)
      - (factorization (Ideal.span {BSD_SchaeferDenO_Q P})
        (Ideal.span {BSD_SchaeferPi13aO_Q}) : ℤ)) := by
  have htot := BSD_norm_factorization_thirteen_Q _
    (BSD_SchaeferNumO_ne_zero_Q P)
  have hid := BSD_norm_NumO_factorization_Q P hP 13
  have h4 : (Nat.factorization 4) 13 = 0 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.factorization_pow,
      (by norm_num : Nat.Prime 2).factorization,
      Finsupp.smul_apply,
      Finsupp.single_eq_of_ne (by norm_num : (13 : ℕ) ≠ 2),
      smul_eq_mul, mul_zero]
  rw [h4] at hid
  have hidZ : (2
        * (((2 * (2 * BSD_pointYrat_Q P + 1)).den.factorization
          13 : ℕ) : ℤ)
      + ((Nat.factorization
          (Algebra.norm ℤ (BSD_SchaeferNumO_Q P)).natAbs) 13 : ℤ)
    = 3 * (((4 * BSD_pointXrat_Q P).den.factorization 13 : ℕ) : ℤ)
      + 0 + 2 * ((Nat.factorization
          (2 * (2 * BSD_pointYrat_Q P + 1)).num.natAbs) 13 : ℤ)) := by
    exact_mod_cast hid
  have htotZ : ((Nat.factorization
        (Algebra.norm ℤ (BSD_SchaeferNumO_Q P)).natAbs) 13 : ℤ)
      = ((factorization (Ideal.span {BSD_SchaeferNumO_Q P})
          (Ideal.span {BSD_SchaeferPi13aO_Q}) : ℕ) : ℤ)
        + 2 * ((factorization (Ideal.span {BSD_SchaeferNumO_Q P})
          (Ideal.span {BSD_SchaeferPi13bO_Q}) : ℕ) : ℤ) := by
    exact_mod_cast htot
  have hDenZ : ((factorization (Ideal.span {BSD_SchaeferDenO_Q P})
        (Ideal.span {BSD_SchaeferPi13aO_Q}) : ℕ) : ℤ)
      = (((4 * BSD_pointXrat_Q P).den.factorization 13 : ℕ)
          : ℤ) := by
    exact_mod_cast BSD_SchaeferDenO_factorization_pi13aO_Q P
  refine ⟨(((4 * BSD_pointXrat_Q P).den.factorization 13 : ℕ) : ℤ)
    + ((Nat.factorization
        (2 * (2 * BSD_pointYrat_Q P + 1)).num.natAbs) 13 : ℤ)
    - (((2 * (2 * BSD_pointYrat_Q P + 1)).den.factorization 13
        : ℕ) : ℤ)
    - ((factorization (Ideal.span {BSD_SchaeferNumO_Q P})
        (Ideal.span {BSD_SchaeferPi13bO_Q}) : ℕ) : ℤ), ?_⟩
  rw [hDenZ]
  linarith [hidZ, htotZ]

/-- The `NumO`/`DenO` factorization differences at `𝔭₁₁ᵦ` and
    `𝔭₁₁ᵦ` are both even.  Pole case (`11 ∣ n`): `NumO` is a
    unit at both primes and the norm identity forces
    `v₁₁(n)` even.  Non-pole case (`11 ∤ n`): both `DenO`
    factorizations vanish, the norm total at `11` is even, and
    `NumO` lies in at most one of the two primes — its two
    residues there are `A − 7n` and `A − 4n`, whose difference
    `3n` is prime to `11`. -/
theorem BSD_even_NumDen_eleven_Q (P : BSD_kummerDomain_Q ⊤)
    (hP : P ≠ 0) :
    Even ((factorization (Ideal.span {BSD_SchaeferNumO_Q P})
        (Ideal.span {BSD_SchaeferPi11aO_Q}) : ℤ)
      - (factorization (Ideal.span {BSD_SchaeferDenO_Q P})
        (Ideal.span {BSD_SchaeferPi11aO_Q}) : ℤ))
    ∧ Even ((factorization (Ideal.span {BSD_SchaeferNumO_Q P})
        (Ideal.span {BSD_SchaeferPi11bO_Q}) : ℤ)
      - (factorization (Ideal.span {BSD_SchaeferDenO_Q P})
        (Ideal.span {BSD_SchaeferPi11bO_Q}) : ℤ)) := by
  have hNumOne : Ideal.span {BSD_SchaeferNumO_Q P} ≠ 0 := by
    have h : Ideal.span {BSD_SchaeferNumO_Q P} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact BSD_SchaeferNumO_ne_zero_Q P
    exact h
  have hidA : ((4 * BSD_pointXrat_Q P).num : BSD_SchaeferOL_Q)
      = BSD_SchaeferNumO_Q P
        + (((4 * BSD_pointXrat_Q P).den : ℤ) : BSD_SchaeferOL_Q)
          * BSD_SchaeferThetaO_Q := by
    unfold BSD_SchaeferNumO_Q BSD_SchaeferIntEltO_Q
    simp only [eq_intCast]
    push_cast
    ring
  have htot := BSD_norm_factorization_eleven_Q _
    (BSD_SchaeferNumO_ne_zero_Q P)
  have hid := BSD_norm_NumO_factorization_Q P hP 11
  have h4 : (Nat.factorization 4) 11 = 0 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.factorization_pow,
      (by norm_num : Nat.Prime 2).factorization,
      Finsupp.smul_apply,
      Finsupp.single_eq_of_ne (by norm_num : (11 : ℕ) ≠ 2),
      smul_eq_mul, mul_zero]
  rw [h4] at hid
  have hDenA := BSD_SchaeferDenO_factorization_pi11aO_Q P
  have hDenB := BSD_SchaeferDenO_factorization_pi11bO_Q P
  by_cases hcase : 11 ∣ (4 * BSD_pointXrat_Q P).den
  · -- Pole case.
    have hF0 : ∀ 𝔭' ∈ (factorization
          (Ideal.span {(11 : BSD_SchaeferOL_Q)})).support,
        factorization (Ideal.span {BSD_SchaeferNumO_Q P}) 𝔭'
          = 0 := by
      intro 𝔭' h𝔭'
      have hbelow : BSD_primeBelow_Q 𝔭' = 11 :=
        BSD_primeBelow_of_support_Q (by norm_num) h𝔭'
      have hℓmem' : ((11 : ℕ) : BSD_SchaeferOL_Q) ∈ 𝔭' := by
        rw [← hbelow]; exact BSD_primeBelow_mem_Q
      have hnmem' : ((4 * BSD_pointXrat_Q P).den :
            BSD_SchaeferOL_Q) ∈ 𝔭' := by
        obtain ⟨k, hk⟩ := hcase
        rw [hk]
        simp only [Nat.cast_mul]
        exact Ideal.mul_mem_right _ _ hℓmem'
      by_contra hne
      obtain ⟨hdvd, -⟩ :=
        BSD_dvd_of_factorization_pos_Q hNumOne hne
      obtain ⟨C, hC⟩ := hdvd
      have hNumMem : BSD_SchaeferNumO_Q P ∈ 𝔭' := by
        have h1 : BSD_SchaeferNumO_Q P
            ∈ Ideal.span {BSD_SchaeferNumO_Q P} :=
          Ideal.subset_span (Set.mem_singleton _)
        rw [hC] at h1
        exact Ideal.mul_le_left h1
      have hAmem : ((4 * BSD_pointXrat_Q P).num :
            BSD_SchaeferOL_Q) ∈ 𝔭' := by
        rw [hidA]
        refine Ideal.add_mem _ hNumMem ?_
        have e : (((4 * BSD_pointXrat_Q P).den : ℤ) :
              BSD_SchaeferOL_Q)
            = ((4 * BSD_pointXrat_Q P).den :
              BSD_SchaeferOL_Q) := by simp
        rw [e]
        exact Ideal.mul_mem_right _ _ hnmem'
      have hdvdA : 11 ∣ (4 * BSD_pointXrat_Q P).num.natAbs := by
        have h := (BSD_intCast_mem_iff_Q _).mp hAmem
        rw [hbelow] at h
        have h2 : (11 : ℤ)
            ∣ ((4 * BSD_pointXrat_Q P).num.natAbs : ℤ) :=
          (Int.dvd_natAbs).mpr h
        exact Int.natCast_dvd_natCast.mp h2
      have hdvd1 : 11 ∣ Nat.gcd
          (4 * BSD_pointXrat_Q P).num.natAbs
          (4 * BSD_pointXrat_Q P).den :=
        Nat.dvd_gcd hdvdA hcase
      have hcop := (4 * BSD_pointXrat_Q P).reduced
      rw [hcop] at hdvd1
      exact (by norm_num : Nat.Prime 11).ne_one
        (Nat.dvd_one.mp hdvd1)
    have hmemA : Ideal.span {BSD_SchaeferPi11aO_Q}
        ∈ (factorization
          (Ideal.span {(11 : BSD_SchaeferOL_Q)})).support :=
      Finsupp.mem_support_iff.mpr (by
        rw [BSD_SchaeferFactorization_eleven_Q, Finsupp.add_apply,
          Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne
            BSD_span_pi11aO_ne_pi11bO_Q]
        norm_num)
    have hmemB : Ideal.span {BSD_SchaeferPi11bO_Q}
        ∈ (factorization
          (Ideal.span {(11 : BSD_SchaeferOL_Q)})).support :=
      Finsupp.mem_support_iff.mpr (by
        rw [BSD_SchaeferFactorization_eleven_Q, Finsupp.add_apply,
          Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne
            BSD_span_pi11bO_ne_pi11aO_Q]
        norm_num)
    have hfa0 := hF0 _ hmemA
    have hfb0 := hF0 _ hmemB
    have hsum0 : (Nat.factorization
        (Algebra.norm ℤ (BSD_SchaeferNumO_Q P)).natAbs) 11
        = 0 := by
      rw [htot, hfa0, hfb0, add_zero]
    rw [hsum0] at hid
    have hidZ : (2
          * (((2 * (2 * BSD_pointYrat_Q P + 1)).den.factorization
            11 : ℕ) : ℤ) + 0
      = 3 * (((4 * BSD_pointXrat_Q P).den.factorization 11 : ℕ)
            : ℤ)
        + 0 + 2 * ((Nat.factorization
            (2 * (2 * BSD_pointYrat_Q P + 1)).num.natAbs) 11
            : ℤ)) := by
      exact_mod_cast hid
    have hEvenn : Even (((4 * BSD_pointXrat_Q P).den.factorization
        11 : ℕ) : ℤ) := by
      refine ⟨(((2 * (2 * BSD_pointYrat_Q P + 1)).den.factorization
            11 : ℕ) : ℤ)
        - ((Nat.factorization
            (2 * (2 * BSD_pointYrat_Q P + 1)).num.natAbs) 11 : ℤ)
        - (((4 * BSD_pointXrat_Q P).den.factorization 11 : ℕ)
            : ℤ), ?_⟩
      linarith [hidZ]
    obtain ⟨k, hk⟩ := hEvenn
    constructor
    · refine ⟨-k, ?_⟩
      rw [hfa0, hDenA, Nat.cast_zero]
      simp only [hk]
      ring
    · refine ⟨-(((4 * BSD_pointXrat_Q P).den.factorization 11
          : ℕ) : ℤ), ?_⟩
      rw [hfb0, hDenB, Nat.cast_zero]
      push_cast
      ring
  · -- Non-pole case.
    have hfn0 : (Nat.factorization (4 * BSD_pointXrat_Q P).den)
        11 = 0 := Nat.factorization_eq_zero_of_not_dvd hcase
    rw [hfn0] at hid
    have hidZ : (2
          * (((2 * (2 * BSD_pointYrat_Q P + 1)).den.factorization
            11 : ℕ) : ℤ)
        + ((Nat.factorization
            (Algebra.norm ℤ (BSD_SchaeferNumO_Q P)).natAbs) 11
            : ℤ)
      = 3 * (0 : ℤ) + 0 + 2 * ((Nat.factorization
            (2 * (2 * BSD_pointYrat_Q P + 1)).num.natAbs) 11
            : ℤ)) := by
      exact_mod_cast hid
    have htotZ : ((Nat.factorization
          (Algebra.norm ℤ (BSD_SchaeferNumO_Q P)).natAbs) 11 : ℤ)
        = ((factorization (Ideal.span {BSD_SchaeferNumO_Q P})
            (Ideal.span {BSD_SchaeferPi11aO_Q}) : ℕ) : ℤ)
          + ((factorization (Ideal.span {BSD_SchaeferNumO_Q P})
            (Ideal.span {BSD_SchaeferPi11bO_Q}) : ℕ) : ℤ) := by
      exact_mod_cast htot
    have hEvenSum : Even
        (((factorization (Ideal.span {BSD_SchaeferNumO_Q P})
            (Ideal.span {BSD_SchaeferPi11aO_Q}) : ℕ) : ℤ)
          + ((factorization (Ideal.span {BSD_SchaeferNumO_Q P})
            (Ideal.span {BSD_SchaeferPi11bO_Q}) : ℕ) : ℤ)) := by
      refine ⟨((Nat.factorization
            (2 * (2 * BSD_pointYrat_Q P + 1)).num.natAbs) 11 : ℤ)
        - (((2 * (2 * BSD_pointYrat_Q P + 1)).den.factorization
            11 : ℕ) : ℤ), ?_⟩
      rw [← htotZ]
      linarith [hidZ]
    have hnotboth : ¬ (BSD_SchaeferNumO_Q P
        ∈ Ideal.span {BSD_SchaeferPi11aO_Q}
        ∧ BSD_SchaeferNumO_Q P
          ∈ Ideal.span {BSD_SchaeferPi11bO_Q}) := by
      rintro ⟨ha, hb⟩
      have e7 : (((4 * BSD_pointXrat_Q P).num
            - 7 * ((4 * BSD_pointXrat_Q P).den : ℤ) : ℤ) :
            BSD_SchaeferOL_Q)
          = BSD_SchaeferNumO_Q P
            + (((4 * BSD_pointXrat_Q P).den : ℤ) :
                BSD_SchaeferOL_Q)
              * (BSD_SchaeferThetaO_Q - 7) := by
        have hcast : (((4 * BSD_pointXrat_Q P).num
              - 7 * ((4 * BSD_pointXrat_Q P).den : ℤ) : ℤ) :
              BSD_SchaeferOL_Q)
            = ((4 * BSD_pointXrat_Q P).num : BSD_SchaeferOL_Q)
              - 7 * (((4 * BSD_pointXrat_Q P).den : ℤ) :
                  BSD_SchaeferOL_Q) := by
          push_cast; ring
        rw [hcast, hidA]; ring
      have h7 : (((4 * BSD_pointXrat_Q P).num
            - 7 * ((4 * BSD_pointXrat_Q P).den : ℤ) : ℤ) :
            BSD_SchaeferOL_Q)
          ∈ Ideal.span {BSD_SchaeferPi11aO_Q} := by
        rw [e7]
        exact Ideal.add_mem _ ha (Ideal.mul_mem_left _ _
          BSD_SchaeferThetaO_sub_seven_mem_Q)
      have h11dvd7 : (11 : ℤ) ∣ (4 * BSD_pointXrat_Q P).num
          - 7 * ((4 * BSD_pointXrat_Q P).den : ℤ) := by
        have h := (BSD_intCast_mem_iff_Q _).mp h7
        rwa [BSD_primeBelow_pi11aO_Q] at h
      have e4 : (((4 * BSD_pointXrat_Q P).num
            - 4 * ((4 * BSD_pointXrat_Q P).den : ℤ) : ℤ) :
            BSD_SchaeferOL_Q)
          = BSD_SchaeferNumO_Q P
            + (((4 * BSD_pointXrat_Q P).den : ℤ) :
                BSD_SchaeferOL_Q)
              * (BSD_SchaeferThetaO_Q - 4) := by
        have hcast : (((4 * BSD_pointXrat_Q P).num
              - 4 * ((4 * BSD_pointXrat_Q P).den : ℤ) : ℤ) :
              BSD_SchaeferOL_Q)
            = ((4 * BSD_pointXrat_Q P).num : BSD_SchaeferOL_Q)
              - 4 * (((4 * BSD_pointXrat_Q P).den : ℤ) :
                  BSD_SchaeferOL_Q) := by
          push_cast; ring
        rw [hcast, hidA]; ring
      have h4m : (((4 * BSD_pointXrat_Q P).num
            - 4 * ((4 * BSD_pointXrat_Q P).den : ℤ) : ℤ) :
            BSD_SchaeferOL_Q)
          ∈ Ideal.span {BSD_SchaeferPi11bO_Q} := by
        rw [e4]
        exact Ideal.add_mem _ hb (Ideal.mul_mem_left _ _
          BSD_SchaeferThetaO_sub_four_mem_Q)
      have h11dvd4 : (11 : ℤ) ∣ (4 * BSD_pointXrat_Q P).num
          - 4 * ((4 * BSD_pointXrat_Q P).den : ℤ) := by
        have h := (BSD_intCast_mem_iff_Q _).mp h4m
        rwa [BSD_primeBelow_pi11bO_Q] at h
      have h3 : (11 : ℤ) ∣ 3 * ((4 * BSD_pointXrat_Q P).den
          : ℤ) := by
        have hsub : (3 : ℤ) * ((4 * BSD_pointXrat_Q P).den : ℤ)
            = ((4 * BSD_pointXrat_Q P).num
              - 4 * ((4 * BSD_pointXrat_Q P).den : ℤ))
              - ((4 * BSD_pointXrat_Q P).num
              - 7 * ((4 * BSD_pointXrat_Q P).den : ℤ)) := by
          ring
        rw [hsub]
        exact dvd_sub h11dvd4 h11dvd7
      have h3N : 11 ∣ 3 * (4 * BSD_pointXrat_Q P).den := by
        have h : ((3 * (4 * BSD_pointXrat_Q P).den : ℕ) : ℤ)
            = 3 * ((4 * BSD_pointXrat_Q P).den : ℤ) := by
          push_cast; ring
        rw [← h] at h3
        exact Int.natCast_dvd_natCast.mp h3
      rcases (by norm_num : Nat.Prime 11).dvd_mul.mp h3N with
        h | h
      · norm_num at h
      · exact hcase h
    have hfact0 : factorization (Ideal.span {BSD_SchaeferNumO_Q P})
          (Ideal.span {BSD_SchaeferPi11aO_Q}) = 0
        ∨ factorization (Ideal.span {BSD_SchaeferNumO_Q P})
          (Ideal.span {BSD_SchaeferPi11bO_Q}) = 0 := by
      by_contra hcon
      push_neg at hcon
      apply hnotboth
      constructor
      · obtain ⟨hdvd, -⟩ :=
          BSD_dvd_of_factorization_pos_Q hNumOne hcon.1
        obtain ⟨C, hC⟩ := hdvd
        have h1 : BSD_SchaeferNumO_Q P
            ∈ Ideal.span {BSD_SchaeferNumO_Q P} :=
          Ideal.subset_span (Set.mem_singleton _)
        rw [hC] at h1
        exact Ideal.mul_le_left h1
      · obtain ⟨hdvd, -⟩ :=
          BSD_dvd_of_factorization_pos_Q hNumOne hcon.2
        obtain ⟨C, hC⟩ := hdvd
        have h1 : BSD_SchaeferNumO_Q P
            ∈ Ideal.span {BSD_SchaeferNumO_Q P} :=
          Ideal.subset_span (Set.mem_singleton _)
        rw [hC] at h1
        exact Ideal.mul_le_left h1
    have hDenA0 : factorization
        (Ideal.span {BSD_SchaeferDenO_Q P})
          (Ideal.span {BSD_SchaeferPi11aO_Q}) = 0 :=
      hDenA.trans hfn0
    have hDenB0 : factorization
        (Ideal.span {BSD_SchaeferDenO_Q P})
          (Ideal.span {BSD_SchaeferPi11bO_Q}) = 0 := by
      rw [hDenB, hfn0, mul_zero]
    obtain ⟨k, hk⟩ := hEvenSum
    rcases hfact0 with h0 | h0
    · constructor
      · rw [h0, hDenA0, Nat.cast_zero, sub_self]
        exact ⟨0, by ring⟩
      · refine ⟨k, ?_⟩
        rw [hDenB0, Nat.cast_zero, sub_zero]
        have hk' : ((factorization
              (Ideal.span {BSD_SchaeferNumO_Q P})
              (Ideal.span {BSD_SchaeferPi11bO_Q}) : ℕ) : ℤ)
            = k + k := by
          rw [h0, Nat.cast_zero, zero_add] at hk
          exact hk
        exact hk'
    · constructor
      · refine ⟨k, ?_⟩
        rw [hDenA0, Nat.cast_zero, sub_zero]
        have hk' : ((factorization
              (Ideal.span {BSD_SchaeferNumO_Q P})
              (Ideal.span {BSD_SchaeferPi11aO_Q}) : ℕ) : ℤ)
            = k + k := by
          rw [h0, Nat.cast_zero, add_zero] at hk
          exact hk
        exact hk'
      · rw [h0, hDenB0, Nat.cast_zero, sub_self]
        exact ⟨0, by ring⟩

/-- **D1 headline.** For a point `P ≠ 0` with descent
    coordinates `e`, the `W0 e` factorizations at `𝔭₂`,
    `𝔭₁₁ᵦ`, `𝔭₁₁ᵦ` and `𝔭₁₃ᵦ` all vanish — the
    factorization components of the local conditions at `2`,
    `11` and `13`. -/
theorem BSD_SchaeferW0_factorization_vanish_Q
    (P : BSD_kummerDomain_Q ⊤) (hP : P ≠ 0)
    (e : Fin 7 → ZMod 2)
    (he : BSD_SchaeferP_Q e
      = BSD_SchaeferClassOf_Q (BSD_deltaAlgUnit_Q P)) :
    (factorization (Ideal.span {BSD_SchaeferW0_Q e})
        (Ideal.span {BSD_SchaeferPi2O_Q})) = 0
    ∧ (factorization (Ideal.span {BSD_SchaeferW0_Q e})
        (Ideal.span {BSD_SchaeferPi11aO_Q})) = 0
    ∧ (factorization (Ideal.span {BSD_SchaeferW0_Q e})
        (Ideal.span {BSD_SchaeferPi11bO_Q})) = 0
    ∧ (factorization (Ideal.span {BSD_SchaeferW0_Q e})
        (Ideal.span {BSD_SchaeferPi13aO_Q})) = 0 := by
  have key : ∀ (𝔭 : Ideal BSD_SchaeferOL_Q) (j : Fin 7),
      (factorization (Ideal.span {BSD_SchaeferW0_Q e}) 𝔭)
        = (e j).val →
      Even ((factorization (Ideal.span {BSD_SchaeferNumO_Q P})
            𝔭 : ℤ)
        - (factorization (Ideal.span {BSD_SchaeferDenO_Q P})
            𝔭 : ℤ)) →
      (factorization (Ideal.span {BSD_SchaeferW0_Q e}) 𝔭)
        = 0 := by
    intro 𝔭 j htab hEven
    have hEvenW : Even ((factorization
        (Ideal.span {BSD_SchaeferW0_Q e}) 𝔭 : ℤ)) :=
      (BSD_W0_factorization_even_iff_Q P hP e he 𝔭).mpr hEven
    rw [htab] at hEvenW
    have hj : e j = 0 := BSD_zmod2_eq_zero_of_even_val_Q hEvenW
    rw [htab, hj]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact key _ 2 (BSD_SchaeferFactorization_W0_Q
      BSD_SchaeferFactorization_at_pi2O_Q e)
      (BSD_even_NumDen_pi2O_Q P hP)
  · exact key _ 3 (BSD_SchaeferFactorization_W0_Q
      BSD_SchaeferFactorization_at_pi11aO_Q e)
      (BSD_even_NumDen_eleven_Q P hP).1
  · exact key _ 4 (BSD_SchaeferFactorization_W0_Q
      BSD_SchaeferFactorization_at_pi11bO_Q e)
      (BSD_even_NumDen_eleven_Q P hP).2
  · exact key _ 5 (BSD_SchaeferFactorization_W0_Q
      BSD_SchaeferFactorization_at_pi13aO_Q e)
      (BSD_even_NumDen_pi13aO_Q P hP)

/-- **The S-unit generation hypothesis (fallback (ii)).**

    Every square class whose valuation parities outside `S` are all
    even lies in the span of the seven certificate generators.

    This statement is the `h(L) = 1` / `Cl(L)[2] = 0` content for the
    Schaefer field, in the exact form the assembly consumes.  It is
    PARI `bnfcertify` data — the `Descent2Cert` precedent — and is
    NOT a Lean proof.  It is carried as a hypothesis ARGUMENT on
    every consuming theorem, never as an axiom and never as an
    instance, and the axiom census of every consumer must show the
    classical trio only. -/
def BSD_SchaeferSUnitGen_Q : Prop :=
  ∀ a : BSD_SchaeferSqClasses_Q,
    (∀ 𝔭 : BSD_SchaeferPrimeOutsideS_Q,
      Even (BSD_valuationParity_Q 𝔭.1 a))
    → a ∈ BSD_SchaeferSpan_Q

/-! ## Chunk D2a. The norm sign: `e 0 + e 1 + e 6 = 0` -/

/-- Every element of the square subgroup has positive norm:
    the norm of a square is a square in `ℚ`, and products and
    inverses of positive rationals are positive. -/
theorem BSD_normUnit_pos_of_sqSub_Q {x : BSD_SchaeferL_Qˣ}
    (hx : x ∈ BSD_SchaeferSqSub_Q) :
    0 < (BSD_SchaeferNormUnit_Q x : ℚ) := by
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨u, rfl⟩ := hy
    rw [map_mul, Units.val_mul]
    exact mul_self_pos.mpr (Units.ne_zero _)
  | one => simp
  | mul x y _ _ hx hy =>
    rw [map_mul, Units.val_mul]
    exact mul_pos hx hy
  | inv x _ hx =>
    rw [map_inv, Units.val_inv_eq_inv_val]
    exact inv_pos.mpr hx

/-- The norm of `δ_alg(P)` is `16(2y+1)²`, and `2y+1 ≠ 0`. -/
theorem BSD_normUnit_deltaAlg_Q (P : BSD_kummerDomain_Q ⊤)
    (hP : P ≠ 0) :
    (BSD_SchaeferNormUnit_Q (BSD_deltaAlgUnit_Q P) : ℚ)
      = 16 * (2 * BSD_pointYrat_Q P + 1) ^ 2
    ∧ (2 * BSD_pointYrat_Q P + 1) ≠ 0 := by
  have hne : (2 * BSD_pointYrat_Q P + 1) ≠ 0 := by
    intro h0
    have hn := BSD_norm_descentElt_Q P hP
    rw [h0] at hn
    norm_num at hn
    exact BSD_descentElt_ne_zero_Q _ hn
  refine ⟨?_, hne⟩
  have hdenL : ((BSD_SchaeferDenO_Q P : BSD_SchaeferOL_Q)
      : BSD_SchaeferL_Q) ≠ 0 :=
    BSD_OL_coe_ne_zero_Q (BSD_SchaeferDenO_ne_zero_Q P)
  have hmul : (BSD_deltaAlgUnit_Q P : BSD_SchaeferL_Q)
      * (BSD_SchaeferDenO_Q P : BSD_SchaeferL_Q)
      = (BSD_SchaeferNumO_Q P : BSD_SchaeferL_Q) := by
    rw [BSD_deltaAlgUnit_presentation_Q P hP]
    exact div_mul_cancel₀ _ hdenL
  have hnorm := congrArg (Algebra.norm ℚ) hmul
  rw [map_mul, BSD_SchaeferNumO_coe_Q, map_mul,
    BSD_norm_descentElt_Q P hP] at hnorm
  have hdenN : Algebra.norm ℚ
      (BSD_SchaeferDenO_Q P : BSD_SchaeferL_Q)
      = ((4 * BSD_pointXrat_Q P).den : ℚ) ^ 3 := by
    rw [BSD_SchaeferDenO_coe_Q, ← map_natCast (algebraMap ℚ
      BSD_SchaeferL_Q), Algebra.norm_algebraMap,
      BSD_SchaeferL_finrank_Q]
  rw [hdenN] at hnorm
  have hdenpos : (0 : ℚ) < ((4 * BSD_pointXrat_Q P).den : ℚ) := by
    exact_mod_cast (4 * BSD_pointXrat_Q P).den_pos
  rw [BSD_SchaeferNormUnit_apply_Q]
  have h3 : ((4 * BSD_pointXrat_Q P).den : ℚ) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (ne_of_gt hdenpos)
  apply mul_left_cancel₀ h3
  linear_combination hnorm

/-- The norm of the `W0` unit, as a sign times a positive
    rational: `N(W0 e) = (-1)^(e0+e1+e3+e6) · (2^e2 · 11^(e3+e4)
    · 13^e5 · 169^e6)`. -/
theorem BSD_normUnit_W0Unit_Q (e : Fin 7 → ZMod 2) :
    (BSD_SchaeferNormUnit_Q (BSD_SchaeferW0Unit_Q e) : ℚ)
      = (-1 : ℚ) ^ ((e 0).val + (e 1).val + (e 3).val + (e 6).val)
        * (2 ^ (e 2).val * 11 ^ ((e 3).val + (e 4).val)
          * 13 ^ (e 5).val * 169 ^ (e 6).val) := by
  have hU2 : BSD_SchaeferU_Q 2 = BSD_SchaeferPi2Unit_Q := by
    simp [BSD_SchaeferU_Q]
  have hU3 : BSD_SchaeferU_Q 3 = BSD_SchaeferPi11aUnit_Q := by
    simp [BSD_SchaeferU_Q]
  have hU4 : BSD_SchaeferU_Q 4 = BSD_SchaeferPi11bUnit_Q := by
    simp [BSD_SchaeferU_Q]
  have hU5 : BSD_SchaeferU_Q 5 = BSD_SchaeferPi13aUnit_Q := by
    simp [BSD_SchaeferU_Q]
  have hU6 : BSD_SchaeferU_Q 6 = BSD_SchaeferPi13bUnit_Q := by
    simp [BSD_SchaeferU_Q]
  have h1 : BSD_SchaeferNormUnit_Q (BSD_SchaeferW0Unit_Q e)
      = ∏ i, (BSD_SchaeferNormUnit_Q (BSD_SchaeferU_Q i))
        ^ (e i).val := by
    rw [BSD_SchaeferW0Unit_Q, map_prod]
    exact Finset.prod_congr rfl (fun i _ => map_pow _ _ _)
  have h2 : (BSD_SchaeferNormUnit_Q (BSD_SchaeferW0Unit_Q e) : ℚ)
      = ∏ i, ((BSD_SchaeferNormUnit_Q (BSD_SchaeferU_Q i) : ℚ))
        ^ (e i).val := by
    rw [h1, ← Units.coeHom_apply, map_prod]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [map_pow, Units.coeHom_apply]
  rw [h2, Fin.prod_univ_seven]
  simp only [BSD_SchaeferU_zero_Q, BSD_SchaeferU_one_Q,
    hU2, hU3, hU4, hU5, hU6,
    BSD_normUnit_neg_one_Q, BSD_SchaeferNormUnit_eps_Q,
    BSD_SchaeferNormUnit_pi2_Q, BSD_SchaeferNormUnit_pi11a_Q,
    BSD_SchaeferNormUnit_pi11b_Q, BSD_SchaeferNormUnit_pi13a_Q,
    BSD_SchaeferNormUnit_pi13b_Q]
  rw [show (-11 : ℚ) = (-1) * 11 by norm_num,
    show (-169 : ℚ) = (-1) * 169 by norm_num, mul_pow, mul_pow,
    pow_add (11 : ℚ) (e 3).val (e 4).val,
    pow_add (-1 : ℚ) ((e 0).val + (e 1).val + (e 3).val) (e 6).val,
    pow_add (-1 : ℚ) ((e 0).val + (e 1).val) (e 3).val,
    pow_add (-1 : ℚ) (e 0).val (e 1).val]
  ring

/-- **D2, norm sign.** The coordinates of a point class satisfy
    `e 0 + e 1 + e 6 = 0` in `ZMod 2`. -/
theorem BSD_e0_add_e1_add_e6_Q (P : BSD_kummerDomain_Q ⊤)
    (hP : P ≠ 0) (e : Fin 7 → ZMod 2)
    (hδ : BSD_SchaeferClassOf_Q (BSD_deltaAlgUnit_Q P)
      = BSD_SchaeferClassOf_Q (BSD_SchaeferW0Unit_Q e))
    (h3 : e 3 = 0) :
    e 0 + e 1 + e 6 = 0 := by
  have hmem : (BSD_deltaAlgUnit_Q P)⁻¹ * BSD_SchaeferW0Unit_Q e
      ∈ BSD_SchaeferSqSub_Q := QuotientGroup.eq.mp hδ
  have hpos1 := BSD_normUnit_pos_of_sqSub_Q hmem
  obtain ⟨hNδ, hne⟩ := BSD_normUnit_deltaAlg_Q P hP
  have hposδ : 0 < (BSD_SchaeferNormUnit_Q
      (BSD_deltaAlgUnit_Q P) : ℚ) := by
    rw [hNδ]
    positivity
  have hposW : 0 < (BSD_SchaeferNormUnit_Q
      (BSD_SchaeferW0Unit_Q e) : ℚ) := by
    have h : BSD_SchaeferW0Unit_Q e
        = BSD_deltaAlgUnit_Q P
          * ((BSD_deltaAlgUnit_Q P)⁻¹
            * BSD_SchaeferW0Unit_Q e) := by
      rw [← mul_assoc, mul_inv_cancel, one_mul]
    rw [h, map_mul, Units.val_mul]
    exact mul_pos hposδ hpos1
  rw [BSD_normUnit_W0Unit_Q, h3] at hposW
  simp only [ZMod.val_zero, add_zero, zero_add] at hposW
  have hposP : (0 : ℚ) < 2 ^ (e 2).val * 11 ^ (e 4).val
      * 13 ^ (e 5).val * 169 ^ (e 6).val := by positivity
  have hEven : Even ((e 0).val + (e 1).val + (e 6).val) := by
    rcases Nat.even_or_odd _ with h | h
    · exact h
    · rw [h.neg_one_pow] at hposW
      linarith
  obtain ⟨k, hk⟩ := hEven
  have hcast : ((e 0 + e 1 + e 6 : ZMod 2))
      = (((e 0).val + (e 1).val + (e 6).val : ℕ) : ZMod 2) := by
    rw [Nat.cast_add, Nat.cast_add, ZMod.natCast_val,
      ZMod.natCast_val, ZMod.natCast_val, ZMod.cast_id,
      ZMod.cast_id, ZMod.cast_id]
  rw [hcast, hk, Nat.cast_add]
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  exact h2 _

/-! ## Chunk D2b. `e 1 = 0` via the residue at `𝔭₁₃ᵦ` -/

/-- The square subgroup is exactly the squares: in a commutative
    group the squares already form a subgroup. -/
theorem BSD_sqSub_extract_Q {x : BSD_SchaeferL_Qˣ}
    (hx : x ∈ BSD_SchaeferSqSub_Q) :
    ∃ t : BSD_SchaeferL_Qˣ, x = t * t := by
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨u, rfl⟩ := hy
    exact ⟨u, rfl⟩
  | one => exact ⟨1, (mul_one 1).symm⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a * b, mul_mul_mul_comm a a b b⟩
  | inv x _ hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨a⁻¹, by rw [mul_inv]⟩

/-- The element identity `(13) = -π₁₃ᵦ · π₁₃ᵦ` in `𝓞_L`:
    the unit part computations at `13` rest on it. -/
theorem BSD_thirteen_O_eq_Q :
    (13 : BSD_SchaeferOL_Q)
      = -(BSD_SchaeferPi13aO_Q * BSD_SchaeferPi13bO_Q) := by
  apply BSD_SchaeferOL_ext_Q
  simp only [← BSD_algebraMap_coe_Q, map_neg, map_mul,
    BSD_SchaeferPi13aO_coe_Q, BSD_SchaeferPi13bO_coe_Q,
    BSD_SchaeferPi13a_Q, BSD_SchaeferPi13b_Q, BSD_SchaeferElt_Q,
    map_div₀, map_neg, map_ofNat, map_one, map_zero]
  linear_combination (-1 / 13 : BSD_SchaeferL_Q)
    * BSD_SchaeferTheta_rel_Q

/-- Prime table at `𝔭₁₃ᵦ`: the rational primes above `13`. -/
theorem BSD_htab_pi13bO_Q : ∀ q : ℕ, q.Prime →
    factorization (Ideal.span {(q : BSD_SchaeferOL_Q)})
        (Ideal.span {BSD_SchaeferPi13bO_Q})
      = if q = 13 then 1 else 0 := by
  intro q hq
  by_cases hq13 : q = 13
  · subst hq13
    rw [Nat.cast_ofNat, BSD_SchaeferFactorization_thirteen_Q,
      Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne BSD_span_pi13bO_ne_pi13aO_Q,
      zero_add, if_pos rfl]
  · rw [if_neg hq13]
    exact BSD_factorization_natCast_eq_zero_of_primeBelow_ne_Q
      BSD_SchaeferPi13bO_prime_Q
      (by rw [Ne, Ideal.span_singleton_eq_bot]; exact BSD_SchaeferPi13bO_ne_zero_Q) hq (by norm_num)
      BSD_primeBelow_pi13bO_Q hq13

/-- Factorization of a natural cast at `𝔭₁₃ᵦ`. -/
theorem BSD_factorization_natCast_pi13bO_Q (m : ℕ) (hm : m ≠ 0) :
    factorization (Ideal.span {(m : BSD_SchaeferOL_Q)})
        (Ideal.span {BSD_SchaeferPi13bO_Q})
      = (Nat.factorization m) 13 := by
  have h := BSD_factorization_natCast_apply_Q m hm _ 13
    (by norm_num) 1 BSD_htab_pi13bO_Q
  simpa using h

section D2Residue13b

attribute [local instance] Ideal.Quotient.field

/-- Every element of the prime subfield of `𝓞_L ⧸ 𝔭₁₃ᵦ` is a
    square there: it satisfies `z^12 = 1`, and `F₁₆₉ˣ` has
    order `168 = 12 · 14`, so `z^84 = 1`. -/
theorem BSD_isSquare_intCast_pi13bO_Q
    [hmax : (Ideal.span {BSD_SchaeferPi13bO_Q}).IsMaximal]
    {k : ℤ} (hk : ¬ (13 : ℤ) ∣ k) :
    IsSquare ((k : BSD_SchaeferOL_Q
      ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})) := by
  have hne : (Ideal.span {BSD_SchaeferPi13bO_Q}
      : Ideal BSD_SchaeferOL_Q) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact BSD_SchaeferPi13bO_ne_zero_Q
  haveI : Fintype (BSD_SchaeferOL_Q
      ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) := Fintype.ofFinite _
  have hcard : Fintype.card (BSD_SchaeferOL_Q
      ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) = 169 := by
    rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply,
      ← Ideal.absNorm_apply, BSD_SchaeferPi13bO_absNorm_Q]
  have hz0 : ((k : BSD_SchaeferOL_Q
      ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})) ≠ 0 := by
    have hmk : (Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi13bO_Q}))
        (k : BSD_SchaeferOL_Q)
        = (k : BSD_SchaeferOL_Q
          ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) :=
      map_intCast _ _
    rw [← hmk, Ne, Ideal.Quotient.eq_zero_iff_mem]
    have h := (BSD_intCast_mem_iff_Q
      (𝔭 := Ideal.span {BSD_SchaeferPi13bO_Q}) k)
    rw [BSD_primeBelow_pi13bO_Q] at h
    exact fun hmem => hk (h.mp hmem)
  have h12 : ((k : BSD_SchaeferOL_Q
      ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})) ^ 12 = 1 := by
    have hfermat : (k : ZMod 13) ^ 12 = 1 := by
      haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
      have hk0 : (k : ZMod 13) ≠ 0 := by
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact hk
      have h := ZMod.pow_card_sub_one_eq_one hk0
      simpa using h
    have hdvd : (13 : ℤ) ∣ k ^ 12 - 1 := by
      have h := (ZMod.intCast_eq_intCast_iff_dvd_sub
        (k ^ 12) 1 13).mp (by exact_mod_cast hfermat)
      have h2 : (13 : ℤ) ∣ -(1 - k ^ 12) := dvd_neg.mpr h
      rwa [show -(1 - k ^ 12) = k ^ 12 - 1 by ring] at h2
    have hmem : ((k ^ 12 - 1 : ℤ) : BSD_SchaeferOL_Q)
        ∈ Ideal.span {BSD_SchaeferPi13bO_Q} := by
      have h := (BSD_intCast_mem_iff_Q
        (𝔭 := Ideal.span {BSD_SchaeferPi13bO_Q}) (k ^ 12 - 1))
      rw [BSD_primeBelow_pi13bO_Q] at h
      exact h.mpr hdvd
    have hmk : (Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi13bO_Q}))
        ((k : BSD_SchaeferOL_Q) ^ 12 - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (by
        have hcast : ((k ^ 12 - 1 : ℤ) : BSD_SchaeferOL_Q)
            = (k : BSD_SchaeferOL_Q) ^ 12 - 1 := by push_cast; ring
        rw [hcast] at hmem
        exact hmem)
    have hmk2 : (Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi13bO_Q}))
        ((k : BSD_SchaeferOL_Q) ^ 12 - 1)
        = ((k : BSD_SchaeferOL_Q
          ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})) ^ 12 - 1 := by
      rw [map_sub, map_one, map_pow, map_intCast]
    rw [hmk2] at hmk
    exact sub_eq_zero.mp hmk
  have hrc : ringChar (BSD_SchaeferOL_Q
      ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) ≠ 2 := by
    have h13 : ((13 : ℕ) : BSD_SchaeferOL_Q
        ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) = 0 := by
      have hmk : (Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi13bO_Q}))
          ((13 : ℕ) : BSD_SchaeferOL_Q)
          = ((13 : ℕ) : BSD_SchaeferOL_Q
            ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) :=
        map_natCast _ _
      rw [← hmk, Ideal.Quotient.eq_zero_iff_mem, Nat.cast_ofNat]
      exact BSD_thirteen_mem_span_pi13bO_Q
    have hdvd : ringChar (BSD_SchaeferOL_Q
        ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) ∣ 13 :=
      (ringChar.spec _ 13).mp h13
    intro h2
    rw [h2] at hdvd
    norm_num at hdvd
  refine (FiniteField.isSquare_iff (F := BSD_SchaeferOL_Q
    ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) hrc hz0).mpr ?_
  rw [hcard]
  norm_num only [show (169 : ℕ) / 2 = 84 from rfl]
  have h84 : ((k : BSD_SchaeferOL_Q
      ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})) ^ 84
      = (((k : BSD_SchaeferOL_Q
        ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})) ^ 12) ^ 7 := by
    rw [← pow_mul]
  rw [h84, h12, one_pow]

end D2Residue13b

/-! ## Chunk D2b-2. The `𝔭₁₃ᵦ` bridge: unit parts and `(★★)` -/

/-- A natural cast splits at `𝔭₁₃ᵦ` as its `13`-part times an
    explicit unit part, by `(13) = -π₁₃ᵦ π₁₃ᵦ`. -/
theorem BSD_natCast_eq_pi13bO_pow_mul_Q (n : ℕ) :
    (n : BSD_SchaeferOL_Q)
      = BSD_SchaeferPi13bO_Q ^ (Nat.factorization n 13)
        * ((-1) ^ (Nat.factorization n 13)
          * BSD_SchaeferPi13aO_Q ^ (Nat.factorization n 13)
          * ((n / 13 ^ (Nat.factorization n 13) : ℕ)
            : BSD_SchaeferOL_Q)) := by
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n 13]
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    BSD_thirteen_O_eq_Q, neg_pow, mul_pow]
  ring

/-- If the `𝔭₁₃ᵦ`-factorization of `(z)` is at least `α`, then
    `π₁₃ᵦ ^ α ∣ z`. Induction on `α`, peeling one prime at a
    time via the landed factorization API. -/
theorem BSD_pow_dvd_of_factorization_le_pi13bO_Q
    {z : BSD_SchaeferOL_Q} (hz : z ≠ 0) {α : ℕ}
    (hα : α ≤ factorization (Ideal.span {z})
      (Ideal.span {BSD_SchaeferPi13bO_Q})) :
    BSD_SchaeferPi13bO_Q ^ α ∣ z := by
  induction α generalizing z with
  | zero => exact one_dvd z
  | succ k ih =>
    have hI0 : Ideal.span {z} ≠ 0 :=
      fun h => hz (Ideal.span_singleton_eq_bot.mp h)
    have hpos : factorization (Ideal.span {z})
        (Ideal.span {BSD_SchaeferPi13bO_Q}) ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (Nat.succ_pos k) hα)
    obtain ⟨hdvd, -⟩ := BSD_dvd_of_factorization_pos_Q hI0 hpos
    obtain ⟨K, hK⟩ := hdvd
    have hzmem : z ∈ Ideal.span {BSD_SchaeferPi13bO_Q} := by
      have h1 : z ∈ Ideal.span {z} :=
        Submodule.mem_span_singleton_self z
      rw [hK] at h1
      exact Ideal.mul_le_left h1
    obtain ⟨z₁, hz₁⟩ := Ideal.mem_span_singleton.mp hzmem
    have hz₁0 : z₁ ≠ 0 := by
      intro h
      rw [h, mul_zero] at hz₁
      exact hz hz₁
    have hfact1 : factorization
        (Ideal.span {BSD_SchaeferPi13bO_Q})
        (Ideal.span {BSD_SchaeferPi13bO_Q}) = 1 := by
      have h6 : BSD_SchaeferUO_Q 6 = BSD_SchaeferPi13bO_Q := by
        simp [BSD_SchaeferUO_Q]
      have h := BSD_SchaeferFactorization_at_pi13bO_Q 6
      rw [h6] at h
      simpa using h
    have happ : factorization (Ideal.span {z})
        (Ideal.span {BSD_SchaeferPi13bO_Q})
        = factorization (Ideal.span {z₁})
          (Ideal.span {BSD_SchaeferPi13bO_Q}) + 1 := by
      have hspan : Ideal.span {z}
          = Ideal.span {BSD_SchaeferPi13bO_Q}
            * Ideal.span {z₁} := by
        rw [hz₁, Ideal.span_singleton_mul_span_singleton]
      have hmul := factorization_mul
        (fun h => BSD_SchaeferPi13bO_ne_zero_Q
          (Ideal.span_singleton_eq_bot.mp h))
        (fun h => hz₁0 (Ideal.span_singleton_eq_bot.mp h))
      rw [← hspan] at hmul
      have h2 := congrArg
        (fun F : Ideal BSD_SchaeferOL_Q →₀ ℕ =>
          F (Ideal.span {BSD_SchaeferPi13bO_Q})) hmul
      rw [Finsupp.add_apply, hfact1] at h2
      omega
    have hk : k ≤ factorization (Ideal.span {z₁})
        (Ideal.span {BSD_SchaeferPi13bO_Q}) := by omega
    obtain ⟨w, hw⟩ := ih hz₁0 hk
    rw [hz₁, hw, pow_succ']
    exact mul_dvd_mul (dvd_refl _) (dvd_mul_right _ _)

/-- **The `(★★)` data.** From the class equality, a common
    denominator `m ≠ 0` and an integral numerator `a₀` with
    `W0 e · DenO · m² = NumO · a₀²` in `𝓞_L`. -/
theorem BSD_point_sq_data_Q (P : BSD_kummerDomain_Q ⊤)
    (hP : P ≠ 0) (e : Fin 7 → ZMod 2)
    (hδ : BSD_SchaeferClassOf_Q (BSD_deltaAlgUnit_Q P)
      = BSD_SchaeferClassOf_Q (BSD_SchaeferW0Unit_Q e)) :
    ∃ (m : ℤ) (a₀ : BSD_SchaeferOL_Q), m ≠ 0 ∧ a₀ ≠ 0
      ∧ BSD_SchaeferW0_Q e * BSD_SchaeferDenO_Q P
          * (m : BSD_SchaeferOL_Q) ^ 2
        = BSD_SchaeferNumO_Q P * a₀ ^ 2 := by
  have hmem : (BSD_deltaAlgUnit_Q P)⁻¹ * BSD_SchaeferW0Unit_Q e
      ∈ BSD_SchaeferSqSub_Q := QuotientGroup.eq.mp hδ
  obtain ⟨t₀, ht₀⟩ := BSD_sqSub_extract_Q hmem
  have hW : BSD_SchaeferW0Unit_Q e
      = BSD_deltaAlgUnit_Q P * (t₀ * t₀) := by
    rw [← ht₀, ← mul_assoc, mul_inv_cancel, one_mul]
  have hdenL : ((BSD_SchaeferDenO_Q P : BSD_SchaeferOL_Q)
      : BSD_SchaeferL_Q) ≠ 0 :=
    BSD_OL_coe_ne_zero_Q (BSD_SchaeferDenO_ne_zero_Q P)
  set mN : ℕ := (BSD_SchaeferCoord_Q (t₀ : BSD_SchaeferL_Q) 0).den
    * (BSD_SchaeferCoord_Q (t₀ : BSD_SchaeferL_Q) 1).den
    * (BSD_SchaeferCoord_Q (t₀ : BSD_SchaeferL_Q) 2).den with hmN
  have hmNpos : 0 < mN := by
    rw [hmN]
    exact Nat.mul_pos (Nat.mul_pos
      (BSD_SchaeferCoord_Q (t₀ : BSD_SchaeferL_Q) 0).den_pos
      (BSD_SchaeferCoord_Q (t₀ : BSD_SchaeferL_Q) 1).den_pos)
      (BSD_SchaeferCoord_Q (t₀ : BSD_SchaeferL_Q) 2).den_pos
  have hci : ∀ i : Fin 3, ∃ c : ℤ, ((mN : ℕ) : ℚ)
      * BSD_SchaeferCoord_Q (t₀ : BSD_SchaeferL_Q) i
      = (c : ℚ) := by
    intro i
    have hdvd : (BSD_SchaeferCoord_Q (t₀ : BSD_SchaeferL_Q) i).den
        ∣ mN := by
      have h1 : (BSD_SchaeferCoord_Q (t₀ : BSD_SchaeferL_Q) i).den
          ∣ ∏ j : Fin 3,
            (BSD_SchaeferCoord_Q (t₀ : BSD_SchaeferL_Q) j).den :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      have h2 : (∏ j : Fin 3,
            (BSD_SchaeferCoord_Q (t₀ : BSD_SchaeferL_Q) j).den)
          = mN := by
        rw [hmN, Fin.prod_univ_three]
      rwa [h2] at h1
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨(k : ℤ)
      * (BSD_SchaeferCoord_Q (t₀ : BSD_SchaeferL_Q) i).num, ?_⟩
    rw [hk]
    push_cast
    rw [mul_right_comm, Rat.den_mul_eq_num, mul_comm]
  obtain ⟨c0, hc0⟩ := hci 0
  obtain ⟨c1, hc1⟩ := hci 1
  obtain ⟨c2, hc2⟩ := hci 2
  have hscale : ((mN : ℕ) : BSD_SchaeferL_Q)
        * (t₀ : BSD_SchaeferL_Q)
      = BSD_SchaeferElt_Q (c0 : ℚ) (c1 : ℚ) (c2 : ℚ) := by
    have h1 : ((mN : ℕ) : BSD_SchaeferL_Q)
        = algebraMap ℚ BSD_SchaeferL_Q ((mN : ℕ) : ℚ) :=
      (map_natCast _ _).symm
    rw [h1, BSD_elt_coord_Q (t₀ : BSD_SchaeferL_Q)]
    simp only [BSD_SchaeferElt_Q, mul_add, ← mul_assoc,
      ← map_mul, hc0, hc1, hc2]
  have hInt : IsIntegral ℤ (((mN : ℕ) : BSD_SchaeferL_Q)
      * (t₀ : BSD_SchaeferL_Q)) := by
    rw [hscale]
    have hElt : BSD_SchaeferElt_Q (c0 : ℚ) (c1 : ℚ) (c2 : ℚ)
        = ((c0 : ℤ) : BSD_SchaeferL_Q)
          + ((c1 : ℤ) : BSD_SchaeferL_Q) * BSD_SchaeferTheta_Q
          + ((c2 : ℤ) : BSD_SchaeferL_Q)
            * BSD_SchaeferTheta_Q ^ 2 := by
      simp only [BSD_SchaeferElt_Q, map_intCast]
    rw [hElt]
    have hi : ∀ c : ℤ, IsIntegral ℤ ((c : BSD_SchaeferL_Q)) :=
      fun c => by
        simpa using isIntegral_algebraMap
          (R := ℤ) (A := BSD_SchaeferL_Q) (x := c)
    exact ((hi c0).add ((hi c1).mul
      BSD_SchaeferTheta_integral_Q)).add
      ((hi c2).mul (BSD_SchaeferTheta_integral_Q.pow (n := 2)))
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : BSD_SchaeferOL_Q,
      (a₀ : BSD_SchaeferL_Q) = ((mN : ℕ) : BSD_SchaeferL_Q)
        * (t₀ : BSD_SchaeferL_Q) :=
    ⟨⟨((mN : ℕ) : BSD_SchaeferL_Q) * (t₀ : BSD_SchaeferL_Q),
      (mem_integralClosure_iff ℤ BSD_SchaeferL_Q).mpr hInt⟩, rfl⟩
  refine ⟨(mN : ℤ), a₀, ?_, ?_, ?_⟩
  · exact_mod_cast hmNpos.ne'
  · intro h
    have h2 : ((mN : ℕ) : BSD_SchaeferL_Q)
        * (t₀ : BSD_SchaeferL_Q) = 0 := by
      rw [← ha₀, h]
      rw [← BSD_algebraMap_coe_Q, map_zero]
    have ht00 : (t₀ : BSD_SchaeferL_Q) ≠ 0 := Units.ne_zero t₀
    have hmN0 : ((mN : ℕ) : BSD_SchaeferL_Q) ≠ 0 := by
      exact_mod_cast hmNpos.ne'
    rcases mul_eq_zero.mp h2 with h4 | h4
    · exact hmN0 h4
    · exact ht00 h4
  · apply BSD_SchaeferOL_ext_Q
    simp only [BSD_SchaeferCoe_mul_Q, BSD_SchaeferCoe_pow_Q,
      BSD_SchaeferCoe_intCast_Q]
    rw [ha₀, Int.cast_natCast, ← BSD_W0Unit_coe_Q, hW,
      Units.val_mul, Units.val_mul,
      BSD_deltaAlgUnit_presentation_Q P hP]
    field_simp

/-- **The `𝔭₁₃ᵦ` bridge.** The divided equation `(★★)` at
    `𝔭₁₃ᵦ`: `UPart 6 e · upDen · b'² = upNum · a'²` in `𝓞_L`,
    where `π₁₃ᵦ ^ α · upNum = NumO`, `upDen` is the explicit
    unit part of `DenO` at `𝔭₁₃ᵦ`, and `b' ∉ 𝔭₁₃ᵦ`. -/
theorem BSD_bridge_pi13bO_Q (P : BSD_kummerDomain_Q ⊤)
    (hP : P ≠ 0) (e : Fin 7 → ZMod 2)
    (hδ : BSD_SchaeferClassOf_Q (BSD_deltaAlgUnit_Q P)
      = BSD_SchaeferClassOf_Q (BSD_SchaeferW0Unit_Q e)) :
    ∃ upNum a' b' : BSD_SchaeferOL_Q,
      BSD_SchaeferPi13bO_Q
          ^ (factorization (Ideal.span {BSD_SchaeferNumO_Q P})
              (Ideal.span {BSD_SchaeferPi13bO_Q})) * upNum
        = BSD_SchaeferNumO_Q P
      ∧ BSD_SchaeferUPart_Q 6 e
          * ((-1) ^ (Nat.factorization (4 * BSD_pointXrat_Q P).den
              13)
            * BSD_SchaeferPi13aO_Q
              ^ (Nat.factorization (4 * BSD_pointXrat_Q P).den 13)
            * (((4 * BSD_pointXrat_Q P).den
                / 13 ^ (Nat.factorization
                  (4 * BSD_pointXrat_Q P).den 13) : ℕ)
              : BSD_SchaeferOL_Q))
          * b' ^ 2
        = upNum * a' ^ 2
      ∧ b' ∉ Ideal.span {BSD_SchaeferPi13bO_Q} := by
  obtain ⟨m, a₀, hm0, ha₀0, hstarO⟩ :=
    BSD_point_sq_data_Q P hP e hδ
  set s : ℕ := (Nat.factorization (4 * BSD_pointXrat_Q P).den) 13
    with hs
  set α : ℕ := factorization (Ideal.span {BSD_SchaeferNumO_Q P})
    (Ideal.span {BSD_SchaeferPi13bO_Q}) with hαdef
  set mv : ℕ := (Nat.factorization m.natAbs) 13 with hmv
  set β : ℕ := factorization (Ideal.span {a₀})
    (Ideal.span {BSD_SchaeferPi13bO_Q}) with hβdef
  have hprime : (Ideal.span {BSD_SchaeferPi13bO_Q}).IsPrime :=
    BSD_SchaeferPi13bO_prime_Q
  have hmO0 : (m : BSD_SchaeferOL_Q) ≠ 0 := Int.cast_ne_zero.mpr hm0
  have hW0ne : BSD_SchaeferW0_Q e ≠ 0 := by
    intro h
    have h2 : ((BSD_SchaeferW0Unit_Q e : BSD_SchaeferL_Qˣ)
        : BSD_SchaeferL_Q) ≠ 0 := Units.ne_zero _
    rw [BSD_W0Unit_coe_Q, h] at h2
    exact h2 (by rw [← BSD_algebraMap_coe_Q, map_zero])
  obtain ⟨upNum, hupNum⟩ :=
    BSD_pow_dvd_of_factorization_le_pi13bO_Q
      (BSD_SchaeferNumO_ne_zero_Q P) (le_refl α)
  obtain ⟨a', ha'⟩ :=
    BSD_pow_dvd_of_factorization_le_pi13bO_Q ha₀0 (le_refl β)
  have hDen : BSD_SchaeferDenO_Q P
      = BSD_SchaeferPi13bO_Q ^ s
        * ((-1) ^ s * BSD_SchaeferPi13aO_Q ^ s
          * (((4 * BSD_pointXrat_Q P).den / 13 ^ s : ℕ)
            : BSD_SchaeferOL_Q)) :=
    BSD_natCast_eq_pi13bO_pow_mul_Q _
  have hmO : (m : BSD_SchaeferOL_Q)
      = BSD_SchaeferPi13bO_Q ^ mv
        * ((Int.sign m : BSD_SchaeferOL_Q)
          * ((-1) ^ mv * (BSD_SchaeferPi13aO_Q ^ mv
            * ((m.natAbs / 13 ^ mv : ℕ)
              : BSD_SchaeferOL_Q)))) := by
    have h1 : (m : BSD_SchaeferOL_Q)
        = (Int.sign m : BSD_SchaeferOL_Q)
          * ((m.natAbs : ℕ) : BSD_SchaeferOL_Q) := by
      rw [← Int.cast_natCast m.natAbs, ← Int.cast_mul,
        Int.sign_mul_natAbs]
    have htmp := BSD_natCast_eq_pi13bO_pow_mul_Q m.natAbs
    rw [← hmv] at htmp
    rw [h1, htmp]
    ring
  have hfactW0 : factorization (Ideal.span {BSD_SchaeferW0_Q e})
      (Ideal.span {BSD_SchaeferPi13bO_Q}) = (e 6).val :=
    BSD_SchaeferFactorization_W0_Q
      (𝔭 := Ideal.span {BSD_SchaeferPi13bO_Q}) (own := 6)
      BSD_SchaeferFactorization_at_pi13bO_Q e
  have hfactDen : factorization
      (Ideal.span {BSD_SchaeferDenO_Q P})
      (Ideal.span {BSD_SchaeferPi13bO_Q}) = s :=
    BSD_factorization_natCast_pi13bO_Q (4 * BSD_pointXrat_Q P).den
      (4 * BSD_pointXrat_Q P).den_nz
  have hfactm : factorization (Ideal.span {(m : BSD_SchaeferOL_Q)})
      (Ideal.span {BSD_SchaeferPi13bO_Q})
      = (Nat.factorization m.natAbs) 13 := by
    have hspan : Ideal.span {(m : BSD_SchaeferOL_Q)}
        = Ideal.span {((m.natAbs : ℕ) : BSD_SchaeferOL_Q)} := by
      cases m with
      | ofNat n =>
        cases n with
        | zero => exact absurd rfl hm0
        | succ n => rfl
      | negSucc n =>
        have e1 : ((Int.negSucc n : ℤ) : BSD_SchaeferOL_Q)
            = -(((n + 1 : ℕ) : BSD_SchaeferOL_Q)) := by
          push_cast
          ring
        have e2 : (Int.negSucc n).natAbs = n + 1 := rfl
        rw [e1, e2]
        apply Ideal.span_singleton_eq_span_singleton.mpr
        exact ⟨-1, by simp [Associated]⟩
    rw [hspan]
    exact BSD_factorization_natCast_pi13bO_Q m.natAbs
      (Int.natAbs_pos.mpr hm0).ne'
  have hfactLHS : factorization
      (Ideal.span {BSD_SchaeferW0_Q e * BSD_SchaeferDenO_Q P
        * (m : BSD_SchaeferOL_Q) ^ 2})
      (Ideal.span {BSD_SchaeferPi13bO_Q})
      = (e 6).val + s + 2 * mv := by
    have hneW0 : Ideal.span {BSD_SchaeferW0_Q e} ≠ 0 :=
      fun h => hW0ne (Ideal.span_singleton_eq_bot.mp h)
    have hneDen : Ideal.span {BSD_SchaeferDenO_Q P} ≠ 0 :=
      fun h => (BSD_SchaeferDenO_ne_zero_Q P)
        (Ideal.span_singleton_eq_bot.mp h)
    have hnem2 : Ideal.span {(m : BSD_SchaeferOL_Q) ^ 2} ≠ 0 :=
      fun h => (pow_ne_zero 2 hmO0)
        (Ideal.span_singleton_eq_bot.mp h)
    have hneWD : Ideal.span {BSD_SchaeferW0_Q e * BSD_SchaeferDenO_Q P} ≠ 0 :=
      fun h => (mul_ne_zero hW0ne (BSD_SchaeferDenO_ne_zero_Q P))
        (Ideal.span_singleton_eq_bot.mp h)
    rw [← Ideal.span_singleton_mul_span_singleton,
      factorization_mul hneWD hnem2,
      ← Ideal.span_singleton_mul_span_singleton,
      factorization_mul hneW0 hneDen,
      Finsupp.add_apply, Finsupp.add_apply, hfactW0, hfactDen]
    congr 1
    rw [← Ideal.span_singleton_pow, factorization_pow,
      Finsupp.smul_apply, smul_eq_mul, hfactm, hmv]
  have hfactRHS : factorization
      (Ideal.span {BSD_SchaeferNumO_Q P * a₀ ^ 2})
      (Ideal.span {BSD_SchaeferPi13bO_Q})
      = α + 2 * β := by
    have hneNum : Ideal.span {BSD_SchaeferNumO_Q P} ≠ 0 :=
      fun h => (BSD_SchaeferNumO_ne_zero_Q P)
        (Ideal.span_singleton_eq_bot.mp h)
    have hnea2 : Ideal.span {a₀ ^ 2} ≠ 0 :=
      fun h => (pow_ne_zero 2 ha₀0)
        (Ideal.span_singleton_eq_bot.mp h)
    rw [← Ideal.span_singleton_mul_span_singleton,
      factorization_mul hneNum hnea2,
      Finsupp.add_apply, hαdef, hβdef]
    congr 1
    rw [← Ideal.span_singleton_pow, factorization_pow,
      Finsupp.smul_apply, smul_eq_mul]
  have hE : (e 6).val + s + 2 * mv = α + 2 * β := by
    have h2 := congrArg
      (fun x : BSD_SchaeferOL_Q => factorization
        (Ideal.span {x}) (Ideal.span {BSD_SchaeferPi13bO_Q}))
      hstarO
    rw [hfactLHS, hfactRHS] at h2
    exact h2
  have hW0 : BSD_SchaeferW0_Q e
      = BSD_SchaeferPi13bO_Q ^ (e 6).val
        * BSD_SchaeferUPart_Q 6 e := by
    have h := BSD_SchaeferW0_eq_mul_UPart_Q 6 e
    rwa [show BSD_SchaeferUO_Q 6 = BSD_SchaeferPi13bO_Q from by
      simp [BSD_SchaeferUO_Q]] at h
  have h2 := hstarO
  rw [hW0, hDen, hmO, hupNum, ha'] at h2
  have hdiv : BSD_SchaeferUPart_Q 6 e
        * ((-1) ^ s * BSD_SchaeferPi13aO_Q ^ s
          * (((4 * BSD_pointXrat_Q P).den / 13 ^ s : ℕ)
            : BSD_SchaeferOL_Q))
        * ((Int.sign m : BSD_SchaeferOL_Q)
          * ((-1) ^ mv * (BSD_SchaeferPi13aO_Q ^ mv
            * ((m.natAbs / 13 ^ mv : ℕ)
              : BSD_SchaeferOL_Q)))) ^ 2
      = upNum * a' ^ 2 := by
    refine mul_left_cancel₀
      (pow_ne_zero ((e 6).val + s + 2 * mv)
        BSD_SchaeferPi13bO_ne_zero_Q) ?_
    have hL : BSD_SchaeferPi13bO_Q ^ ((e 6).val + s + 2 * mv)
        * (BSD_SchaeferUPart_Q 6 e
          * ((-1) ^ s * BSD_SchaeferPi13aO_Q ^ s
            * (((4 * BSD_pointXrat_Q P).den / 13 ^ s : ℕ)
              : BSD_SchaeferOL_Q))
          * ((Int.sign m : BSD_SchaeferOL_Q)
            * ((-1) ^ mv * (BSD_SchaeferPi13aO_Q ^ mv
              * ((m.natAbs / 13 ^ mv : ℕ)
                : BSD_SchaeferOL_Q)))) ^ 2)
        = (BSD_SchaeferPi13bO_Q ^ (e 6).val
            * BSD_SchaeferUPart_Q 6 e)
          * (BSD_SchaeferPi13bO_Q ^ s
            * ((-1) ^ s * BSD_SchaeferPi13aO_Q ^ s
              * (((4 * BSD_pointXrat_Q P).den / 13 ^ s : ℕ)
                : BSD_SchaeferOL_Q)))
          * ((BSD_SchaeferPi13bO_Q ^ mv
            * ((Int.sign m : BSD_SchaeferOL_Q)
              * ((-1) ^ mv * (BSD_SchaeferPi13aO_Q ^ mv
                * ((m.natAbs / 13 ^ mv : ℕ)
                  : BSD_SchaeferOL_Q))))) ^ 2) := by
      rw [pow_add, pow_add, show (2 * mv) = mv * 2 from
        Nat.mul_comm 2 mv, pow_mul]
      ring
    have hR : BSD_SchaeferPi13bO_Q ^ ((e 6).val + s + 2 * mv)
        * (upNum * a' ^ 2)
        = (BSD_SchaeferPi13bO_Q ^ α * upNum)
          * (BSD_SchaeferPi13bO_Q ^ β * a') ^ 2 := by
      rw [hE, pow_add, show (2 * β) = β * 2 from
        Nat.mul_comm 2 β, pow_mul]
      ring
    rw [hL, h2]
    exact hR.symm
  have hb' : (Int.sign m : BSD_SchaeferOL_Q)
        * ((-1) ^ mv * (BSD_SchaeferPi13aO_Q ^ mv
          * ((m.natAbs / 13 ^ mv : ℕ) : BSD_SchaeferOL_Q)))
      ∉ Ideal.span {BSD_SchaeferPi13bO_Q} := by
    have hnotmem : ∀ {x y : BSD_SchaeferOL_Q},
        x ∉ Ideal.span {BSD_SchaeferPi13bO_Q}
        → y ∉ Ideal.span {BSD_SchaeferPi13bO_Q}
        → x * y ∉ Ideal.span {BSD_SchaeferPi13bO_Q} :=
      fun hx hy h =>
        (hprime.mul_mem_iff_mem_or_mem.mp h).elim hx hy
    have h1not : (1 : BSD_SchaeferOL_Q)
        ∉ Ideal.span {BSD_SchaeferPi13bO_Q} :=
      fun hmem => hprime.ne_top
        (Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one)
    have hsign : (Int.sign m : BSD_SchaeferOL_Q)
        ∉ Ideal.span {BSD_SchaeferPi13bO_Q} := by
      intro hmem
      have hsq : (Int.sign m : BSD_SchaeferOL_Q)
          * (Int.sign m : BSD_SchaeferOL_Q) = 1 := by
        have h : Int.sign m * Int.sign m = 1 := by
          cases m with
          | ofNat n =>
            cases n with
            | zero => exact absurd rfl hm0
            | succ n => rfl
          | negSucc n => rfl
        exact_mod_cast h
      exact h1not (hsq ▸ Ideal.mul_mem_left _ _ hmem)
    have hneg1 : ((-1 : BSD_SchaeferOL_Q) ^ mv)
        ∉ Ideal.span {BSD_SchaeferPi13bO_Q} := by
      rcases Nat.even_or_odd mv with h | h
      · rw [h.neg_one_pow]
        exact h1not
      · rw [h.neg_one_pow]
        intro hmem
        have hsq : (-1 : BSD_SchaeferOL_Q)
            * (-1 : BSD_SchaeferOL_Q) = 1 := by ring
        exact h1not (hsq ▸ Ideal.mul_mem_left _ _ hmem)
    have hpi13a : (BSD_SchaeferPi13aO_Q ^ mv)
        ∉ Ideal.span {BSD_SchaeferPi13bO_Q} := by
      by_cases hmv0 : mv = 0
      · rw [hmv0, pow_zero]
        exact h1not
      · rw [hprime.pow_mem_iff_mem mv
          (Nat.pos_of_ne_zero hmv0)]
        exact BSD_SchaeferPi13aO_not_mem_pi13bO_Q
    have hm' : ((m.natAbs / 13 ^ mv : ℕ) : BSD_SchaeferOL_Q)
        ∉ Ideal.span {BSD_SchaeferPi13bO_Q} := by
      have h1 : ((m.natAbs / 13 ^ mv : ℕ) : BSD_SchaeferOL_Q)
          = (((m.natAbs / 13 ^ mv : ℕ) : ℤ)
            : BSD_SchaeferOL_Q) := by
        rw [Int.cast_natCast]
      rw [h1, BSD_intCast_mem_iff_Q, BSD_primeBelow_pi13bO_Q]
      exact_mod_cast Nat.not_dvd_ordCompl (by norm_num)
        (Int.natAbs_pos.mpr hm0).ne'
    exact hnotmem hsign (hnotmem hneg1 (hnotmem hpi13a hm'))
  exact ⟨upNum, a',
    (Int.sign m : BSD_SchaeferOL_Q)
      * ((-1) ^ mv * (BSD_SchaeferPi13aO_Q ^ mv
        * ((m.natAbs / 13 ^ mv : ℕ) : BSD_SchaeferOL_Q))),
    hupNum.symm, hdiv, hb'⟩

section D2Transfer13b

attribute [local instance] Ideal.Quotient.field

/-- The unit part of `DenO` at `𝔭₁₃ᵦ` does not lie in
    `𝔭₁₃ᵦ`: each of its three factors avoids the prime. -/
theorem BSD_upDen13b_not_mem_Q (P : BSD_kummerDomain_Q ⊤) :
    ((-1) ^ (Nat.factorization (4 * BSD_pointXrat_Q P).den 13)
      * BSD_SchaeferPi13aO_Q
        ^ (Nat.factorization (4 * BSD_pointXrat_Q P).den 13)
      * (((4 * BSD_pointXrat_Q P).den
          / 13 ^ (Nat.factorization (4 * BSD_pointXrat_Q P).den
            13) : ℕ) : BSD_SchaeferOL_Q))
    ∉ Ideal.span {BSD_SchaeferPi13bO_Q} := by
  set s : ℕ := (Nat.factorization (4 * BSD_pointXrat_Q P).den) 13
    with hs
  have hprime : (Ideal.span {BSD_SchaeferPi13bO_Q}).IsPrime :=
    BSD_SchaeferPi13bO_prime_Q
  have hnotmem : ∀ {x y : BSD_SchaeferOL_Q},
      x ∉ Ideal.span {BSD_SchaeferPi13bO_Q}
      → y ∉ Ideal.span {BSD_SchaeferPi13bO_Q}
      → x * y ∉ Ideal.span {BSD_SchaeferPi13bO_Q} :=
    fun hx hy h =>
      (hprime.mul_mem_iff_mem_or_mem.mp h).elim hx hy
  have h1not : (1 : BSD_SchaeferOL_Q)
      ∉ Ideal.span {BSD_SchaeferPi13bO_Q} :=
    fun hmem => hprime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one)
  have hneg1 : ((-1 : BSD_SchaeferOL_Q) ^ s)
      ∉ Ideal.span {BSD_SchaeferPi13bO_Q} := by
    rcases Nat.even_or_odd s with h | h
    · rw [h.neg_one_pow]
      exact h1not
    · rw [h.neg_one_pow]
      intro hmem
      have hsq : (-1 : BSD_SchaeferOL_Q)
          * (-1 : BSD_SchaeferOL_Q) = 1 := by ring
      exact h1not (hsq ▸ Ideal.mul_mem_left _ _ hmem)
  have hpi13a : (BSD_SchaeferPi13aO_Q ^ s)
      ∉ Ideal.span {BSD_SchaeferPi13bO_Q} := by
    by_cases hs0 : s = 0
    · rw [hs0, pow_zero]
      exact h1not
    · rw [hprime.pow_mem_iff_mem s (Nat.pos_of_ne_zero hs0)]
      exact BSD_SchaeferPi13aO_not_mem_pi13bO_Q
  have hn' : (((4 * BSD_pointXrat_Q P).den / 13 ^ s : ℕ)
        : BSD_SchaeferOL_Q)
      ∉ Ideal.span {BSD_SchaeferPi13bO_Q} := by
    have h1 : (((4 * BSD_pointXrat_Q P).den / 13 ^ s : ℕ)
          : BSD_SchaeferOL_Q)
        = ((((4 * BSD_pointXrat_Q P).den / 13 ^ s : ℕ) : ℤ)
          : BSD_SchaeferOL_Q) := by
      rw [Int.cast_natCast]
    rw [h1, BSD_intCast_mem_iff_Q, BSD_primeBelow_pi13bO_Q]
    exact_mod_cast Nat.not_dvd_ordCompl (by norm_num)
      (4 * BSD_pointXrat_Q P).den_nz
  exact hnotmem (hnotmem hneg1 hpi13a) hn'

/-- The image of `NumO` in `𝓞_L ⧸ 𝔭₁₃ᵦ` is the prime-subfield
    element `A - 3n`, since `θ ↦ 3` there. -/
theorem BSD_mk_pi13bO_NumO_Q (P : BSD_kummerDomain_Q ⊤) :
    (Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13bO_Q}))
      (BSD_SchaeferNumO_Q P)
    = (((4 * BSD_pointXrat_Q P).num
        - 3 * (4 * BSD_pointXrat_Q P).den : ℤ)
        : BSD_SchaeferOL_Q ⧸ Ideal.span
          {BSD_SchaeferPi13bO_Q}) := by
  have h1 : (((4 * BSD_pointXrat_Q P).num
        - 3 * (4 * BSD_pointXrat_Q P).den : ℤ)
        : BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})
      = (Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13bO_Q}))
        (((4 * BSD_pointXrat_Q P).num
          - 3 * (4 * BSD_pointXrat_Q P).den : ℤ)
          : BSD_SchaeferOL_Q) := (map_intCast _ _).symm
  rw [h1, Ideal.Quotient.eq]
  have h2 : BSD_SchaeferNumO_Q P
      - (((4 * BSD_pointXrat_Q P).num
          - 3 * (4 * BSD_pointXrat_Q P).den : ℤ)
          : BSD_SchaeferOL_Q)
      = ((4 * BSD_pointXrat_Q P).den : BSD_SchaeferOL_Q)
        * BSD_SchaeferPi13bO_Q := by
    apply BSD_SchaeferOL_ext_Q
    simp only [BSD_SchaeferCoe_sub_Q, BSD_SchaeferCoe_mul_Q,
      BSD_SchaeferCoe_intCast_Q, BSD_SchaeferCoe_natCast_Q,
      BSD_SchaeferNumO_Q, BSD_SchaeferIntEltO_coe_Q,
      BSD_SchaeferPi13bO_coe_Q, BSD_SchaeferPi13b_Q,
      BSD_SchaeferElt_Q, map_ofNat]
    push_cast
    ring
  rw [h2]
  exact Ideal.mul_mem_left _ _
    (Submodule.mem_span_singleton_self _)

/-- **Transfer at `𝔭₁₃ᵦ`.** From the divided equation
    `(★★)`, if `upNum * upDen` is a square in the residue
    field then so is `UPart 6 e`. -/
theorem BSD_isSquare_UPart6_of_square_Q (e : Fin 7 → ZMod 2)
    {upNum a' b' upDen : BSD_SchaeferOL_Q}
    (hdiv : BSD_SchaeferUPart_Q 6 e * upDen * b' ^ 2
      = upNum * a' ^ 2)
    (hb' : b' ∉ Ideal.span {BSD_SchaeferPi13bO_Q})
    (hupDen : upDen ∉ Ideal.span {BSD_SchaeferPi13bO_Q})
    (hSq : IsSquare ((Ideal.Quotient.mk
      (Ideal.span {BSD_SchaeferPi13bO_Q})) (upNum * upDen))) :
    IsSquare ((Ideal.Quotient.mk
      (Ideal.span {BSD_SchaeferPi13bO_Q}))
      (BSD_SchaeferUPart_Q 6 e)) := by
  haveI : (Ideal.span {BSD_SchaeferPi13bO_Q}).IsMaximal :=
    BSD_SchaeferPi13bO_prime_Q.isMaximal (fun h =>
      BSD_SchaeferPi13bO_ne_zero_Q (Ideal.span_singleton_eq_bot.mp h))
  have hb'0 : (Ideal.Quotient.mk
      (Ideal.span {BSD_SchaeferPi13bO_Q})) b' ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  have hupDen0 : (Ideal.Quotient.mk
      (Ideal.span {BSD_SchaeferPi13bO_Q})) upDen ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  have hdiv' : (Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi13bO_Q}))
        (BSD_SchaeferUPart_Q 6 e)
      * (Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13bO_Q}))
        upDen
      * ((Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13bO_Q}))
        b') ^ 2
      = (Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13bO_Q}))
        upNum
      * ((Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13bO_Q}))
        a') ^ 2 := by
    have h := congrArg
      (Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13bO_Q})) hdiv
    simpa only [map_mul, map_pow] using h
  obtain ⟨t, ht⟩ := hSq
  rw [map_mul] at ht
  refine ⟨((t * (Ideal.Quotient.mk
      (Ideal.span {BSD_SchaeferPi13bO_Q})) a')
    / ((Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13bO_Q}))
      upDen * (Ideal.Quotient.mk
      (Ideal.span {BSD_SchaeferPi13bO_Q})) b')), ?_⟩
  have hX : ((t * (Ideal.Quotient.mk
      (Ideal.span {BSD_SchaeferPi13bO_Q})) a')
    / ((Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13bO_Q}))
      upDen * (Ideal.Quotient.mk
      (Ideal.span {BSD_SchaeferPi13bO_Q})) b'))
    * ((t * (Ideal.Quotient.mk
      (Ideal.span {BSD_SchaeferPi13bO_Q})) a')
    / ((Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13bO_Q}))
      upDen * (Ideal.Quotient.mk
      (Ideal.span {BSD_SchaeferPi13bO_Q})) b'))
    = ((t * (Ideal.Quotient.mk
      (Ideal.span {BSD_SchaeferPi13bO_Q})) a') ^ 2)
    / (((Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13bO_Q}))
      upDen * (Ideal.Quotient.mk
      (Ideal.span {BSD_SchaeferPi13bO_Q})) b') ^ 2) := by
    rw [div_mul_div_comm, ← pow_two, ← pow_two]
  rw [hX, eq_div_iff (pow_ne_zero 2 (mul_ne_zero hupDen0 hb'0))]
  linear_combination
    ((Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13bO_Q}))
      upDen) * hdiv'
    + (((Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13bO_Q}))
      a') ^ 2) * ht

end D2Transfer13b

/-- The `ℤ`-norm identity behind the local rows at `13`:
    `(w.den)² · N(NumO) = n³ · 4 · (w.num)²`, the integral
    form of `N(δ) = 16(2y+1)²`. -/
theorem BSD_norm_NumO_eq_Q (P : BSD_kummerDomain_Q ⊤)
    (hP : P ≠ 0) :
    ((2 * (2 * BSD_pointYrat_Q P + 1)).den : ℤ) ^ 2
      * Algebra.norm ℤ (BSD_SchaeferNumO_Q P)
    = ((4 * BSD_pointXrat_Q P).den : ℤ) ^ 3 * 4
      * ((2 * (2 * BSD_pointYrat_Q P + 1)).num : ℤ) ^ 2 := by
  set n := (4 * BSD_pointXrat_Q P).den with hn
  set w := 2 * (2 * BSD_pointYrat_Q P + 1) with hw
  have hnormL : (Algebra.norm ℤ (BSD_SchaeferNumO_Q P) : ℚ)
      = (n : ℚ) ^ 3 * 4 * w ^ 2 := by
    have hbridge : (Algebra.norm ℤ (BSD_SchaeferNumO_Q P) : ℚ)
        = Algebra.norm ℚ (BSD_SchaeferNumO_Q P
          : BSD_SchaeferL_Q) := by
      have h : Algebra.norm ℚ (algebraMap BSD_SchaeferOL_Q
            BSD_SchaeferL_Q (BSD_SchaeferNumO_Q P))
          = algebraMap ℤ ℚ
            (Algebra.norm ℤ (BSD_SchaeferNumO_Q P)) :=
        Algebra.norm_localization (Sₘ := BSD_SchaeferL_Q) ℤ
          (nonZeroDivisors ℤ) (BSD_SchaeferNumO_Q P)
      rw [BSD_algebraMap_coe_Q] at h
      exact h.symm
    rw [hbridge, BSD_SchaeferNumO_coe_Q,
      map_mul (Algebra.norm ℚ), BSD_norm_descentElt_Q P hP]
    have hden : (BSD_SchaeferDenO_Q P : BSD_SchaeferL_Q)
        = algebraMap ℚ BSD_SchaeferL_Q (n : ℚ) := by
      rw [BSD_SchaeferDenO_coe_Q]
      simp [hn]
    rw [show (BSD_SchaeferDenO_Q P : BSD_SchaeferL_Q)
        = algebraMap ℚ BSD_SchaeferL_Q (n : ℚ) from hden,
      Algebra.norm_algebraMap, BSD_SchaeferL_finrank_Q]
    rw [hw]
    ring
  have hden0 : (w.den : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.cast_ne_zero.mpr (Rat.den_nz w) :
      (w.den : ℚ) ≠ 0)
  have hnum : (w.num : ℚ) = w * (w.den : ℚ) := by
    rw [mul_comm]
    exact (Rat.den_mul_eq_num w).symm
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [hnormL, hnum]
  ring

/-- The norm of `NumO` as an explicit cubic in `(A, n)`. -/
theorem BSD_norm_NumO_poly_Q (P : BSD_kummerDomain_Q ⊤) :
    (Algebra.norm ℤ (BSD_SchaeferNumO_Q P) : ℚ)
    = ((4 * BSD_pointXrat_Q P).num : ℚ) ^ 3
      - 4 * ((4 * BSD_pointXrat_Q P).num : ℚ) ^ 2
        * ((4 * BSD_pointXrat_Q P).den : ℚ)
      - 16 * ((4 * BSD_pointXrat_Q P).num : ℚ)
        * ((4 * BSD_pointXrat_Q P).den : ℚ) ^ 2
      - 112 * ((4 * BSD_pointXrat_Q P).den : ℚ) ^ 3 := by
  have hbridge : (Algebra.norm ℤ (BSD_SchaeferNumO_Q P) : ℚ)
      = Algebra.norm ℚ (BSD_SchaeferNumO_Q P
        : BSD_SchaeferL_Q) := by
    have h : Algebra.norm ℚ (algebraMap BSD_SchaeferOL_Q
          BSD_SchaeferL_Q (BSD_SchaeferNumO_Q P))
        = algebraMap ℤ ℚ (Algebra.norm ℤ (BSD_SchaeferNumO_Q P)) :=
      Algebra.norm_localization (Sₘ := BSD_SchaeferL_Q) ℤ
        (nonZeroDivisors ℤ) (BSD_SchaeferNumO_Q P)
    rw [BSD_algebraMap_coe_Q] at h
    exact h.symm
  have hNum : (BSD_SchaeferNumO_Q P : BSD_SchaeferL_Q)
      = BSD_SchaeferElt_Q ((4 * BSD_pointXrat_Q P).num : ℚ)
        (-((4 * BSD_pointXrat_Q P).den : ℚ)) 0 := by
    rw [BSD_SchaeferNumO_Q, BSD_SchaeferIntEltO_coe_Q,
      BSD_SchaeferElt_Q]
    simp only [map_intCast, map_natCast, map_neg, map_zero]
    push_cast
    ring
  rw [hbridge, hNum, BSD_SchaeferNorm_formula_Q]
  push_cast
  ring

/-- In case `B` (`A = 3n + 13k`), `N(NumO) = 169 · U` for the
    explicit integer `U`. -/
theorem BSD_norm_NumO_caseB_Q (P : BSD_kummerDomain_Q ⊤)
    {k : ℤ} (hkA : (4 * BSD_pointXrat_Q P).num
      = 3 * ((4 * BSD_pointXrat_Q P).den : ℤ) + 13 * k) :
    Algebra.norm ℤ (BSD_SchaeferNumO_Q P)
    = 169 * (((4 * BSD_pointXrat_Q P).num
        - 11 * ((4 * BSD_pointXrat_Q P).den : ℤ)) * k ^ 2
      - ((4 * BSD_pointXrat_Q P).den : ℤ) ^ 3
      - ((4 * BSD_pointXrat_Q P).den : ℤ) ^ 2 * k
      + 13 * ((4 * BSD_pointXrat_Q P).den : ℤ) * k ^ 2) := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [BSD_norm_NumO_poly_Q, hkA]
  push_cast
  ring

/-- The seven square certificates at `𝔭₁₃ᵦ`: for
    `t₀ ∈ {0, 1, 2, 4, 6, 7, 8}`, `1 - π₁₃ᵦ · t₀` is a square
    modulo `𝔭₁₃ᵦ`, with explicit root and quotient. -/
theorem BSD_cert13b_sq_Q (t₀ : ℤ)
    (ht₀ : t₀ = 0 ∨ t₀ = 1 ∨ t₀ = 2 ∨ t₀ = 4 ∨ t₀ = 6
      ∨ t₀ = 7 ∨ t₀ = 8) :
    ∃ σ Q : BSD_SchaeferOL_Q,
      σ ^ 2 = 1 - BSD_SchaeferPi13aO_Q * (t₀ : BSD_SchaeferOL_Q)
        + BSD_SchaeferPi13bO_Q * Q := by
  rcases ht₀ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 0, by simp⟩
  · refine ⟨BSD_SchaeferBasisO_Q 4 11 0,
      BSD_SchaeferBasisO_Q 5 35 7, ?_⟩
    apply BSD_SchaeferOL_ext_Q
    simp only [← BSD_algebraMap_coe_Q, map_add, map_sub, map_mul,
      map_pow, map_neg, map_one, map_zero, map_ofNat, map_div₀,
      map_intCast, BSD_SchaeferBasisO_coe_Q,
      BSD_SchaeferPi13aO_coe_Q, BSD_SchaeferPi13bO_coe_Q,
      BSD_SchaeferEps_Q, BSD_SchaeferPi13a_Q, BSD_SchaeferPi13b_Q,
      BSD_SchaeferElt_Q]
    linear_combination ((7 / 2704 : BSD_SchaeferL_Q) * BSD_SchaeferTheta_Q ^ 2
      + (-17 / 676 : BSD_SchaeferL_Q) * BSD_SchaeferTheta_Q
      + (37 / 676 : BSD_SchaeferL_Q))
      * BSD_SchaeferTheta_rel_Q
  · refine ⟨BSD_SchaeferBasisO_Q 5 3 0,
      BSD_SchaeferBasisO_Q 5 5 (-3), ?_⟩
    apply BSD_SchaeferOL_ext_Q
    simp only [← BSD_algebraMap_coe_Q, map_add, map_sub, map_mul,
      map_pow, map_neg, map_one, map_zero, map_ofNat, map_div₀,
      map_intCast, BSD_SchaeferBasisO_coe_Q,
      BSD_SchaeferPi13aO_coe_Q, BSD_SchaeferPi13bO_coe_Q,
      BSD_SchaeferEps_Q, BSD_SchaeferPi13a_Q, BSD_SchaeferPi13b_Q,
      BSD_SchaeferElt_Q]
    linear_combination ((-3 / 2704 : BSD_SchaeferL_Q) * BSD_SchaeferTheta_Q ^ 2
      + (45 / 1352 : BSD_SchaeferL_Q) * BSD_SchaeferTheta_Q
      + (-121 / 676 : BSD_SchaeferL_Q))
      * BSD_SchaeferTheta_rel_Q
  · refine ⟨BSD_SchaeferBasisO_Q 5 10 0,
      BSD_SchaeferBasisO_Q 8 32 4, ?_⟩
    apply BSD_SchaeferOL_ext_Q
    simp only [← BSD_algebraMap_coe_Q, map_add, map_sub, map_mul,
      map_pow, map_neg, map_one, map_zero, map_ofNat, map_div₀,
      map_intCast, BSD_SchaeferBasisO_coe_Q,
      BSD_SchaeferPi13aO_coe_Q, BSD_SchaeferPi13bO_coe_Q,
      BSD_SchaeferEps_Q, BSD_SchaeferPi13a_Q, BSD_SchaeferPi13b_Q,
      BSD_SchaeferElt_Q]
    linear_combination ((1 / 676 : BSD_SchaeferL_Q) * BSD_SchaeferTheta_Q ^ 2
      + (-1 / 338 : BSD_SchaeferL_Q) * BSD_SchaeferTheta_Q
      + (-2 / 169 : BSD_SchaeferL_Q))
      * BSD_SchaeferTheta_rel_Q
  · refine ⟨BSD_SchaeferBasisO_Q 4 2 0,
      BSD_SchaeferBasisO_Q 1 4 (-2), ?_⟩
    apply BSD_SchaeferOL_ext_Q
    simp only [← BSD_algebraMap_coe_Q, map_add, map_sub, map_mul,
      map_pow, map_neg, map_one, map_zero, map_ofNat, map_div₀,
      map_intCast, BSD_SchaeferBasisO_coe_Q,
      BSD_SchaeferPi13aO_coe_Q, BSD_SchaeferPi13bO_coe_Q,
      BSD_SchaeferEps_Q, BSD_SchaeferPi13a_Q, BSD_SchaeferPi13b_Q,
      BSD_SchaeferElt_Q]
    linear_combination ((-1 / 1352 : BSD_SchaeferL_Q) * BSD_SchaeferTheta_Q ^ 2
      + (29 / 1352 : BSD_SchaeferL_Q) * BSD_SchaeferTheta_Q
      + (-15 / 169 : BSD_SchaeferL_Q))
      * BSD_SchaeferTheta_rel_Q
  · refine ⟨BSD_SchaeferBasisO_Q 3 9 0,
      BSD_SchaeferBasisO_Q 0 25 5, ?_⟩
    apply BSD_SchaeferOL_ext_Q
    simp only [← BSD_algebraMap_coe_Q, map_add, map_sub, map_mul,
      map_pow, map_neg, map_one, map_zero, map_ofNat, map_div₀,
      map_intCast, BSD_SchaeferBasisO_coe_Q,
      BSD_SchaeferPi13aO_coe_Q, BSD_SchaeferPi13bO_coe_Q,
      BSD_SchaeferEps_Q, BSD_SchaeferPi13a_Q, BSD_SchaeferPi13b_Q,
      BSD_SchaeferElt_Q]
    linear_combination ((5 / 2704 : BSD_SchaeferL_Q) * BSD_SchaeferTheta_Q ^ 2
      + (-27 / 1352 : BSD_SchaeferL_Q) * BSD_SchaeferTheta_Q
      + (59 / 676 : BSD_SchaeferL_Q))
      * BSD_SchaeferTheta_rel_Q
  · refine ⟨BSD_SchaeferBasisO_Q 3 4 0,
      BSD_SchaeferBasisO_Q 0 8 0, ?_⟩
    apply BSD_SchaeferOL_ext_Q
    simp only [← BSD_algebraMap_coe_Q, map_add, map_sub, map_mul,
      map_pow, map_neg, map_one, map_zero, map_ofNat, map_div₀,
      map_intCast, BSD_SchaeferBasisO_coe_Q,
      BSD_SchaeferPi13aO_coe_Q, BSD_SchaeferPi13bO_coe_Q,
      BSD_SchaeferEps_Q, BSD_SchaeferPi13a_Q, BSD_SchaeferPi13b_Q,
      BSD_SchaeferElt_Q]
    linear_combination ((1 / 169 : BSD_SchaeferL_Q)
      * BSD_SchaeferTheta_Q + (2 / 169 : BSD_SchaeferL_Q))
      * BSD_SchaeferTheta_rel_Q

/-- The norm-side input for case `B`: from the two norm
    identities, `8t₀² + t₀ + 1` is `-4` times a square in
    `ZMod 13`, where `t₀` is the residue of `k / n`. -/
theorem BSD_caseB_norm_sq_Q (P : BSD_kummerDomain_Q ⊤)
    (hP : P ≠ 0) {k t₀ : ℤ}
    (hn13 : ¬ (13 ∣ (4 * BSD_pointXrat_Q P).den))
    (hk : (4 * BSD_pointXrat_Q P).num
      - 3 * ((4 * BSD_pointXrat_Q P).den : ℤ) = 13 * k)
    (hkA : (4 * BSD_pointXrat_Q P).num
      = 3 * ((4 * BSD_pointXrat_Q P).den : ℤ) + 13 * k)
    (hkt : (k : ZMod 13) = (t₀ : ZMod 13)
      * (((4 * BSD_pointXrat_Q P).den : ℕ) : ZMod 13)) :
    ∃ z : ZMod 13, 8 * (t₀ : ZMod 13) ^ 2 + (t₀ : ZMod 13) + 1
      = -4 * z ^ 2 := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  set n : ℕ := (4 * BSD_pointXrat_Q P).den with hn
  set w : ℚ := 2 * (2 * BSD_pointYrat_Q P + 1) with hw
  set U : ℤ := ((4 * BSD_pointXrat_Q P).num
      - 11 * ((4 * BSD_pointXrat_Q P).den : ℤ)) * k ^ 2
    - ((4 * BSD_pointXrat_Q P).den : ℤ) ^ 3
    - ((4 * BSD_pointXrat_Q P).den : ℤ) ^ 2 * k
    + 13 * ((4 * BSD_pointXrat_Q P).den : ℤ) * k ^ 2 with hUdef
  have hid1 : (w.den : ℤ) ^ 2
      * Algebra.norm ℤ (BSD_SchaeferNumO_Q P)
    = ((4 * BSD_pointXrat_Q P).den : ℤ) ^ 3 * 4 * (w.num : ℤ) ^ 2 :=
    BSD_norm_NumO_eq_Q P hP
  have hid2 : Algebra.norm ℤ (BSD_SchaeferNumO_Q P) = 169 * U :=
    BSD_norm_NumO_caseB_Q P hkA
  have hn13' : ((n : ℕ) : ZMod 13) ≠ 0 := by
    intro h
    apply hn13
    rw [← Int.cast_natCast] at h
    exact Int.natCast_dvd_natCast.mp
      ((ZMod.intCast_zmod_eq_zero_iff_dvd ((n : ℕ) : ℤ) 13).mp h)
  have hnum13 : (13 : ℤ) ∣ w.num := by
    by_contra hcon
    have hwn : ((w.num : ℤ) : ZMod 13) ≠ 0 := by
      rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h13 : (((w.den : ℕ)) : ZMod 13) ^ 2
        * ((Algebra.norm ℤ (BSD_SchaeferNumO_Q P) : ℤ)
          : ZMod 13)
      = (((4 * BSD_pointXrat_Q P).den : ℕ) : ZMod 13) ^ 3 * 4
        * ((w.num : ℤ) : ZMod 13) ^ 2 := by
      have h := congrArg (fun x : ℤ => (x : ZMod 13)) hid1
      push_cast at h
      exact h
    have hN13 : ((Algebra.norm ℤ (BSD_SchaeferNumO_Q P) : ℤ)
        : ZMod 13) = 0 := by
      have h := congrArg (fun x : ℤ => (x : ZMod 13)) hid2
      rw [Int.cast_mul,
        (ZMod.intCast_zmod_eq_zero_iff_dvd 169 13).mpr
          (by norm_num), zero_mul] at h
      exact h
    rw [hN13, mul_zero] at h13
    have h4ne : (4 : ZMod 13) ≠ 0 := by
      intro h
      have h' : ((4 : ℕ) : ZMod 13) = 0 := h
      rw [CharP.cast_eq_zero_iff (ZMod 13) 13] at h'
      norm_num at h'
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hn13')
      h4ne) (pow_ne_zero 2 hwn)) h13.symm
  obtain ⟨a₁, ha₁⟩ := hnum13
  have hwd : ¬ (13 ∣ w.den) := by
    intro hd
    have h13num : 13 ∣ w.num.natAbs :=
      ⟨a₁.natAbs, by rw [ha₁, Int.natAbs_mul]; rfl⟩
    have hgcdeq : Nat.gcd w.num.natAbs w.den = 1 := Rat.reduced w
    have hdvd := Nat.dvd_gcd h13num hd
    rw [hgcdeq] at hdvd
    norm_num at hdvd
  have hid4 : (w.den : ℤ) ^ 2 * U
      = ((4 * BSD_pointXrat_Q P).den : ℤ) ^ 3 * 4 * a₁ ^ 2 := by
    have hid3 : (169 : ℤ) * ((w.den : ℤ) ^ 2 * U)
        = 169 * (((4 * BSD_pointXrat_Q P).den : ℤ) ^ 3 * 4
          * a₁ ^ 2) := by
      rw [ha₁] at hid1
      rw [hid2] at hid1
      linear_combination hid1
    exact mul_left_cancel₀ (by norm_num) hid3
  have h13z : (13 : ZMod 13) = 0 := ZMod.natCast_self 13
  have hA13 : (((4 * BSD_pointXrat_Q P).num : ℤ) : ZMod 13)
      = 3 * (((4 * BSD_pointXrat_Q P).den : ℕ) : ZMod 13) := by
    have h := congrArg (fun x : ℤ => (x : ZMod 13)) hk
    push_cast at h
    rw [h13z, zero_mul] at h
    linear_combination h
  have hU : (U : ZMod 13)
      = -(((4 * BSD_pointXrat_Q P).den : ℕ) : ZMod 13) ^ 3
        * (8 * (t₀ : ZMod 13) ^ 2 + (t₀ : ZMod 13) + 1) := by
    rw [hUdef]
    push_cast
    rw [hA13, hkt, h13z]
    ring
  have h5 : (((w.den : ℕ)) : ZMod 13) ^ 2 * (U : ZMod 13)
      = (((4 * BSD_pointXrat_Q P).den : ℕ) : ZMod 13) ^ 3 * 4
        * (a₁ : ZMod 13) ^ 2 := by
    have h := congrArg (fun x : ℤ => (x : ZMod 13)) hid4
    push_cast at h
    exact h
  rw [hU] at h5
  have hwd' : (((w.den : ℕ)) : ZMod 13) ≠ 0 := by
    intro h
    apply hwd
    rw [← Int.cast_natCast] at h
    exact Int.natCast_dvd_natCast.mp
      ((ZMod.intCast_zmod_eq_zero_iff_dvd ((w.den : ℕ) : ℤ)
        13).mp h)
  refine ⟨(a₁ : ZMod 13) * (((w.den : ℕ)) : ZMod 13)⁻¹, ?_⟩
  have h7 : (((4 * BSD_pointXrat_Q P).den : ℕ) : ZMod 13) ^ 3
        * ((((w.den : ℕ)) : ZMod 13) ^ 2
          * -(8 * (t₀ : ZMod 13) ^ 2 + (t₀ : ZMod 13) + 1))
      = (((4 * BSD_pointXrat_Q P).den : ℕ) : ZMod 13) ^ 3
        * (4 * (a₁ : ZMod 13) ^ 2) := by
    linear_combination h5
  have h8 : (((w.den : ℕ)) : ZMod 13) ^ 2
        * -(8 * (t₀ : ZMod 13) ^ 2 + (t₀ : ZMod 13) + 1)
      = 4 * (a₁ : ZMod 13) ^ 2 :=
    mul_left_cancel₀ (pow_ne_zero 3 hn13') h7
  have h9 : (8 * (t₀ : ZMod 13) ^ 2 + (t₀ : ZMod 13) + 1)
        * (((w.den : ℕ)) : ZMod 13) ^ 2
      = -4 * (a₁ : ZMod 13) ^ 2 := by
    linear_combination -h8
  field_simp
  linear_combination h9

/-- Finite check in `ZMod 13`: `8t² + t + 1` is `-4` times
    a square only for `t ∈ {0, 1, 2, 4, 6, 7, 8}`. -/
theorem BSD_zmod13_sq_aux_Q : ∀ t z : ZMod 13,
    8 * t ^ 2 + t + 1 = -4 * z ^ 2 →
    t = ((0 : ℕ) : ZMod 13) ∨ t = ((1 : ℕ) : ZMod 13)
      ∨ t = ((2 : ℕ) : ZMod 13) ∨ t = ((4 : ℕ) : ZMod 13)
      ∨ t = ((6 : ℕ) : ZMod 13) ∨ t = ((7 : ℕ) : ZMod 13)
      ∨ t = ((8 : ℕ) : ZMod 13) := by
  decide

/-- Case `B` at `𝔭₁₃ᵦ` (`13 ∤ n`, `13 ∣ A - 3n`): the
    divided equation's unit part at `𝔭₁₃ᵦ` is a square in
    `𝓞 ⧸ 𝔭₁₃ᵦ`. -/
theorem BSD_isSquare_upNum_upDen_caseB_Q
    (P : BSD_kummerDomain_Q ⊤) (hP : P ≠ 0)
    {upNum : BSD_SchaeferOL_Q}
    (hn13 : ¬ (13 ∣ (4 * BSD_pointXrat_Q P).den))
    (hk13 : (13 : ℤ) ∣ ((4 * BSD_pointXrat_Q P).num
      - 3 * ((4 * BSD_pointXrat_Q P).den : ℤ)))
    (hup : BSD_SchaeferPi13bO_Q * upNum
      = BSD_SchaeferNumO_Q P) :
    IsSquare ((Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi13bO_Q}))
      (upNum * ((-1)
          ^ (Nat.factorization (4 * BSD_pointXrat_Q P).den 13)
        * BSD_SchaeferPi13aO_Q
          ^ (Nat.factorization (4 * BSD_pointXrat_Q P).den 13)
        * (((4 * BSD_pointXrat_Q P).den
            / 13 ^ (Nat.factorization
              (4 * BSD_pointXrat_Q P).den 13) : ℕ)
          : BSD_SchaeferOL_Q)))) := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  obtain ⟨k, hk⟩ := hk13
  have hkA : (4 * BSD_pointXrat_Q P).num
      = 3 * ((4 * BSD_pointXrat_Q P).den : ℤ) + 13 * k := by
    linarith
  have hs0 : Nat.factorization (4 * BSD_pointXrat_Q P).den 13
      = 0 := Nat.factorization_eq_zero_of_not_dvd hn13
  have hupDen : ((-1)
        ^ (Nat.factorization (4 * BSD_pointXrat_Q P).den 13)
      * BSD_SchaeferPi13aO_Q
        ^ (Nat.factorization (4 * BSD_pointXrat_Q P).den 13)
      * (((4 * BSD_pointXrat_Q P).den
          / 13 ^ (Nat.factorization
            (4 * BSD_pointXrat_Q P).den 13) : ℕ)
        : BSD_SchaeferOL_Q))
      = ((4 * BSD_pointXrat_Q P).den : BSD_SchaeferOL_Q) := by
    rw [hs0]
    simp
  rw [hupDen]
  have hupNum : upNum
      = ((4 * BSD_pointXrat_Q P).den : BSD_SchaeferOL_Q)
        - BSD_SchaeferPi13aO_Q * (k : BSD_SchaeferOL_Q) := by
    apply mul_left_cancel₀ BSD_SchaeferPi13bO_ne_zero_Q
    rw [hup]
    apply BSD_SchaeferOL_ext_Q
    simp only [← BSD_algebraMap_coe_Q, map_sub, map_mul, map_add,
      BSD_SchaeferNumO_Q, BSD_SchaeferIntEltO_coe_Q,
      BSD_SchaeferPi13aO_coe_Q, BSD_SchaeferPi13bO_coe_Q,
      BSD_SchaeferPi13a_Q, BSD_SchaeferPi13b_Q, BSD_SchaeferElt_Q,
      map_div₀, map_neg, map_ofNat, map_one, map_zero, map_intCast,
      map_natCast]
    rw [hkA]
    push_cast
    linear_combination (-((k : BSD_SchaeferL_Q) / 13))
      * BSD_SchaeferTheta_rel_Q
  have hn13'' : (((4 * BSD_pointXrat_Q P).den : ℕ) : ZMod 13)
      ≠ 0 := by
    intro h
    apply hn13
    rw [← Int.cast_natCast] at h
    exact Int.natCast_dvd_natCast.mp
      ((ZMod.intCast_zmod_eq_zero_iff_dvd
        (((4 * BSD_pointXrat_Q P).den : ℕ) : ℤ) 13).mp h)
  set t₀ : ℕ := ((k : ZMod 13)
    * (((4 * BSD_pointXrat_Q P).den : ℕ) : ZMod 13)⁻¹).val
    with ht₀def
  have ht₀13 : ((t₀ : ℕ) : ZMod 13) = (k : ZMod 13)
      * (((4 * BSD_pointXrat_Q P).den : ℕ) : ZMod 13)⁻¹ := by
    rw [ht₀def, ZMod.natCast_val, ZMod.cast_id]
  have ht0lt : t₀ < 13 := by
    rw [ht₀def]
    exact ZMod.val_lt _
  have hkt : (k : ZMod 13) = ((t₀ : ℕ) : ZMod 13)
      * (((4 * BSD_pointXrat_Q P).den : ℕ) : ZMod 13) := by
    rw [ht₀13, mul_assoc, inv_mul_cancel₀ hn13'', mul_one]
  have hkt' : (k : ZMod 13) = (((t₀ : ℕ) : ℤ) : ZMod 13)
      * (((4 * BSD_pointXrat_Q P).den : ℕ) : ZMod 13) := by
    rwa [Int.cast_natCast]
  have hkq : ((k : ℤ)
        : BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})
      = (((t₀ : ℕ) : ℤ)
          : BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})
        * (((4 * BSD_pointXrat_Q P).den : ℕ)
          : BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})
      := by
    have e1 : ((k : ℤ)
          : BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})
        = (Ideal.Quotient.mk _) ((k : ℤ) : BSD_SchaeferOL_Q) :=
      (map_intCast _ _).symm
    have e2 : (((t₀ : ℕ) : ℤ)
          : BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})
        * (((4 * BSD_pointXrat_Q P).den : ℕ)
          : BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})
        = (Ideal.Quotient.mk _)
          ((((t₀ : ℕ) : ℤ) : BSD_SchaeferOL_Q)
            * (((4 * BSD_pointXrat_Q P).den : ℕ)
              : BSD_SchaeferOL_Q)) := by
      have h1 : (((t₀ : ℕ) : ℤ)
            : BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})
          = (Ideal.Quotient.mk _) (((t₀ : ℕ) : ℤ)
            : BSD_SchaeferOL_Q) := (map_intCast _ _).symm
      have h2 : (((4 * BSD_pointXrat_Q P).den : ℕ)
            : BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})
          = (Ideal.Quotient.mk _)
            (((4 * BSD_pointXrat_Q P).den : ℕ)
              : BSD_SchaeferOL_Q) := (map_natCast _ _).symm
      rw [h1, h2, ← map_mul]
    rw [e1, e2, Ideal.Quotient.eq]
    have e3 : ((k : ℤ) : BSD_SchaeferOL_Q)
        - (((t₀ : ℕ) : ℤ) : BSD_SchaeferOL_Q)
          * (((4 * BSD_pointXrat_Q P).den : ℕ)
            : BSD_SchaeferOL_Q)
        = ((k - ((t₀ : ℕ) : ℤ)
            * ((4 * BSD_pointXrat_Q P).den : ℤ) : ℤ)
          : BSD_SchaeferOL_Q) := by
      push_cast
      ring
    rw [e3, BSD_intCast_mem_iff_Q, BSD_primeBelow_pi13bO_Q,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd
        (k - ((t₀ : ℕ) : ℤ)
          * ((4 * BSD_pointXrat_Q P).den : ℤ)) 13]
    push_cast
    rw [ht₀13, mul_assoc, inv_mul_cancel₀ hn13'', mul_one,
      sub_self]
  obtain ⟨z, hz⟩ := BSD_caseB_norm_sq_Q P hP hn13 hk hkA hkt'
  rw [Int.cast_natCast] at hz
  have hgood := BSD_zmod13_sq_aux_Q _ z hz
  have hgoodN : t₀ = 0 ∨ t₀ = 1 ∨ t₀ = 2 ∨ t₀ = 4 ∨ t₀ = 6
      ∨ t₀ = 7 ∨ t₀ = 8 := by
    rcases hgood with h | h | h | h | h | h | h
    · exact Or.inl (by
        have hv := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt ht0lt,
          ZMod.val_natCast_of_lt (by norm_num)] at hv)
    · exact Or.inr (Or.inl (by
        have hv := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt ht0lt,
          ZMod.val_natCast_of_lt (by norm_num)] at hv))
    · exact Or.inr (Or.inr (Or.inl (by
        have hv := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt ht0lt,
          ZMod.val_natCast_of_lt (by norm_num)] at hv)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by
        have hv := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt ht0lt,
          ZMod.val_natCast_of_lt (by norm_num)] at hv))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
        have hv := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt ht0lt,
          ZMod.val_natCast_of_lt (by norm_num)] at hv)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
        have hv := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt ht0lt,
          ZMod.val_natCast_of_lt (by norm_num)] at hv))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (by
        have hv := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt ht0lt,
          ZMod.val_natCast_of_lt (by norm_num)] at hv))))))
  have hcert : ((t₀ : ℕ) : ℤ) = 0 ∨ ((t₀ : ℕ) : ℤ) = 1
      ∨ ((t₀ : ℕ) : ℤ) = 2 ∨ ((t₀ : ℕ) : ℤ) = 4
      ∨ ((t₀ : ℕ) : ℤ) = 6 ∨ ((t₀ : ℕ) : ℤ) = 7
      ∨ ((t₀ : ℕ) : ℤ) = 8 := by
    rcases hgoodN with h | h | h | h | h | h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (Or.inl (by exact_mod_cast h))
    · exact Or.inr (Or.inr (Or.inl (by exact_mod_cast h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (by exact_mod_cast h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (by exact_mod_cast h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (by exact_mod_cast h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (by exact_mod_cast h))))))
  obtain ⟨σ, Q, hσ⟩ := BSD_cert13b_sq_Q ((t₀ : ℕ) : ℤ) hcert
  have hmk0 : (Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi13bO_Q}))
        BSD_SchaeferPi13bO_Q = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton_self _)
  have hSq1 : IsSquare (1
      - (Ideal.Quotient.mk _) BSD_SchaeferPi13aO_Q
        * (((t₀ : ℕ) : ℤ) : BSD_SchaeferOL_Q
          ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})) :=
    ⟨(Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13bO_Q})) σ,
      by
      have h := congrArg
        (Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13bO_Q})) hσ
      rw [map_pow] at h
      have h2 : (Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi13bO_Q}))
          (1 - BSD_SchaeferPi13aO_Q
            * (((t₀ : ℕ) : ℤ) : BSD_SchaeferOL_Q)
            + BSD_SchaeferPi13bO_Q * Q)
          = 1 - (Ideal.Quotient.mk _)
              BSD_SchaeferPi13aO_Q
            * (((t₀ : ℕ) : ℤ) : BSD_SchaeferOL_Q
              ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) := by
        simp only [map_add, map_sub, map_mul, map_one,
          map_intCast, hmk0, mul_zero, zero_mul, add_zero]
      rw [h2, pow_two] at h
      exact h.symm⟩
  have hmk : (Ideal.Quotient.mk _)
      (upNum * ((4 * BSD_pointXrat_Q P).den
        : BSD_SchaeferOL_Q))
      = (((4 * BSD_pointXrat_Q P).den : ℕ)
          : BSD_SchaeferOL_Q
            ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) ^ 2
        * (1 - (Ideal.Quotient.mk _)
            BSD_SchaeferPi13aO_Q
          * (((t₀ : ℕ) : ℤ) : BSD_SchaeferOL_Q
            ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})) := by
    rw [map_mul, hupNum]
    simp only [map_sub, map_mul, map_natCast, map_intCast]
    rw [hkq]
    ring
  rw [hmk]
  exact IsSquare.mul
    ⟨(((4 * BSD_pointXrat_Q P).den : ℕ)
      : BSD_SchaeferOL_Q
        ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}),
      (pow_two _)⟩ hSq1

/-- The norm of `NumO` as an explicit cubic in `(A, n)`,
    in `ℤ`. -/
theorem BSD_norm_NumO_polyZ_Q (P : BSD_kummerDomain_Q ⊤) :
    Algebra.norm ℤ (BSD_SchaeferNumO_Q P)
    = ((4 * BSD_pointXrat_Q P).num) ^ 3
      - 4 * ((4 * BSD_pointXrat_Q P).num) ^ 2
        * ((4 * BSD_pointXrat_Q P).den : ℤ)
      - 16 * ((4 * BSD_pointXrat_Q P).num)
        * ((4 * BSD_pointXrat_Q P).den : ℤ) ^ 2
      - 112 * ((4 * BSD_pointXrat_Q P).den : ℤ) ^ 3 := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [BSD_norm_NumO_poly_Q]

/-- Finite check in `ZMod 13`: `8t² + t + 1` never
    vanishes. -/
theorem BSD_zmod13_quad_ne_zero_Q : ∀ t : ZMod 13,
    8 * t ^ 2 + t + 1 ≠ 0 := by
  decide

/-- If `NumO` is a unit at `𝔭₁₃ᵦ`, its factorization there
    vanishes. -/
theorem BSD_factorization_NumO_pi13bO_eq_zero_Q
    (P : BSD_kummerDomain_Q ⊤)
    (hmk : (Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13bO_Q}))
      (BSD_SchaeferNumO_Q P) ≠ 0) :
    factorization (Ideal.span {BSD_SchaeferNumO_Q P})
      (Ideal.span {BSD_SchaeferPi13bO_Q}) = 0 := by
  by_contra hne
  obtain ⟨hdvd, -⟩ := BSD_dvd_of_factorization_pos_Q
    (I := Ideal.span {BSD_SchaeferNumO_Q P})
    (𝔭 := Ideal.span {BSD_SchaeferPi13bO_Q})
    (fun h => BSD_SchaeferNumO_ne_zero_Q P
      (Ideal.span_singleton_eq_bot.mp h)) hne
  exact hmk (Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.dvd_span_singleton.mp hdvd))

/-- The residue of the case-`B` integer `U` in `ZMod 13`. -/
theorem BSD_caseB_U_cast_Q (P : BSD_kummerDomain_Q ⊤)
    {k : ℤ} {t₀ : ℕ}
    (hk : (4 * BSD_pointXrat_Q P).num
      - 3 * ((4 * BSD_pointXrat_Q P).den : ℤ) = 13 * k)
    (hkt : (k : ZMod 13) = ((t₀ : ℕ) : ZMod 13)
      * (((4 * BSD_pointXrat_Q P).den : ℕ) : ZMod 13)) :
    ((((4 * BSD_pointXrat_Q P).num
        - 11 * ((4 * BSD_pointXrat_Q P).den : ℤ)) * k ^ 2
      - ((4 * BSD_pointXrat_Q P).den : ℤ) ^ 3
      - ((4 * BSD_pointXrat_Q P).den : ℤ) ^ 2 * k
      + 13 * ((4 * BSD_pointXrat_Q P).den : ℤ) * k ^ 2 : ℤ)
      : ZMod 13)
    = -(((4 * BSD_pointXrat_Q P).den : ℕ) : ZMod 13) ^ 3
      * (8 * ((t₀ : ℕ) : ZMod 13) ^ 2 + ((t₀ : ℕ) : ZMod 13)
        + 1) := by
  have h13z : (13 : ZMod 13) = 0 := ZMod.natCast_self 13
  have hA13 : (((4 * BSD_pointXrat_Q P).num : ℤ) : ZMod 13)
      = 3 * (((4 * BSD_pointXrat_Q P).den : ℕ) : ZMod 13) := by
    have h := congrArg (fun x : ℤ => (x : ZMod 13)) hk
    push_cast at h
    rw [h13z, zero_mul] at h
    linear_combination h
  push_cast
  rw [hA13, hkt, h13z]
  ring

/-- Case `A` at `𝔭₁₃ᵦ` (`13 ∤ n`, `13 ∤ A - 3n`): the
    divided equation's unit part at `𝔭₁₃ᵦ` is a square in
    `𝓞 ⧸ 𝔭₁₃ᵦ`. -/
theorem BSD_isSquare_upNum_upDen_caseA_Q
    (P : BSD_kummerDomain_Q ⊤) (hP : P ≠ 0)
    {upNum : BSD_SchaeferOL_Q}
    (hn13 : ¬ (13 ∣ (4 * BSD_pointXrat_Q P).den))
    (hA13 : ¬ (13 : ℤ) ∣ ((4 * BSD_pointXrat_Q P).num
      - 3 * ((4 * BSD_pointXrat_Q P).den : ℤ)))
    (hup : BSD_SchaeferPi13bO_Q
        ^ (factorization (Ideal.span {BSD_SchaeferNumO_Q P})
            (Ideal.span {BSD_SchaeferPi13bO_Q})) * upNum
      = BSD_SchaeferNumO_Q P) :
    IsSquare ((Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi13bO_Q}))
      (upNum * ((-1)
          ^ (Nat.factorization (4 * BSD_pointXrat_Q P).den 13)
        * BSD_SchaeferPi13aO_Q
          ^ (Nat.factorization (4 * BSD_pointXrat_Q P).den 13)
        * (((4 * BSD_pointXrat_Q P).den
            / 13 ^ (Nat.factorization
              (4 * BSD_pointXrat_Q P).den 13) : ℕ)
          : BSD_SchaeferOL_Q)))) := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  haveI : (Ideal.span {BSD_SchaeferPi13bO_Q}).IsMaximal :=
    BSD_SchaeferPi13bO_prime_Q.isMaximal
      (fun h => BSD_SchaeferPi13bO_ne_zero_Q
        (Ideal.span_singleton_eq_bot.mp h))
  have hmkne : (Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi13bO_Q}))
      (BSD_SchaeferNumO_Q P) ≠ 0 := by
    rw [BSD_mk_pi13bO_NumO_Q]
    intro h
    apply hA13
    have hmem : (((4 * BSD_pointXrat_Q P).num
        - 3 * ((4 * BSD_pointXrat_Q P).den : ℤ) : ℤ)
        : BSD_SchaeferOL_Q)
        ∈ Ideal.span {BSD_SchaeferPi13bO_Q} := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_intCast]
      exact h
    rwa [BSD_intCast_mem_iff_Q, BSD_primeBelow_pi13bO_Q] at hmem
  have hα : factorization (Ideal.span {BSD_SchaeferNumO_Q P})
      (Ideal.span {BSD_SchaeferPi13bO_Q}) = 0 :=
    BSD_factorization_NumO_pi13bO_eq_zero_Q P hmkne
  rw [hα, pow_zero, one_mul] at hup
  have hs0 : Nat.factorization (4 * BSD_pointXrat_Q P).den 13
      = 0 := Nat.factorization_eq_zero_of_not_dvd hn13
  have hupDen : ((-1)
        ^ (Nat.factorization (4 * BSD_pointXrat_Q P).den 13)
      * BSD_SchaeferPi13aO_Q
        ^ (Nat.factorization (4 * BSD_pointXrat_Q P).den 13)
      * (((4 * BSD_pointXrat_Q P).den
          / 13 ^ (Nat.factorization
            (4 * BSD_pointXrat_Q P).den 13) : ℕ)
        : BSD_SchaeferOL_Q))
      = ((4 * BSD_pointXrat_Q P).den : BSD_SchaeferOL_Q) := by
    rw [hs0]
    simp
  rw [hupDen, hup]
  have hne1 : (((4 * BSD_pointXrat_Q P).num
      - 3 * ((4 * BSD_pointXrat_Q P).den : ℤ) : ℤ) : ZMod 13)
      ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hne2 : (((4 * BSD_pointXrat_Q P).den : ℤ) : ZMod 13)
      ≠ 0 := by
    intro h
    apply hn13
    rw [← Int.cast_natCast] at h
    exact Int.natCast_dvd_natCast.mp
      ((ZMod.intCast_zmod_eq_zero_iff_dvd
        (((4 * BSD_pointXrat_Q P).den : ℕ) : ℤ) 13).mp h)
  have hprod : ¬ (13 : ℤ) ∣ ((4 * BSD_pointXrat_Q P).num
      - 3 * ((4 * BSD_pointXrat_Q P).den : ℤ))
      * ((4 * BSD_pointXrat_Q P).den : ℤ) := by
    intro hdvd
    have h0 : ((((4 * BSD_pointXrat_Q P).num
        - 3 * ((4 * BSD_pointXrat_Q P).den : ℤ))
        * ((4 * BSD_pointXrat_Q P).den : ℤ) : ℤ) : ZMod 13)
        = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mpr
        (by exact_mod_cast hdvd)
    push_cast at h0
    have hne1' : (((4 * BSD_pointXrat_Q P).num : ℤ) : ZMod 13)
        - 3 * (((4 * BSD_pointXrat_Q P).den : ℕ) : ZMod 13)
        ≠ 0 := by
      have h := hne1
      push_cast at h
      exact h
    have hne2' : (((4 * BSD_pointXrat_Q P).den : ℕ) : ZMod 13)
        ≠ 0 := by
      rw [← Int.cast_natCast]
      exact hne2
    exact (mul_ne_zero hne1' hne2') h0
  have hmk : (Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi13bO_Q}))
      (BSD_SchaeferNumO_Q P
        * ((4 * BSD_pointXrat_Q P).den : BSD_SchaeferOL_Q))
      = ((((4 * BSD_pointXrat_Q P).num
          - 3 * ((4 * BSD_pointXrat_Q P).den : ℤ))
          * ((4 * BSD_pointXrat_Q P).den : ℤ) : ℤ)
          : BSD_SchaeferOL_Q ⧸ Ideal.span
            {BSD_SchaeferPi13bO_Q}) := by
    rw [map_mul, map_natCast, BSD_mk_pi13bO_NumO_Q,
      (Int.cast_natCast
        (R := BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})
        (4 * BSD_pointXrat_Q P).den).symm, ← Int.cast_mul]
  rw [hmk]
  exact BSD_isSquare_intCast_pi13bO_Q hprod

/-- Case `C` at `𝔭₁₃ᵦ` (`13 ∣ n`): the divided equation's
    unit part at `𝔭₁₃ᵦ` is a square in `𝓞 ⧸ 𝔭₁₃ᵦ`. -/
theorem BSD_isSquare_upNum_upDen_caseC_Q
    (P : BSD_kummerDomain_Q ⊤) (hP : P ≠ 0)
    {upNum : BSD_SchaeferOL_Q}
    (hn13 : 13 ∣ (4 * BSD_pointXrat_Q P).den)
    (hup : BSD_SchaeferPi13bO_Q
        ^ (factorization (Ideal.span {BSD_SchaeferNumO_Q P})
            (Ideal.span {BSD_SchaeferPi13bO_Q})) * upNum
      = BSD_SchaeferNumO_Q P) :
    IsSquare ((Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi13bO_Q}))
      (upNum * ((-1)
          ^ (Nat.factorization (4 * BSD_pointXrat_Q P).den 13)
        * BSD_SchaeferPi13aO_Q
          ^ (Nat.factorization (4 * BSD_pointXrat_Q P).den 13)
        * (((4 * BSD_pointXrat_Q P).den
            / 13 ^ (Nat.factorization
              (4 * BSD_pointXrat_Q P).den 13) : ℕ)
          : BSD_SchaeferOL_Q)))) := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  haveI : (Ideal.span {BSD_SchaeferPi13bO_Q}).IsMaximal :=
    BSD_SchaeferPi13bO_prime_Q.isMaximal
      (fun h => BSD_SchaeferPi13bO_ne_zero_Q
        (Ideal.span_singleton_eq_bot.mp h))
  set s : ℕ := Nat.factorization (4 * BSD_pointXrat_Q P).den 13
    with hs
  set n' : ℕ := (4 * BSD_pointXrat_Q P).den / 13 ^ s with hn'
  have hA : ¬ (13 : ℤ) ∣ (4 * BSD_pointXrat_Q P).num := by
    intro hdvd
    obtain ⟨c, hc⟩ := hdvd
    have h13num : 13 ∣ (4 * BSD_pointXrat_Q P).num.natAbs :=
      ⟨c.natAbs, by rw [hc, Int.natAbs_mul]; rfl⟩
    have hgcdeq : Nat.gcd (4 * BSD_pointXrat_Q P).num.natAbs
        (4 * BSD_pointXrat_Q P).den = 1 := Rat.reduced _
    have hdvd2 := Nat.dvd_gcd h13num hn13
    rw [hgcdeq] at hdvd2
    norm_num at hdvd2
  have hmkne : (Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi13bO_Q}))
      (BSD_SchaeferNumO_Q P) ≠ 0 := by
    rw [BSD_mk_pi13bO_NumO_Q]
    intro h
    have hmem : (((4 * BSD_pointXrat_Q P).num
        - 3 * ((4 * BSD_pointXrat_Q P).den : ℤ) : ℤ)
        : BSD_SchaeferOL_Q)
        ∈ Ideal.span {BSD_SchaeferPi13bO_Q} := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_intCast]
      exact h
    rw [BSD_intCast_mem_iff_Q, BSD_primeBelow_pi13bO_Q] at hmem
    have h := hmem
    apply hA
    have h13n : (13 : ℤ)
        ∣ ((4 * BSD_pointXrat_Q P).den : ℤ) :=
      Int.natCast_dvd_natCast.mpr hn13
    have hsum : (4 * BSD_pointXrat_Q P).num
        = ((4 * BSD_pointXrat_Q P).num
          - 3 * ((4 * BSD_pointXrat_Q P).den : ℤ))
          + 3 * ((4 * BSD_pointXrat_Q P).den : ℤ) := by ring
    rw [hsum]
    exact dvd_add h (dvd_mul_of_dvd_right h13n 3)
  have hα : factorization (Ideal.span {BSD_SchaeferNumO_Q P})
      (Ideal.span {BSD_SchaeferPi13bO_Q}) = 0 :=
    BSD_factorization_NumO_pi13bO_eq_zero_Q P hmkne
  rw [hα, pow_zero, one_mul] at hup
  have hNz : ((Algebra.norm ℤ (BSD_SchaeferNumO_Q P) : ℤ)
      : ZMod 13) ≠ 0 := by
    have hA' : (((4 * BSD_pointXrat_Q P).num : ℤ) : ZMod 13)
        ≠ 0 := by
      rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hn'' : (((4 * BSD_pointXrat_Q P).den : ℕ) : ZMod 13)
        = 0 := by
      rw [← Int.cast_natCast]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mpr
        (Int.natCast_dvd_natCast.mpr hn13)
    have hcast : ((Algebra.norm ℤ (BSD_SchaeferNumO_Q P) : ℤ)
        : ZMod 13)
        = (((4 * BSD_pointXrat_Q P).num : ℤ) : ZMod 13) ^ 3 := by
      rw [BSD_norm_NumO_polyZ_Q]
      push_cast
      rw [hn'']
      ring
    rw [hcast]
    exact pow_ne_zero 3 hA'
  have hfact13a : factorization
      (Ideal.span {BSD_SchaeferNumO_Q P})
      (Ideal.span {BSD_SchaeferPi13aO_Q}) = 0 := by
    have hN : (Nat.factorization
        (Algebra.norm ℤ (BSD_SchaeferNumO_Q P)).natAbs) 13
        = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hdvd
      have h0 : (((Algebra.norm ℤ (BSD_SchaeferNumO_Q P)).natAbs
          : ℤ) : ZMod 13) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mpr
          (Int.natCast_dvd_natCast.mpr hdvd)
      have habs : (((Algebra.norm ℤ
            (BSD_SchaeferNumO_Q P)).natAbs : ℤ) : ZMod 13)
          = ((Algebra.norm ℤ (BSD_SchaeferNumO_Q P) : ℤ)
            : ZMod 13)
          ∨ (((Algebra.norm ℤ (BSD_SchaeferNumO_Q P)).natAbs
              : ℤ) : ZMod 13)
            = -((Algebra.norm ℤ (BSD_SchaeferNumO_Q P) : ℤ)
              : ZMod 13) := by
        have h2 : ((|(Algebra.norm ℤ (BSD_SchaeferNumO_Q P))|
            : ℤ) : ZMod 13)
            = (((Algebra.norm ℤ (BSD_SchaeferNumO_Q P)).natAbs
              : ℤ) : ZMod 13) := by
          rw [Int.abs_eq_natAbs]
        rcases abs_cases
            (Algebra.norm ℤ (BSD_SchaeferNumO_Q P))
          with ⟨h3, -⟩ | ⟨h3, -⟩
        · exact Or.inl (by rw [← h2, h3])
        · exact Or.inr (by rw [← h2, h3, Int.cast_neg])
      rcases habs with h1 | h1
      · rw [h1] at h0
        exact hNz h0
      · rw [h1] at h0
        exact hNz (neg_eq_zero.mp h0)
    have htot := BSD_norm_factorization_thirteen_Q _
      (BSD_SchaeferNumO_ne_zero_Q P)
    rw [hN] at htot
    exact (Nat.add_eq_zero_iff.mp htot.symm).1
  obtain ⟨t, ht⟩ : Even s := by
    have hev := BSD_even_NumDen_pi13aO_Q P hP
    rw [BSD_SchaeferDenO_factorization_pi13aO_Q, hfact13a,
      ← hs] at hev
    have hev2 : Even (s : ℤ) := by
      have hev' : Even (-(s : ℤ)) := by simpa using hev
      simpa using hev'.neg
    obtain ⟨u, hu⟩ := hev2
    refine ⟨u.natAbs, ?_⟩
    have hu0 : 0 ≤ u := by
      have hnn : (0 : ℤ) ≤ (s : ℤ) := Int.natCast_nonneg s
      omega
    rw [← Int.natAbs_of_nonneg hu0] at hu
    exact_mod_cast hu
  have hn'dvd : ¬ (13 : ℤ) ∣ (n' : ℤ) := by
    have h := Nat.not_dvd_ordCompl (by norm_num : Nat.Prime 13)
      (4 * BSD_pointXrat_Q P).den_nz
    rw [← hs, ← hn'] at h
    intro hdvd
    apply h
    exact_mod_cast hdvd
  have hprod : ¬ (13 : ℤ) ∣ (4 * BSD_pointXrat_Q P).num
      * (n' : ℤ) := by
    intro hdvd
    have h0 : (((4 * BSD_pointXrat_Q P).num * (n' : ℤ) : ℤ)
        : ZMod 13) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mpr
        (by exact_mod_cast hdvd)
    push_cast at h0
    have hA' : (((4 * BSD_pointXrat_Q P).num : ℤ) : ZMod 13)
        ≠ 0 := by
      rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hn'' : ((n' : ℤ) : ZMod 13) ≠ 0 := by
      rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact (mul_ne_zero hA' hn'') h0
  have hmkDen : (Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi13bO_Q}))
      ((-1) ^ s * BSD_SchaeferPi13aO_Q ^ s * (n' : BSD_SchaeferOL_Q))
      = ((n' : BSD_SchaeferOL_Q
          ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}))
        * ((Ideal.Quotient.mk
            (Ideal.span {BSD_SchaeferPi13bO_Q}))
            BSD_SchaeferPi13aO_Q ^ t
          * (Ideal.Quotient.mk
              (Ideal.span {BSD_SchaeferPi13bO_Q}))
              BSD_SchaeferPi13aO_Q ^ t) := by
    rw [map_mul, map_mul, map_pow, map_pow, map_natCast,
      map_neg, map_one, ht,
      Even.neg_one_pow (show Even (t + t) from ⟨t, rfl⟩),
      pow_add]
    ring
  rw [hup]
  have hmk : (Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi13bO_Q}))
      (BSD_SchaeferNumO_Q P
        * ((-1) ^ s * BSD_SchaeferPi13aO_Q ^ s
          * (n' : BSD_SchaeferOL_Q)))
      = (((4 * BSD_pointXrat_Q P).num * (n' : ℤ) : ℤ)
          : BSD_SchaeferOL_Q ⧸ Ideal.span
            {BSD_SchaeferPi13bO_Q})
        * ((Ideal.Quotient.mk
            (Ideal.span {BSD_SchaeferPi13bO_Q}))
            BSD_SchaeferPi13aO_Q ^ t
          * (Ideal.Quotient.mk
              (Ideal.span {BSD_SchaeferPi13bO_Q}))
              BSD_SchaeferPi13aO_Q ^ t) := by
    rw [map_mul, BSD_mk_pi13bO_NumO_Q, hmkDen]
    have hAeq : (((4 * BSD_pointXrat_Q P).num
        - 3 * ((4 * BSD_pointXrat_Q P).den : ℤ) : ℤ)
        : BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})
        = (((4 * BSD_pointXrat_Q P).num : ℤ)
          : BSD_SchaeferOL_Q ⧸ Ideal.span
            {BSD_SchaeferPi13bO_Q}) := by
      have e1 : (((4 * BSD_pointXrat_Q P).num
          - 3 * ((4 * BSD_pointXrat_Q P).den : ℤ) : ℤ)
          : BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})
          = (Ideal.Quotient.mk _)
            (((4 * BSD_pointXrat_Q P).num
              - 3 * ((4 * BSD_pointXrat_Q P).den : ℤ) : ℤ)
              : BSD_SchaeferOL_Q) := (map_intCast _ _).symm
      have e2 : (((4 * BSD_pointXrat_Q P).num : ℤ)
          : BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})
          = (Ideal.Quotient.mk _)
            (((4 * BSD_pointXrat_Q P).num : ℤ)
              : BSD_SchaeferOL_Q) := (map_intCast _ _).symm
      rw [e1, e2, Ideal.Quotient.eq]
      have e3 : (((4 * BSD_pointXrat_Q P).num
          - 3 * ((4 * BSD_pointXrat_Q P).den : ℤ) : ℤ)
          : BSD_SchaeferOL_Q)
          - (((4 * BSD_pointXrat_Q P).num : ℤ)
            : BSD_SchaeferOL_Q)
          = ((-(3 * ((4 * BSD_pointXrat_Q P).den : ℤ)) : ℤ)
            : BSD_SchaeferOL_Q) := by
        push_cast
        ring
      rw [e3, BSD_intCast_mem_iff_Q, BSD_primeBelow_pi13bO_Q]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right
        (Int.natCast_dvd_natCast.mpr hn13) 3)
    rw [hAeq]
    have e : (((4 * BSD_pointXrat_Q P).num : ℤ)
        : BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})
        * ((n' : BSD_SchaeferOL_Q
          ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}))
        = (((4 * BSD_pointXrat_Q P).num * (n' : ℤ) : ℤ)
          : BSD_SchaeferOL_Q ⧸ Ideal.span
            {BSD_SchaeferPi13bO_Q}) := by
      rw [← Int.cast_natCast
        (R := BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})
        n', ← Int.cast_mul]
    conv_lhs => rw [← mul_assoc, e]
  rw [hmk]
  exact IsSquare.mul (BSD_isSquare_intCast_pi13bO_Q hprod)
    ⟨(Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13bO_Q}))
      BSD_SchaeferPi13aO_Q ^ t, by ring⟩

/-- The assembly at `𝔭₁₃ᵦ`: for a class coming from a
    rational point, `e 1 = 0` and the `𝔭₁₃ᵦ` unit part is
    a square. -/
theorem BSD_e1_and_square_Q (P : BSD_kummerDomain_Q ⊤)
    (hP : P ≠ 0) (e : Fin 7 → ZMod 2)
    (hδ : BSD_SchaeferClassOf_Q (BSD_deltaAlgUnit_Q P)
      = BSD_SchaeferClassOf_Q (BSD_SchaeferW0Unit_Q e)) :
    e 1 = 0 ∧ IsSquare ((Ideal.Quotient.mk
      (Ideal.span {BSD_SchaeferPi13bO_Q}))
      (BSD_SchaeferUPart_Q 6 e)) := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have he : BSD_SchaeferP_Q e
      = BSD_SchaeferClassOf_Q (BSD_deltaAlgUnit_Q P) :=
    (BSD_classOf_W0Unit_Q e).symm.trans hδ.symm
  obtain ⟨hf2, hf11a, hf11b, hf13a⟩ :=
    BSD_SchaeferW0_factorization_vanish_Q P hP e he
  have he2 : e 2 = 0 := by
    have h := BSD_SchaeferFactorization_W0_Q
      BSD_SchaeferFactorization_at_pi2O_Q e
    rw [hf2] at h
    exact (BSD_zmod2_val_eq_zero_Q _).mp h.symm
  have he5 : e 5 = 0 := by
    have h := BSD_SchaeferFactorization_W0_Q
      BSD_SchaeferFactorization_at_pi13aO_Q e
    rw [hf13a] at h
    exact (BSD_zmod2_val_eq_zero_Q _).mp h.symm
  obtain ⟨upNum, a', b', hup, hdiv, hb'⟩ :=
    BSD_bridge_pi13bO_Q P hP e hδ
  have hsqUp : IsSquare ((Ideal.Quotient.mk
      (Ideal.span {BSD_SchaeferPi13bO_Q}))
      (upNum * ((-1)
          ^ (Nat.factorization (4 * BSD_pointXrat_Q P).den 13)
        * BSD_SchaeferPi13aO_Q
          ^ (Nat.factorization (4 * BSD_pointXrat_Q P).den 13)
        * (((4 * BSD_pointXrat_Q P).den
            / 13 ^ (Nat.factorization
              (4 * BSD_pointXrat_Q P).den 13) : ℕ)
          : BSD_SchaeferOL_Q)))) := by
    by_cases hn13 : 13 ∣ (4 * BSD_pointXrat_Q P).den
    · exact BSD_isSquare_upNum_upDen_caseC_Q P hP hn13 hup
    · by_cases hA13 : (13 : ℤ) ∣ ((4 * BSD_pointXrat_Q P).num
          - 3 * ((4 * BSD_pointXrat_Q P).den : ℤ))
      · have hα1 : factorization
            (Ideal.span {BSD_SchaeferNumO_Q P})
            (Ideal.span {BSD_SchaeferPi13bO_Q}) = 1 := by
          obtain ⟨k, hk⟩ := hA13
          have hkA : (4 * BSD_pointXrat_Q P).num
              = 3 * ((4 * BSD_pointXrat_Q P).den : ℤ)
                + 13 * k := by
            linarith
          have hmemZ : (((4 * BSD_pointXrat_Q P).num
              - 3 * ((4 * BSD_pointXrat_Q P).den : ℤ) : ℤ)
              : BSD_SchaeferOL_Q)
              ∈ Ideal.span {BSD_SchaeferPi13bO_Q} := by
            rw [BSD_intCast_mem_iff_Q, BSD_primeBelow_pi13bO_Q]
            exact ⟨k, hk⟩
          have hmem : BSD_SchaeferNumO_Q P
              ∈ Ideal.span {BSD_SchaeferPi13bO_Q} := by
            have e : (((4 * BSD_pointXrat_Q P).num
                - 3 * ((4 * BSD_pointXrat_Q P).den : ℤ) : ℤ)
                : BSD_SchaeferOL_Q ⧸ Ideal.span
                  {BSD_SchaeferPi13bO_Q})
                = (Ideal.Quotient.mk
                  (Ideal.span {BSD_SchaeferPi13bO_Q}))
                  (((4 * BSD_pointXrat_Q P).num
                    - 3 * ((4 * BSD_pointXrat_Q P).den : ℤ)
                    : ℤ) : BSD_SchaeferOL_Q) :=
              (map_intCast _ _).symm
            have h0 : (Ideal.Quotient.mk
                (Ideal.span {BSD_SchaeferPi13bO_Q}))
                (BSD_SchaeferNumO_Q P) = 0 := by
              rw [BSD_mk_pi13bO_NumO_Q]
              exact Ideal.Quotient.eq_zero_iff_mem.mpr hmemZ
            exact Ideal.Quotient.eq_zero_iff_mem.mp h0
          have hαge : 1 ≤ factorization
              (Ideal.span {BSD_SchaeferNumO_Q P})
              (Ideal.span {BSD_SchaeferPi13bO_Q}) :=
            Nat.pos_of_ne_zero
              (BSD_factorization_pos_of_dvd_Q
                (fun h => BSD_SchaeferNumO_ne_zero_Q P
                  (Ideal.span_singleton_eq_bot.mp h))
                BSD_SchaeferPi13bO_irreducible_Q
                (Ideal.dvd_span_singleton.mpr hmem))
          have hn13'' : (((4 * BSD_pointXrat_Q P).den : ℕ)
              : ZMod 13) ≠ 0 := by
            intro h
            apply hn13
            rw [← Int.cast_natCast] at h
            exact Int.natCast_dvd_natCast.mp
              ((ZMod.intCast_zmod_eq_zero_iff_dvd
                (((4 * BSD_pointXrat_Q P).den : ℕ) : ℤ)
                13).mp h)
          set t₀ : ℕ := ((k : ZMod 13)
            * (((4 * BSD_pointXrat_Q P).den : ℕ)
              : ZMod 13)⁻¹).val with ht₀def
          have ht₀13 : ((t₀ : ℕ) : ZMod 13) = (k : ZMod 13)
              * (((4 * BSD_pointXrat_Q P).den : ℕ)
                : ZMod 13)⁻¹ := by
            rw [ht₀def, ZMod.natCast_val, ZMod.cast_id]
          have hkt : (k : ZMod 13) = ((t₀ : ℕ) : ZMod 13)
              * (((4 * BSD_pointXrat_Q P).den : ℕ)
                : ZMod 13) := by
            rw [ht₀13, mul_assoc, inv_mul_cancel₀ hn13'',
              mul_one]
          have hUne : ((((4 * BSD_pointXrat_Q P).num - 11 * ((4 * BSD_pointXrat_Q P).den : ℤ)) * k ^ 2 - ((4 * BSD_pointXrat_Q P).den : ℤ) ^ 3 - ((4 * BSD_pointXrat_Q P).den : ℤ) ^ 2 * k + 13 * ((4 * BSD_pointXrat_Q P).den : ℤ) * k ^ 2 : ℤ) : ZMod 13) ≠ 0 := by
            rw [BSD_caseB_U_cast_Q P hk hkt]
            exact mul_ne_zero
              (neg_ne_zero.mpr (pow_ne_zero 3 hn13''))
              (BSD_zmod13_quad_ne_zero_Q _)
          have hU0 : (((4 * BSD_pointXrat_Q P).num - 11 * ((4 * BSD_pointXrat_Q P).den : ℤ)) * k ^ 2 - ((4 * BSD_pointXrat_Q P).den : ℤ) ^ 3 - ((4 * BSD_pointXrat_Q P).den : ℤ) ^ 2 * k + 13 * ((4 * BSD_pointXrat_Q P).den : ℤ) * k ^ 2 : ℤ) ≠ 0 := by
            intro hU
            apply hUne
            rw [hU]
            simp
          have hv2 : (Nat.factorization
              (Algebra.norm ℤ (BSD_SchaeferNumO_Q P)).natAbs)
              13 = 2 := by
            have hN := BSD_norm_NumO_caseB_Q P hkA
            have habs : (Algebra.norm ℤ
                (BSD_SchaeferNumO_Q P)).natAbs
                = 169 * (((4 * BSD_pointXrat_Q P).num - 11 * ((4 * BSD_pointXrat_Q P).den : ℤ)) * k ^ 2 - ((4 * BSD_pointXrat_Q P).den : ℤ) ^ 3 - ((4 * BSD_pointXrat_Q P).den : ℤ) ^ 2 * k + 13 * ((4 * BSD_pointXrat_Q P).den : ℤ) * k ^ 2).natAbs := by
              rw [hN, Int.natAbs_mul]
              norm_num
            have hfact : (Nat.factorization
                (169 * (((4 * BSD_pointXrat_Q P).num - 11 * ((4 * BSD_pointXrat_Q P).den : ℤ)) * k ^ 2 - ((4 * BSD_pointXrat_Q P).den : ℤ) ^ 3 - ((4 * BSD_pointXrat_Q P).den : ℤ) ^ 2 * k + 13 * ((4 * BSD_pointXrat_Q P).den : ℤ) * k ^ 2).natAbs)) 13
                = (Nat.factorization 169) 13
                  + (Nat.factorization (((4 * BSD_pointXrat_Q P).num - 11 * ((4 * BSD_pointXrat_Q P).den : ℤ)) * k ^ 2 - ((4 * BSD_pointXrat_Q P).den : ℤ) ^ 3 - ((4 * BSD_pointXrat_Q P).den : ℤ) ^ 2 * k + 13 * ((4 * BSD_pointXrat_Q P).den : ℤ) * k ^ 2).natAbs) 13 := by
              have h := Nat.factorization_mul
                (show (169 : ℕ) ≠ 0 by norm_num)
                (Int.natAbs_ne_zero.mpr hU0)
              rw [h, Finsupp.add_apply]
            have h169 : (Nat.factorization 169) 13 = 2 := by
              rw [show (169 : ℕ) = 13 ^ 2 by norm_num,
                Nat.factorization_pow,
                (by norm_num : Nat.Prime 13).factorization,
                Finsupp.smul_apply, Finsupp.single_eq_same,
                smul_eq_mul, mul_one]
            have hUf : (Nat.factorization (((4 * BSD_pointXrat_Q P).num - 11 * ((4 * BSD_pointXrat_Q P).den : ℤ)) * k ^ 2 - ((4 * BSD_pointXrat_Q P).den : ℤ) ^ 3 - ((4 * BSD_pointXrat_Q P).den : ℤ) ^ 2 * k + 13 * ((4 * BSD_pointXrat_Q P).den : ℤ) * k ^ 2).natAbs) 13 = 0 := by
              apply Nat.factorization_eq_zero_of_not_dvd
              intro hdvd
              have h0 : (((((4 * BSD_pointXrat_Q P).num - 11 * ((4 * BSD_pointXrat_Q P).den : ℤ)) * k ^ 2 - ((4 * BSD_pointXrat_Q P).den : ℤ) ^ 3 - ((4 * BSD_pointXrat_Q P).den : ℤ) ^ 2 * k + 13 * ((4 * BSD_pointXrat_Q P).den : ℤ) * k ^ 2).natAbs : ℤ) : ZMod 13) = 0 :=
                (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mpr
                  (Int.natCast_dvd_natCast.mpr hdvd)
              have habs2 : (((((4 * BSD_pointXrat_Q P).num - 11 * ((4 * BSD_pointXrat_Q P).den : ℤ)) * k ^ 2 - ((4 * BSD_pointXrat_Q P).den : ℤ) ^ 3 - ((4 * BSD_pointXrat_Q P).den : ℤ) ^ 2 * k + 13 * ((4 * BSD_pointXrat_Q P).den : ℤ) * k ^ 2).natAbs : ℤ) : ZMod 13) = ((((4 * BSD_pointXrat_Q P).num - 11 * ((4 * BSD_pointXrat_Q P).den : ℤ)) * k ^ 2 - ((4 * BSD_pointXrat_Q P).den : ℤ) ^ 3 - ((4 * BSD_pointXrat_Q P).den : ℤ) ^ 2 * k + 13 * ((4 * BSD_pointXrat_Q P).den : ℤ) * k ^ 2 : ℤ) : ZMod 13)
                  ∨ (((((4 * BSD_pointXrat_Q P).num - 11 * ((4 * BSD_pointXrat_Q P).den : ℤ)) * k ^ 2 - ((4 * BSD_pointXrat_Q P).den : ℤ) ^ 3 - ((4 * BSD_pointXrat_Q P).den : ℤ) ^ 2 * k + 13 * ((4 * BSD_pointXrat_Q P).den : ℤ) * k ^ 2).natAbs : ℤ) : ZMod 13) = -((((4 * BSD_pointXrat_Q P).num - 11 * ((4 * BSD_pointXrat_Q P).den : ℤ)) * k ^ 2 - ((4 * BSD_pointXrat_Q P).den : ℤ) ^ 3 - ((4 * BSD_pointXrat_Q P).den : ℤ) ^ 2 * k + 13 * ((4 * BSD_pointXrat_Q P).den : ℤ) * k ^ 2 : ℤ) : ZMod 13) := by
                have h2 : ((|((4 * BSD_pointXrat_Q P).num - 11 * ((4 * BSD_pointXrat_Q P).den : ℤ)) * k ^ 2 - ((4 * BSD_pointXrat_Q P).den : ℤ) ^ 3 - ((4 * BSD_pointXrat_Q P).den : ℤ) ^ 2 * k + 13 * ((4 * BSD_pointXrat_Q P).den : ℤ) * k ^ 2| : ℤ) : ZMod 13)
                    = (((((4 * BSD_pointXrat_Q P).num - 11 * ((4 * BSD_pointXrat_Q P).den : ℤ)) * k ^ 2 - ((4 * BSD_pointXrat_Q P).den : ℤ) ^ 3 - ((4 * BSD_pointXrat_Q P).den : ℤ) ^ 2 * k + 13 * ((4 * BSD_pointXrat_Q P).den : ℤ) * k ^ 2).natAbs : ℤ) : ZMod 13) := by
                  rw [Int.abs_eq_natAbs]
                rcases abs_cases (((4 * BSD_pointXrat_Q P).num - 11 * ((4 * BSD_pointXrat_Q P).den : ℤ)) * k ^ 2 - ((4 * BSD_pointXrat_Q P).den : ℤ) ^ 3 - ((4 * BSD_pointXrat_Q P).den : ℤ) ^ 2 * k + 13 * ((4 * BSD_pointXrat_Q P).den : ℤ) * k ^ 2) with ⟨h3, -⟩ | ⟨h3, -⟩
                · exact Or.inl (by rw [← h2, h3])
                · exact Or.inr (by rw [← h2, h3, Int.cast_neg])
              rcases habs2 with h1 | h1
              · rw [h1] at h0
                exact hUne h0
              · rw [h1] at h0
                exact hUne (neg_eq_zero.mp h0)
            rw [habs, hfact, h169, hUf, add_zero]
          have htot := BSD_norm_factorization_thirteen_Q _
            (BSD_SchaeferNumO_ne_zero_Q P)
          rw [hv2] at htot
          omega
        rw [hα1, pow_one] at hup
        exact BSD_isSquare_upNum_upDen_caseB_Q P hP hn13 hA13
          hup
      · exact BSD_isSquare_upNum_upDen_caseA_Q P hP hn13 hA13
          hup
  have hsq : IsSquare ((Ideal.Quotient.mk
      (Ideal.span {BSD_SchaeferPi13bO_Q}))
      (BSD_SchaeferUPart_Q 6 e)) :=
    BSD_isSquare_UPart6_of_square_Q e hdiv hb'
      (BSD_upDen13b_not_mem_Q P) hsqUp
  have hdot : BSD_SchaeferDot_Q ![0, 1, 1, 0, 0, 1, 0] e = 0 :=
    (BSD_SchaeferResidue_pi13bO_Q e).mp hsq
  have hdot' : BSD_SchaeferDot_Q ![0, 1, 1, 0, 0, 1, 0] e
      = e 1 + e 2 + e 5 := by
    simp [BSD_SchaeferDot_Q, Fin.sum_univ_seven]
  rw [hdot', he2, he5] at hdot
  exact ⟨by simpa using hdot, hsq⟩

/-- `e 1 = 0` for a class coming from a rational point. -/
theorem BSD_e1_eq_zero_Q (P : BSD_kummerDomain_Q ⊤)
    (hP : P ≠ 0) (e : Fin 7 → ZMod 2)
    (hδ : BSD_SchaeferClassOf_Q (BSD_deltaAlgUnit_Q P)
      = BSD_SchaeferClassOf_Q (BSD_SchaeferW0Unit_Q e)) :
    e 1 = 0 :=
  (BSD_e1_and_square_Q P hP e hδ).1

/-- The D2 headline: the full local condition at `2`, `11`
    and `13` for a class coming from a rational point. -/
theorem BSD_SchaeferLocalCond_point_Q
    (P : BSD_kummerDomain_Q ⊤) (hP : P ≠ 0)
    (e : Fin 7 → ZMod 2)
    (hδ : BSD_SchaeferClassOf_Q (BSD_deltaAlgUnit_Q P)
      = BSD_SchaeferClassOf_Q (BSD_SchaeferW0Unit_Q e)) :
    (factorization (Ideal.span {BSD_SchaeferW0_Q e})
        (Ideal.span {BSD_SchaeferPi11aO_Q}) = 0
      ∧ IsSquare (Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi11aO_Q})
          (BSD_SchaeferUPart_Q 3 e))
      ∧ factorization (Ideal.span {BSD_SchaeferW0_Q e})
          (Ideal.span {BSD_SchaeferPi11bO_Q}) = 0)
    ∧ (factorization (Ideal.span {BSD_SchaeferW0_Q e})
          (Ideal.span {BSD_SchaeferPi13aO_Q}) = 0
      ∧ IsSquare (Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi13bO_Q})
          (BSD_SchaeferUPart_Q 6 e))
      ∧ (IsSquare (Ideal.Quotient.mk
            (Ideal.span {BSD_SchaeferPi13aO_Q})
            (BSD_SchaeferUPart_Q 5 e)) ↔ e 6 = 0))
    ∧ (factorization (Ideal.span {BSD_SchaeferW0_Q e})
          (Ideal.span {BSD_SchaeferPi2O_Q}) = 0
      ∧ BSD_SchaeferDet2_Q (BSD_SchaeferUPart_Q 2 e) = 0
      ∧ BSD_SchaeferDet56_Q (BSD_SchaeferUPart_Q 2 e) = 0
      ∧ BSD_SchaeferDet83_Q (BSD_SchaeferUPart_Q 2 e) = 0) := by
  obtain ⟨he1, hsq6⟩ := BSD_e1_and_square_Q P hP e hδ
  have he : BSD_SchaeferP_Q e
      = BSD_SchaeferClassOf_Q (BSD_deltaAlgUnit_Q P) :=
    (BSD_classOf_W0Unit_Q e).symm.trans hδ.symm
  obtain ⟨hf2, hf11a, hf11b, hf13a⟩ :=
    BSD_SchaeferW0_factorization_vanish_Q P hP e he
  have he2 : e 2 = 0 := by
    have h := BSD_SchaeferFactorization_W0_Q
      BSD_SchaeferFactorization_at_pi2O_Q e
    rw [hf2] at h
    exact (BSD_zmod2_val_eq_zero_Q _).mp h.symm
  have he3 : e 3 = 0 := by
    have h := BSD_SchaeferFactorization_W0_Q
      BSD_SchaeferFactorization_at_pi11aO_Q e
    rw [hf11a] at h
    exact (BSD_zmod2_val_eq_zero_Q _).mp h.symm
  have he4 : e 4 = 0 := by
    have h := BSD_SchaeferFactorization_W0_Q
      BSD_SchaeferFactorization_at_pi11bO_Q e
    rw [hf11b] at h
    exact (BSD_zmod2_val_eq_zero_Q _).mp h.symm
  have he5 : e 5 = 0 := by
    have h := BSD_SchaeferFactorization_W0_Q
      BSD_SchaeferFactorization_at_pi13aO_Q e
    rw [hf13a] at h
    exact (BSD_zmod2_val_eq_zero_Q _).mp h.symm
  have he016 : e 0 + e 6 = 0 := by
    have h := BSD_e0_add_e1_add_e6_Q P hP e hδ he3
    rw [he1] at h
    simpa using h
  have hSq11a : IsSquare (Ideal.Quotient.mk
      (Ideal.span {BSD_SchaeferPi11aO_Q})
      (BSD_SchaeferUPart_Q 3 e)) := by
    apply (BSD_SchaeferResidue_pi11aO_Q e).mpr
    have hd : BSD_SchaeferDot_Q ![1, 1, 1, 0, 0, 1, 1] e
        = e 0 + e 1 + e 2 + e 5 + e 6 := by
      simp [BSD_SchaeferDot_Q, Fin.sum_univ_seven]
    rw [hd, he1, he2, he5]
    linear_combination he016
  have hiff13a : (IsSquare (Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi13aO_Q})
        (BSD_SchaeferUPart_Q 5 e)) ↔ e 6 = 0) := by
    have hd : BSD_SchaeferDot_Q ![0, 1, 0, 1, 1, 0, 1] e
        = e 6 := by
      have hd0 : BSD_SchaeferDot_Q ![0, 1, 0, 1, 1, 0, 1] e
          = e 1 + e 3 + e 4 + e 6 := by
        simp [BSD_SchaeferDot_Q, Fin.sum_univ_seven]
      rw [hd0, he1, he3, he4]
      simp
    rw [BSD_SchaeferResidue_pi13aO_Q, hd]
  have hDet2 : BSD_SchaeferDet2_Q (BSD_SchaeferUPart_Q 2 e)
      = 0 := by
    rw [BSD_SchaeferDet2_UPart_Q]
    have hd : BSD_SchaeferDot_Q ![0, 1, 0, 0, 0, 0, 0] e
        = e 1 := by
      simp [BSD_SchaeferDot_Q, Fin.sum_univ_seven]
    rw [hd, he1]
  have hDet56 : BSD_SchaeferDet56_Q (BSD_SchaeferUPart_Q 2 e)
      = 0 := by
    rw [BSD_SchaeferDet56_UPart_Q]
    have hd : BSD_SchaeferDot_Q ![0, 0, 0, 1, 1, 1, 0] e
        = e 3 + e 4 + e 5 := by
      simp [BSD_SchaeferDot_Q, Fin.sum_univ_seven]
    rw [hd, he3, he4, he5]
    simp
  have hDet83 : BSD_SchaeferDet83_Q (BSD_SchaeferUPart_Q 2 e)
      = 0 := by
    rw [BSD_SchaeferDet83_UPart_Q]
    have hd : BSD_SchaeferDot_Q ![1, 1, 0, 0, 1, 0, 1] e
        = e 0 + e 1 + e 4 + e 6 := by
      simp [BSD_SchaeferDot_Q, Fin.sum_univ_seven]
    rw [hd, he1, he4]
    linear_combination he016
  exact ⟨⟨hf11a, hSq11a, hf11b⟩, ⟨hf13a, hsq6, hiff13a⟩,
    ⟨hf2, hDet2, hDet56, hDet83⟩⟩

/-! ## §5. Assembly: `δ_alg(P) ∈ LC-I` under the hypothesis -/

/-- **Assembly (B-C1c3 headline).**  Under the S-unit generation
    hypothesis `BSD_SchaeferSUnitGen_Q` — carried as a hypothesis
    argument, never an axiom — the class of `δ_alg(P)` lies in
    the span (§2 parities + the hypothesis), its coordinates
    satisfy the full local condition at `2`, `11` and `13` (§4),
    and hence `δ_alg(P) ∈ BSD_localCondAlg_Q` (LC-I). -/
theorem BSD_deltaAlg_mem_localCondAlg_Q
    (hS : BSD_SchaeferSUnitGen_Q) (P : BSD_kummerDomain_Q ⊤)
    (hP : P ≠ 0) :
    Additive.ofMul (BSD_SchaeferClassOf_Q
      (BSD_deltaAlgUnit_Q P)) ∈ BSD_localCondAlg_Q := by
  have hspan : Additive.ofMul (BSD_SchaeferClassOf_Q
        (BSD_deltaAlgUnit_Q P)) ∈ BSD_SchaeferSpan_Q :=
    hS _ (fun 𝔭 => BSD_even_parity_outside_S_Q P hP 𝔭)
  obtain ⟨e, he⟩ := AddMonoidHom.mem_range.mp hspan
  have hδ : BSD_SchaeferClassOf_Q (BSD_deltaAlgUnit_Q P)
      = BSD_SchaeferClassOf_Q (BSD_SchaeferW0Unit_Q e) := by
    have h2 : BSD_SchaeferCoordHom_Q e
        = Additive.ofMul (BSD_SchaeferP_Q e) := rfl
    have h3 : BSD_SchaeferP_Q e
        = BSD_SchaeferClassOf_Q (BSD_deltaAlgUnit_Q P) :=
      h2.symm.trans he
    rw [BSD_classOf_W0Unit_Q]
    exact h3.symm
  obtain ⟨h11, h13, h2c⟩ :=
    BSD_SchaeferLocalCond_point_Q P hP e hδ
  have hrows11 := (BSD_SchaeferLocalCond11_Q e).mpr h11
  have hrows13 := (BSD_SchaeferLocalCond13_Q e).mpr h13
  have hrows2 := (BSD_SchaeferLocalCond2_Q e).mpr h2c
  refine (BSD_mem_localCondAlg_Q _).mpr ⟨e, ?_, he⟩
  intro r hr
  simp only [BSD_SchaeferLocalRows_Q, Finset.mem_insert,
    Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl
  · exact hrows2.1
  · exact hrows2.2.1
  · exact hrows2.2.2.1
  · exact hrows2.2.2.2
  · exact hrows11.1
  · exact hrows11.2.1
  · exact hrows11.2.2
  · exact hrows13.1
  · exact hrows13.2.1
  · exact hrows13.2.2

end Towers.BSD
