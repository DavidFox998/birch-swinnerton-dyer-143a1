import Towers.BSD.BSD_SchaeferSplitCriterion
import Towers.BSD.BSD_Step2aModelQ

namespace Towers.BSD

/-! # Bridge joint S5 — point reduction mod 𝔮 (the residue package)

Commission: David's T-MEP 2026-12-24 12:38 PST (corrected
bridge form adopted). Consumer: BRIDGE-STATEMENT-2026-12-24
§4's halving clause via its §5 step (S5) — reduction of
points of E(ℚ̄) mod a place 𝔮, E[2] reducing injectively,
halvings of local points reducing, Galois equivariance.
Record: landing-B-L5/BRIDGE-S5-RECORD-2026-12-24.md, which
carries the consumer trace line by line and the banked
statement S5.1–S5.9.

Built here: the local ring `O_𝔮` at a place (a subring of
ℚ̄, fractions with denominator outside 𝔮), the residue hom
`ρ : O_𝔮 →+* κ(𝔮)` extending γ-1a's quotient map,
integral closedness of `O_𝔮`, reduction of 𝔮-integral
points to the reduced curve over `κ(𝔮)`, E[2]-integrality
and E[2]-injectivity at `p ≠ 2`, halving integrality,
Galois equivariance, the pole estimate for a difference
of congruent points, and doubling compatibility.

NAMED OPEN SOCKET (not in this file): **S5-TOTAL**, the
total Néron reduction hom on all of E(ℚ̄) — equivalently
additivity of reduction in the congruent case, including
points with a pole at 𝔮. Its classical proof is the
formal-group argument at 𝔮; no formal-group or valuation
package at a prime of ℤ̄ exists in this tree or in
Mathlib v4.36.0. Banked verbatim, with price, in the
record §3. This file is the package at 𝔮-integral
points, exactly as traced.

Model-internal. No finiteness / Sel² = 0 / Ш[2] = 0
claim. (LIFT) is not consumed anywhere in this file. -/

open WeierstrassCurve Affine

-- ============================================================
-- §1. S5.1 — the local ring at a place
-- ============================================================

/-- The product of two elements outside a prime ideal is
    outside it. -/
theorem BSD_not_mem_mul_of_not_mem {𝔮 : BSD_PlaceQ}
    {a b : BSD_IntClosureQ} (ha : a ∉ 𝔮.1) (hb : b ∉ 𝔮.1) :
    a * b ∉ 𝔮.1 :=
  fun h => (𝔮.2.1.mem_or_mem h).elim ha hb

/-- The unit of the ring of algebraic integers is outside
    every place prime. -/
theorem BSD_one_not_mem_place (𝔮 : BSD_PlaceQ) :
    (1 : BSD_IntClosureQ) ∉ 𝔮.1 :=
  fun h => 𝔮.2.1.ne_top ((Ideal.eq_top_iff_one 𝔮.1).mpr h)

/-- **S5.1 — the local ring at a place** `𝔮`: the subring
    of ℚ̄ of fractions `a / s` with `a` an algebraic
    integer and `s` an algebraic integer outside `𝔮`.
    Membership is stated in cross-multiplied form:
    `x ∈ O_𝔮` iff `x * s = a` for some such pair. -/
def BSD_localRing_Q (𝔮 : BSD_PlaceQ) : Subring BSD_KbarQ where
  carrier := {x | ∃ a s : BSD_IntClosureQ, s ∉ 𝔮.1 ∧
    x * (s : BSD_KbarQ) = (a : BSD_KbarQ)}
  zero_mem' := ⟨0, 1, BSD_one_not_mem_place 𝔮, by simp⟩
  one_mem' := ⟨1, 1, BSD_one_not_mem_place 𝔮, by simp⟩
  add_mem' := by
    rintro x y ⟨a₁, s₁, hs₁, hx⟩ ⟨a₂, s₂, hs₂, hy⟩
    refine ⟨a₁ * s₂ + a₂ * s₁, s₁ * s₂,
      BSD_not_mem_mul_of_not_mem hs₁ hs₂, ?_⟩
    push_cast
    linear_combination hx * (s₂ : BSD_KbarQ) + hy * (s₁ : BSD_KbarQ)
  mul_mem' := by
    rintro x y ⟨a₁, s₁, hs₁, hx⟩ ⟨a₂, s₂, hs₂, hy⟩
    refine ⟨a₁ * a₂, s₁ * s₂, BSD_not_mem_mul_of_not_mem hs₁ hs₂, ?_⟩
    push_cast
    linear_combination hx * (y * (s₂ : BSD_KbarQ)) + hy * (a₁ : BSD_KbarQ)
  neg_mem' := by
    rintro x ⟨a, s, hs, hx⟩
    refine ⟨-a, s, hs, ?_⟩
    push_cast
    linear_combination -hx

/-- Membership in the local ring at `𝔮`, in the
    cross-multiplied form of its definition. -/
theorem BSD_mem_localRing_Q {𝔮 : BSD_PlaceQ} {x : BSD_KbarQ} :
    x ∈ BSD_localRing_Q 𝔮 ↔
      ∃ a s : BSD_IntClosureQ, s ∉ 𝔮.1 ∧
        x * (s : BSD_KbarQ) = (a : BSD_KbarQ) :=
  Iff.rfl

/-- Every algebraic integer lies in the local ring at
    every place (denominator `1`). -/
theorem BSD_intClosure_mem_localRing_Q (𝔮 : BSD_PlaceQ)
    (a : BSD_IntClosureQ) :
    (a : BSD_KbarQ) ∈ BSD_localRing_Q 𝔮 :=
  ⟨a, 1, BSD_one_not_mem_place 𝔮, by simp⟩

-- ============================================================
-- §2. S5.2 — the residue hom `O_𝔮 →+* κ(𝔮)`
-- ============================================================

/-- A chosen numerator for an element of the local ring. -/
noncomputable def BSD_residueNum_Q (𝔮 : BSD_PlaceQ)
    (z : BSD_localRing_Q 𝔮) : BSD_IntClosureQ :=
  Classical.choose (BSD_mem_localRing_Q.mp z.2)

/-- A chosen denominator for an element of the local
    ring, outside `𝔮`. -/
noncomputable def BSD_residueDen_Q (𝔮 : BSD_PlaceQ)
    (z : BSD_localRing_Q 𝔮) : BSD_IntClosureQ :=
  Classical.choose (Classical.choose_spec
    (BSD_mem_localRing_Q.mp z.2))

theorem BSD_residueDen_not_mem_Q (𝔮 : BSD_PlaceQ)
    (z : BSD_localRing_Q 𝔮) :
    BSD_residueDen_Q 𝔮 z ∉ 𝔮.1 :=
  (Classical.choose_spec (Classical.choose_spec
    (BSD_mem_localRing_Q.mp z.2))).1

theorem BSD_residue_spec_Q (𝔮 : BSD_PlaceQ)
    (z : BSD_localRing_Q 𝔮) :
    (z : BSD_KbarQ) * (BSD_residueDen_Q 𝔮 z : BSD_KbarQ)
      = (BSD_residueNum_Q 𝔮 z : BSD_KbarQ) :=
  (Classical.choose_spec (Classical.choose_spec
    (BSD_mem_localRing_Q.mp z.2))).2

/-- The residue of the chosen denominator is nonzero in
    `κ(𝔮)`. -/
theorem BSD_toResidueField_residueDen_ne_zero (𝔮 : BSD_PlaceQ)
    (z : BSD_localRing_Q 𝔮) :
    BSD_toResidueField_Q 𝔮 (BSD_residueDen_Q 𝔮 z) ≠ 0 := by
  have h : (Ideal.Quotient.mk 𝔮.1) (BSD_residueDen_Q 𝔮 z) ≠ 0 :=
    fun hh => BSD_residueDen_not_mem_Q 𝔮 z
      (Ideal.Quotient.eq_zero_iff_mem.mp hh)
  exact h

/-- The residue value of `z ∈ O_𝔮`: `ā · s̄⁻¹` for the
    chosen representative. The residue hom is this
    function, once its laws are proved. -/
noncomputable def BSD_residueVal_Q (𝔮 : BSD_PlaceQ)
    (z : BSD_localRing_Q 𝔮) : BSD_residueField_Q 𝔮 :=
  BSD_toResidueField_Q 𝔮 (BSD_residueNum_Q 𝔮 z)
    * (BSD_toResidueField_Q 𝔮 (BSD_residueDen_Q 𝔮 z))⁻¹

/-- Two representatives of the same local-ring element
    have cross-equal numerator–denominator products. -/
theorem BSD_residue_cross_eq (𝔮 : BSD_PlaceQ)
    (z : BSD_localRing_Q 𝔮) {a s : BSD_IntClosureQ}
    (hz : (z : BSD_KbarQ) * (s : BSD_KbarQ) = (a : BSD_KbarQ)) :
    BSD_residueNum_Q 𝔮 z * s = a * BSD_residueDen_Q 𝔮 z := by
  apply Subtype.coe_injective
  push_cast
  have h1 := BSD_residue_spec_Q 𝔮 z
  linear_combination hz * (BSD_residueDen_Q 𝔮 z : BSD_KbarQ)
    - h1 * (s : BSD_KbarQ)

/-- **Characterization of the residue value**: for every
    representative `z * s = a` of `z ∈ O_𝔮` with
    `s ∉ 𝔮`, `ρ z * s̄ = ā` in `κ(𝔮)`. -/
theorem BSD_residueVal_Q_apply_mk (𝔮 : BSD_PlaceQ)
    {a s : BSD_IntClosureQ} (_hs : s ∉ 𝔮.1)
    (z : BSD_localRing_Q 𝔮)
    (hz : (z : BSD_KbarQ) * (s : BSD_KbarQ) = (a : BSD_KbarQ)) :
    BSD_residueVal_Q 𝔮 z * BSD_toResidueField_Q 𝔮 s
      = BSD_toResidueField_Q 𝔮 a := by
  have hcross := BSD_residue_cross_eq 𝔮 z hz
  have hden0 := BSD_toResidueField_residueDen_ne_zero 𝔮 z
  have h1 : BSD_toResidueField_Q 𝔮 (BSD_residueNum_Q 𝔮 z)
        * BSD_toResidueField_Q 𝔮 s
      = BSD_toResidueField_Q 𝔮 a
        * BSD_toResidueField_Q 𝔮 (BSD_residueDen_Q 𝔮 z) := by
    rw [← map_mul, ← map_mul, hcross]
  rw [BSD_residueVal_Q]
  field_simp
  linear_combination h1

theorem BSD_residueVal_Q_zero (𝔮 : BSD_PlaceQ) :
    BSD_residueVal_Q 𝔮 0 = 0 := by
  have h := BSD_residueVal_Q_apply_mk 𝔮 (a := 0) (s := 1)
    (BSD_one_not_mem_place 𝔮) (0 : BSD_localRing_Q 𝔮) (by simp)
  simpa using h

theorem BSD_residueVal_Q_one (𝔮 : BSD_PlaceQ) :
    BSD_residueVal_Q 𝔮 1 = 1 := by
  have h := BSD_residueVal_Q_apply_mk 𝔮 (a := 1) (s := 1)
    (BSD_one_not_mem_place 𝔮) (1 : BSD_localRing_Q 𝔮) (by simp)
  simpa using h

theorem BSD_residueVal_Q_add (𝔮 : BSD_PlaceQ)
    (z w : BSD_localRing_Q 𝔮) :
    BSD_residueVal_Q 𝔮 (z + w) = BSD_residueVal_Q 𝔮 z
      + BSD_residueVal_Q 𝔮 w := by
  have hzw : ((z + w : BSD_localRing_Q 𝔮) : BSD_KbarQ)
        * ((BSD_residueDen_Q 𝔮 z * BSD_residueDen_Q 𝔮 w
            : BSD_IntClosureQ) : BSD_KbarQ)
      = ((BSD_residueNum_Q 𝔮 z * BSD_residueDen_Q 𝔮 w
          + BSD_residueNum_Q 𝔮 w * BSD_residueDen_Q 𝔮 z
            : BSD_IntClosureQ) : BSD_KbarQ) := by
    have hz := BSD_residue_spec_Q 𝔮 z
    have hw := BSD_residue_spec_Q 𝔮 w
    push_cast
    linear_combination hz * (BSD_residueDen_Q 𝔮 w : BSD_KbarQ)
      + hw * (BSD_residueDen_Q 𝔮 z : BSD_KbarQ)
  have hE := BSD_residueVal_Q_apply_mk 𝔮
    (BSD_not_mem_mul_of_not_mem (BSD_residueDen_not_mem_Q 𝔮 z)
      (BSD_residueDen_not_mem_Q 𝔮 w)) (z + w) hzw
  have hz' := BSD_residueVal_Q_apply_mk 𝔮
    (BSD_residueDen_not_mem_Q 𝔮 z) z (BSD_residue_spec_Q 𝔮 z)
  have hw' := BSD_residueVal_Q_apply_mk 𝔮
    (BSD_residueDen_not_mem_Q 𝔮 w) w (BSD_residue_spec_Q 𝔮 w)
  rw [map_mul, map_add, map_mul, map_mul] at hE
  have hsum : (BSD_residueVal_Q 𝔮 z + BSD_residueVal_Q 𝔮 w)
        * (BSD_toResidueField_Q 𝔮 (BSD_residueDen_Q 𝔮 z)
          * BSD_toResidueField_Q 𝔮 (BSD_residueDen_Q 𝔮 w))
      = BSD_toResidueField_Q 𝔮 (BSD_residueNum_Q 𝔮 z)
          * BSD_toResidueField_Q 𝔮 (BSD_residueDen_Q 𝔮 w)
        + BSD_toResidueField_Q 𝔮 (BSD_residueNum_Q 𝔮 w)
          * BSD_toResidueField_Q 𝔮 (BSD_residueDen_Q 𝔮 z) := by
    rw [add_mul]
    have e1 : BSD_residueVal_Q 𝔮 z
          * (BSD_toResidueField_Q 𝔮 (BSD_residueDen_Q 𝔮 z)
            * BSD_toResidueField_Q 𝔮 (BSD_residueDen_Q 𝔮 w))
        = BSD_toResidueField_Q 𝔮 (BSD_residueNum_Q 𝔮 z)
            * BSD_toResidueField_Q 𝔮 (BSD_residueDen_Q 𝔮 w) := by
      rw [← mul_assoc, hz']
    have e2 : BSD_residueVal_Q 𝔮 w
          * (BSD_toResidueField_Q 𝔮 (BSD_residueDen_Q 𝔮 z)
            * BSD_toResidueField_Q 𝔮 (BSD_residueDen_Q 𝔮 w))
        = BSD_toResidueField_Q 𝔮 (BSD_residueNum_Q 𝔮 w)
            * BSD_toResidueField_Q 𝔮 (BSD_residueDen_Q 𝔮 z) := by
      rw [mul_comm (BSD_toResidueField_Q 𝔮 (BSD_residueDen_Q 𝔮 z))
        (BSD_toResidueField_Q 𝔮 (BSD_residueDen_Q 𝔮 w)), ← mul_assoc, hw']
    rw [e1, e2]
  exact mul_right_cancel₀ (mul_ne_zero
    (BSD_toResidueField_residueDen_ne_zero 𝔮 z)
    (BSD_toResidueField_residueDen_ne_zero 𝔮 w)) (hE.trans hsum.symm)

theorem BSD_residueVal_Q_mul (𝔮 : BSD_PlaceQ)
    (z w : BSD_localRing_Q 𝔮) :
    BSD_residueVal_Q 𝔮 (z * w) = BSD_residueVal_Q 𝔮 z
      * BSD_residueVal_Q 𝔮 w := by
  have hzw : ((z * w : BSD_localRing_Q 𝔮) : BSD_KbarQ)
        * ((BSD_residueDen_Q 𝔮 z * BSD_residueDen_Q 𝔮 w
            : BSD_IntClosureQ) : BSD_KbarQ)
      = ((BSD_residueNum_Q 𝔮 z * BSD_residueNum_Q 𝔮 w
            : BSD_IntClosureQ) : BSD_KbarQ) := by
    have hz := BSD_residue_spec_Q 𝔮 z
    have hw := BSD_residue_spec_Q 𝔮 w
    push_cast
    linear_combination hz * ((w : BSD_KbarQ)
      * (BSD_residueDen_Q 𝔮 w : BSD_KbarQ))
      + hw * (BSD_residueNum_Q 𝔮 z : BSD_KbarQ)
  have hE := BSD_residueVal_Q_apply_mk 𝔮
    (BSD_not_mem_mul_of_not_mem (BSD_residueDen_not_mem_Q 𝔮 z)
      (BSD_residueDen_not_mem_Q 𝔮 w)) (z * w) hzw
  have hz' := BSD_residueVal_Q_apply_mk 𝔮
    (BSD_residueDen_not_mem_Q 𝔮 z) z (BSD_residue_spec_Q 𝔮 z)
  have hw' := BSD_residueVal_Q_apply_mk 𝔮
    (BSD_residueDen_not_mem_Q 𝔮 w) w (BSD_residue_spec_Q 𝔮 w)
  rw [map_mul, map_mul] at hE
  have hprod : (BSD_residueVal_Q 𝔮 z * BSD_residueVal_Q 𝔮 w)
        * (BSD_toResidueField_Q 𝔮 (BSD_residueDen_Q 𝔮 z)
          * BSD_toResidueField_Q 𝔮 (BSD_residueDen_Q 𝔮 w))
      = BSD_toResidueField_Q 𝔮 (BSD_residueNum_Q 𝔮 z)
          * BSD_toResidueField_Q 𝔮 (BSD_residueNum_Q 𝔮 w) := by
    have e1 : (BSD_residueVal_Q 𝔮 z * BSD_residueVal_Q 𝔮 w)
          * (BSD_toResidueField_Q 𝔮 (BSD_residueDen_Q 𝔮 z)
            * BSD_toResidueField_Q 𝔮 (BSD_residueDen_Q 𝔮 w))
        = (BSD_residueVal_Q 𝔮 z
            * BSD_toResidueField_Q 𝔮 (BSD_residueDen_Q 𝔮 z))
          * (BSD_residueVal_Q 𝔮 w
            * BSD_toResidueField_Q 𝔮 (BSD_residueDen_Q 𝔮 w)) := by ring
    rw [e1, hz', hw']
  exact mul_right_cancel₀ (mul_ne_zero
    (BSD_toResidueField_residueDen_ne_zero 𝔮 z)
    (BSD_toResidueField_residueDen_ne_zero 𝔮 w)) (hE.trans hprod.symm)

/-- **S5.2 — the residue hom** at a place:
    `O_𝔮 →+* κ(𝔮)`, sending `a / s` to `ā · s̄⁻¹`. -/
noncomputable def BSD_residueMap_Q (𝔮 : BSD_PlaceQ) :
    BSD_localRing_Q 𝔮 →+* BSD_residueField_Q 𝔮 where
  toFun := BSD_residueVal_Q 𝔮
  map_zero' := BSD_residueVal_Q_zero 𝔮
  map_one' := BSD_residueVal_Q_one 𝔮
  map_add' := BSD_residueVal_Q_add 𝔮
  map_mul' := BSD_residueVal_Q_mul 𝔮

/-- The residue hom applied: its defining characterization,
    for every representative of `z`. -/
theorem BSD_residueMap_Q_apply_mk (𝔮 : BSD_PlaceQ)
    {a s : BSD_IntClosureQ} (hs : s ∉ 𝔮.1)
    (z : BSD_localRing_Q 𝔮)
    (hz : (z : BSD_KbarQ) * (s : BSD_KbarQ) = (a : BSD_KbarQ)) :
    BSD_residueMap_Q 𝔮 z * BSD_toResidueField_Q 𝔮 s
      = BSD_toResidueField_Q 𝔮 a :=
  BSD_residueVal_Q_apply_mk 𝔮 hs z hz

/-- The residue hom extends the quotient map of γ-1a:
    an algebraic integer reduces to its class mod `𝔮`. -/
theorem BSD_residueMap_Q_intClosure (𝔮 : BSD_PlaceQ)
    (a : BSD_IntClosureQ) :
    BSD_residueMap_Q 𝔮 ⟨(a : BSD_KbarQ),
      BSD_intClosure_mem_localRing_Q 𝔮 a⟩
      = BSD_toResidueField_Q 𝔮 a := by
  have h := BSD_residueMap_Q_apply_mk 𝔮 (BSD_one_not_mem_place 𝔮)
    ⟨(a : BSD_KbarQ), BSD_intClosure_mem_localRing_Q 𝔮 a⟩
    (show ((⟨(a : BSD_KbarQ), BSD_intClosure_mem_localRing_Q 𝔮 a⟩
        : BSD_localRing_Q 𝔮) : BSD_KbarQ) * ((1 : BSD_IntClosureQ)
          : BSD_KbarQ) = (a : BSD_KbarQ) by simp)
  simpa using h

/-- The residue of `z ∈ O_𝔮` vanishes iff the chosen
    numerator lies in `𝔮`. -/
theorem BSD_residueMap_Q_eq_zero_iff (𝔮 : BSD_PlaceQ)
    (z : BSD_localRing_Q 𝔮) :
    BSD_residueMap_Q 𝔮 z = 0 ↔ BSD_residueNum_Q 𝔮 z ∈ 𝔮.1 := by
  have hden0 := BSD_toResidueField_residueDen_ne_zero 𝔮 z
  constructor
  · intro h
    have h2 : BSD_residueMap_Q 𝔮 z
        * BSD_toResidueField_Q 𝔮 (BSD_residueDen_Q 𝔮 z)
      = BSD_toResidueField_Q 𝔮 (BSD_residueNum_Q 𝔮 z) :=
      BSD_residueMap_Q_apply_mk 𝔮 (BSD_residueDen_not_mem_Q 𝔮 z) z
        (BSD_residue_spec_Q 𝔮 z)
    rw [h, zero_mul] at h2
    have h3 : (Ideal.Quotient.mk 𝔮.1) (BSD_residueNum_Q 𝔮 z) = 0 := h2.symm
    exact Ideal.Quotient.eq_zero_iff_mem.mp h3
  · intro h
    have h2 : BSD_toResidueField_Q 𝔮 (BSD_residueNum_Q 𝔮 z) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr h
    show BSD_residueVal_Q 𝔮 z = 0
    rw [BSD_residueVal_Q, h2, zero_mul]

-- ============================================================
-- §3. S5.3 — the local ring is integrally closed
-- ============================================================

/-- **S5.3 — `O_𝔮` is integrally closed in ℚ̄**: an
    element of ℚ̄ integral over the local ring at `𝔮`
    already lies in it. Proof: clear denominators — if
    `S` is the product of the denominators of the
    coefficients of the integral equation, then `S * z`
    is integral over ℤ̄, hence over ℤ by
    `isIntegral_trans`, hence an algebraic integer
    `A`, and `z = A / S ∈ O_𝔮`. -/
theorem BSD_localRing_Q_integrallyClosed (𝔮 : BSD_PlaceQ) {z : BSD_KbarQ}
    (hz : IsIntegral (BSD_localRing_Q 𝔮) z) : z ∈ BSD_localRing_Q 𝔮 := by
  classical
  obtain ⟨p, hpmonic, hpeval⟩ := hz
  have hpeval' : Polynomial.aeval z p = 0 := hpeval
  set n := p.natDegree with hn_def
  have hrep : ∀ i : ℕ, ∃ a s : BSD_IntClosureQ, s ∉ 𝔮.1 ∧
      ((p.coeff i : BSD_localRing_Q 𝔮) : BSD_KbarQ) * (s : BSD_KbarQ)
        = (a : BSD_KbarQ) :=
    fun i => BSD_mem_localRing_Q.mp (p.coeff i).2
  choose a s hs_notmem hspec using hrep
  set S : BSD_IntClosureQ := ∏ i ∈ Finset.range (n + 1), s i with hS_def
  have hS : S ∉ 𝔮.1 := by
    have key : ∀ t : Finset ℕ, (∏ j ∈ t, s j) ∉ 𝔮.1 := by
      intro t
      induction t using Finset.induction with
      | empty => simpa using BSD_one_not_mem_place 𝔮
      | insert j t hj ih =>
          rw [Finset.prod_insert hj]
          exact BSD_not_mem_mul_of_not_mem (hs_notmem j) ih
    exact key _
  set T : ℕ → BSD_IntClosureQ :=
    fun i => ∏ j ∈ (Finset.range (n + 1)).erase i, s j with hT_def
  set A : ℕ → BSD_IntClosureQ := fun i => a i * T i with hA_def
  have hST : ∀ i ∈ Finset.range (n + 1), S = s i * T i := by
    intro i hi
    exact (Finset.mul_prod_erase _ _ hi).symm
  have hA : ∀ i ∈ Finset.range (n + 1),
      ((p.coeff i : BSD_localRing_Q 𝔮) : BSD_KbarQ) * (S : BSD_KbarQ)
        = (A i : BSD_KbarQ) := by
    intro i hi
    have hSi : (S : BSD_KbarQ) = (s i : BSD_KbarQ) * (T i : BSD_KbarQ) := by
      have h := congrArg (fun w : BSD_IntClosureQ => (w : BSD_KbarQ))
        (hST i hi)
      push_cast at h
      exact h
    calc ((p.coeff i : BSD_localRing_Q 𝔮) : BSD_KbarQ) * (S : BSD_KbarQ)
        = (((p.coeff i : BSD_localRing_Q 𝔮) : BSD_KbarQ)
            * (s i : BSD_KbarQ)) * (T i : BSD_KbarQ) := by
          rw [hSi]; ring
      _ = (a i : BSD_KbarQ) * (T i : BSD_KbarQ) := by rw [hspec i]
      _ = (A i : BSD_KbarQ) :=
          (Subalgebra.coe_mul _ (a i) (T i)).symm
  -- the degree is positive (else `p = 1`, against `hpeval`)
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with hn0 | hn0
    · exfalso
      have hp0 : p.coeff 0 = 1 := by
        have h := hpmonic.coeff_natDegree
        rw [← hn_def, hn0] at h
        exact h
      have hpC : p = Polynomial.C (p.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (hn_def.symm.trans hn0)
      rw [hpC, hp0] at hpeval'
      simp only [Polynomial.aeval_C, map_one] at hpeval'
      exact one_ne_zero hpeval'
    · exact hn0
  set c : ℕ → BSD_IntClosureQ := fun i => A i * S ^ (n - 1 - i) with hc_def
  set q : Polynomial BSD_IntClosureQ :=
    Polynomial.X ^ n + ∑ i ∈ Finset.range n, Polynomial.C (c i) * Polynomial.X ^ i with hq_def
  have hcoeff_sum : ∀ (t : Finset ℕ) (j : ℕ),
      (∑ i ∈ t, Polynomial.C (c i) * Polynomial.X ^ i).coeff j
        = ∑ i ∈ t, (Polynomial.C (c i) * Polynomial.X ^ i).coeff j := by
    intro t j
    induction t using Finset.induction with
    | empty => simp
    | insert i t hi ih =>
        rw [Finset.sum_insert hi, Polynomial.coeff_add, ih,
          Finset.sum_insert hi]
  have hcoeff_r : ∀ j : ℕ,
      (∑ i ∈ Finset.range n, Polynomial.C (c i) * Polynomial.X ^ i).coeff j
        = if j < n then c j else 0 := by
    intro j
    rw [hcoeff_sum]
    by_cases hj : j < n
    · rw [if_pos hj]
      rw [Finset.sum_eq_single j]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        simp
      · intro i _ hji
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hne : ¬ (j = i) := fun h => hji h.symm
        rw [if_neg hne, mul_zero]
      · intro hjnot
        exact absurd (Finset.mem_range.mpr hj) hjnot
    · rw [if_neg hj]
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hne : ¬ (j = i) := by omega
      rw [if_neg hne, mul_zero]
  have hqcoeff_n : q.coeff n = 1 := by
    rw [hq_def, Polynomial.coeff_add, Polynomial.coeff_X_pow, if_pos rfl,
      hcoeff_r n, if_neg (lt_irrefl n), add_zero]
  have hqnatdeg_le : q.natDegree ≤ n := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    have e1 : ((Polynomial.X ^ n : Polynomial BSD_IntClosureQ)).coeff N
        = 0 := by
      rw [Polynomial.coeff_X_pow, if_neg (Nat.ne_of_gt hN)]
    have e2 : (∑ i ∈ Finset.range n, Polynomial.C (c i)
        * Polynomial.X ^ i).coeff N = 0 := by
      rw [hcoeff_r N, if_neg (Nat.not_lt_of_gt hN)]
    rw [hq_def, Polynomial.coeff_add, e1, e2]
    exact add_zero 0
  have hqnatdeg : q.natDegree = n :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hqnatdeg_le
      (by rw [hqcoeff_n]; exact one_ne_zero)
  have hqmonic : q.Monic := by
    show q.coeff q.natDegree = 1
    rw [hqnatdeg, hqcoeff_n]
  have hqcoeff : ∀ j ∈ Finset.range n, q.coeff j = c j := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [hq_def, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      if_neg (Nat.ne_of_lt hj), hcoeff_r j, if_pos hj, zero_add]
  have hterm : ∀ i ∈ Finset.range n,
      (S : BSD_KbarQ) ^ n * ((p.coeff i : BSD_localRing_Q 𝔮) : BSD_KbarQ)
          * z ^ i
        = ((c i : BSD_IntClosureQ) : BSD_KbarQ)
          * ((S : BSD_KbarQ) * z) ^ i := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hAi : ((p.coeff i : BSD_localRing_Q 𝔮) : BSD_KbarQ)
        * (S : BSD_KbarQ) = (A i : BSD_KbarQ) :=
      hA i (Finset.mem_range.mpr (Nat.lt_succ_of_lt hi))
    have hexp : (S : BSD_KbarQ) ^ n = (S : BSD_KbarQ)
        * (S : BSD_KbarQ) ^ (n - 1 - i) * (S : BSD_KbarQ) ^ i := by
      have e : n = 1 + (n - 1 - i) + i := by omega
      conv_lhs => rw [e]
      rw [pow_add, pow_add, pow_one]
    calc (S : BSD_KbarQ) ^ n * ((p.coeff i : BSD_localRing_Q 𝔮) : BSD_KbarQ)
          * z ^ i
        = (((p.coeff i : BSD_localRing_Q 𝔮) : BSD_KbarQ) * (S : BSD_KbarQ))
            * (S : BSD_KbarQ) ^ (n - 1 - i)
            * ((S : BSD_KbarQ) * z) ^ i := by
          rw [hexp, mul_pow]; ring
      _ = (A i : BSD_KbarQ) * (S : BSD_KbarQ) ^ (n - 1 - i)
            * ((S : BSD_KbarQ) * z) ^ i := by
          rw [hAi]
      _ = ((c i : BSD_IntClosureQ) : BSD_KbarQ)
            * ((S : BSD_KbarQ) * z) ^ i := by
          show (A i : BSD_KbarQ) * (S : BSD_KbarQ) ^ (n - 1 - i)
              * ((S : BSD_KbarQ) * z) ^ i
            = ((A i * S ^ (n - 1 - i) : BSD_IntClosureQ) : BSD_KbarQ)
              * ((S : BSD_KbarQ) * z) ^ i
          push_cast
          ring
  have hsum_q : Polynomial.aeval ((S : BSD_KbarQ) * z) q
      = (∑ i ∈ Finset.range n, ((c i : BSD_IntClosureQ) : BSD_KbarQ)
          * ((S : BSD_KbarQ) * z) ^ i) + ((S : BSD_KbarQ) * z) ^ n := by
    rw [Polynomial.aeval_eq_sum_range, hqnatdeg, Finset.sum_range_succ]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      rw [hqcoeff j hj, Algebra.smul_def,
        show (algebraMap BSD_IntClosureQ BSD_KbarQ) (c j)
          = ((c j : BSD_IntClosureQ) : BSD_KbarQ) from rfl]
    · rw [hqcoeff_n]
      simp
  have hsum_p : (S : BSD_KbarQ) ^ n * Polynomial.aeval z p
      = (∑ i ∈ Finset.range n, ((c i : BSD_IntClosureQ) : BSD_KbarQ)
          * ((S : BSD_KbarQ) * z) ^ i) + ((S : BSD_KbarQ) * z) ^ n := by
    rw [Polynomial.aeval_eq_sum_range, ← hn_def, Finset.sum_range_succ,
      mul_add, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      rw [Algebra.smul_def, Algebra.algebraMap_ofSubsemiring_apply,
        ← mul_assoc]
      exact hterm i hi
    · rw [Algebra.smul_def, Algebra.algebraMap_ofSubsemiring_apply]
      have hcn : ((p.coeff n : BSD_localRing_Q 𝔮) : BSD_KbarQ) = 1 := by
        have h := hpmonic.coeff_natDegree
        rw [← hn_def] at h
        rw [h]
        simp
      rw [hcn, one_mul, mul_pow]
  have hqeval : Polynomial.aeval ((S : BSD_KbarQ) * z) q = 0 := by
    have h := hsum_p.trans hsum_q.symm
    rw [hpeval', mul_zero] at h
    exact h.symm
  have hSz : IsIntegral BSD_IntClosureQ ((S : BSD_KbarQ) * z) :=
    ⟨q, hqmonic, hqeval⟩
  have hSzZ : IsIntegral ℤ ((S : BSD_KbarQ) * z) :=
    isIntegral_trans (A := integralClosure ℤ BSD_KbarQ) _ hSz
  obtain ⟨Afin, hAfin⟩ : ∃ w : BSD_IntClosureQ,
      (w : BSD_KbarQ) = (S : BSD_KbarQ) * z :=
    ⟨⟨(S : BSD_KbarQ) * z,
      (mem_integralClosure_iff ℤ BSD_KbarQ).mpr hSzZ⟩, rfl⟩
  exact ⟨Afin, S, hS, by rw [hAfin]; ring⟩

/-- **S5.3, corollary**: if `x ∈ O_𝔮` and `y ∈ ℚ̄`
    satisfies the curve equation `Equation x y` (a monic
    quadratic in `y` over `O_𝔮`), then `y ∈ O_𝔮`. -/
theorem BSD_mem_localRing_Q_of_equation {𝔮 : BSD_PlaceQ}
    {x y : BSD_KbarQ} (hx : x ∈ BSD_localRing_Q 𝔮)
    (h : WeierstrassCurve.Affine.Equation (BSD_E143.baseChange BSD_KbarQ) x y) :
    y ∈ BSD_localRing_Q 𝔮 := by
  have hEq : y ^ 2 + y = x ^ 3 - x ^ 2 - x - 2 := by
    have h2 := h
    rw [Affine.equation_iff] at h2
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map, BSD_E143,
      map_zero, map_one, map_neg, map_ofNat] at h2
    linear_combination h2
  have h2mem : (2 : BSD_KbarQ) ∈ BSD_localRing_Q 𝔮 := by
    have h := BSD_intClosure_mem_localRing_Q 𝔮 (1 + 1)
    have h2 : ((1 + 1 : BSD_IntClosureQ) : BSD_KbarQ) = 2 := by
      push_cast
      norm_num
    rwa [h2] at h
  have hmem : x ^ 3 - x ^ 2 - x - 2 ∈ BSD_localRing_Q 𝔮 := by
    have hx2 : x ^ 2 ∈ BSD_localRing_Q 𝔮 := pow_mem hx 2
    have hx3 : x ^ 3 ∈ BSD_localRing_Q 𝔮 := pow_mem hx 3
    exact sub_mem (sub_mem (sub_mem hx3 hx2) hx) h2mem
  apply BSD_localRing_Q_integrallyClosed 𝔮
  refine ⟨Polynomial.X ^ 2 + (Polynomial.X
    - Polynomial.C ⟨x ^ 3 - x ^ 2 - x - 2, hmem⟩), ?_, ?_⟩
  · apply Polynomial.monic_X_pow_add
    refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) ?_
    rw [max_lt_iff]
    constructor
    · rw [Polynomial.degree_X]
      decide
    · refine lt_of_le_of_lt Polynomial.degree_C_le ?_
      decide
  · rw [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C,
      Algebra.algebraMap_ofSubsemiring_apply]
    show y ^ 2 + (y - (x ^ 3 - x ^ 2 - x - 2)) = 0
    linear_combination hEq

-- ============================================================
-- §4. S5.4 — the reduced curve and reduction of points
-- ============================================================

/-- The reduced curve at `𝔮`: the integral model
    `⟨0, −1, 1, −1, −2⟩` over `ℤ` base-changed to the
    residue field `κ(𝔮)`. -/
noncomputable def BSD_E143ResidueCurve_Q (𝔮 : BSD_PlaceQ) :
    WeierstrassCurve.Affine (BSD_residueField_Q 𝔮) :=
  (⟨0, -1, 1, -1, -2⟩ : WeierstrassCurve ℤ).baseChange
    (BSD_residueField_Q 𝔮)

/-- The discriminant of the reduced curve is the image
    of `Δ = −1859`; in particular the hypothesis
    `hΔ : (reduced curve).Δ ≠ 0` of the package is the
    condition `p ∤ 1859` at the residue characteristic. -/
theorem BSD_E143ResidueCurve_Q_Δ (𝔮 : BSD_PlaceQ) :
    (BSD_E143ResidueCurve_Q 𝔮).Δ = (-1859 : BSD_residueField_Q 𝔮) := by
  have hΔ : (⟨0, -1, 1, -1, -2⟩ : WeierstrassCurve ℤ).Δ = -1859 := by
    decide
  have e : BSD_E143ResidueCurve_Q 𝔮
      = (⟨0, -1, 1, -1, -2⟩ : WeierstrassCurve ℤ).map
          (algebraMap ℤ (BSD_residueField_Q 𝔮)) := rfl
  rw [e, WeierstrassCurve.map_Δ, hΔ,
    show (-1859 : BSD_residueField_Q 𝔮)
      = ((-1859 : ℤ) : BSD_residueField_Q 𝔮) from by norm_num]
  exact eq_intCast _ _

/-- Nonsingularity transport: an affine point of
    `E(ℚ̄)` with both coordinates in `O_𝔮` reduces to a
    nonsingular point of the reduced curve, provided
    `Δ ≢ 0 (mod 𝔮)`. The equation is first read over
    `O_𝔮`, then mapped by `ρ`. -/
theorem BSD_residueCurve_nonsingular_of (𝔮 : BSD_PlaceQ)
    (hΔ : (BSD_E143ResidueCurve_Q 𝔮).Δ ≠ 0)
    {x y : BSD_KbarQ} (hx : x ∈ BSD_localRing_Q 𝔮)
    (hy : y ∈ BSD_localRing_Q 𝔮)
    (h : WeierstrassCurve.Affine.Nonsingular
      (BSD_E143.baseChange BSD_KbarQ) x y) :
    WeierstrassCurve.Affine.Nonsingular (BSD_E143ResidueCurve_Q 𝔮)
      (BSD_residueMap_Q 𝔮 ⟨x, hx⟩) (BSD_residueMap_Q 𝔮 ⟨y, hy⟩) := by
  have hEq : y ^ 2 + y = x ^ 3 - x ^ 2 - x - 2 := by
    have h2 := h.1
    rw [Affine.equation_iff] at h2
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map, BSD_E143,
      map_zero, map_one, map_neg, map_ofNat] at h2
    linear_combination h2
  have hEqO : (⟨y, hy⟩ : BSD_localRing_Q 𝔮) ^ 2 + ⟨y, hy⟩
      = (⟨x, hx⟩ : BSD_localRing_Q 𝔮) ^ 3
        - (⟨x, hx⟩ : BSD_localRing_Q 𝔮) ^ 2
        - (⟨x, hx⟩ : BSD_localRing_Q 𝔮) - (1 + 1) := by
    apply Subtype.coe_injective
    show y ^ 2 + y = x ^ 3 - x ^ 2 - x - (1 + 1)
    linear_combination hEq
  apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
  rw [Affine.equation_iff]
  simp only [BSD_E143ResidueCurve_Q, WeierstrassCurve.baseChange,
    WeierstrassCurve.map, map_zero, map_one, map_neg, map_ofNat]
  have h3 := congrArg (BSD_residueMap_Q 𝔮) hEqO
  simp only [map_add, map_sub, map_pow, map_one] at h3
  linear_combination h3

/-- A point of `E(ℚ̄)` is **integral at `𝔮`** if it is
    the point at infinity, or both of its coordinates
    lie in the local ring at `𝔮`. -/
def BSD_integralAt_Q (𝔮 : BSD_PlaceQ) :
    BSD_E143Points BSD_KbarQ → Prop
  | .zero => True
  | .some x y _ => x ∈ BSD_localRing_Q 𝔮 ∧ y ∈ BSD_localRing_Q 𝔮

theorem BSD_integralAt_Q_zero (𝔮 : BSD_PlaceQ) :
    BSD_integralAt_Q 𝔮 0 :=
  trivial

theorem BSD_integralAt_Q_some {𝔮 : BSD_PlaceQ} {x y : BSD_KbarQ}
    {h : WeierstrassCurve.Affine.Nonsingular
      (BSD_E143.baseChange BSD_KbarQ) x y} :
    BSD_integralAt_Q 𝔮 (.some x y h)
      ↔ x ∈ BSD_localRing_Q 𝔮 ∧ y ∈ BSD_localRing_Q 𝔮 :=
  Iff.rfl

/-- **S5.4 — reduction of a 𝔮-integral point**: the
    point at infinity reduces to the point at infinity;
    an affine 𝔮-integral point reduces coordinatewise
    by the residue hom `ρ`. -/
noncomputable def BSD_reducePoint_Q (𝔮 : BSD_PlaceQ)
    (hΔ : (BSD_E143ResidueCurve_Q 𝔮).Δ ≠ 0) :
    (P : BSD_E143Points BSD_KbarQ) → BSD_integralAt_Q 𝔮 P
      → WeierstrassCurve.Affine.Point (BSD_E143ResidueCurve_Q 𝔮)
  | .zero, _ => .zero
  | .some x y h, hP =>
      .some _ _ (BSD_residueCurve_nonsingular_of 𝔮 hΔ hP.1 hP.2 h)

theorem BSD_reducePoint_Q_zero (𝔮 : BSD_PlaceQ)
    (hΔ : (BSD_E143ResidueCurve_Q 𝔮).Δ ≠ 0)
    (hP : BSD_integralAt_Q 𝔮 0) :
    BSD_reducePoint_Q 𝔮 hΔ 0 hP = 0 :=
  rfl

theorem BSD_reducePoint_Q_some {𝔮 : BSD_PlaceQ}
    (hΔ : (BSD_E143ResidueCurve_Q 𝔮).Δ ≠ 0) {x y : BSD_KbarQ}
    {h : WeierstrassCurve.Affine.Nonsingular
      (BSD_E143.baseChange BSD_KbarQ) x y}
    (hP : BSD_integralAt_Q 𝔮 (.some x y h)) :
    BSD_reducePoint_Q 𝔮 hΔ (.some x y h) hP
      = .some (BSD_residueMap_Q 𝔮 ⟨x, hP.1⟩)
          (BSD_residueMap_Q 𝔮 ⟨y, hP.2⟩)
          (BSD_residueCurve_nonsingular_of 𝔮 hΔ hP.1 hP.2 h) :=
  rfl

-- ============================================================
-- §5. S5.5 — E[2] at 𝔮: integrality and injectivity
-- ============================================================

/-- If `(2 : κ(𝔮)) ≠ 0` then `(4 : ℤ̄) ∉ 𝔮`: the class
    of `4` in `κ(𝔮)` is `(2 : κ(𝔮))²`. -/
theorem BSD_four_not_mem_of_two_ne_zero {𝔮 : BSD_PlaceQ}
    (h2 : (2 : BSD_residueField_Q 𝔮) ≠ 0) :
    (4 : BSD_IntClosureQ) ∉ 𝔮.1 := by
  intro hmem
  apply h2
  have h2' : BSD_toResidueField_Q 𝔮 (2 : BSD_IntClosureQ)
      = (2 : BSD_residueField_Q 𝔮) := by
    have e2 : (2 : BSD_IntClosureQ) = ((2 : ℕ) : BSD_IntClosureQ) := by
      norm_num
    rw [e2]
    have h : (Ideal.Quotient.mk 𝔮.1) ((2 : ℕ) : BSD_IntClosureQ)
        = (2 : BSD_residueField_Q 𝔮) := by
      rw [map_natCast]
      exact Nat.cast_ofNat
    exact h
  have h4 : BSD_toResidueField_Q 𝔮 (4 : BSD_IntClosureQ)
      = (2 : BSD_residueField_Q 𝔮) ^ 2 := by
    have e : (4 : BSD_IntClosureQ)
        = (2 : BSD_IntClosureQ) * (2 : BSD_IntClosureQ) := by norm_num
    rw [e, map_mul, h2', pow_two]
  have h0 : BSD_toResidueField_Q 𝔮 (4 : BSD_IntClosureQ) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [h4] at h0
  exact (pow_eq_zero_iff (show (2 : ℕ) ≠ 0 by norm_num)).mp h0

/-- **S5.5, integrality**: a 2-torsion point of `E(ℚ̄)`
    is integral at every place above a prime `p ≠ 2`.
    Its `x`-coordinate satisfies `4x³ − 4x² − 4x − 7 = 0`,
    so `4x` is an algebraic integer (root of
    `u³ − 4u² − 16u − 112`), and `x = (4x)/4 ∈ O_𝔮`;
    then `y ∈ O_𝔮` by the monic quadratic of S5.3's
    corollary. -/
theorem BSD_E2_integralAt_Q {𝔮 : BSD_PlaceQ}
    (h2 : (2 : BSD_residueField_Q 𝔮) ≠ 0)
    {T : BSD_E143Points BSD_KbarQ} (hT : T ∈ BSD_E2_Q) :
    BSD_integralAt_Q 𝔮 T := by
  classical
  rw [BSD_mem_E2_Q] at hT
  cases T with
  | zero => trivial
  | some x y h =>
      have hP : (Point.some x y h) + (Point.some x y h) = 0 := by
        rwa [two_nsmul] at hT
      have hroot4 : 4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7 = 0 := by
        have hroot := Point.isRoot_twoTorsionPolynomial_of_add_self h hP
        rw [Polynomial.IsRoot.def,
          WeierstrassCurve.eval_toPoly_twoTorsionPolynomial]
          at hroot
        simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map,
          BSD_E143, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
          WeierstrassCurve.b₆, map_zero, map_one, map_neg, map_ofNat]
          at hroot
        linear_combination hroot
      have hxO : x ∈ BSD_localRing_Q 𝔮 := by
        -- x ∈ O_𝔮, via `4x ∈ ℤ̄` and the denominator `4 ∉ 𝔮`
        have hu_eq : (4 * x) ^ 3 - 4 * (4 * x) ^ 2 - 16 * (4 * x) - 112
            = 0 := by
          linear_combination 16 * hroot4
        have hq3_monic : (Polynomial.X ^ 3 + (Polynomial.C (-112)
            + Polynomial.C (-16) * Polynomial.X
            + Polynomial.C (-4) * Polynomial.X ^ 2) :
            Polynomial ℤ).Monic := by
          apply Polynomial.monic_X_pow_add
          have hnd : (Polynomial.C (-112) + Polynomial.C (-16)
              * Polynomial.X + Polynomial.C (-4)
              * Polynomial.X ^ 2).natDegree ≤ 2 := by
            rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
            intro j hj
            simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_X]
            rw [if_neg (by omega : ¬ j = 0), if_neg (by omega : ¬ (1 : ℕ) = j),
              if_neg (by omega : ¬ j = 2)]
            norm_num
          have hdeg : (Polynomial.C (-112) + Polynomial.C (-16)
              * Polynomial.X + Polynomial.C (-4)
              * Polynomial.X ^ 2).degree < ((3 : ℕ) : WithBot ℕ) := by
            refine lt_of_le_of_lt ?_ (show ((2 : ℕ) : WithBot ℕ)
              < ((3 : ℕ) : WithBot ℕ) from by
              exact_mod_cast (show (2 : ℕ) < 3 by norm_num))
            refine le_trans Polynomial.degree_le_natDegree ?_
            exact_mod_cast hnd
          exact hdeg
        have hq3_eval : Polynomial.aeval (4 * x)
            (Polynomial.X ^ 3 + (Polynomial.C (-112)
              + Polynomial.C (-16) * Polynomial.X
              + Polynomial.C (-4) * Polynomial.X ^ 2) : Polynomial ℤ)
            = 0 := by
          have hcast : ∀ n : ℤ, (algebraMap ℤ BSD_KbarQ) n
              = (n : BSD_KbarQ) :=
            fun n => eq_intCast _ _
          have he : Polynomial.aeval (4 * x)
              (Polynomial.X ^ 3 + (Polynomial.C (-112)
                + Polynomial.C (-16) * Polynomial.X
                + Polynomial.C (-4) * Polynomial.X ^ 2) : Polynomial ℤ)
              = (4 * x) ^ 3 - 4 * (4 * x) ^ 2 - 16 * (4 * x) - 112 := by
            simp only [map_add, map_mul, map_pow, Polynomial.aeval_X,
              Polynomial.aeval_C, hcast]
            ring
          rw [he]
          exact hu_eq
        have hu_int : IsIntegral ℤ (4 * x) :=
          ⟨_, hq3_monic, hq3_eval⟩
        obtain ⟨ū, hū⟩ : ∃ w : BSD_IntClosureQ, (w : BSD_KbarQ) = 4 * x :=
          ⟨⟨4 * x, (mem_integralClosure_iff ℤ BSD_KbarQ).mpr hu_int⟩, rfl⟩
        refine ⟨ū, 4, BSD_four_not_mem_of_two_ne_zero h2, ?_⟩
        have e4 : ((4 : BSD_IntClosureQ) : BSD_KbarQ) = 4 := by
          have e : (4 : BSD_IntClosureQ) = (1 + 1) * (1 + 1) := by norm_num
          rw [e]
          push_cast
          norm_num
        rw [hū, e4]
        ring
      exact BSD_integralAt_Q_some.mpr
        ⟨hxO, BSD_mem_localRing_Q_of_equation hxO h.1⟩

/-- **S5.5, injectivity**: at a place above `p ≠ 2` with
    `Δ ≢ 0 (mod 𝔮)`, reduction is injective on `E[2]`:
    a 2-torsion point reducing to the point at infinity
    is itself the point at infinity (a `.some` point
    reduces to a `.some` point). -/
theorem BSD_reducePoint_Q_E2_injective {𝔮 : BSD_PlaceQ}
    (hΔ : (BSD_E143ResidueCurve_Q 𝔮).Δ ≠ 0)
    (h2 : (2 : BSD_residueField_Q 𝔮) ≠ 0)
    {T : BSD_E143Points BSD_KbarQ} (hT : T ∈ BSD_E2_Q)
    (hred : BSD_reducePoint_Q 𝔮 hΔ T (BSD_E2_integralAt_Q h2 hT) = 0) :
    T = 0 := by
  cases T with
  | zero => rfl
  | some x y h =>
      rw [BSD_reducePoint_Q_some] at hred
      exact (Point.some_ne_zero _ hred).elim

/-! ## §5b. Negation (completing banked S5.4) -/

theorem BSD_integralAt_Q_neg {𝔮 : BSD_PlaceQ}
    {P : BSD_E143Points BSD_KbarQ} (hP : BSD_integralAt_Q 𝔮 P) :
    BSD_integralAt_Q 𝔮 (-P) := by
  cases P with
  | zero =>
      exact BSD_integralAt_Q_zero 𝔮
  | some x y h =>
      obtain ⟨hx, hy⟩ := BSD_integralAt_Q_some.mp hP
      have hneg : WeierstrassCurve.Affine.negY (BSD_E143.baseChange BSD_KbarQ) x y = -y - 1 := by
        simp only [WeierstrassCurve.Affine.negY,
          WeierstrassCurve.baseChange, WeierstrassCurve.map, BSD_E143,
          map_neg, map_one, map_zero, map_ofNat]
        ring
      rw [Point.neg_some, BSD_integralAt_Q_some]
      exact ⟨hx, hneg ▸ sub_mem (neg_mem hy) (Subring.one_mem _)⟩

theorem BSD_reducePoint_Q_neg {𝔮 : BSD_PlaceQ}
    (hΔ : (BSD_E143ResidueCurve_Q 𝔮).Δ ≠ 0)
    {P : BSD_E143Points BSD_KbarQ} (hP : BSD_integralAt_Q 𝔮 P) :
    BSD_reducePoint_Q 𝔮 hΔ (-P) (BSD_integralAt_Q_neg hP)
      = -BSD_reducePoint_Q 𝔮 hΔ P hP := by
  cases P with
  | zero =>
      rfl
  | some x y h =>
      obtain ⟨hx, hy⟩ := BSD_integralAt_Q_some.mp hP
      have hneg : WeierstrassCurve.Affine.negY (BSD_E143.baseChange BSD_KbarQ) x y = -y - 1 := by
        simp only [WeierstrassCurve.Affine.negY,
          WeierstrassCurve.baseChange, WeierstrassCurve.map, BSD_E143,
          map_neg, map_one, map_zero, map_ofNat]
        ring
      have hnegO : WeierstrassCurve.Affine.negY (BSD_E143.baseChange BSD_KbarQ) x y
          ∈ BSD_localRing_Q 𝔮 :=
        hneg ▸ sub_mem (neg_mem hy) (Subring.one_mem _)
      have hρ : BSD_residueMap_Q 𝔮
            ⟨WeierstrassCurve.Affine.negY (BSD_E143.baseChange BSD_KbarQ) x y, hnegO⟩
          = WeierstrassCurve.Affine.negY (BSD_E143ResidueCurve_Q 𝔮)
              (BSD_residueMap_Q 𝔮 ⟨x, hx⟩) (BSD_residueMap_Q 𝔮 ⟨y, hy⟩) := by
        have h1 : BSD_residueMap_Q 𝔮
              ⟨WeierstrassCurve.Affine.negY (BSD_E143.baseChange BSD_KbarQ) x y, hnegO⟩
            = -BSD_residueMap_Q 𝔮 ⟨y, hy⟩ - 1 := by
          have h2 : (⟨WeierstrassCurve.Affine.negY (BSD_E143.baseChange BSD_KbarQ) x y, hnegO⟩ :
                BSD_localRing_Q 𝔮)
              = -⟨y, hy⟩ - 1 := by
            apply Subtype.ext
            show WeierstrassCurve.Affine.negY (BSD_E143.baseChange BSD_KbarQ) x y
              = ((-⟨y, hy⟩ - 1 : BSD_localRing_Q 𝔮) : BSD_KbarQ)
            rw [show ((-⟨y, hy⟩ - 1 : BSD_localRing_Q 𝔮) : BSD_KbarQ)
              = -y - 1 from rfl]
            exact hneg
          rw [h2]
          simp only [map_sub, map_neg, map_one]
        rw [h1]
        simp only [WeierstrassCurve.Affine.negY, BSD_E143ResidueCurve_Q,
          WeierstrassCurve.baseChange, WeierstrassCurve.map, BSD_E143,
          map_neg, map_one, map_zero, map_ofNat]
        ring
      show (Point.some (BSD_residueMap_Q 𝔮 ⟨x, hx⟩)
              (BSD_residueMap_Q 𝔮
                ⟨WeierstrassCurve.Affine.negY
                  (BSD_E143.baseChange BSD_KbarQ) x y, hnegO⟩) _
            : WeierstrassCurve.Affine.Point (BSD_E143ResidueCurve_Q 𝔮))
          = -Point.some (BSD_residueMap_Q 𝔮 ⟨x, hx⟩)
              (BSD_residueMap_Q 𝔮 ⟨y, hy⟩) _
      simp only [Point.neg_some, Point.some.injEq]
      exact ⟨trivial, hρ⟩

/-! ## §6. Integrality of a halving (S5.6) -/

open Classical in
theorem BSD_halving_integralAt_Q {𝔮 : BSD_PlaceQ}
    (h2 : (2 : BSD_residueField_Q 𝔮) ≠ 0)
    {P Q : BSD_E143Points BSD_KbarQ} (hP : BSD_integralAt_Q 𝔮 P)
    (hQ2 : 2 • Q = P) : BSD_integralAt_Q 𝔮 Q := by
  classical
  cases P with
  | zero =>
      exact BSD_E2_integralAt_Q h2 (BSD_mem_E2_Q.mpr hQ2)
  | some xP yP hP' =>
      cases Q with
      | zero =>
          exfalso
          have h2z : (2 : ℕ) • (Point.zero : BSD_E143Points BSD_KbarQ)
              = 0 := by
            have e : (Point.zero : BSD_E143Points BSD_KbarQ)
                = (0 : BSD_E143Points BSD_KbarQ) := rfl
            rw [e]
            exact (two_nsmul _).trans (add_zero _)
          rw [h2z] at hQ2
          exact Point.some_ne_zero _ hQ2.symm
      | some xQ yQ hQ' =>
          obtain ⟨hxPmem, -⟩ := BSD_integralAt_Q_some.mp hP
          by_cases hy : yQ
              = WeierstrassCurve.Affine.negY (BSD_E143.baseChange BSD_KbarQ) xQ yQ
          · exfalso
            have hQQ : (Point.some xQ yQ hQ' : BSD_E143Points BSD_KbarQ)
                + Point.some xQ yQ hQ' = 0 :=
              Point.add_of_Y_eq rfl hy
            have hP0 : (Point.some xP yP hP' : BSD_E143Points BSD_KbarQ)
                = 0 := by
              rw [← hQ2, two_nsmul]
              exact hQQ
            exact absurd hP0 (Point.some_ne_zero _)
          · have hden : (2 : BSD_KbarQ) * yQ + 1 ≠ 0 := by
              intro hd
              apply hy
              show yQ = WeierstrassCurve.Affine.negY (BSD_E143.baseChange BSD_KbarQ) xQ yQ
              simp only [WeierstrassCurve.Affine.negY,
                WeierstrassCurve.baseChange, WeierstrassCurve.map, BSD_E143,
                map_neg, map_one, map_zero, map_ofNat]
              linear_combination hd
            have hslope : WeierstrassCurve.Affine.slope (BSD_E143.baseChange BSD_KbarQ) xQ xQ yQ yQ
                * (2 * yQ + 1) = 3 * xQ ^ 2 - 2 * xQ - 1 := by
              have hs : WeierstrassCurve.Affine.slope (BSD_E143.baseChange BSD_KbarQ) xQ xQ yQ yQ
                  = (3 * xQ ^ 2 - 2 * xQ - 1) / (2 * yQ + 1) := by
                rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy]
                congr 1
                · simp only [WeierstrassCurve.baseChange,
                    WeierstrassCurve.map, BSD_E143, map_neg, map_one,
                    map_zero, map_ofNat]
                  ring
                · simp only [WeierstrassCurve.Affine.negY,
                    WeierstrassCurve.baseChange, WeierstrassCurve.map,
                    BSD_E143, map_neg, map_one, map_zero, map_ofNat]
                  ring
              rw [hs]
              exact div_mul_cancel₀ _ hden
            have hEqQ : yQ ^ 2 + yQ
                = xQ ^ 3 - xQ ^ 2 - xQ - 2 := by
              have h := hQ'.1
              rw [WeierstrassCurve.Affine.equation_iff] at h
              simp only [WeierstrassCurve.baseChange,
                WeierstrassCurve.map, BSD_E143, map_zero, map_one, map_neg,
                map_ofNat] at h
              linear_combination h
            have hψ : (2 * yQ + 1) ^ 2
                = 4 * xQ ^ 3 - 4 * xQ ^ 2 - 4 * xQ - 7 := by
              linear_combination 4 * hEqQ
            have hxP : xP = (WeierstrassCurve.Affine.slope (BSD_E143.baseChange BSD_KbarQ)
                  xQ xQ yQ yQ) ^ 2 + 1 - 2 * xQ := by
              have hsum : (Point.some xQ yQ hQ' :
                    BSD_E143Points BSD_KbarQ)
                  + Point.some xQ yQ hQ'
                  = Point.some xP yP hP' := by
                rw [← two_nsmul]
                exact hQ2
              rw [Point.add_of_Y_ne hy] at hsum
              have hx : WeierstrassCurve.Affine.addX (BSD_E143.baseChange BSD_KbarQ) xQ xQ
                  (WeierstrassCurve.Affine.slope (BSD_E143.baseChange BSD_KbarQ) xQ xQ yQ yQ)
                  = xP := by
                have h2 := hsum
                simp only [Point.some.injEq] at h2
                exact h2.1
              rw [← hx]
              simp only [WeierstrassCurve.Affine.addX,
                WeierstrassCurve.baseChange, WeierstrassCurve.map, BSD_E143,
                map_neg, map_one, map_zero, map_ofNat]
              ring
            have hN2 : (3 * xQ ^ 2 - 2 * xQ - 1) ^ 2
                = (WeierstrassCurve.Affine.slope (BSD_E143.baseChange BSD_KbarQ) xQ xQ yQ yQ) ^ 2
                  * (2 * yQ + 1) ^ 2 := by
              rw [← hslope]
              ring
            have key : xP * (4 * xQ ^ 3 - 4 * xQ ^ 2 - 4 * xQ - 7)
                = xQ ^ 4 + 2 * xQ ^ 2 + 14 * xQ - 6 := by
              calc xP * (4 * xQ ^ 3 - 4 * xQ ^ 2 - 4 * xQ - 7)
                  = xP * (2 * yQ + 1) ^ 2 := by rw [hψ]
                _ = ((WeierstrassCurve.Affine.slope (BSD_E143.baseChange BSD_KbarQ) xQ xQ yQ yQ)
                        ^ 2 + 1 - 2 * xQ) * (2 * yQ + 1) ^ 2 := by
                    rw [hxP]
                _ = (WeierstrassCurve.Affine.slope (BSD_E143.baseChange BSD_KbarQ) xQ xQ yQ yQ)
                        ^ 2 * (2 * yQ + 1) ^ 2
                    + (1 - 2 * xQ)
                      * (4 * xQ ^ 3 - 4 * xQ ^ 2 - 4 * xQ - 7) := by
                    rw [hψ]
                    ring
                _ = (3 * xQ ^ 2 - 2 * xQ - 1) ^ 2
                    + (1 - 2 * xQ)
                      * (4 * xQ ^ 3 - 4 * xQ ^ 2 - 4 * xQ - 7) := by
                    rw [hN2]
                _ = xQ ^ 4 + 2 * xQ ^ 2 + 14 * xQ - 6 := by ring
            obtain ⟨xPhat, hxPhat⟩ : ∃ w : BSD_localRing_Q 𝔮,
                (w : BSD_KbarQ) = xP :=
              ⟨⟨xP, hxPmem⟩, rfl⟩
            have hxO : xQ ∈ BSD_localRing_Q 𝔮 := by
              apply BSD_localRing_Q_integrallyClosed
              refine ⟨Polynomial.X ^ 4 + (Polynomial.C ((-4) * xPhat)
                  * Polynomial.X ^ 3 + Polynomial.C (4 * xPhat + 2)
                  * Polynomial.X ^ 2 + Polynomial.C (4 * xPhat + 14)
                  * Polynomial.X + Polynomial.C (7 * xPhat - 6)), ?_, ?_⟩
              · apply Polynomial.monic_X_pow_add
                have hnd : (Polynomial.C ((-4) * xPhat) * Polynomial.X ^ 3
                    + Polynomial.C (4 * xPhat + 2) * Polynomial.X ^ 2
                    + Polynomial.C (4 * xPhat + 14) * Polynomial.X
                    + Polynomial.C (7 * xPhat - 6)).natDegree ≤ 3 := by
                  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
                  intro j hj
                  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
                    Polynomial.coeff_X_pow, Polynomial.coeff_C,
                    Polynomial.coeff_X]
                  rw [if_neg (by omega : ¬ j = 0),
                    if_neg (by omega : ¬ (1 : ℕ) = j),
                    if_neg (by omega : ¬ j = 2),
                    if_neg (by omega : ¬ j = 3)]
                  simp
                have hdeg : (Polynomial.C ((-4) * xPhat) * Polynomial.X ^ 3
                    + Polynomial.C (4 * xPhat + 2) * Polynomial.X ^ 2
                    + Polynomial.C (4 * xPhat + 14) * Polynomial.X
                    + Polynomial.C (7 * xPhat - 6)).degree
                    < ((4 : ℕ) : WithBot ℕ) := by
                  refine lt_of_le_of_lt ?_ (show ((3 : ℕ) : WithBot ℕ)
                    < ((4 : ℕ) : WithBot ℕ) from by
                    exact_mod_cast (show (3 : ℕ) < 4 by norm_num))
                  refine le_trans Polynomial.degree_le_natDegree ?_
                  exact_mod_cast hnd
                exact hdeg
              · have e : Polynomial.aeval xQ (Polynomial.X ^ 4
                    + (Polynomial.C ((-4) * xPhat) * Polynomial.X ^ 3
                      + Polynomial.C (4 * xPhat + 2) * Polynomial.X ^ 2
                      + Polynomial.C (4 * xPhat + 14) * Polynomial.X
                      + Polynomial.C (7 * xPhat - 6)))
                    = xQ ^ 4 + (-4 * xP) * xQ ^ 3 + (4 * xP + 2) * xQ ^ 2
                      + (4 * xP + 14) * xQ + (7 * xP - 6) := by
                  have hc4 : ((4 : BSD_localRing_Q 𝔮) : BSD_KbarQ) = 4 :=
                    rfl
                  have hc2 : ((2 : BSD_localRing_Q 𝔮) : BSD_KbarQ) = 2 :=
                    rfl
                  have hc6 : ((6 : BSD_localRing_Q 𝔮) : BSD_KbarQ) = 6 :=
                    rfl
                  have hc7 : ((7 : BSD_localRing_Q 𝔮) : BSD_KbarQ) = 7 :=
                    rfl
                  have hc14 : ((14 : BSD_localRing_Q 𝔮) : BSD_KbarQ) = 14 :=
                    rfl
                  have hsub : ∀ a b : BSD_localRing_Q 𝔮,
                      ((a - b : BSD_localRing_Q 𝔮) : BSD_KbarQ)
                        = (a : BSD_KbarQ) - (b : BSD_KbarQ) :=
                    fun a b => by
                      rw [sub_eq_add_neg, Subring.coe_add, Subring.coe_neg,
                        sub_eq_add_neg]
                  simp only [map_add, map_mul, map_pow, Polynomial.aeval_X,
                    Polynomial.aeval_C,
                    Algebra.algebraMap_ofSubsemiring_apply, Subring.coe_add,
                    Subring.coe_mul, hsub, Subring.coe_neg,
                    hc4, hc2, hc6, hc7, hc14]
                  rw [hxPhat]
                  ring
                have efin : Polynomial.aeval xQ (Polynomial.X ^ 4
                    + (Polynomial.C ((-4) * xPhat) * Polynomial.X ^ 3
                      + Polynomial.C (4 * xPhat + 2) * Polynomial.X ^ 2
                      + Polynomial.C (4 * xPhat + 14) * Polynomial.X
                      + Polynomial.C (7 * xPhat - 6))) = 0 := by
                  rw [e]
                  linear_combination -key
                exact efin
            exact BSD_integralAt_Q_some.mpr
              ⟨hxO, BSD_mem_localRing_Q_of_equation hxO hQ'.1⟩

/-! ## §7. Galois equivariance (S5.7) -/

theorem BSD_galois_mem_localRing_Q {𝔮 : BSD_PlaceQ}
    (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)
    (hσ : Ideal.map (BSD_intClosureEquiv_Q σ).toRingHom 𝔮.1 = 𝔮.1)
    {z : BSD_KbarQ} (hz : z ∈ BSD_localRing_Q 𝔮) :
    σ z ∈ BSD_localRing_Q 𝔮 := by
  obtain ⟨a, s, hs, hspec⟩ := BSD_mem_localRing_Q.mp hz
  refine BSD_mem_localRing_Q.mpr
    ⟨(BSD_intClosureEquiv_Q σ) a, (BSD_intClosureEquiv_Q σ) s, ?_, ?_⟩
  · intro hmem
    apply hs
    have h2 : (BSD_intClosureEquiv_Q σ) s
        ∈ Ideal.map (BSD_intClosureEquiv_Q σ).toRingHom 𝔮.1 := by
      rw [hσ]
      exact hmem
    obtain ⟨y, hy, hys⟩ := (Ideal.mem_map_iff_of_surjective _
      (BSD_intClosureEquiv_Q σ).surjective).mp h2
    have hy2 : y = s := (BSD_intClosureEquiv_Q σ).injective hys
    rwa [hy2] at hy
  · have e1 : (((BSD_intClosureEquiv_Q σ) s : BSD_IntClosureQ) :
        BSD_KbarQ) = σ (s : BSD_KbarQ) := rfl
    have e2 : (((BSD_intClosureEquiv_Q σ) a : BSD_IntClosureQ) :
        BSD_KbarQ) = σ (a : BSD_KbarQ) := rfl
    rw [e1, e2, ← map_mul, hspec]

/-- The residue-field automorphism of the split criterion,
    read as a `ℤ`-algebra hom (any ring hom between
    `ℤ`-algebras is one). -/
noncomputable def BSD_residueAutAlgHom_Q (𝔮 : BSD_PlaceQ)
    (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)
    (hσ : Ideal.map (BSD_intClosureEquiv_Q σ).toRingHom 𝔮.1 = 𝔮.1) :
    BSD_residueField_Q 𝔮 →ₐ[ℤ] BSD_residueField_Q 𝔮 :=
  (BSD_residueAut_Q 𝔮 σ hσ).toIntAlgHom

theorem BSD_residueMap_Q_galois {𝔮 : BSD_PlaceQ}
    (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)
    (hσ : Ideal.map (BSD_intClosureEquiv_Q σ).toRingHom 𝔮.1 = 𝔮.1)
    (z : BSD_localRing_Q 𝔮) :
    BSD_residueMap_Q 𝔮 ⟨σ (z : BSD_KbarQ),
        BSD_galois_mem_localRing_Q σ hσ z.2⟩
      = BSD_residueAut_Q 𝔮 σ hσ (BSD_residueMap_Q 𝔮 z) := by
  have hdenQ : BSD_residueDen_Q 𝔮 z ∉ 𝔮.1 :=
    BSD_residueDen_not_mem_Q 𝔮 z
  have hspec : (z : BSD_KbarQ)
      * ((BSD_residueDen_Q 𝔮 z : BSD_IntClosureQ) : BSD_KbarQ)
      = ((BSD_residueNum_Q 𝔮 z : BSD_IntClosureQ) : BSD_KbarQ) :=
    BSD_residue_spec_Q 𝔮 z
  have hρz : BSD_residueMap_Q 𝔮 z
      = BSD_toResidueField_Q 𝔮 (BSD_residueNum_Q 𝔮 z)
        * (BSD_toResidueField_Q 𝔮 (BSD_residueDen_Q 𝔮 z))⁻¹ := rfl
  have hσden : (BSD_intClosureEquiv_Q σ) (BSD_residueDen_Q 𝔮 z)
      ∉ 𝔮.1 := by
    intro hmem
    apply hdenQ
    have h2 : (BSD_intClosureEquiv_Q σ) (BSD_residueDen_Q 𝔮 z)
        ∈ Ideal.map (BSD_intClosureEquiv_Q σ).toRingHom 𝔮.1 := by
      rw [hσ]
      exact hmem
    obtain ⟨y, hy, hys⟩ := (Ideal.mem_map_iff_of_surjective _
      (BSD_intClosureEquiv_Q σ).surjective).mp h2
    have hy2 : y = BSD_residueDen_Q 𝔮 z :=
      (BSD_intClosureEquiv_Q σ).injective hys
    rwa [hy2] at hy
  have hσz : σ (z : BSD_KbarQ)
      * (((BSD_intClosureEquiv_Q σ) (BSD_residueDen_Q 𝔮 z) :
          BSD_IntClosureQ) : BSD_KbarQ)
      = (((BSD_intClosureEquiv_Q σ) (BSD_residueNum_Q 𝔮 z) :
          BSD_IntClosureQ) : BSD_KbarQ) := by
    have e1 : (((BSD_intClosureEquiv_Q σ) (BSD_residueDen_Q 𝔮 z) :
        BSD_IntClosureQ) : BSD_KbarQ)
        = σ ((BSD_residueDen_Q 𝔮 z : BSD_IntClosureQ) : BSD_KbarQ) := rfl
    have e2 : (((BSD_intClosureEquiv_Q σ) (BSD_residueNum_Q 𝔮 z) :
        BSD_IntClosureQ) : BSD_KbarQ)
        = σ ((BSD_residueNum_Q 𝔮 z : BSD_IntClosureQ) : BSD_KbarQ) := rfl
    rw [e1, e2, ← map_mul, hspec]
  have hLHS : BSD_residueMap_Q 𝔮 ⟨σ (z : BSD_KbarQ),
        BSD_galois_mem_localRing_Q σ hσ z.2⟩
      * BSD_toResidueField_Q 𝔮
          ((BSD_intClosureEquiv_Q σ) (BSD_residueDen_Q 𝔮 z))
      = BSD_toResidueField_Q 𝔮
          ((BSD_intClosureEquiv_Q σ) (BSD_residueNum_Q 𝔮 z)) :=
    BSD_residueMap_Q_apply_mk 𝔮 hσden _ hσz
  have hmkden : BSD_toResidueField_Q 𝔮
      ((BSD_intClosureEquiv_Q σ) (BSD_residueDen_Q 𝔮 z)) ≠ 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).not.mpr hσden
  have hRHS : BSD_residueAut_Q 𝔮 σ hσ (BSD_residueMap_Q 𝔮 z)
      = BSD_toResidueField_Q 𝔮
          ((BSD_intClosureEquiv_Q σ) (BSD_residueNum_Q 𝔮 z))
        * (BSD_toResidueField_Q 𝔮
            ((BSD_intClosureEquiv_Q σ) (BSD_residueDen_Q 𝔮 z)))⁻¹ := by
    have g1 : BSD_residueAut_Q 𝔮 σ hσ
          (BSD_toResidueField_Q 𝔮 (BSD_residueNum_Q 𝔮 z))
        = BSD_toResidueField_Q 𝔮
            ((BSD_intClosureEquiv_Q σ) (BSD_residueNum_Q 𝔮 z)) :=
      BSD_residueAut_mk_Q 𝔮 σ hσ (BSD_residueNum_Q 𝔮 z)
    have g2 : BSD_residueAut_Q 𝔮 σ hσ
          (BSD_toResidueField_Q 𝔮 (BSD_residueDen_Q 𝔮 z))
        = BSD_toResidueField_Q 𝔮
            ((BSD_intClosureEquiv_Q σ) (BSD_residueDen_Q 𝔮 z)) :=
      BSD_residueAut_mk_Q 𝔮 σ hσ (BSD_residueDen_Q 𝔮 z)
    rw [hρz, map_mul, map_inv₀, g1, g2]
  have h3 : BSD_residueMap_Q 𝔮 ⟨σ (z : BSD_KbarQ),
        BSD_galois_mem_localRing_Q σ hσ z.2⟩
      = BSD_toResidueField_Q 𝔮
          ((BSD_intClosureEquiv_Q σ) (BSD_residueNum_Q 𝔮 z))
        * (BSD_toResidueField_Q 𝔮
            ((BSD_intClosureEquiv_Q σ) (BSD_residueDen_Q 𝔮 z)))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hmkden]
    exact hLHS
  rw [h3, hRHS]

open Classical in
theorem BSD_integralAt_Q_galois {𝔮 : BSD_PlaceQ}
    (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)
    (hσ : Ideal.map (BSD_intClosureEquiv_Q σ).toRingHom 𝔮.1 = 𝔮.1)
    {P : BSD_E143Points BSD_KbarQ} (hP : BSD_integralAt_Q 𝔮 P) :
    BSD_integralAt_Q 𝔮 (BSD_galoisAction_Q σ P) := by
  cases P with
  | zero =>
      exact BSD_integralAt_Q_zero 𝔮
  | some x y h =>
      have hmap : BSD_galoisAction_Q σ (Point.some x y h)
          = WeierstrassCurve.Affine.Point.map σ.toAlgHom
              (Point.some x y h) := rfl
      rw [hmap, WeierstrassCurve.Affine.Point.map_some]
      obtain ⟨hx, hy⟩ := BSD_integralAt_Q_some.mp hP
      exact BSD_integralAt_Q_some.mpr
        ⟨BSD_galois_mem_localRing_Q σ hσ hx,
          BSD_galois_mem_localRing_Q σ hσ hy⟩

open Classical in
theorem BSD_reducePoint_Q_galois {𝔮 : BSD_PlaceQ}
    (hΔ : (BSD_E143ResidueCurve_Q 𝔮).Δ ≠ 0)
    (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)
    (hσ : Ideal.map (BSD_intClosureEquiv_Q σ).toRingHom 𝔮.1 = 𝔮.1)
    (P : BSD_E143Points BSD_KbarQ) (hP : BSD_integralAt_Q 𝔮 P) :
    BSD_reducePoint_Q 𝔮 hΔ (BSD_galoisAction_Q σ P)
        (BSD_integralAt_Q_galois σ hσ hP)
      = WeierstrassCurve.Affine.Point.map
          (BSD_residueAutAlgHom_Q 𝔮 σ hσ)
          (BSD_reducePoint_Q 𝔮 hΔ P hP) := by
  cases P with
  | zero =>
      rfl
  | some x y h =>
      obtain ⟨hx, hy⟩ := BSD_integralAt_Q_some.mp hP
      have hmap : BSD_galoisAction_Q σ (Point.some x y h)
          = WeierstrassCurve.Affine.Point.map σ.toAlgHom
              (Point.some x y h) := rfl
      show (Point.some
              (BSD_residueMap_Q 𝔮 ⟨σ x, BSD_galois_mem_localRing_Q σ hσ hx⟩)
              (BSD_residueMap_Q 𝔮 ⟨σ y, BSD_galois_mem_localRing_Q σ hσ hy⟩)
              _
            : WeierstrassCurve.Affine.Point (BSD_E143ResidueCurve_Q 𝔮))
          = Point.some
              ((BSD_residueAutAlgHom_Q 𝔮 σ hσ)
                (BSD_residueMap_Q 𝔮 ⟨x, hx⟩))
              ((BSD_residueAutAlgHom_Q 𝔮 σ hσ)
                (BSD_residueMap_Q 𝔮 ⟨y, hy⟩)) _
      congr 1
      · exact BSD_residueMap_Q_galois σ hσ ⟨x, hx⟩
      · exact BSD_residueMap_Q_galois σ hσ ⟨y, hy⟩

/-! ## §8. The pole estimate (S5.8) -/

/-- Core estimate: a square of a quotient `num / den` with
    `ρ num ≠ 0` and `ρ den = 0` is never in `O_𝔮`. -/
theorem BSD_sq_div_not_mem_localRing_Q {𝔮 : BSD_PlaceQ}
    {num den : BSD_KbarQ} (hnum : num ∈ BSD_localRing_Q 𝔮)
    (hden : den ∈ BSD_localRing_Q 𝔮) (hden0 : den ≠ 0)
    (hρnum : BSD_residueMap_Q 𝔮 ⟨num, hnum⟩ ≠ 0)
    (hρden : BSD_residueMap_Q 𝔮 ⟨den, hden⟩ = 0) :
    ∀ ℓ : BSD_KbarQ, ℓ * den = num →
      ℓ ^ 2 ∉ BSD_localRing_Q 𝔮 := by
  intro ℓ hℓ hmem
  have hsq : num ^ 2 = ℓ ^ 2 * den ^ 2 := by
    have h : num = ℓ * den := hℓ.symm
    rw [h]
    ring
  have hO : (⟨num, hnum⟩ ^ 2 : BSD_localRing_Q 𝔮)
      = ⟨ℓ ^ 2, hmem⟩ * (⟨den, hden⟩ ^ 2) :=
    Subtype.ext hsq
  have hρ := congrArg (BSD_residueMap_Q 𝔮) hO
  rw [map_mul, map_pow, map_pow, hρden] at hρ
  have hfin : BSD_residueMap_Q 𝔮 ⟨num, hnum⟩ ^ 2 = 0 := by
    rw [hρ]
    simp
  exact hρnum ((pow_eq_zero_iff (show (2 : ℕ) ≠ 0 by norm_num)).mp hfin)

open Classical in
theorem BSD_sub_X_not_mem_localRing_Q {𝔮 : BSD_PlaceQ}
    {A B : BSD_E143Points BSD_KbarQ}
    {xA yA xB yB : BSD_KbarQ}
    {hA : WeierstrassCurve.Affine.Nonsingular
      (BSD_E143.baseChange BSD_KbarQ) xA yA}
    {hB : WeierstrassCurve.Affine.Nonsingular
      (BSD_E143.baseChange BSD_KbarQ) xB yB}
    (hAeq : A = Point.some xA yA hA) (hBeq : B = Point.some xB yB hB)
    (hAi : BSD_integralAt_Q 𝔮 A) (hBi : BSD_integralAt_Q 𝔮 B)
    (hx : xA ≠ xB)
    (hden : BSD_residueMap_Q 𝔮
      ⟨xA - xB, Subring.sub_mem _
        (BSD_integralAt_Q_some.mp (hAeq ▸ hAi)).1
        (BSD_integralAt_Q_some.mp (hBeq ▸ hBi)).1⟩ = 0)
    (hnum : BSD_residueMap_Q 𝔮
      ⟨yA + yB + 1, add_mem (add_mem
        (BSD_integralAt_Q_some.mp (hAeq ▸ hAi)).2
        (BSD_integralAt_Q_some.mp (hBeq ▸ hBi)).2)
        (Subring.one_mem _)⟩ ≠ 0) :
    ∀ (x y : BSD_KbarQ)
      (h : WeierstrassCurve.Affine.Nonsingular
        (BSD_E143.baseChange BSD_KbarQ) x y),
      A - B = Point.some x y h → x ∉ BSD_localRing_Q 𝔮 := by
  subst hAeq
  subst hBeq
  obtain ⟨hxA, hyA⟩ := BSD_integralAt_Q_some.mp hAi
  obtain ⟨hxB, hyB⟩ := BSD_integralAt_Q_some.mp hBi
  intro x y h hsub hxmem
  have hnegY : WeierstrassCurve.Affine.negY
        (BSD_E143.baseChange BSD_KbarQ) xB yB = -yB - 1 := by
    simp only [WeierstrassCurve.Affine.negY,
      WeierstrassCurve.baseChange, WeierstrassCurve.map, BSD_E143,
      map_neg, map_one, map_zero, map_ofNat]
    ring
  set ℓ := WeierstrassCurve.Affine.slope (BSD_E143.baseChange BSD_KbarQ)
    xA xB yA (WeierstrassCurve.Affine.negY
      (BSD_E143.baseChange BSD_KbarQ) xB yB) with hℓdef
  have hsum : (Point.some xA yA hA : BSD_E143Points BSD_KbarQ)
        - Point.some xB yB hB
      = Point.some
          (WeierstrassCurve.Affine.addX (BSD_E143.baseChange BSD_KbarQ)
            xA xB ℓ)
          (WeierstrassCurve.Affine.addY (BSD_E143.baseChange BSD_KbarQ)
            xA xB yA ℓ)
          (WeierstrassCurve.Affine.nonsingular_add hA
            ((WeierstrassCurve.Affine.nonsingular_neg xB yB).mpr hB)
            (fun hxy => hx hxy.left)) := by
    rw [sub_eq_add_neg, Point.neg_some, Point.add_of_X_ne hx]
  have hx2 : x = WeierstrassCurve.Affine.addX
      (BSD_E143.baseChange BSD_KbarQ) xA xB ℓ := by
    have hEq : Point.some
          (WeierstrassCurve.Affine.addX (BSD_E143.baseChange BSD_KbarQ)
            xA xB ℓ)
          (WeierstrassCurve.Affine.addY (BSD_E143.baseChange BSD_KbarQ)
            xA xB yA ℓ)
          (WeierstrassCurve.Affine.nonsingular_add hA
            ((WeierstrassCurve.Affine.nonsingular_neg xB yB).mpr hB)
            (fun hxy => hx hxy.left))
        = Point.some x y h :=
      hsum.symm.trans hsub
    have h3 := hEq
    simp only [Point.some.injEq] at h3
    exact h3.1.symm
  have hℓ2 : ℓ ^ 2 ∈ BSD_localRing_Q 𝔮 := by
    have hform : WeierstrassCurve.Affine.addX
          (BSD_E143.baseChange BSD_KbarQ) xA xB ℓ
        = ℓ ^ 2 + 1 - xA - xB := by
      simp only [WeierstrassCurve.Affine.addX,
        WeierstrassCurve.baseChange, WeierstrassCurve.map, BSD_E143,
        map_neg, map_one, map_zero, map_ofNat]
      ring
    have hmem2 : ℓ ^ 2 + 1 - xA - xB ∈ BSD_localRing_Q 𝔮 := by
      rw [← hform, ← hx2]
      exact hxmem
    have : ℓ ^ 2 = (ℓ ^ 2 + 1 - xA - xB) - 1 + xA + xB := by ring
    rw [this]
    exact add_mem (add_mem (sub_mem hmem2 (Subring.one_mem _)) hxA) hxB
  have hℓ : ℓ * (xA - xB) = yA + yB + 1 := by
    have hs : ℓ = (yA + yB + 1) / (xA - xB) := by
      rw [hℓdef, WeierstrassCurve.Affine.slope_of_X_ne hx, hnegY]
      congr 1
      ring
    rw [hs]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hx)
  exact BSD_sq_div_not_mem_localRing_Q
    (add_mem (add_mem hyA hyB) (Subring.one_mem _))
    (Subring.sub_mem _ hxA hxB) (sub_ne_zero.mpr hx) hnum hden
    ℓ hℓ hℓ2

/-! ## §9. Doubling compatibility (S5.9) -/

theorem BSD_negY_mem_localRing_Q {𝔮 : BSD_PlaceQ} {x y : BSD_KbarQ}
    (hy : y ∈ BSD_localRing_Q 𝔮) :
    WeierstrassCurve.Affine.negY (BSD_E143.baseChange BSD_KbarQ) x y
      ∈ BSD_localRing_Q 𝔮 := by
  have hneg : WeierstrassCurve.Affine.negY
        (BSD_E143.baseChange BSD_KbarQ) x y = -y - 1 := by
    simp only [WeierstrassCurve.Affine.negY,
      WeierstrassCurve.baseChange, WeierstrassCurve.map, BSD_E143,
      map_neg, map_one, map_zero, map_ofNat]
    ring
  rw [hneg]
  exact sub_mem (neg_mem hy) (Subring.one_mem _)

theorem BSD_residueMap_Q_negY {𝔮 : BSD_PlaceQ} {x y : BSD_KbarQ}
    (hx : x ∈ BSD_localRing_Q 𝔮) (hy : y ∈ BSD_localRing_Q 𝔮) :
    BSD_residueMap_Q 𝔮 ⟨WeierstrassCurve.Affine.negY
        (BSD_E143.baseChange BSD_KbarQ) x y, BSD_negY_mem_localRing_Q hy⟩
      = WeierstrassCurve.Affine.negY (BSD_E143ResidueCurve_Q 𝔮)
          (BSD_residueMap_Q 𝔮 ⟨x, hx⟩) (BSD_residueMap_Q 𝔮 ⟨y, hy⟩) := by
  have hneg : WeierstrassCurve.Affine.negY
        (BSD_E143.baseChange BSD_KbarQ) x y = -y - 1 := by
    simp only [WeierstrassCurve.Affine.negY,
      WeierstrassCurve.baseChange, WeierstrassCurve.map, BSD_E143,
      map_neg, map_one, map_zero, map_ofNat]
    ring
  have h1 : BSD_residueMap_Q 𝔮 ⟨WeierstrassCurve.Affine.negY
        (BSD_E143.baseChange BSD_KbarQ) x y, BSD_negY_mem_localRing_Q hy⟩
      = -BSD_residueMap_Q 𝔮 ⟨y, hy⟩ - 1 := by
    have h2 : (⟨WeierstrassCurve.Affine.negY
          (BSD_E143.baseChange BSD_KbarQ) x y,
          BSD_negY_mem_localRing_Q hy⟩ : BSD_localRing_Q 𝔮)
        = -⟨y, hy⟩ - 1 := by
      apply Subtype.ext
      show WeierstrassCurve.Affine.negY (BSD_E143.baseChange BSD_KbarQ)
          x y
        = ((-⟨y, hy⟩ - 1 : BSD_localRing_Q 𝔮) : BSD_KbarQ)
      rw [show ((-⟨y, hy⟩ - 1 : BSD_localRing_Q 𝔮) : BSD_KbarQ)
        = -y - 1 from rfl]
      exact hneg
    rw [h2]
    simp only [map_sub, map_neg, map_one]
  rw [h1]
  simp only [WeierstrassCurve.Affine.negY, BSD_E143ResidueCurve_Q,
    WeierstrassCurve.baseChange, WeierstrassCurve.map, BSD_E143,
    map_neg, map_one, map_zero, map_ofNat]
  ring

/-- Unit criterion: an element of `O_𝔮` with nonzero residue
    has its inverse in `O_𝔮`. -/
theorem BSD_inv_mem_localRing_Q_of_residue_ne_zero {𝔮 : BSD_PlaceQ}
    {z : BSD_KbarQ} (hz : z ∈ BSD_localRing_Q 𝔮)
    (hρ : BSD_residueMap_Q 𝔮 ⟨z, hz⟩ ≠ 0) :
    z⁻¹ ∈ BSD_localRing_Q 𝔮 := by
  obtain ⟨a, s, hs, hspec⟩ := BSD_mem_localRing_Q.mp hz
  have hmks : BSD_toResidueField_Q 𝔮 s ≠ 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).not.mpr hs
  have hmka : BSD_toResidueField_Q 𝔮 a ≠ 0 := by
    have h := BSD_residueMap_Q_apply_mk 𝔮 hs ⟨z, hz⟩ hspec
    rw [← h]
    exact mul_ne_zero hρ hmks
  have ha : a ∉ 𝔮.1 := (Ideal.Quotient.eq_zero_iff_mem).not.mp hmka
  have hz0 : z ≠ 0 := by
    intro hzz
    apply hρ
    have hze : (⟨z, hz⟩ : BSD_localRing_Q 𝔮) = 0 := Subtype.ext hzz
    rw [hze]
    exact map_zero _
  refine BSD_mem_localRing_Q.mpr ⟨s, a, ha, ?_⟩
  rw [← hspec]
  exact inv_mul_cancel_left₀ hz0 _

theorem BSD_natCast_mem_localRing_Q {𝔮 : BSD_PlaceQ} (n : ℕ) :
    ((n : BSD_KbarQ)) ∈ BSD_localRing_Q 𝔮 :=
  BSD_intClosure_mem_localRing_Q 𝔮 (n : BSD_IntClosureQ)

open Classical in
theorem BSD_reducePoint_Q_two_smul {𝔮 : BSD_PlaceQ}
    (hΔ : (BSD_E143ResidueCurve_Q 𝔮).Δ ≠ 0)
    {Q : BSD_E143Points BSD_KbarQ} (hQ : BSD_integralAt_Q 𝔮 Q)
    (h2Q : BSD_integralAt_Q 𝔮 (2 • Q)) :
    BSD_reducePoint_Q 𝔮 hΔ (2 • Q) h2Q
      = 2 • BSD_reducePoint_Q 𝔮 hΔ Q hQ := by
  classical
  cases Q with
  | zero =>
      rfl
  | some x y h =>
      obtain ⟨hx, hy⟩ := BSD_integralAt_Q_some.mp hQ
      by_cases hy2 : y = WeierstrassCurve.Affine.negY
          (BSD_E143.baseChange BSD_KbarQ) x y
      · have hQQ : (2 : ℕ) • (Point.some x y h :
            BSD_E143Points BSD_KbarQ) = 0 := by
          rw [two_nsmul]
          exact Point.add_of_Y_eq rfl hy2
        have hLHS : BSD_reducePoint_Q 𝔮 hΔ
              ((2 : ℕ) • (Point.some x y h : BSD_E143Points BSD_KbarQ))
              h2Q = 0 := by
          simp only [hQQ]
          exact BSD_reducePoint_Q_zero 𝔮 hΔ _
        have hρy : BSD_residueMap_Q 𝔮 ⟨y, hQ.2⟩
            = WeierstrassCurve.Affine.negY (BSD_E143ResidueCurve_Q 𝔮)
                (BSD_residueMap_Q 𝔮 ⟨x, hQ.1⟩)
                (BSD_residueMap_Q 𝔮 ⟨y, hQ.2⟩) := by
          have e1 : (⟨y, hQ.2⟩ : BSD_localRing_Q 𝔮)
              = ⟨WeierstrassCurve.Affine.negY
                  (BSD_E143.baseChange BSD_KbarQ) x y,
                  BSD_negY_mem_localRing_Q hQ.2⟩ :=
            Subtype.ext hy2
          calc BSD_residueMap_Q 𝔮 ⟨y, hQ.2⟩
              = BSD_residueMap_Q 𝔮 ⟨WeierstrassCurve.Affine.negY
                    (BSD_E143.baseChange BSD_KbarQ) x y,
                    BSD_negY_mem_localRing_Q hQ.2⟩ :=
                congrArg _ e1
            _ = WeierstrassCurve.Affine.negY (BSD_E143ResidueCurve_Q 𝔮)
                  (BSD_residueMap_Q 𝔮 ⟨x, hQ.1⟩)
                  (BSD_residueMap_Q 𝔮 ⟨y, hQ.2⟩) :=
                BSD_residueMap_Q_negY hQ.1 hQ.2
        have hRHS : (2 : ℕ) • BSD_reducePoint_Q 𝔮 hΔ
              (Point.some x y h) hQ = 0 := by
          rw [two_nsmul, BSD_reducePoint_Q_some,
            Point.add_of_Y_eq rfl hρy]
        exact hLHS.trans hRHS.symm
      · -- slope data, as in §6
        have hden : (2 : BSD_KbarQ) * y + 1 ≠ 0 := by
          intro hd
          apply hy2
          show y = WeierstrassCurve.Affine.negY
            (BSD_E143.baseChange BSD_KbarQ) x y
          simp only [WeierstrassCurve.Affine.negY,
            WeierstrassCurve.baseChange, WeierstrassCurve.map, BSD_E143,
            map_neg, map_one, map_zero, map_ofNat]
          linear_combination hd
        have hslope : WeierstrassCurve.Affine.slope
              (BSD_E143.baseChange BSD_KbarQ) x x y y * (2 * y + 1)
            = 3 * x ^ 2 - 2 * x - 1 := by
          have hs : WeierstrassCurve.Affine.slope
                (BSD_E143.baseChange BSD_KbarQ) x x y y
              = (3 * x ^ 2 - 2 * x - 1) / (2 * y + 1) := by
            rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy2]
            congr 1
            · simp only [WeierstrassCurve.baseChange,
                WeierstrassCurve.map, BSD_E143, map_neg, map_one,
                map_zero, map_ofNat]
              ring
            · simp only [WeierstrassCurve.Affine.negY,
                WeierstrassCurve.baseChange, WeierstrassCurve.map,
                BSD_E143, map_neg, map_one, map_zero, map_ofNat]
              ring
          rw [hs]
          exact div_mul_cancel₀ _ hden
        set ℓt := WeierstrassCurve.Affine.slope
          (BSD_E143.baseChange BSD_KbarQ) x x y y with hℓtdef
        have hsum : (2 : ℕ) • (Point.some x y h :
              BSD_E143Points BSD_KbarQ)
            = Point.some
                (WeierstrassCurve.Affine.addX
                  (BSD_E143.baseChange BSD_KbarQ) x x ℓt)
                (WeierstrassCurve.Affine.addY
                  (BSD_E143.baseChange BSD_KbarQ) x x y ℓt)
                (WeierstrassCurve.Affine.nonsingular_add h h
                  (fun hxy => hy2 hxy.right)) := by
          rw [two_nsmul]
          exact Point.add_of_Y_ne hy2
        have h2Q' : BSD_integralAt_Q 𝔮 (Point.some
              (WeierstrassCurve.Affine.addX
                (BSD_E143.baseChange BSD_KbarQ) x x ℓt)
              (WeierstrassCurve.Affine.addY
                (BSD_E143.baseChange BSD_KbarQ) x x y ℓt)
              (WeierstrassCurve.Affine.nonsingular_add h h
                (fun hxy => hy2 hxy.right))) :=
          hsum ▸ h2Q
        obtain ⟨hx2, hy2'⟩ := BSD_integralAt_Q_some.mp h2Q'
        have h1mem : (1 : BSD_KbarQ) ∈ BSD_localRing_Q 𝔮 :=
          Subring.one_mem _
        have h2mem : (2 : BSD_KbarQ) ∈ BSD_localRing_Q 𝔮 := by
          have hh : ((2 : ℕ) : BSD_KbarQ) ∈ BSD_localRing_Q 𝔮 :=
            BSD_natCast_mem_localRing_Q 2
          rwa [Nat.cast_ofNat] at hh
        have h3mem : (3 : BSD_KbarQ) ∈ BSD_localRing_Q 𝔮 := by
          have hh : ((3 : ℕ) : BSD_KbarQ) ∈ BSD_localRing_Q 𝔮 :=
            BSD_natCast_mem_localRing_Q 3
          rwa [Nat.cast_ofNat] at hh
        have hNmem : 3 * x ^ 2 - 2 * x - 1 ∈ BSD_localRing_Q 𝔮 :=
          sub_mem (sub_mem (mul_mem h3mem (pow_mem hx 2))
            (mul_mem h2mem hx)) h1mem
        have hDmem : 2 * y + 1 ∈ BSD_localRing_Q 𝔮 :=
          add_mem (mul_mem h2mem hy) h1mem
        have hneg : WeierstrassCurve.Affine.negY
              (BSD_E143ResidueCurve_Q 𝔮) (BSD_residueMap_Q 𝔮 ⟨x, hx⟩)
              (BSD_residueMap_Q 𝔮 ⟨y, hy⟩)
            = -BSD_residueMap_Q 𝔮 ⟨y, hy⟩ - 1 := by
          simp only [WeierstrassCurve.Affine.negY,
            BSD_E143ResidueCurve_Q, WeierstrassCurve.baseChange,
            WeierstrassCurve.map, BSD_E143, map_neg, map_one, map_zero,
            map_ofNat]
          ring
        have hc2 : ((2 : BSD_localRing_Q 𝔮) : BSD_KbarQ) = 2 := rfl
        have hc3 : ((3 : BSD_localRing_Q 𝔮) : BSD_KbarQ) = 3 := rfl
        have hρN : BSD_residueMap_Q 𝔮 ⟨3 * x ^ 2 - 2 * x - 1, hNmem⟩
            = 3 * (BSD_residueMap_Q 𝔮 ⟨x, hx⟩) ^ 2
              - 2 * BSD_residueMap_Q 𝔮 ⟨x, hx⟩ - 1 := by
          have e : (⟨3 * x ^ 2 - 2 * x - 1, hNmem⟩ :
                BSD_localRing_Q 𝔮)
              = 3 * ⟨x, hx⟩ ^ 2 - 2 * ⟨x, hx⟩ - 1 :=
            Subtype.ext (by push_cast [hc2, hc3]; ring)
          rw [e]
          simp only [map_sub, map_mul, map_pow, map_ofNat, map_one]
        have hρD : BSD_residueMap_Q 𝔮 ⟨2 * y + 1, hDmem⟩
            = 2 * BSD_residueMap_Q 𝔮 ⟨y, hy⟩ + 1 := by
          have e : (⟨2 * y + 1, hDmem⟩ : BSD_localRing_Q 𝔮)
              = 2 * ⟨y, hy⟩ + 1 :=
            Subtype.ext (by push_cast [hc2]; ring)
          rw [e]
          simp only [map_add, map_mul, map_ofNat, map_one]
        by_cases hκ : BSD_residueMap_Q 𝔮 ⟨y, hy⟩
            = WeierstrassCurve.Affine.negY (BSD_E143ResidueCurve_Q 𝔮)
                (BSD_residueMap_Q 𝔮 ⟨x, hx⟩) (BSD_residueMap_Q 𝔮 ⟨y, hy⟩)
        · -- vacuous: `x (2Q)` would have a pole at `𝔮`
          exfalso
          have hκ' : BSD_residueMap_Q 𝔮 ⟨y, hy⟩
              = -BSD_residueMap_Q 𝔮 ⟨y, hy⟩ - 1 := hneg ▸ hκ
          have hκ0 : (2 : BSD_residueField_Q 𝔮)
              * BSD_residueMap_Q 𝔮 ⟨y, hy⟩ + 1 = 0 := by
            linear_combination hκ'
          have hρD0 : BSD_residueMap_Q 𝔮 ⟨2 * y + 1, hDmem⟩ = 0 := by
            rw [hρD]
            exact hκ0
          have hpf := (WeierstrassCurve.Affine.nonsingular_iff' _ _).mp
            (BSD_residueCurve_nonsingular_of 𝔮 hΔ hx hy h)
          have hN : (3 : BSD_residueField_Q 𝔮)
                * (BSD_residueMap_Q 𝔮 ⟨x, hx⟩) ^ 2
                - 2 * BSD_residueMap_Q 𝔮 ⟨x, hx⟩ - 1 ≠ 0 := by
            rcases hpf.2 with h1 | h2
            · have e : (BSD_E143ResidueCurve_Q 𝔮).a₁
                    * BSD_residueMap_Q 𝔮 ⟨y, hy⟩
                  - (3 * (BSD_residueMap_Q 𝔮 ⟨x, hx⟩) ^ 2
                    + 2 * (BSD_E143ResidueCurve_Q 𝔮).a₂
                      * BSD_residueMap_Q 𝔮 ⟨x, hx⟩
                    + (BSD_E143ResidueCurve_Q 𝔮).a₄)
                  = -(3 * (BSD_residueMap_Q 𝔮 ⟨x, hx⟩) ^ 2
                    - 2 * BSD_residueMap_Q 𝔮 ⟨x, hx⟩ - 1) := by
                simp only [BSD_E143ResidueCurve_Q,
                  WeierstrassCurve.baseChange, WeierstrassCurve.map,
                  BSD_E143, map_neg, map_one, map_zero, map_ofNat]
                ring
              rw [e] at h1
              exact neg_ne_zero.mp h1
            · exfalso
              apply h2
              have e : 2 * BSD_residueMap_Q 𝔮 ⟨y, hy⟩
                  + (BSD_E143ResidueCurve_Q 𝔮).a₁
                    * BSD_residueMap_Q 𝔮 ⟨x, hx⟩
                  + (BSD_E143ResidueCurve_Q 𝔮).a₃
                  = 2 * BSD_residueMap_Q 𝔮 ⟨y, hy⟩ + 1 := by
                simp only [BSD_E143ResidueCurve_Q,
                  WeierstrassCurve.baseChange, WeierstrassCurve.map,
                  BSD_E143, map_neg, map_one, map_zero, map_ofNat]
                ring
              rw [e]
              exact hκ0
          have hℓt2 : ℓt ^ 2 ∈ BSD_localRing_Q 𝔮 := by
            have hform : WeierstrassCurve.Affine.addX
                  (BSD_E143.baseChange BSD_KbarQ) x x ℓt
                = ℓt ^ 2 + 1 - 2 * x := by
              simp only [WeierstrassCurve.Affine.addX,
                WeierstrassCurve.baseChange, WeierstrassCurve.map,
                BSD_E143, map_neg, map_one, map_zero, map_ofNat]
              ring
            have hxx : ℓt ^ 2
                = WeierstrassCurve.Affine.addX
                    (BSD_E143.baseChange BSD_KbarQ) x x ℓt
                  - 1 + 2 * x := by
              rw [hform]
              ring
            rw [hxx]
            exact add_mem (sub_mem hx2 h1mem) (mul_mem h2mem hx)
          exact (BSD_sq_div_not_mem_localRing_Q hNmem hDmem hden
            (hρN.symm ▸ hN) hρD0 ℓt hslope) hℓt2
        · -- the tangent slope is a unit at `𝔮`
          have hρDne : BSD_residueMap_Q 𝔮 ⟨2 * y + 1, hDmem⟩ ≠ 0 := by
            rw [hρD]
            intro hd
            apply hκ
            rw [hneg]
            linear_combination hd
          have hℓtmem : ℓt ∈ BSD_localRing_Q 𝔮 := by
            have e : ℓt = (3 * x ^ 2 - 2 * x - 1) * (2 * y + 1)⁻¹ := by
              calc ℓt = ℓt * ((2 * y + 1) * (2 * y + 1)⁻¹) := by
                    rw [mul_inv_cancel₀ hden, mul_one]
                _ = (3 * x ^ 2 - 2 * x - 1) * (2 * y + 1)⁻¹ := by
                    rw [← mul_assoc, hslope]
            rw [e]
            exact mul_mem hNmem
              (BSD_inv_mem_localRing_Q_of_residue_ne_zero hDmem hρDne)
          have hρℓt : BSD_residueMap_Q 𝔮 ⟨ℓt, hℓtmem⟩
              = WeierstrassCurve.Affine.slope (BSD_E143ResidueCurve_Q 𝔮)
                  (BSD_residueMap_Q 𝔮 ⟨x, hx⟩) (BSD_residueMap_Q 𝔮 ⟨x, hx⟩)
                  (BSD_residueMap_Q 𝔮 ⟨y, hy⟩)
                  (BSD_residueMap_Q 𝔮 ⟨y, hy⟩) := by
            have hsκ : WeierstrassCurve.Affine.slope
                  (BSD_E143ResidueCurve_Q 𝔮) (BSD_residueMap_Q 𝔮 ⟨x, hx⟩)
                  (BSD_residueMap_Q 𝔮 ⟨x, hx⟩) (BSD_residueMap_Q 𝔮 ⟨y, hy⟩)
                  (BSD_residueMap_Q 𝔮 ⟨y, hy⟩)
                = (3 * (BSD_residueMap_Q 𝔮 ⟨x, hx⟩) ^ 2
                    - 2 * BSD_residueMap_Q 𝔮 ⟨x, hx⟩ - 1)
                  / (2 * BSD_residueMap_Q 𝔮 ⟨y, hy⟩ + 1) := by
              rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hκ]
              congr 1
              · simp only [BSD_E143ResidueCurve_Q,
                  WeierstrassCurve.baseChange, WeierstrassCurve.map,
                  BSD_E143, map_neg, map_one, map_zero, map_ofNat]
                ring
              · rw [hneg]
                ring
            have hmul : (⟨ℓt, hℓtmem⟩ : BSD_localRing_Q 𝔮)
                  * ⟨2 * y + 1, hDmem⟩
                = ⟨3 * x ^ 2 - 2 * x - 1, hNmem⟩ :=
              Subtype.ext hslope
            have hρmul := congrArg (BSD_residueMap_Q 𝔮) hmul
            rw [map_mul] at hρmul
            rw [hsκ, ← hρN, ← hρD, eq_div_iff_mul_eq hρDne]
            exact hρmul
          have hcoordX : BSD_residueMap_Q 𝔮
                ⟨WeierstrassCurve.Affine.addX
                  (BSD_E143.baseChange BSD_KbarQ) x x ℓt, hx2⟩
              = WeierstrassCurve.Affine.addX (BSD_E143ResidueCurve_Q 𝔮)
                  (BSD_residueMap_Q 𝔮 ⟨x, hx⟩) (BSD_residueMap_Q 𝔮 ⟨x, hx⟩)
                  (WeierstrassCurve.Affine.slope
                    (BSD_E143ResidueCurve_Q 𝔮) (BSD_residueMap_Q 𝔮 ⟨x, hx⟩)
                    (BSD_residueMap_Q 𝔮 ⟨x, hx⟩)
                    (BSD_residueMap_Q 𝔮 ⟨y, hy⟩)
                    (BSD_residueMap_Q 𝔮 ⟨y, hy⟩)) := by
            have hform : WeierstrassCurve.Affine.addX
                  (BSD_E143.baseChange BSD_KbarQ) x x ℓt
                = ℓt ^ 2 + 1 - 2 * x := by
              simp only [WeierstrassCurve.Affine.addX,
                WeierstrassCurve.baseChange, WeierstrassCurve.map,
                BSD_E143, map_neg, map_one, map_zero, map_ofNat]
              ring
            have e : (⟨WeierstrassCurve.Affine.addX
                    (BSD_E143.baseChange BSD_KbarQ) x x ℓt, hx2⟩ :
                  BSD_localRing_Q 𝔮)
                = ⟨ℓt, hℓtmem⟩ ^ 2 + 1 - 2 * ⟨x, hx⟩ :=
              Subtype.ext (by push_cast [hc2]; exact hform)
            rw [e]
            simp only [map_add, map_sub, map_mul, map_pow, map_ofNat,
              map_one]
            rw [hρℓt]
            simp only [WeierstrassCurve.Affine.addX,
              BSD_E143ResidueCurve_Q, WeierstrassCurve.baseChange,
              WeierstrassCurve.map, BSD_E143, map_neg, map_one, map_zero,
              map_ofNat]
            ring
          have hcoordY : BSD_residueMap_Q 𝔮
                ⟨WeierstrassCurve.Affine.addY
                  (BSD_E143.baseChange BSD_KbarQ) x x y ℓt, hy2'⟩
              = WeierstrassCurve.Affine.addY (BSD_E143ResidueCurve_Q 𝔮)
                  (BSD_residueMap_Q 𝔮 ⟨x, hx⟩) (BSD_residueMap_Q 𝔮 ⟨x, hx⟩)
                  (BSD_residueMap_Q 𝔮 ⟨y, hy⟩)
                  (WeierstrassCurve.Affine.slope
                    (BSD_E143ResidueCurve_Q 𝔮) (BSD_residueMap_Q 𝔮 ⟨x, hx⟩)
                    (BSD_residueMap_Q 𝔮 ⟨x, hx⟩)
                    (BSD_residueMap_Q 𝔮 ⟨y, hy⟩)
                    (BSD_residueMap_Q 𝔮 ⟨y, hy⟩)) := by
            have hformY : WeierstrassCurve.Affine.addY
                  (BSD_E143.baseChange BSD_KbarQ) x x y ℓt
                = WeierstrassCurve.Affine.negY
                    (BSD_E143.baseChange BSD_KbarQ)
                    (WeierstrassCurve.Affine.addX
                      (BSD_E143.baseChange BSD_KbarQ) x x ℓt)
                    (ℓt * (WeierstrassCurve.Affine.addX
                        (BSD_E143.baseChange BSD_KbarQ) x x ℓt - x)
                      + y) := rfl
            have hmemNA : ℓt * (WeierstrassCurve.Affine.addX
                    (BSD_E143.baseChange BSD_KbarQ) x x ℓt - x) + y
                  ∈ BSD_localRing_Q 𝔮 :=
              add_mem (mul_mem hℓtmem (sub_mem hx2 hx)) hy
            have e : (⟨WeierstrassCurve.Affine.addY
                    (BSD_E143.baseChange BSD_KbarQ) x x y ℓt, hy2'⟩ :
                  BSD_localRing_Q 𝔮)
                = ⟨WeierstrassCurve.Affine.negY
                    (BSD_E143.baseChange BSD_KbarQ)
                    (WeierstrassCurve.Affine.addX
                      (BSD_E143.baseChange BSD_KbarQ) x x ℓt)
                    (ℓt * (WeierstrassCurve.Affine.addX
                        (BSD_E143.baseChange BSD_KbarQ) x x ℓt - x)
                      + y), BSD_negY_mem_localRing_Q hmemNA⟩ :=
              Subtype.ext hformY
            rw [e, BSD_residueMap_Q_negY hx2 hmemNA]
            have hρNA : BSD_residueMap_Q 𝔮
                  ⟨ℓt * (WeierstrassCurve.Affine.addX
                      (BSD_E143.baseChange BSD_KbarQ) x x ℓt - x) + y,
                    hmemNA⟩
                = (WeierstrassCurve.Affine.slope
                      (BSD_E143ResidueCurve_Q 𝔮)
                      (BSD_residueMap_Q 𝔮 ⟨x, hx⟩)
                      (BSD_residueMap_Q 𝔮 ⟨x, hx⟩)
                      (BSD_residueMap_Q 𝔮 ⟨y, hy⟩)
                      (BSD_residueMap_Q 𝔮 ⟨y, hy⟩))
                  * (WeierstrassCurve.Affine.addX
                      (BSD_E143ResidueCurve_Q 𝔮)
                      (BSD_residueMap_Q 𝔮 ⟨x, hx⟩)
                      (BSD_residueMap_Q 𝔮 ⟨x, hx⟩)
                      (WeierstrassCurve.Affine.slope
                        (BSD_E143ResidueCurve_Q 𝔮)
                        (BSD_residueMap_Q 𝔮 ⟨x, hx⟩)
                        (BSD_residueMap_Q 𝔮 ⟨x, hx⟩)
                        (BSD_residueMap_Q 𝔮 ⟨y, hy⟩)
                        (BSD_residueMap_Q 𝔮 ⟨y, hy⟩))
                    - BSD_residueMap_Q 𝔮 ⟨x, hx⟩)
                  + BSD_residueMap_Q 𝔮 ⟨y, hy⟩ := by
              have e2 : (⟨ℓt * (WeierstrassCurve.Affine.addX
                      (BSD_E143.baseChange BSD_KbarQ) x x ℓt - x) + y,
                    hmemNA⟩ : BSD_localRing_Q 𝔮)
                  = ⟨ℓt, hℓtmem⟩ * (⟨WeierstrassCurve.Affine.addX
                        (BSD_E143.baseChange BSD_KbarQ) x x ℓt, hx2⟩
                      - ⟨x, hx⟩) + ⟨y, hy⟩ :=
                Subtype.ext (by push_cast [hc2, hc3]; rfl)
              rw [e2]
              simp only [map_add, map_mul, map_sub]
              rw [hρℓt, hcoordX]
            rw [hρNA, hcoordX]
            simp only [WeierstrassCurve.Affine.addY,
              WeierstrassCurve.Affine.negAddY]
          have hκ2 : BSD_residueMap_Q 𝔮 ⟨y, hQ.2⟩
              ≠ WeierstrassCurve.Affine.negY (BSD_E143ResidueCurve_Q 𝔮)
                  (BSD_residueMap_Q 𝔮 ⟨x, hQ.1⟩)
                  (BSD_residueMap_Q 𝔮 ⟨y, hQ.2⟩) := hκ
          simp only [hsum, BSD_reducePoint_Q_some, two_nsmul,
            Point.add_of_Y_ne hκ2]
          congr 1

end Towers.BSD
