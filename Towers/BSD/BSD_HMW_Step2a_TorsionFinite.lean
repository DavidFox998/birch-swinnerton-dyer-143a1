import Towers.BSD.BSD_HMW_Step2a_Halving

/-!
# BSD_HMW_Step2a_TorsionFinite — K3 sprint, Item 0: E[2] is finite

Sprint: K3 (David's word 2026-12-29). The coefficient group
`BSD_E2` — the 2-torsion of E(K̄) — is finite. A nonzero
2-torsion point `some x y h` has its x-coordinate a root of the
two-torsion polynomial (`Affine.isRoot_twoTorsionPolynomial_of_add_self`),
a nonzero cubic, so there are finitely many possible
x-coordinates; and the x-coordinate determines the point,
because a 2-torsion point satisfies `y = negY x y`, i.e.
`2y = −(a₁x + a₃)`, and `2 ≠ 0` in `K̄`. Hence the
x-coordinate map injects `BSD_E2` into
`Option {x // IsRoot (two-torsion polynomial) x}`, a finite
type. This is the coefficient finiteness the counting assembly
(Item 4a) consumes: Galois acts on `BSD_E2` through a finite
group of automorphisms.
-/

namespace Towers.BSD

open WeierstrassCurve Polynomial

/-- The x-coordinate of a point of E(K̄), read as `0` at the
    point at infinity. -/
noncomputable def BSD_xCoord : BSD_E143Points BSD_Kbar43 → BSD_Kbar43
  | .zero => 0
  | .some x _ _ => x

open Classical in
/-- The x-coordinate of a nonzero 2-torsion point is a root of
    the two-torsion polynomial. -/
theorem BSD_isRoot_xCoord {P : BSD_E143Points BSD_Kbar43}
    (hP : P ∈ BSD_E2) (h0 : P ≠ 0) :
    (BSD_Ebar.twoTorsionPolynomial.toPoly).IsRoot (BSD_xCoord P) := by
  cases P with
  | zero => exact absurd Affine.Point.zero_def.symm h0
  | some x y h =>
    refine Affine.Point.isRoot_twoTorsionPolynomial_of_add_self h ?_
    have h2 : (2 : ℕ) • Affine.Point.some x y h = 0 := BSD_mem_E2.mp hP
    rwa [two_nsmul] at h2

open Classical in
/-- On 2-torsion points, the x-coordinate is injective: a
    2-torsion point satisfies `y = negY x y`, which pins `y`
    to `−(a₁x + a₃)/2`. -/
theorem BSD_xCoord_injOn_E2 {P Q : BSD_E143Points BSD_Kbar43}
    (hP : P ∈ BSD_E2) (hQ : Q ∈ BSD_E2)
    (h0P : P ≠ 0) (h0Q : Q ≠ 0) (h : BSD_xCoord P = BSD_xCoord Q) :
    P = Q := by
  cases P with
  | zero => exact absurd Affine.Point.zero_def.symm h0P
  | some x y hPns =>
    cases Q with
    | zero => exact absurd Affine.Point.zero_def.symm h0Q
    | some x' y' hQns =>
      have hx : x = x' := h
      subst hx
      have hy : y = -y - BSD_Ebar.a₁ * x - BSD_Ebar.a₃ := by
        by_contra hne
        have hne' : y ≠ BSD_Ebar.negY x y := hne
        have h2 : (2 : ℕ) • Affine.Point.some x y hPns = 0 := BSD_mem_E2.mp hP
        rw [two_nsmul, Affine.Point.add_self_of_Y_ne hne'] at h2
        exact Affine.Point.some_ne_zero _ h2
      have hy' : y' = -y' - BSD_Ebar.a₁ * x - BSD_Ebar.a₃ := by
        by_contra hne
        have hne' : y' ≠ BSD_Ebar.negY x y' := hne
        have h2 : (2 : ℕ) • Affine.Point.some x y' hQns = 0 := BSD_mem_E2.mp hQ
        rw [two_nsmul, Affine.Point.add_self_of_Y_ne hne'] at h2
        exact Affine.Point.some_ne_zero _ h2
      have h2y : 2 * y = 2 * y' := by
        have e1 : 2 * y = -(BSD_Ebar.a₁ * x + BSD_Ebar.a₃) := by
          linear_combination hy
        have e2 : 2 * y' = -(BSD_Ebar.a₁ * x + BSD_Ebar.a₃) := by
          linear_combination hy'
        rw [e1, e2]
      have hyy : y = y' :=
        mul_left_cancel₀ (show (2 : BSD_Kbar43) ≠ 0 from two_ne_zero) h2y
      subst hyy
      rfl

open Classical in
/-- **Item 0 — `Finite BSD_E2`**: the 2-torsion group of
    E(K̄) is finite. -/
theorem BSD_E2_finite : Finite BSD_E2 := by
  classical
  have hp0 : BSD_Ebar.twoTorsionPolynomial.toPoly ≠ 0 := by
    intro h
    have hc := congrArg (fun p : BSD_Kbar43[X] => p.coeff 3) h
    simp only [coeff_zero] at hc
    rw [Cubic.coeff_eq_a] at hc
    change (4 : BSD_Kbar43) = 0 at hc
    exact (by norm_num : (4 : BSD_Kbar43) ≠ 0) hc
  haveI : Fintype {x // (BSD_Ebar.twoTorsionPolynomial.toPoly).IsRoot x} :=
    (Polynomial.finite_setOfPred_isRoot hp0).fintype
  haveI : Finite {x // (BSD_Ebar.twoTorsionPolynomial.toPoly).IsRoot x} :=
    Finite.of_fintype _
  refine Finite.of_injective
    (fun P : BSD_E2 => (if h : P.1 = 0 then none else
      some ⟨BSD_xCoord P.1, BSD_isRoot_xCoord P.2 h⟩ :
      Option {x // (BSD_Ebar.twoTorsionPolynomial.toPoly).IsRoot x})) ?_
  intro P Q hPQ
  by_cases hP0 : P.1 = 0
  · by_cases hQ0 : Q.1 = 0
    · exact Subtype.ext (hP0.trans hQ0.symm)
    · exfalso
      simp [hP0, hQ0] at hPQ
  · by_cases hQ0 : Q.1 = 0
    · exfalso
      simp [hP0, hQ0] at hPQ
    · have hcoord : BSD_xCoord P.1 = BSD_xCoord Q.1 := by
        simp [hP0, hQ0] at hPQ
        exact hPQ
      exact Subtype.ext (BSD_xCoord_injOn_E2 P.2 Q.2 hP0 hQ0 hcoord)

end Towers.BSD
