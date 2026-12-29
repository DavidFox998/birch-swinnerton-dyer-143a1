import Towers.BSD.BSD_KolyvaginGrounding

/-!
# BSD_SchaeferAlgebra — B3-1: Schaefer stem field + square classes

Brick B3-1 of the B(iii) Schaefer-algebra Selmer redefinition
(`SCOPING-B-III-2026-12-20.md` §3), fired by David Fox's word
2026-12-20. The stem field of the 2-division cubic of 143a1 and
its square-class group — the finite object the redefinition
computes in. B3-1 only: no norm map, no local conditions, no
comparison map, no Selmer redefinition (supersede-in-place is
B3-4).

Model-internal throughout. Identification OPEN. (KLG) and
(GEN₂) truth OPEN in both directions; B(iii) bypasses them, it
does not decide them. The old abstract Selmer still stands
until B3-4. No Sel² = 0 / Ш[2] = 0 claim.

The cubic's coefficients are verified against the landed curve
data in §1: `BSD_SchaeferCubic_eq_of_E143_Q` identifies the
cubic with X³ + b₂X² + 8b₄X + 16b₆ for `BSD_E143`, the
b-values computed from the landed model by
`BSD_E143_bvals_Q`. The irreducibility is the finite root
check of the scope: a rational root of the monic cubic would
be an integer dividing 112 (integral root theorem), and none
of the ten divisors of 112 is a root.
-/

namespace Towers.BSD

open Polynomial

-- ============================================================
-- §1. The Schaefer cubic and its irreducibility
-- ============================================================

/-- The Schaefer cubic over ℤ: X³ − 4X² − 16X − 112, the monic
    form of the 2-division cubic 4x³ − 4x² − 4x − 7 of 143a1
    (f(4x) = 16·(4x³ − 4x² − 4x − 7)). Integer form, carried
    for the integral root theorem. -/
noncomputable def BSD_SchaeferCubicInt_Q : ℤ[X] :=
  X ^ 3 - 4 * X ^ 2 - 16 * X - 112

/-- The Schaefer cubic over ℚ: X³ − 4X² − 16X − 112 ∈ ℚ[X],
    whose roots are the x-coordinates of the nonzero E[2]
    points, rescaled (t = 4x). -/
noncomputable def BSD_SchaeferCubic_Q : ℚ[X] :=
  X ^ 3 - 4 * X ^ 2 - 16 * X - 112

/-- The rational cubic is the integer cubic mapped to ℚ. -/
theorem BSD_SchaeferCubic_map_intCast_Q :
    BSD_SchaeferCubic_Q
      = BSD_SchaeferCubicInt_Q.map (Int.castRingHom ℚ) := by
  simp [BSD_SchaeferCubic_Q, BSD_SchaeferCubicInt_Q]

/-- The b-invariants of the landed curve `BSD_E143`
    ([0, −1, 1, −1, −2]), computed from the landed model. -/
theorem BSD_E143_bvals_Q : BSD_E143.b₂ = -4 ∧ BSD_E143.b₄ = -2
    ∧ BSD_E143.b₆ = -7 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [BSD_E143, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆]

/-- Coefficient verification against landed curve data: the
    Schaefer cubic is X³ + b₂X² + 8b₄X + 16b₆ for `BSD_E143`
    (the monic rescaling of the 2-division polynomial
    4x³ + b₂x² + 2b₄x + b₆). -/
theorem BSD_SchaeferCubic_eq_of_E143_Q : BSD_SchaeferCubic_Q =
    X ^ 3 + C BSD_E143.b₂ * X ^ 2 + C (8 * BSD_E143.b₄) * X
      + C (16 * BSD_E143.b₆) := by
  obtain ⟨h2, h4, h6⟩ := BSD_E143_bvals_Q
  rw [h2, h4, h6]
  simp only [BSD_SchaeferCubic_Q, map_neg, Polynomial.C_mul,
    Polynomial.C_ofNat]
  ring

theorem BSD_SchaeferCubic_natDegree_Q :
    BSD_SchaeferCubic_Q.natDegree = 3 := by
  show (X ^ 3 - 4 * X ^ 2 - 16 * X - 112 : ℚ[X]).natDegree = 3
  compute_degree!

theorem BSD_SchaeferCubicInt_natDegree_Q :
    BSD_SchaeferCubicInt_Q.natDegree = 3 := by
  show (X ^ 3 - 4 * X ^ 2 - 16 * X - 112 : ℤ[X]).natDegree = 3
  compute_degree!

theorem BSD_SchaeferCubic_monic_Q : BSD_SchaeferCubic_Q.Monic := by
  have h1 : BSD_SchaeferCubic_Q
      = X ^ 3 + (-4 * X ^ 2 - 16 * X - 112) := by
    show (X ^ 3 - 4 * X ^ 2 - 16 * X - 112 : ℚ[X])
      = X ^ 3 + (-4 * X ^ 2 - 16 * X - 112)
    ring
  rw [h1]
  apply monic_X_pow_add
  show (-4 * X ^ 2 - 16 * X - 112 : ℚ[X]).degree < 3
  compute_degree!

theorem BSD_SchaeferCubicInt_monic_Q :
    BSD_SchaeferCubicInt_Q.Monic := by
  have h1 : BSD_SchaeferCubicInt_Q
      = X ^ 3 + (-4 * X ^ 2 - 16 * X - 112) := by
    show (X ^ 3 - 4 * X ^ 2 - 16 * X - 112 : ℤ[X])
      = X ^ 3 + (-4 * X ^ 2 - 16 * X - 112)
    ring
  rw [h1]
  apply monic_X_pow_add
  show (-4 * X ^ 2 - 16 * X - 112 : ℤ[X]).degree < 3
  compute_degree!

theorem BSD_SchaeferCubic_ne_one_Q : BSD_SchaeferCubic_Q ≠ 1 := by
  intro h
  have h1 : BSD_SchaeferCubic_Q.natDegree
      = (1 : ℚ[X]).natDegree := by rw [h]
  rw [BSD_SchaeferCubic_natDegree_Q, natDegree_one] at h1
  exact absurd h1 (by norm_num)

/-- The finite root check: the Schaefer cubic has no rational
    root. A rational root of the monic integer cubic is an
    integer (integral root theorem) dividing 112, from the
    equation itself; the ten divisors of 112 are checked
    one by one. -/
theorem BSD_SchaeferCubic_no_root_Q (r : ℚ) :
    BSD_SchaeferCubic_Q.eval r ≠ 0 := by
  intro hr
  have haeval : aeval r BSD_SchaeferCubicInt_Q = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq,
      ← BSD_SchaeferCubic_map_intCast_Q]
    exact hr
  obtain ⟨z, hz⟩ := isInteger_of_is_root_of_monic
    BSD_SchaeferCubicInt_monic_Q haeval
  have hz2 : (z : ℚ) = r := hz
  subst hz2
  have heval : BSD_SchaeferCubic_Q.eval (z : ℚ) = 0 := hr
  simp only [BSD_SchaeferCubic_Q, eval_sub, eval_pow, eval_X,
    eval_mul, eval_ofNat] at heval
  have heq : z ^ 3 - 4 * z ^ 2 - 16 * z - 112 = 0 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    linear_combination heval
  have hdvd112 : z ∣ 112 :=
    ⟨z ^ 2 - 4 * z - 16, by linear_combination -heq⟩
  have hnat : z.natAbs ∈ Nat.divisors 112 := by
    rw [Nat.mem_divisors]
    exact ⟨Int.natAbs_dvd_natAbs.mpr hdvd112, by norm_num⟩
  have hdiv : Nat.divisors 112
      = {1, 2, 4, 7, 8, 14, 16, 28, 56, 112} := by decide
  rw [hdiv] at hnat
  simp only [Finset.mem_insert, Finset.mem_singleton] at hnat
  rcases hnat with h | h | h | h | h | h | h | h | h | h <;>
    rw [Int.natAbs_eq_iff] at h <;> rcases h with rfl | rfl <;>
    norm_num at heq

/-- Irreducibility of the Schaefer cubic over ℚ, by the
    finite root check: a monic divisor in the
    `irreducible_iff_lt_natDegree_lt` window has degree 1,
    hence a root, which the check excludes. -/
theorem BSD_SchaeferCubic_irreducible_Q :
    Irreducible BSD_SchaeferCubic_Q := by
  rw [BSD_SchaeferCubic_monic_Q.irreducible_iff_lt_natDegree_lt
    BSD_SchaeferCubic_ne_one_Q]
  intro q hq hqdeg hdvd
  rw [BSD_SchaeferCubic_natDegree_Q] at hqdeg
  simp only [Finset.mem_Ioc] at hqdeg
  obtain ⟨hlo, hhi⟩ := hqdeg
  have hq1 : q.natDegree = 1 := by omega
  have hdeg : q.degree = 1 := by
    rw [degree_eq_natDegree hq.ne_zero, hq1]
    norm_cast
  obtain ⟨r, hr⟩ := exists_root_of_degree_eq_one hdeg
  obtain ⟨s, hs⟩ := hdvd
  have hr0 : q.eval r = 0 := hr
  have hfr : BSD_SchaeferCubic_Q.eval r = 0 := by
    rw [hs, eval_mul, hr0, zero_mul]
  exact BSD_SchaeferCubic_no_root_Q r hfr

instance : Fact (Irreducible BSD_SchaeferCubic_Q) :=
  ⟨BSD_SchaeferCubic_irreducible_Q⟩

-- ============================================================
-- §2. The stem field L and the algebra A
-- ============================================================

/-- **The Schaefer stem field** L = ℚ[t]/(f), f the Schaefer
    cubic, as `AdjoinRoot f` — an `abbrev`, so the field and
    number-field instances for `AdjoinRoot` are inherited
    transparently (the landed `BSD_K43` pattern). A field by
    the irreducibility of §1. -/
noncomputable abbrev BSD_SchaeferL_Q : Type :=
  AdjoinRoot BSD_SchaeferCubic_Q

/-- **The Schaefer algebra** A: the étale ℚ-algebra of the
    2-division cubic. The cubic is irreducible, so the étale
    algebra ℚ[t]/(f) IS the field L; A is recorded as L, no
    product-of-fields form is needed for this curve. -/
noncomputable abbrev BSD_SchaeferA_Q : Type := BSD_SchaeferL_Q

/-- θ, the root of the Schaefer cubic in L — the stem root;
    the descent element is x − θ. -/
noncomputable def BSD_SchaeferTheta_Q : BSD_SchaeferL_Q :=
  AdjoinRoot.root BSD_SchaeferCubic_Q

/-- θ is a root of the Schaefer cubic. -/
theorem BSD_SchaeferTheta_aeval_Q :
    aeval BSD_SchaeferTheta_Q BSD_SchaeferCubic_Q = 0 :=
  (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self

/-- The descent-element form x − θ, for a rational
    x-coordinate x: the element of L whose square class the
    Schaefer attachment assigns to a point of x-coordinate x
    (consumed by B3-3's δ_alg). -/
noncomputable def BSD_SchaeferDescentElt_Q (x : ℚ) :
    BSD_SchaeferL_Q :=
  algebraMap ℚ BSD_SchaeferL_Q x - BSD_SchaeferTheta_Q

-- ============================================================
-- §3. Square classes Lˣ/Lˣ²
-- ============================================================

/-- The subgroup of squares of Lˣ, in the closure-of-range
    form: the subgroup generated by all u·u. -/
noncomputable def BSD_SchaeferSqSub_Q :
    Subgroup BSD_SchaeferL_Qˣ :=
  Subgroup.closure (Set.range (fun u : BSD_SchaeferL_Qˣ => u * u))

/-- Every square lies in the square subgroup. -/
theorem BSD_SchaeferSq_mem_Q (u : BSD_SchaeferL_Qˣ) :
    u * u ∈ BSD_SchaeferSqSub_Q :=
  Subgroup.subset_closure ⟨u, rfl⟩

/-- **The square-class group** Lˣ/Lˣ², carried as the
    quotient type. Measured correction (B(iii) scope §1.1):
    this quotient carries no AddGroup instance; the algebra
    kernel is a `Subgroup` of this quotient, or an
    `AddSubgroup` of its `Multiplicative` wrap — the model's
    own dictionary, carried by B3-2. No AddGroup instance is
    assumed, invented, or forced here. -/
def BSD_SchaeferSqClasses_Q : Type :=
  BSD_SchaeferL_Qˣ ⧸ BSD_SchaeferSqSub_Q

/-- The canonical projection of a unit to its square class. -/
noncomputable def BSD_SchaeferClassOf_Q (u : BSD_SchaeferL_Qˣ) :
    BSD_SchaeferSqClasses_Q :=
  QuotientGroup.mk u

end Towers.BSD
