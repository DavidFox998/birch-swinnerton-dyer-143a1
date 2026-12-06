/-
# Stage 3, part S3-1: `E[3]` as a discrete `G_K`-module (PIPE PART, scratch)

Scope: STUDY2-STAGE3-SELMER-GROUNDING-2026-12-05.md, step S3-1, taken
exactly as scoped there: package the 3-torsion of `E = 143a1` over an
algebraic closure as a `TopRep ℤ (G_K K43)` — finite, discrete,
continuous action. The pieces exist at the pin (absolute Galois group
with Krull topology, `TopRep`, the tree's grounded `E143K`); the
packaging itself was absent.

Contents:
* `Kbar` — the algebraic closure `AlgebraicClosure K43`.
* `E143KbarCurve`, `E143KbarPoints` — `143a1` base-changed to `Kbar`
  and its affine point group (a genuine `AddCommGroup`).
* `galAct` — the `G_K`-action on `E(Kbar)` via `Affine.Point.map`
  (Mathlib transport along algebra equivalences), with its
  `MulAction` / `DistribMulAction` instances.
* `E3` — the 3-torsion submodule `ker (3 • ·)` of `E(Kbar)`, a
  `Submodule ℤ`, stable under the Galois action (`galActE3`).
* `E3TopRep` — the packaged object: `TopRep ℤ (absoluteGaloisGroup K43)`
  whose underlying type is `↥E3` with the discrete topology and whose
  representation is the Galois action by continuous `ℤ`-linear maps.
  This is the exact shape `ContinuousCohomology.tateShafarevich`
  consumes (`A : TopRep ℤ (Field.absoluteGaloisGroup K)`).
* `instFiniteE3` — `E[3]` is finite (via the 3-division polynomial).
* `instContinuousSMulGalE3` — the action is jointly continuous:
  `E[3]` is a discrete Galois module in the strong sense (each point
  stabilizer contains the open fixing subgroup of its coordinate
  field, Krull topology).

No `axiom`, no `opaque`, no `sorry`. New file only; no tree file is
modified, so the K12 socket and the descent module are untouched.
-/

import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.RepresentationTheory.Homological.ContCohomology.Sha
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Towers.BSD.BSD_Stage0_Grounded
import Towers.BSD.BSD_Stage2A_TateLimit

open WeierstrassCurve Polynomial
open scoped Pointwise Topology

namespace Towers.BSD

noncomputable section

/-! ### The algebraic closure and the base-changed curve -/

/-- The algebraic closure of `K = ℚ(√−43)`, the field `G_K` acts on. -/
abbrev Kbar : Type := AlgebraicClosure K43

/-- `143a1` base-changed to the algebraic closure, as an affine
Weierstrass curve. -/
abbrev E143KbarCurve : WeierstrassCurve.Affine Kbar :=
  WeierstrassCurve.Affine.baseChange E143K Kbar

/-- The base-changed curve is elliptic: its discriminant is the image
of `E143K`'s, which is a unit (the `IsElliptic` instance for the
mapped curve, transported along the definition of base change). -/
instance : E143KbarCurve.IsElliptic := by
  show (E143K.map (algebraMap K43 Kbar)).IsElliptic
  infer_instance

/-- `E(Kbar)` — the affine point group of `143a1` over the algebraic
closure. A genuine `AddCommGroup` (Mathlib's point group law). -/
abbrev E143KbarPoints : Type := WeierstrassCurve.Affine.Point E143KbarCurve

/-- Equality of points of `E(Kbar)` is decidable, classically. Needed
because Mathlib's affine point group law is stated under a
`DecidableEq` hypothesis on the field. Scoped to this namespace. -/
scoped instance : DecidableEq Kbar := Classical.decEq _

/-! ### The Galois action on `E(Kbar)` -/

/-- The action of `σ ∈ G_K` on `E(Kbar)`: transport of points along
the algebra equivalence `σ : Kbar ≃ₐ[K43] Kbar`, via Mathlib's
`Affine.Point.map`. An additive monoid homomorphism. -/
noncomputable def galAct (σ : Field.absoluteGaloisGroup K43) :
    E143KbarPoints →+ E143KbarPoints :=
  WeierstrassCurve.Affine.Point.map (W' := E143K) (AlgEquiv.toAlgHom σ)

theorem galAct_apply (σ : Field.absoluteGaloisGroup K43) (P : E143KbarPoints) :
    galAct σ P =
      WeierstrassCurve.Affine.Point.map (W' := E143K) (AlgEquiv.toAlgHom σ) P :=
  rfl

theorem galAct_one_apply (P : E143KbarPoints) : galAct 1 P = P := by
  cases P with
  | zero => exact map_zero (galAct 1)
  | some x y h =>
    rw [galAct_apply, WeierstrassCurve.Affine.Point.map_some]
    rfl

theorem galAct_mul_apply (σ τ : Field.absoluteGaloisGroup K43) (P : E143KbarPoints) :
    galAct (σ * τ) P = galAct σ (galAct τ P) := by
  have hmul : AlgEquiv.toAlgHom (σ * τ) =
      (AlgEquiv.toAlgHom σ).comp (AlgEquiv.toAlgHom τ) := by
    ext x
    rfl
  rw [galAct_apply, hmul, ← WeierstrassCurve.Affine.Point.map_map]
  rfl

/-- The Galois action as a multiplicative action of `G_K` on
`E(Kbar)`. -/
instance : MulAction (Field.absoluteGaloisGroup K43) E143KbarPoints where
  smul σ P := galAct σ P
  one_smul := galAct_one_apply
  mul_smul := galAct_mul_apply

/-- The Galois action distributes over the point group law. -/
instance : DistribMulAction (Field.absoluteGaloisGroup K43) E143KbarPoints where
  smul_add σ P Q := map_add (galAct σ) P Q
  smul_zero σ := map_zero (galAct σ)

theorem galAct_smul (σ : Field.absoluteGaloisGroup K43) (P : E143KbarPoints) :
    σ • P = galAct σ P :=
  rfl

/-! ### The 3-torsion submodule and its stability -/

/-- **`E[3]`**: the 3-torsion of `E(Kbar)`, as the kernel of
multiplication by `3`, a `ℤ`-submodule of `E(Kbar)`. -/
def E3 : Submodule ℤ E143KbarPoints :=
  LinearMap.ker ((3 : ℤ) • LinearMap.id)

theorem mem_E3 {P : E143KbarPoints} : P ∈ E3 ↔ 3 • P = 0 := by
  simp [E3, LinearMap.mem_ker]

theorem galAct_mem_E3 (σ : Field.absoluteGaloisGroup K43) {P : E143KbarPoints}
    (hP : P ∈ E3) : galAct σ P ∈ E3 := by
  rw [mem_E3] at hP ⊢
  rw [← map_nsmul, hP, map_zero]

/-- The Galois action restricted to `E[3]`, as an additive
equivalence of `↥E3`. -/
noncomputable def galActE3 (σ : Field.absoluteGaloisGroup K43) : ↥E3 ≃+ ↥E3 where
  toFun P := ⟨galAct σ P.1, galAct_mem_E3 σ P.2⟩
  invFun P := ⟨galAct σ⁻¹ P.1, galAct_mem_E3 σ⁻¹ P.2⟩
  left_inv P := by
    apply Subtype.ext
    show galAct σ⁻¹ (galAct σ P.1) = P.1
    rw [← galAct_mul_apply, inv_mul_cancel, galAct_one_apply]
  right_inv P := by
    apply Subtype.ext
    show galAct σ (galAct σ⁻¹ P.1) = P.1
    rw [← galAct_mul_apply, mul_inv_cancel, galAct_one_apply]
  map_add' P Q := by
    apply Subtype.ext
    show galAct σ (P.1 + Q.1) = galAct σ P.1 + galAct σ Q.1
    exact map_add (galAct σ) P.1 Q.1

/-! ### The packaged `TopRep` -/

/-- `E[3]` carries the discrete topology (it is a finite discrete
Galois module). -/
instance : TopologicalSpace ↥E3 := ⊥

instance : DiscreteTopology ↥E3 := ⟨rfl⟩

instance : IsTopologicalAddGroup ↥E3 where
  continuous_add := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology

instance : ContinuousSMul ℤ ↥E3 :=
  ⟨continuous_of_discreteTopology⟩

/-- The Galois action on `E[3]` as a continuous `ℤ`-linear map
(continuity is automatic from the discrete topology). -/
noncomputable def galCLM (σ : Field.absoluteGaloisGroup K43) : ↥E3 →L[ℤ] ↥E3 where
  toLinearMap := (galActE3 σ).toIntLinearEquiv.toLinearMap
  cont := continuous_of_discreteTopology

theorem galCLM_apply (σ : Field.absoluteGaloisGroup K43) (P : ↥E3) :
    galCLM σ P = galActE3 σ P :=
  rfl

theorem galCLM_one : galCLM 1 = ContinuousLinearMap.id ℤ ↥E3 := by
  apply ContinuousLinearMap.ext
  intro P
  show galActE3 1 P = P
  apply Subtype.ext
  show galAct 1 P.1 = P.1
  exact galAct_one_apply P.1

theorem galCLM_mul (σ τ : Field.absoluteGaloisGroup K43) :
    galCLM (σ * τ) = (galCLM σ).comp (galCLM τ) := by
  apply ContinuousLinearMap.ext
  intro P
  show galActE3 (σ * τ) P = galActE3 σ (galActE3 τ P)
  apply Subtype.ext
  show galAct (σ * τ) P.1 = galAct σ (galAct τ P.1)
  exact galAct_mul_apply σ τ P.1

/-- The continuous representation of `G_K` on `E[3]`: each Galois
element acts by a continuous `ℤ`-linear map, multiplicatively. -/
noncomputable def galContRep :
    ContRepresentation ℤ (Field.absoluteGaloisGroup K43) ↥E3 where
  toMonoidHom :=
    { toFun := galCLM
      map_one' := galCLM_one
      map_mul' := galCLM_mul }

/-- **S3-1, the packaged part**: `E[3]` as a discrete `G_K`-module —
a term of `TopRep ℤ (G_K K43)`, the exact type consumed by
`ContinuousCohomology.tateShafarevich`. -/
noncomputable def E3TopRep : TopRep ℤ (Field.absoluteGaloisGroup K43) :=
  TopRep.of galContRep

/-! ### The curve's coefficients over `Kbar` -/

theorem curve_a1 : E143KbarCurve.a₁ = 0 := by
  simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, E143K]

theorem curve_a2 : E143KbarCurve.a₂ = -1 := by
  simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₂, E143K]

theorem curve_a3 : E143KbarCurve.a₃ = 1 := by
  simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₃, E143K]

theorem curve_a4 : E143KbarCurve.a₄ = -1 := by
  simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₄, E143K]

theorem curve_a6 : E143KbarCurve.a₆ = -2 := by
  have h : E143KbarCurve.a₆ = (algebraMap K43 Kbar) (-2) := by
    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₆, E143K]
  rw [h]
  simp only [map_neg, map_ofNat]

theorem curve_b2 : E143KbarCurve.b₂ = -4 := by
  show E143KbarCurve.a₁ ^ 2 + 4 * E143KbarCurve.a₂ = -4
  rw [curve_a1, curve_a2]
  norm_num

theorem curve_b4 : E143KbarCurve.b₄ = -2 := by
  show 2 * E143KbarCurve.a₄ + E143KbarCurve.a₁ * E143KbarCurve.a₃ = -2
  rw [curve_a4, curve_a1, curve_a3]
  norm_num

theorem curve_b6 : E143KbarCurve.b₆ = -7 := by
  show E143KbarCurve.a₃ ^ 2 + 4 * E143KbarCurve.a₆ = -7
  rw [curve_a3, curve_a6]
  norm_num

theorem curve_b8 : E143KbarCurve.b₈ = 6 := by
  show E143KbarCurve.a₁ ^ 2 * E143KbarCurve.a₆ + 4 * E143KbarCurve.a₂ * E143KbarCurve.a₆
    - E143KbarCurve.a₁ * E143KbarCurve.a₃ * E143KbarCurve.a₄
    + E143KbarCurve.a₂ * E143KbarCurve.a₃ ^ 2 - E143KbarCurve.a₄ ^ 2 = 6
  rw [curve_a1, curve_a2, curve_a3, curve_a4, curve_a6]
  norm_num

theorem curve_negY (x y : Kbar) : E143KbarCurve.negY x y = -y - 1 := by
  simp [WeierstrassCurve.Affine.negY, E143K]

theorem curve_equation (x y : Kbar) :
    E143KbarCurve.Equation x y ↔ y ^ 2 + y = x ^ 3 - x ^ 2 - x - 2 := by
  rw [WeierstrassCurve.Affine.equation_iff, curve_a1, curve_a2, curve_a3,
    curve_a4, curve_a6]
  constructor <;> intro h <;> linear_combination h

/-! ### The 3-division polynomial of `143a1` -/

theorem psi3_eval (x : Kbar) :
    E143KbarCurve.Ψ₃.eval x = 3 * x ^ 4 - 4 * x ^ 3 - 6 * x ^ 2 - 21 * x + 6 := by
  simp [WeierstrassCurve.Ψ₃, curve_b2, curve_b4, curve_b6, curve_b8]
  ring

theorem psi3_ne_zero : E143KbarCurve.Ψ₃ ≠ 0 := by
  intro h
  have h0 := congrArg (fun p : Kbar[X] => p.eval 0) h
  simp only [Polynomial.eval_zero] at h0
  rw [psi3_eval] at h0
  norm_num at h0

/-! ### Finiteness of `E[3]` via the division polynomial -/

/-- The key arithmetic step: the `x`-coordinate of a 3-torsion point is
a root of the 3-division polynomial. Hand computation for `143a1`
(`a₁=0, a₂=-1, a₃=1, a₄=-1, a₆=-2`): if `P = (x, y)` satisfies
`2P = -P` and `y ≠ negY x y`, the slope formula gives
`(3x² - 2x - 1)² = (3x - 1)(2y + 1)²`, and the polynomial identity
`(3x² - 2x - 1)² - (3x - 1)(2y + 1)² = -Ψ₃(x) - 4(3x - 1)·E(x, y)`
(where `E` is the curve equation) forces `Ψ₃(x) = 0`. -/
theorem psi3_isRoot_of_zsmul_eq_zero {x y : Kbar}
    (h : E143KbarCurve.Nonsingular x y)
    (h3 : (3 : ℤ) • (WeierstrassCurve.Affine.Point.some x y h :
      E143KbarPoints) = 0) :
    E143KbarCurve.Ψ₃.IsRoot x := by
  set P : E143KbarPoints := WeierstrassCurve.Affine.Point.some x y h with hPdef
  have h2 : (2 : ℤ) • P = P + P := by
    rw [show (2 : ℤ) = 1 + 1 by norm_num, add_zsmul, one_zsmul]
  have hPP : P + P = -P := by
    have h3' : (3 : ℤ) • P = (2 : ℤ) • P + P := by
      rw [show (3 : ℤ) = 2 + 1 by norm_num, add_zsmul, one_zsmul]
    rw [h3', h2] at h3
    exact eq_neg_of_add_eq_zero_left h3
  by_cases hy : y = E143KbarCurve.negY x y
  · -- Then `P + P = 0`, so `3 • P = P`, forcing `P = 0`: contradiction.
    exfalso
    have hPP0 : P + P = 0 :=
      WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy
    rw [hPP] at hPP0
    have hP0 : P = 0 := neg_eq_zero.mp hPP0
    rw [hPdef] at hP0
    exact WeierstrassCurve.Affine.Point.some_ne_zero h hP0
  · -- The slope computation.
    rw [hPdef] at hPP
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy,
      WeierstrassCurve.Affine.Point.neg_some,
      WeierstrassCurve.Affine.Point.some.injEq] at hPP
    obtain ⟨hX, -⟩ := hPP
    have hslope : (E143KbarCurve.slope x x y y) ^ 2 = 3 * x - 1 := by
      have hX' := hX
      simp only [WeierstrassCurve.Affine.addX, curve_a1, curve_a2] at hX'
      linear_combination hX'
    have hslope_eq : E143KbarCurve.slope x x y y =
        (3 * x ^ 2 - 2 * x - 1) / (2 * y + 1) := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy, curve_negY, curve_a1,
        curve_a2, curve_a4]
      ring_nf
    have hden : (2 : Kbar) * y + 1 ≠ 0 := by
      have hne : y - E143KbarCurve.negY x y ≠ 0 := sub_ne_zero.mpr hy
      rw [curve_negY] at hne
      have h2y : y - (-y - 1) = 2 * y + 1 := by ring
      rwa [h2y] at hne
    have hnum : (3 * x ^ 2 - 2 * x - 1) ^ 2 = (3 * x - 1) * (2 * y + 1) ^ 2 := by
      rw [hslope_eq, div_pow] at hslope
      exact (div_eq_iff (pow_ne_zero 2 hden)).mp hslope
    have heq : y ^ 2 + y - (x ^ 3 - x ^ 2 - x - 2) = 0 := by
      have h1 : E143KbarCurve.Equation x y := h.1
      rw [curve_equation] at h1
      linear_combination h1
    rw [Polynomial.IsRoot.def, psi3_eval]
    have hnum' : (3 * x ^ 2 - 2 * x - 1) ^ 2 - (3 * x - 1) * (2 * y + 1) ^ 2 = 0 :=
      sub_eq_zero.mpr hnum
    linear_combination -hnum' - 4 * (3 * x - 1) * heq

/-- The auxiliary polynomial in `Y` whose roots bound the possible
`y`-coordinates of points over a fixed `x`. -/
noncomputable def yPoly (x : Kbar) : Kbar[X] :=
  X ^ 2 + X - C (x ^ 3 - x ^ 2 - x - 2)

theorem yPoly_ne_zero (x : Kbar) : yPoly x ≠ 0 := by
  have hd : (yPoly x).natDegree = 2 := by
    rw [yPoly]
    compute_degree!
  intro h
  rw [h] at hd
  simp at hd

theorem yPoly_eval (x y : Kbar) :
    (yPoly x).eval y = y ^ 2 + y - (x ^ 3 - x ^ 2 - x - 2) := by
  simp [yPoly]

/-- **`E[3]` is finite**: its points have `x`-coordinates among the
(finitely many) roots of `Ψ₃`, and over each such `x` the
`y`-coordinates among the roots of a quadratic. -/
instance instFiniteE3 : Finite ↥E3 := by
  classical
  set S₂ : Set (Kbar × Kbar) := {(x, y) | E143KbarCurve.Ψ₃.IsRoot x ∧
      y ^ 2 + y - (x ^ 3 - x ^ 2 - x - 2) = 0} with hS₂def
  have hS₂fin : S₂.Finite := by
    have hU : (⋃ x ∈ {x | E143KbarCurve.Ψ₃.IsRoot x},
        {x} ×ˢ {y | (yPoly x).IsRoot y}).Finite :=
      Set.Finite.biUnion (Polynomial.finite_setOfPred_isRoot psi3_ne_zero)
        (fun x _ => (Set.finite_singleton x).prod
          (Polynomial.finite_setOfPred_isRoot (yPoly_ne_zero x)))
    refine hU.subset ?_
    rintro ⟨x, y⟩ hp
    refine Set.mem_biUnion hp.1 ?_
    refine Set.mk_mem_prod (Set.mem_singleton x) ?_
    rw [Set.mem_setOf_eq, Polynomial.IsRoot.def, yPoly_eval]
    exact hp.2
  set Φ : Kbar × Kbar → E143KbarPoints := fun p =>
    if h : E143KbarCurve.Nonsingular p.1 p.2 then
      WeierstrassCurve.Affine.Point.some p.1 p.2 h else 0 with hΦdef
  have hT : (↑E3 : Set E143KbarPoints) ⊆ {0} ∪ Φ '' S₂ := by
    intro P hP
    have hP' : (3 : ℤ) • P = 0 := mem_E3.mp hP
    cases P with
    | zero =>
      exact Or.inl rfl
    | some x y h =>
      refine Or.inr ⟨(x, y), ⟨?_, ?_⟩, ?_⟩
      · exact psi3_isRoot_of_zsmul_eq_zero h hP'
      · have h1 : E143KbarCurve.Equation x y := h.1
        rw [curve_equation] at h1
        linear_combination h1
      · exact dif_pos h
  have hfin : (↑E3 : Set E143KbarPoints).Finite :=
    ((Set.finite_singleton 0).union (hS₂fin.image Φ)).subset hT
  haveI : Fintype ↥E3 := hfin.fintype
  exact inferInstance

/-! ### Joint continuity of the Galois action on `E[3]` -/

/-- The Galois action on `↥E3` itself — the action the `TopRep`
implements pointwise (`σ • P = galActE3 σ P = galCLM σ P`). -/
instance : MulAction (Field.absoluteGaloisGroup K43) ↥E3 where
  smul σ P := galActE3 σ P
  one_smul P := by
    apply Subtype.ext
    show galAct 1 P.1 = P.1
    exact galAct_one_apply P.1
  mul_smul σ τ P := by
    apply Subtype.ext
    show galAct (σ * τ) P.1 = galAct σ (galAct τ P.1)
    exact galAct_mul_apply σ τ P.1

/-- **The action is jointly continuous** (`E[3]` is a discrete Galois
module in the strong sense): each point's stabilizer contains the
open fixing subgroup of its coordinate field (Krull topology), so
every orbit map is locally constant. -/
instance instContinuousSMulGalE3 :
    ContinuousSMul (Field.absoluteGaloisGroup K43) ↥E3 := by
  refine ⟨?_⟩
  rw [continuous_iff_continuousAt]
  rintro ⟨σ₀, P₀⟩
  rw [continuousAt_def, congrFun (nhds_discrete ↥E3) (σ₀ • P₀)]
  intro A hA
  rw [Filter.mem_pure] at hA
  show (fun p : Field.absoluteGaloisGroup K43 × ↥E3 => p.1 • p.2) ⁻¹' A ∈
    𝓝 (σ₀, P₀)
  by_cases hP0 : P₀ = 0
  · -- Near `(σ₀, 0)` the second coordinate is constantly `0`.
    have hmem : (σ₀, P₀) ∈ (Set.univ ×ˢ {P₀} :
        Set (Field.absoluteGaloisGroup K43 × ↥E3)) :=
      ⟨Set.mem_univ σ₀, Set.mem_singleton P₀⟩
    refine Filter.mem_of_superset
      ((isOpen_univ.prod (isOpen_discrete {P₀})).mem_nhds hmem) ?_
    rintro ⟨σ, P⟩ ⟨-, hP⟩
    rw [Set.mem_singleton_iff] at hP
    have hP' : P = P₀ := hP
    show σ • P ∈ A
    have e : σ • P = σ₀ • P₀ := by
      rw [hP', hP0]
      exact (map_zero (galActE3 σ)).trans (map_zero (galActE3 σ₀)).symm
    rw [e]
    exact hA
  · -- `P₀` has coordinates; its fixing subgroup is open.
    obtain ⟨x₀, y₀, h₀, hP₀v⟩ :
        ∃ x y h, P₀.1 = WeierstrassCurve.Affine.Point.some x y h := by
      cases h1 : P₀.1 with
      | zero =>
        exfalso
        apply hP0
        apply Subtype.ext
        rw [h1]
        rfl
      | some x y h => exact ⟨x, y, h, rfl⟩
    set E₀ : IntermediateField K43 Kbar :=
      IntermediateField.adjoin K43 {x₀, y₀} with hE₀def
    haveI : FiniteDimensional K43 E₀ :=
      IntermediateField.finiteDimensional_adjoin_pair
        (Algebra.IsIntegral.isIntegral x₀) (Algebra.IsIntegral.isIntegral y₀)
    set H : Subgroup (Field.absoluteGaloisGroup K43) := E₀.fixingSubgroup with hHdef
    have hHopen : IsOpen (H : Set (Field.absoluteGaloisGroup K43)) :=
      IntermediateField.fixingSubgroup_isOpen E₀
    have hfix : ∀ u : Field.absoluteGaloisGroup K43, u ∈ H → u • P₀ = P₀ := by
      intro u hu
      have hmem : (u : Kbar ≃ₐ[K43] Kbar) ∈ E₀.fixingSubgroup := hu
      have h2 := (IntermediateField.mem_fixingSubgroup_iff (K := E₀)
        (σ := (u : Kbar ≃ₐ[K43] Kbar))).mp hmem
      have hu' : ∀ z ∈ (↑E₀ : Set Kbar), (AlgEquiv.toAlgHom u) z = z :=
        fun z hz => h2 z hz
      apply Subtype.ext
      show galAct u P₀.1 = P₀.1
      rw [hP₀v, galAct_apply, WeierstrassCurve.Affine.Point.map_some,
        WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨hu' x₀ (IntermediateField.subset_adjoin K43 {x₀, y₀} (by simp)),
        hu' y₀ (IntermediateField.subset_adjoin K43 {x₀, y₀} (by simp))⟩
    have hσmem : σ₀ ∈ σ₀ • (H : Set (Field.absoluteGaloisGroup K43)) :=
      Set.mem_smul_set.mpr ⟨1, Subgroup.one_mem H, mul_one σ₀⟩
    have hmem : (σ₀, P₀) ∈ ((σ₀ • (H : Set (Field.absoluteGaloisGroup K43))) ×ˢ
        {P₀} : Set (Field.absoluteGaloisGroup K43 × ↥E3)) :=
      ⟨hσmem, Set.mem_singleton P₀⟩
    refine Filter.mem_of_superset
      (((hHopen.smul σ₀).prod (isOpen_discrete {P₀})).mem_nhds hmem) ?_
    rintro ⟨σ, P⟩ ⟨hσ, hP⟩
    rw [Set.mem_singleton_iff] at hP
    have hP' : P = P₀ := hP
    obtain ⟨u, huH, rfl⟩ := hσ
    show (σ₀ * u) • P ∈ A
    have e : (σ₀ * u) • P = σ₀ • P₀ := by
      rw [hP', mul_smul, hfix u huH]
    rw [e]
    exact hA

end

end Towers.BSD
