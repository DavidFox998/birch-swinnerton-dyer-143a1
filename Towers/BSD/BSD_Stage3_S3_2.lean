/-
# Stage 3, part S3-2: `E(K̄)` as a discrete `G_K`-module, and the
multiplication-by-3 exact sequence (PIPE PART, scratch)

Scope: STUDY2-STAGE3-SELMER-GROUNDING-2026-12-05.md, step S3-2, taken
exactly as scoped there: "`E(K̄)` as a discrete `G_K`-module and the
multiplication-by-3 sequence. The exact sequence
`0 → E[3] → E(K̄) →(3•) E(K̄) → 0` of `G_K`-modules."

Contents:
* `EbarTopRep` — `E(Kbar)` packaged as a `TopRep ℤ (G_K K43)` with
  the discrete topology; the Galois action is S3-1's `galAct`.
* `instContinuousSMulGalBar` — the action is jointly continuous:
  `E(Kbar)` is a discrete Galois module in the strong sense.
* `seqIncl` — the inclusion `E[3] ↪ E(Kbar)` as a continuous
  `ℤ`-linear map: injective and `G_K`-equivariant.
* `seqMul3` — multiplication by `3` on `E(Kbar)` as a continuous
  `ℤ`-linear map, `G_K`-equivariant.
* Exactness of the sequence: `seqMul3_comp_incl` (the composite is
  zero), `seq_range_eq_ker` (`range incl = ker (3•)`), and
  `seqMul3_surjective` (`3•` is surjective on `E(Kbar)` — the
  arithmetic content of the part, proved via the explicit
  `3`-division formula for `143a1`).

No `axiom`, no `opaque`, no `sorry`. New file only; no tree file is
modified, so the K12 socket and the descent module are untouched.
-/

import Towers.BSD.BSD_Stage3_S3_1

open WeierstrassCurve Polynomial
open scoped Pointwise Topology

namespace Towers.BSD

noncomputable section

/-! ### `E(Kbar)` with the discrete topology -/

/-- `E(Kbar)` carries the discrete topology (it is a discrete Galois
module). -/
instance : TopologicalSpace E143KbarPoints := ⊥

instance : DiscreteTopology E143KbarPoints := ⟨rfl⟩

instance : IsTopologicalAddGroup E143KbarPoints where
  continuous_add := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology

instance : ContinuousSMul ℤ E143KbarPoints :=
  ⟨continuous_of_discreteTopology⟩

/-! ### The Galois action on `E(Kbar)` as a continuous representation -/

/-- The Galois action on `E(Kbar)` as an additive equivalence
(S3-1's `galAct`, with its inverse). -/
noncomputable def galActBarEquiv (σ : Field.absoluteGaloisGroup K43) :
    E143KbarPoints ≃+ E143KbarPoints where
  toFun P := galAct σ P
  invFun P := galAct σ⁻¹ P
  left_inv P := by
    show galAct σ⁻¹ (galAct σ P) = P
    rw [← galAct_mul_apply, inv_mul_cancel, galAct_one_apply]
  right_inv P := by
    show galAct σ (galAct σ⁻¹ P) = P
    rw [← galAct_mul_apply, mul_inv_cancel, galAct_one_apply]
  map_add' P Q := map_add (galAct σ) P Q

/-- The Galois action on `E(Kbar)` as a continuous `ℤ`-linear map
(continuity is automatic from the discrete topology). -/
noncomputable def galBarCLM (σ : Field.absoluteGaloisGroup K43) :
    E143KbarPoints →L[ℤ] E143KbarPoints where
  toLinearMap := (galActBarEquiv σ).toIntLinearEquiv.toLinearMap
  cont := continuous_of_discreteTopology

theorem galBarCLM_apply (σ : Field.absoluteGaloisGroup K43) (P : E143KbarPoints) :
    galBarCLM σ P = galAct σ P :=
  rfl

theorem galBarCLM_one : galBarCLM 1 = ContinuousLinearMap.id ℤ E143KbarPoints := by
  apply ContinuousLinearMap.ext
  intro P
  show galAct 1 P = P
  exact galAct_one_apply P

theorem galBarCLM_mul (σ τ : Field.absoluteGaloisGroup K43) :
    galBarCLM (σ * τ) = (galBarCLM σ).comp (galBarCLM τ) := by
  apply ContinuousLinearMap.ext
  intro P
  show galAct (σ * τ) P = galAct σ (galAct τ P)
  exact galAct_mul_apply σ τ P

/-- The continuous representation of `G_K` on `E(Kbar)`: each Galois
element acts by a continuous `ℤ`-linear map, multiplicatively. -/
noncomputable def galContRepBar :
    ContRepresentation ℤ (Field.absoluteGaloisGroup K43) E143KbarPoints where
  toMonoidHom :=
    { toFun := galBarCLM
      map_one' := galBarCLM_one
      map_mul' := galBarCLM_mul }

/-- **S3-2, first piece**: `E(Kbar)` as a discrete `G_K`-module — a
term of `TopRep ℤ (G_K K43)`, the ambient module of the
multiplication-by-3 sequence. -/
noncomputable def EbarTopRep : TopRep ℤ (Field.absoluteGaloisGroup K43) :=
  TopRep.of galContRepBar

/-- **The action is jointly continuous** (`E(Kbar)` is a discrete
Galois module in the strong sense): each point's stabilizer contains
the open fixing subgroup of its coordinate field (Krull topology), so
every orbit map is locally constant. Transport of S3-1's argument for
`E[3]` to the ambient point group. -/
instance instContinuousSMulGalBar :
    ContinuousSMul (Field.absoluteGaloisGroup K43) E143KbarPoints := by
  refine ⟨?_⟩
  rw [continuous_iff_continuousAt]
  rintro ⟨σ₀, P₀⟩
  rw [continuousAt_def, congrFun (nhds_discrete E143KbarPoints) (σ₀ • P₀)]
  intro A hA
  rw [Filter.mem_pure] at hA
  show (fun p : Field.absoluteGaloisGroup K43 × E143KbarPoints => p.1 • p.2) ⁻¹' A ∈
    𝓝 (σ₀, P₀)
  by_cases hP0 : P₀ = 0
  · -- Near `(σ₀, 0)` the second coordinate is constantly `0`.
    have hmem : (σ₀, P₀) ∈ (Set.univ ×ˢ {P₀} :
        Set (Field.absoluteGaloisGroup K43 × E143KbarPoints)) :=
      ⟨Set.mem_univ σ₀, Set.mem_singleton P₀⟩
    refine Filter.mem_of_superset
      ((isOpen_univ.prod (isOpen_discrete {P₀})).mem_nhds hmem) ?_
    rintro ⟨σ, P⟩ ⟨-, hP⟩
    rw [Set.mem_singleton_iff] at hP
    have hP' : P = P₀ := hP
    show σ • P ∈ A
    have e : σ • P = σ₀ • P₀ := by
      rw [hP', hP0]
      show galAct σ 0 = galAct σ₀ 0
      rw [map_zero, map_zero]
    rw [e]
    exact hA
  · -- `P₀` has coordinates; its fixing subgroup is open.
    obtain ⟨x₀, y₀, h₀, hP₀v⟩ :
        ∃ x y h, P₀ = WeierstrassCurve.Affine.Point.some x y h := by
      cases h1 : P₀ with
      | zero => exact absurd h1 hP0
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
      show galAct u P₀ = P₀
      rw [hP₀v, galAct_apply, WeierstrassCurve.Affine.Point.map_some,
        WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨hu' x₀ (IntermediateField.subset_adjoin K43 {x₀, y₀} (by simp)),
        hu' y₀ (IntermediateField.subset_adjoin K43 {x₀, y₀} (by simp))⟩
    have hσmem : σ₀ ∈ σ₀ • (H : Set (Field.absoluteGaloisGroup K43)) :=
      Set.mem_smul_set.mpr ⟨1, Subgroup.one_mem H, mul_one σ₀⟩
    have hmem : (σ₀, P₀) ∈ ((σ₀ • (H : Set (Field.absoluteGaloisGroup K43))) ×ˢ
        {P₀} : Set (Field.absoluteGaloisGroup K43 × E143KbarPoints)) :=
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

/-! ### The multiplication-by-3 sequence of `G_K`-modules -/

/-- The inclusion `E[3] ↪ E(Kbar)` as a continuous `ℤ`-linear map. -/
noncomputable def seqIncl : ↥E3 →L[ℤ] E143KbarPoints where
  toLinearMap := E3.subtype
  cont := continuous_of_discreteTopology

theorem seqIncl_apply (P : ↥E3) : seqIncl P = (P : E143KbarPoints) :=
  rfl

/-- The inclusion is injective (exactness at `E[3]`). -/
theorem seqIncl_injective : Function.Injective seqIncl :=
  fun a b h => Subtype.ext h

/-- The inclusion is `G_K`-equivariant: it is a morphism of
`G_K`-modules. -/
theorem seqIncl_equivariant (σ : Field.absoluteGaloisGroup K43) (P : ↥E3) :
    galAct σ (seqIncl P) = seqIncl (galActE3 σ P) :=
  rfl

/-- Multiplication by `3` on `E(Kbar)` as a continuous `ℤ`-linear
map. -/
noncomputable def seqMul3 : E143KbarPoints →L[ℤ] E143KbarPoints where
  toLinearMap := (3 : ℤ) • LinearMap.id
  cont := continuous_of_discreteTopology

theorem seqMul3_apply (P : E143KbarPoints) : seqMul3 P = 3 • P :=
  rfl

/-- Multiplication by `3` is `G_K`-equivariant: it is a morphism of
`G_K`-modules. -/
theorem seqMul3_equivariant (σ : Field.absoluteGaloisGroup K43)
    (P : E143KbarPoints) :
    galAct σ (seqMul3 P) = seqMul3 (galAct σ P) := by
  rw [seqMul3_apply, seqMul3_apply]
  exact map_zsmul (galAct σ) 3 P

/-- The composite `E[3] ↪ E(Kbar) →(3•) E(Kbar)` is zero: the
sequence is a complex. -/
theorem seqMul3_comp_incl (P : ↥E3) : seqMul3 (seqIncl P) = 0 := by
  rw [seqIncl_apply, seqMul3_apply]
  exact mem_E3.mp P.2

/-- The kernel of multiplication by `3` is `E[3]`, by its very
definition in S3-1. -/
theorem seqMul3_ker : LinearMap.ker seqMul3.toLinearMap = E3 :=
  rfl

/-- Exactness at `E(Kbar)`: the range of the inclusion is the kernel
of multiplication by `3`. -/
theorem seq_range_eq_ker :
    LinearMap.range seqIncl.toLinearMap = LinearMap.ker seqMul3.toLinearMap := by
  rw [seqMul3_ker]
  exact Submodule.range_subtype E3

/-! ### The `3`-division formula for `143a1` -/

/-- `D(T) = 4T³ − 4T² − 4T − 7`: the polynomial whose value at `x_Q`
is `(2y_Q + 1)²`, the square of the doubling-slope denominator. -/
noncomputable def Dpoly : Kbar[X] :=
  C 4 * X ^ 3 - C 4 * X ^ 2 - C 4 * X - C 7

/-- `num(T) = 3T² − 2T − 1`: the numerator of the doubling slope. -/
noncomputable def numpoly : Kbar[X] :=
  C 3 * X ^ 2 - C 2 * X - 1

/-- `φ₃(T) = T⁹ + 12T⁷ + 160T⁶ − 348T⁵ + 246T⁴ + 211T³ − 228T² − 474T
− 427`: the numerator of the `x`-coordinate of `3Q` as a rational
function of `x_Q` — `x(3Q) = φ₃(x_Q) / Ψ₃(x_Q)²` (computed from the
addition formulas for `143a1` and cross-checked numerically). -/
noncomputable def phi3poly : Kbar[X] :=
  X ^ 9 + C 12 * X ^ 7 + C 160 * X ^ 6 - C 348 * X ^ 5 + C 246 * X ^ 4
    + C 211 * X ^ 3 - C 228 * X ^ 2 - C 474 * X - C 427

theorem Dpoly_eval (t : Kbar) :
    Dpoly.eval t = 4 * t ^ 3 - 4 * t ^ 2 - 4 * t - 7 := by
  simp only [Dpoly, eval_sub, eval_mul, eval_pow, eval_C, eval_X]

theorem numpoly_eval (t : Kbar) :
    numpoly.eval t = 3 * t ^ 2 - 2 * t - 1 := by
  simp only [numpoly, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one]

theorem phi3poly_eval (t : Kbar) :
    phi3poly.eval t = t ^ 9 + 12 * t ^ 7 + 160 * t ^ 6 - 348 * t ^ 5
      + 246 * t ^ 4 + 211 * t ^ 3 - 228 * t ^ 2 - 474 * t - 427 := by
  simp only [phi3poly, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]

/-- The closed form of `φ₃`: `φ₃ = X·Ψ₃² + D³ − 2·num·D·Ψ₃` at the
level of values. -/
theorem phi3poly_eval_eq (t : Kbar) :
    phi3poly.eval t = t * (E143KbarCurve.Ψ₃.eval t) ^ 2 + (Dpoly.eval t) ^ 3
      - 2 * (numpoly.eval t) * (Dpoly.eval t) * (E143KbarCurve.Ψ₃.eval t) := by
  rw [phi3poly_eval, Dpoly_eval, numpoly_eval, psi3_eval]
  ring

/-- The `Ψ₃`-Bezout polynomial: `S·Ψ₃ + T·φ₃` is a nonzero constant. -/
noncomputable def bezSpoly : Kbar[X] :=
  C 26453952 * X ^ 8 + C 8817984 * X ^ 7 + C 315347904 * X ^ 6
    + C 4342542192 * X ^ 5 - C 7810214400 * X ^ 4 + C 3141511776 * X ^ 3
    + C 9296359632 * X ^ 2 - C 4535593056 * X - C 18635129568

/-- The `φ₃`-Bezout polynomial: `S·Ψ₃ + T·φ₃` is a nonzero constant. -/
noncomputable def bezTpoly : Kbar[X] :=
  - C 79361856 * X ^ 3 + C 79361856 * X ^ 2 + C 200294208 * X + C 587760624

theorem bezSpoly_eval (t : Kbar) :
    bezSpoly.eval t = 26453952 * t ^ 8 + 8817984 * t ^ 7 + 315347904 * t ^ 6
      + 4342542192 * t ^ 5 - 7810214400 * t ^ 4 + 3141511776 * t ^ 3
      + 9296359632 * t ^ 2 - 4535593056 * t - 18635129568 := by
  simp only [bezSpoly, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]

theorem bezTpoly_eval (t : Kbar) :
    bezTpoly.eval t = -79361856 * t ^ 3 + 79361856 * t ^ 2 + 200294208 * t
      + 587760624 := by
  simp only [bezTpoly, eval_add, eval_neg, eval_mul, eval_pow, eval_C, eval_X]

/-- **Bezout for `Ψ₃` and `φ₃`**: they are coprime — the explicit
combination `S·Ψ₃ + T·φ₃` is the nonzero constant `-362784563856`.
Consequently `Ψ₃` and `φ₃` have no common root in `Kbar`. -/
theorem bezout_eval (t : Kbar) :
    bezSpoly.eval t * (E143KbarCurve.Ψ₃.eval t)
      + bezTpoly.eval t * (phi3poly.eval t) = (-362784563856 : Kbar) := by
  rw [bezSpoly_eval, bezTpoly_eval, psi3_eval, phi3poly_eval]
  ring

/-- **The `3`-division formula for `143a1`**: if `Q = (X, Y)` is a
point of `E(Kbar)` with `Ψ₃(X) ≠ 0`, then `3 • Q` is a point whose
`x`-coordinate is `φ₃(X) / Ψ₃(X)²`. Proved from the addition formulas:
the doubling slope gives `x(2Q) = X − Ψ₃(X)/(2Y+1)²`, and a second
slope computation gives `x(3Q)`; the degenerate case `(2Y+1)² = 0`
forces `2 • Q = 0`, hence `3 • Q = Q`, and the formula persists. -/
theorem xcoord_three_zsmul {X Y : Kbar} (h : E143KbarCurve.Nonsingular X Y)
    (hψ : E143KbarCurve.Ψ₃.eval X ≠ 0) :
    ∃ (y₃ : Kbar) (h₃ : E143KbarCurve.Nonsingular
        (phi3poly.eval X / (E143KbarCurve.Ψ₃.eval X) ^ 2) y₃),
      (3 : ℤ) • (WeierstrassCurve.Affine.Point.some X Y h : E143KbarPoints)
        = WeierstrassCurve.Affine.Point.some
            (phi3poly.eval X / (E143KbarCurve.Ψ₃.eval X) ^ 2) y₃ h₃ := by
  have heq : Y ^ 2 + Y = X ^ 3 - X ^ 2 - X - 2 := (curve_equation X Y).mp h.1
  have hs2 : (2 * Y + 1) ^ 2 = Dpoly.eval X := by
    rw [Dpoly_eval]
    linear_combination 4 * heq
  have hnum2 : (3 * X ^ 2 - 2 * X - 1) ^ 2
      = (3 * X - 1) * (2 * Y + 1) ^ 2 - E143KbarCurve.Ψ₃.eval X := by
    have hE : Y ^ 2 + Y - (X ^ 3 - X ^ 2 - X - 2) = 0 := sub_eq_zero.mpr heq
    have hident : (3 * X ^ 2 - 2 * X - 1) ^ 2
        = (3 * X - 1) * (2 * Y + 1) ^ 2
          - (3 * X ^ 4 - 4 * X ^ 3 - 6 * X ^ 2 - 21 * X + 6)
          - 4 * (3 * X - 1) * (Y ^ 2 + Y - (X ^ 3 - X ^ 2 - X - 2)) := by
      ring
    rw [hE, ← psi3_eval] at hident
    simpa using hident
  by_cases hD : Dpoly.eval X = 0
  · -- Degenerate case: `(2Y + 1)² = 0`, so `2 • Q = 0` and `3 • Q = Q`.
    have hs0 : 2 * Y + 1 = 0 := by
      have h0 : (2 * Y + 1) ^ 2 = 0 := by rw [hs2, hD]
      exact (pow_eq_zero_iff (show (2 : ℕ) ≠ 0 by norm_num)).mp h0
    have hYeq : Y = E143KbarCurve.negY X Y := by
      rw [curve_negY]
      linear_combination hs0
    have h2Q : (2 : ℤ) • (WeierstrassCurve.Affine.Point.some X Y h :
        E143KbarPoints) = 0 := by
      have h2 : (2 : ℤ) • (WeierstrassCurve.Affine.Point.some X Y h :
          E143KbarPoints)
          = WeierstrassCurve.Affine.Point.some X Y h
            + WeierstrassCurve.Affine.Point.some X Y h := by
        rw [show (2 : ℤ) = 1 + 1 by norm_num, add_zsmul, one_zsmul]
      rw [h2, WeierstrassCurve.Affine.Point.add_self_of_Y_eq hYeq]
    have h3Q : (3 : ℤ) • (WeierstrassCurve.Affine.Point.some X Y h :
        E143KbarPoints) = WeierstrassCurve.Affine.Point.some X Y h := by
      have h3' : (3 : ℤ) • (WeierstrassCurve.Affine.Point.some X Y h :
          E143KbarPoints)
          = (2 : ℤ) • (WeierstrassCurve.Affine.Point.some X Y h :
              E143KbarPoints)
            + WeierstrassCurve.Affine.Point.some X Y h := by
        rw [show (3 : ℤ) = 2 + 1 by norm_num, add_zsmul, one_zsmul]
      rw [h3', h2Q, zero_add]
    have hφ : phi3poly.eval X = X * (E143KbarCurve.Ψ₃.eval X) ^ 2 := by
      rw [phi3poly_eval_eq, hD]
      ring
    have hratio : phi3poly.eval X / (E143KbarCurve.Ψ₃.eval X) ^ 2 = X := by
      rw [div_eq_iff (pow_ne_zero 2 hψ)]
      exact hφ
    have hpt : ∀ (pf : E143KbarCurve.Nonsingular
        (phi3poly.eval X / (E143KbarCurve.Ψ₃.eval X) ^ 2) Y),
        (WeierstrassCurve.Affine.Point.some
          (phi3poly.eval X / (E143KbarCurve.Ψ₃.eval X) ^ 2) Y pf :
          E143KbarPoints)
        = WeierstrassCurve.Affine.Point.some X Y h := fun pf => by
      rw [WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨hratio, rfl⟩
    refine ⟨Y, ?_, ?_⟩
    · rw [hratio]; exact h
    · exact h3Q.trans (hpt _).symm
  · -- Main case: the two slope computations.
    have hs : 2 * Y + 1 ≠ 0 := by
      intro hcon
      have h0 : (2 * Y + 1) ^ 2 = 0 := by rw [hcon]; norm_num
      rw [hs2] at h0
      exact hD h0
    have hYne : Y ≠ E143KbarCurve.negY X Y := by
      rw [curve_negY]
      intro hcon
      apply hs
      linear_combination hcon
    have h2 : (2 : ℤ) • (WeierstrassCurve.Affine.Point.some X Y h :
        E143KbarPoints)
        = WeierstrassCurve.Affine.Point.some X Y h
          + WeierstrassCurve.Affine.Point.some X Y h := by
      rw [show (2 : ℤ) = 1 + 1 by norm_num, add_zsmul, one_zsmul]
    have h2Q : (2 : ℤ) • (WeierstrassCurve.Affine.Point.some X Y h :
        E143KbarPoints)
        = WeierstrassCurve.Affine.Point.some
            (E143KbarCurve.addX X X (E143KbarCurve.slope X X Y Y))
            (E143KbarCurve.addY X X Y (E143KbarCurve.slope X X Y Y))
            (WeierstrassCurve.Affine.nonsingular_add h h
              (fun hxy => hYne hxy.right)) := by
      rw [h2, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hYne]
    set lam : Kbar := E143KbarCurve.slope X X Y Y with hlamdef
    set x₂ : Kbar := E143KbarCurve.addX X X lam with hx2def
    set y₂ : Kbar := E143KbarCurve.addY X X Y lam with hy2def
    have hlamval : lam = (3 * X ^ 2 - 2 * X - 1) / (2 * Y + 1) := by
      rw [hlamdef, WeierstrassCurve.Affine.slope_of_Y_ne rfl hYne, curve_negY,
        curve_a1, curve_a2, curve_a4]
      ring_nf
    have hx2val : x₂ = X - (E143KbarCurve.Ψ₃.eval X) / (2 * Y + 1) ^ 2 := by
      have hx2' : x₂ = lam ^ 2 + 1 - 2 * X := by
        rw [hx2def]
        simp only [WeierstrassCurve.Affine.addX, curve_a1, curve_a2]
        ring
      rw [hx2', hlamval]
      field_simp
      linear_combination hnum2
    have hy2val : y₂ = lam * (X - x₂) - Y - 1 := by
      rw [hy2def]
      simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.negY, curve_a1, curve_a3, ← hx2def]
      ring
    have hx2ne : x₂ ≠ X := by
      rw [hx2val]
      have h0 : (E143KbarCurve.Ψ₃.eval X) / (2 * Y + 1) ^ 2 ≠ 0 :=
        div_ne_zero hψ (pow_ne_zero 2 hs)
      intro hcon
      apply h0
      have h1 : X - (E143KbarCurve.Ψ₃.eval X) / (2 * Y + 1) ^ 2 - X = 0 := by
        rw [hcon]; ring
      have h2' : X - (E143KbarCurve.Ψ₃.eval X) / (2 * Y + 1) ^ 2 - X
          = -((E143KbarCurve.Ψ₃.eval X) / (2 * Y + 1) ^ 2) := by ring
      rw [h2'] at h1
      exact neg_eq_zero.mp h1
    have hns2 : E143KbarCurve.Nonsingular x₂ y₂ :=
      WeierstrassCurve.Affine.nonsingular_add h h (fun hxy => hYne hxy.right)
    have h3Q : (3 : ℤ) • (WeierstrassCurve.Affine.Point.some X Y h :
        E143KbarPoints)
        = (WeierstrassCurve.Affine.Point.some x₂ y₂ hns2 : E143KbarPoints)
          + WeierstrassCurve.Affine.Point.some X Y h := by
      have h3' : (3 : ℤ) • (WeierstrassCurve.Affine.Point.some X Y h :
          E143KbarPoints)
          = (2 : ℤ) • (WeierstrassCurve.Affine.Point.some X Y h :
              E143KbarPoints)
            + WeierstrassCurve.Affine.Point.some X Y h := by
        rw [show (3 : ℤ) = 2 + 1 by norm_num, add_zsmul, one_zsmul]
      rw [h3', h2Q]
    rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx2ne] at h3Q
    set μ : Kbar := E143KbarCurve.slope x₂ X y₂ Y with hμdef
    set X₃ : Kbar := E143KbarCurve.addX x₂ X μ with hX3def
    set y₃ : Kbar := E143KbarCurve.addY x₂ X y₂ μ with hy3def
    have hy2' : y₂ - Y = lam * ((E143KbarCurve.Ψ₃.eval X) / (2 * Y + 1) ^ 2)
        - (2 * Y + 1) := by
      rw [hy2val, hx2val]
      field_simp
      ring
    have hx2' : x₂ - X = -((E143KbarCurve.Ψ₃.eval X) / (2 * Y + 1) ^ 2) := by
      rw [hx2val]; ring
    have hμval : μ = (2 * Y + 1) ^ 3 / (E143KbarCurve.Ψ₃.eval X) - lam := by
      rw [hμdef, WeierstrassCurve.Affine.slope_of_X_ne hx2ne, hy2', hx2']
      field_simp
      ring
    have hX3form : X₃ = X + (Dpoly.eval X) ^ 3 / (E143KbarCurve.Ψ₃.eval X) ^ 2
        - 2 * (3 * X ^ 2 - 2 * X - 1) * (Dpoly.eval X)
          / (E143KbarCurve.Ψ₃.eval X) := by
      rw [hX3def]
      simp only [WeierstrassCurve.Affine.addX, curve_a1, curve_a2]
      rw [hμval, hlamval, hx2val]
      field_simp
      linear_combination (E143KbarCurve.Ψ₃.eval X) ^ 2 * hnum2
        + ((2 * Y + 1) ^ 6 + (2 * Y + 1) ^ 4 * Dpoly.eval X
          + (2 * Y + 1) ^ 2 * (Dpoly.eval X) ^ 2
          - 2 * (3 * X ^ 2 - 2 * X - 1) * (E143KbarCurve.Ψ₃.eval X)
            * (2 * Y + 1) ^ 2) * hs2
    have hX3val : X₃ = phi3poly.eval X / (E143KbarCurve.Ψ₃.eval X) ^ 2 := by
      rw [hX3form, phi3poly_eval_eq, numpoly_eval]
      field_simp
    have hns3 : E143KbarCurve.Nonsingular X₃ y₃ :=
      WeierstrassCurve.Affine.nonsingular_add hns2 h
        (fun hxy => hx2ne hxy.left)
    have h3Q' : (3 : ℤ) • (WeierstrassCurve.Affine.Point.some X Y h :
        E143KbarPoints)
        = WeierstrassCurve.Affine.Point.some X₃ y₃ hns3 := h3Q
    have hpt : ∀ (pf : E143KbarCurve.Nonsingular
        (phi3poly.eval X / (E143KbarCurve.Ψ₃.eval X) ^ 2) y₃),
        (WeierstrassCurve.Affine.Point.some
          (phi3poly.eval X / (E143KbarCurve.Ψ₃.eval X) ^ 2) y₃ pf :
          E143KbarPoints)
        = WeierstrassCurve.Affine.Point.some X₃ y₃ hns3 := fun pf => by
      rw [WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨hX3val.symm, rfl⟩
    refine ⟨y₃, ?_, ?_⟩
    · rw [← hX3val]; exact hns3
    · exact h3Q'.trans (hpt _).symm

/-- **Surjectivity of multiplication by `3` on `E(Kbar)`**: since
`Kbar` is algebraically closed, the `x`-coordinate of a preimage of
`(x, y)` is a root of `φ₃ − x·Ψ₃²`, a polynomial of degree `9`
(leading coefficient `1`); the Bezout identity excludes the root
being a root of `Ψ₃`, the `y`-coordinate comes from `yPoly`, and the
`3`-division formula then identifies `3 • Q` with `(x, ±y)`. -/
theorem seqMul3_surjective : Function.Surjective seqMul3 := by
  intro P
  cases P with
  | zero => exact ⟨0, by simp only [seqMul3_apply]; exact WeierstrassCurve.Affine.Point.zero_def⟩
  | some x y h =>
    set F : Kbar[X] := phi3poly - C x * E143KbarCurve.Ψ₃ ^ 2 with hFdef
    have hΨ9 : (E143KbarCurve.Ψ₃ ^ 2).coeff 9 = 0 := by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [Polynomial.natDegree_pow,
        WeierstrassCurve.natDegree_Ψ₃ E143KbarCurve (show (3 : Kbar) ≠ 0 by norm_num)]
      norm_num
    have hF9 : F.coeff 9 = 1 := by
      rw [hFdef, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hΨ9]
      simp [phi3poly]
    have hFdeg : F.degree ≠ 0 := by
      have h9 : (9 : WithBot ℕ) ≤ F.degree :=
        Polynomial.le_degree_of_ne_zero (by rw [hF9]; norm_num)
      intro h0
      rw [h0] at h9
      exact (by decide : ¬ ((9 : WithBot ℕ) ≤ (0 : WithBot ℕ))) h9
    obtain ⟨T, hTroot⟩ := IsAlgClosed.exists_root F hFdeg
    have hF0 : F.eval T = 0 := hTroot
    have hψT : E143KbarCurve.Ψ₃.eval T ≠ 0 := by
      intro hcon
      have hφ0 : phi3poly.eval T = 0 := by
        rw [hFdef] at hF0
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow] at hF0
        rw [hcon] at hF0
        simpa using hF0
      have hbez := bezout_eval T
      rw [hcon, hφ0] at hbez
      simp at hbez
    have hdeg2 : (yPoly T).degree ≠ 0 := by
      have hnd : (yPoly T).natDegree = 2 := by
        rw [yPoly]
        compute_degree!
      rw [Polynomial.degree_eq_natDegree (yPoly_ne_zero T), hnd]
      norm_num
    obtain ⟨Y, hYroot⟩ := IsAlgClosed.exists_root (yPoly T) hdeg2
    have heqT : Y ^ 2 + Y = T ^ 3 - T ^ 2 - T - 2 := by
      have h0 : (yPoly T).eval Y = 0 := hYroot
      rw [yPoly_eval] at h0
      exact sub_eq_zero.mp h0
    have hnsT : E143KbarCurve.Nonsingular T Y := by
      rw [WeierstrassCurve.Affine.nonsingular_iff']
      refine ⟨(curve_equation T Y).mpr heqT, ?_⟩
      by_cases hsT : 2 * Y + 1 = 0
      · left
        have hDT : Dpoly.eval T = 0 := by
          have hsq : (2 * Y + 1) ^ 2 = Dpoly.eval T := by
            rw [Dpoly_eval]
            linear_combination 4 * heqT
          rw [hsT] at hsq
          norm_num at hsq
          exact hsq.symm
        have hnumT : (3 * T ^ 2 - 2 * T - 1) ≠ 0 := by
          intro hcon
          have hfac : (T - 1) * (3 * T + 1) = 0 := by
            linear_combination hcon
          rcases mul_eq_zero.mp hfac with h1 | h1
          · have hT1 : T = 1 := sub_eq_zero.mp h1
            rw [hT1, Dpoly_eval] at hDT
            norm_num at hDT
          · have h3 : 3 * T = -1 := by linear_combination h1
            have h9 : 9 * T ^ 2 = 1 := by
              have hcc := congrArg (fun u : Kbar => u * u) h3
              linear_combination hcc
            have h27 : 27 * T ^ 3 = -1 := by
              have h9' : (3 * T) ^ 2 = 1 := by linear_combination h9
              have hprod : (3 * T) * ((3 * T) ^ 2) = -1 * 1 := by
                rw [h9', h3]
              linear_combination hprod
            have h169 : 27 * (Dpoly.eval T) = -169 := by
              rw [Dpoly_eval]
              linear_combination 4 * h27 - 12 * h9 - 36 * h3
            rw [hDT] at h169
            norm_num at h169
        rw [curve_a1, curve_a2, curve_a4]
        intro hcon
        apply hnumT
        linear_combination -hcon
      · right
        rw [curve_a1, curve_a3]
        have hrw : 2 * Y + 0 * T + 1 = 2 * Y + 1 := by ring
        rwa [hrw]
    have hratio : phi3poly.eval T / (E143KbarCurve.Ψ₃.eval T) ^ 2 = x := by
      rw [hFdef] at hF0
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow] at hF0
      rw [div_eq_iff (pow_ne_zero 2 hψT)]
      linear_combination hF0
    obtain ⟨y₃, h₃, hform⟩ := xcoord_three_zsmul hnsT hψT
    have hEq3 : y₃ ^ 2 + y₃
        = (phi3poly.eval T / (E143KbarCurve.Ψ₃.eval T) ^ 2) ^ 3
          - (phi3poly.eval T / (E143KbarCurve.Ψ₃.eval T) ^ 2) ^ 2
          - (phi3poly.eval T / (E143KbarCurve.Ψ₃.eval T) ^ 2) - 2 :=
      (curve_equation _ _).mp h₃.1
    have hEqP : y ^ 2 + y = x ^ 3 - x ^ 2 - x - 2 :=
      (curve_equation x y).mp h.1
    rw [hratio] at hEq3
    have hfac : (y₃ - y) * (y₃ + y + 1) = 0 := by
      linear_combination hEq3 - hEqP
    rcases mul_eq_zero.mp hfac with hcase | hcase
    · have hy3 : y₃ = y := sub_eq_zero.mp hcase
      refine ⟨WeierstrassCurve.Affine.Point.some T Y hnsT, ?_⟩
      rw [seqMul3_apply]
      have hpt : (WeierstrassCurve.Affine.Point.some
          (phi3poly.eval T / (E143KbarCurve.Ψ₃.eval T) ^ 2) y₃ h₃ :
          E143KbarPoints)
          = WeierstrassCurve.Affine.Point.some x y h := by
        rw [WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨hratio, hy3⟩
      exact hform.trans hpt
    · have hy3 : y₃ = E143KbarCurve.negY x y := by
        rw [curve_negY]
        linear_combination hcase
      refine ⟨-WeierstrassCurve.Affine.Point.some T Y hnsT, ?_⟩
      rw [map_neg, seqMul3_apply]
      refine (congrArg Neg.neg hform).trans ?_
      rw [WeierstrassCurve.Affine.Point.neg_some,
        WeierstrassCurve.Affine.Point.some.injEq]
      refine ⟨hratio, ?_⟩
      rw [curve_negY]
      linear_combination -hcase

/-- **S3-2: the Kummer sequence of `G_K`-modules for `143a1`.**
The sequence `0 → E[3] → E(Kbar) →(3•) E(Kbar) → 0` of discrete
`G_K`-modules (the representations `E3TopRep` of S3-1 and
`EbarTopRep`) is exact: the inclusion composed with multiplication
by `3` is zero, the kernel of multiplication by `3` is exactly the
range of the inclusion, and multiplication by `3` is surjective. -/
theorem mul3_exact_sequence :
    (seqMul3.comp seqIncl = 0)
      ∧ LinearMap.ker seqMul3.toLinearMap
        = LinearMap.range seqIncl.toLinearMap
      ∧ Function.Surjective seqMul3 :=
  ⟨ContinuousLinearMap.ext fun P => seqMul3_comp_incl P,
   seq_range_eq_ker.symm, seqMul3_surjective⟩

end

end Towers.BSD
