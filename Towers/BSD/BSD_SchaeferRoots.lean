import Towers.BSD.BSD_SchaeferXCoord
import Towers.BSD.BSD_SchaeferAlgebra

/-!
# AT-2: E[2] ↔ roots of the Schaefer cubic

Attachment brick AT-2 of 6, scoped by
SCOPING-ATTACHMENT-2026-12-20.md §3 (route A). The
two-torsion polynomial of the base-changed landed curve
is measured to be 4X³ − 4X² − 4X − 7, the scaling
identity f(4X) = 16·(4X³ − 4X² − 4X − 7) transports
Mathlib's two-torsion iff to the identification
P ≠ 0 ↔ aeval (4 · x P) f = 0 for P : ↥BSD_E2_Q, roots
of f conversely give explicit nonzero 2-torsion points
(x = t/4, y = −1/2), and the enumeration follows: three
roots, three nonzero points, card ↥BSD_E2_Q = 4, with a
chosen bijection roots ↔ nonzero points. The bijection
is a choice (Classical, via the root set); canonicity is
not claimed beyond the scope. This enumeration is the
named input of the Φ-kernel finite check at B-L4; the
arrow itself is not claimed here.

Devices: `open Classical in` on the identification, the
forced-y lemma, the point-of-root construction, the
zero/nonzero split of E[2], and the E[2] Fintype
instance — Mathlib's two-torsion point lemmas synthesize
`DecidableEq` on the coordinate field at this pin, the
split's case split needs a decidable equality on E[2],
and the Option Fintype needs a decidable equality on
the root set; supplied classically per declaration
(instance-supply class, AT-1's pattern).

Model-internal identification only — NOT the
genuine-object identification B-I1. Identification OPEN.
(KLG)/(GEN₂) OPEN both directions; bypassed, not
decided. Old abstract Selmer stands. Φ, δ_alg, closed
algSelmer owed. Missing arrows: 1, Φ-kernel inclusion
at B-L4. No Sel² = 0 / Ш[2] = 0 claim.
-/

namespace Towers.BSD

open Polynomial

/-- The b-invariants of the landed curve in the base
    change to `BSD_KbarQ`, from the landed ℚ-values. -/
theorem BSD_E143_baseChange_bvals_Q :
    (BSD_E143.baseChange BSD_KbarQ).b₂ = -4
    ∧ (BSD_E143.baseChange BSD_KbarQ).b₄ = -2
    ∧ (BSD_E143.baseChange BSD_KbarQ).b₆ = -7 := by
  obtain ⟨h2, h4, h6⟩ := BSD_E143_bvals_Q
  refine ⟨?_, ?_, ?_⟩
  · rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂,
      h2]; simp
  · rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₄,
      h4]; simp
  · rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₆,
      h6]; simp

/-- MEASURED: the two-torsion polynomial of the
    base-changed landed curve is 4X³ − 4X² − 4X − 7. -/
theorem BSD_twoTorsionPolynomial_Q :
    (BSD_E143.baseChange BSD_KbarQ).twoTorsionPolynomial.toPoly
      = C 4 * X ^ 3 + C (-4) * X ^ 2 + C (-4) * X + C (-7) := by
  obtain ⟨h2, h4, h6⟩ := BSD_E143_baseChange_bvals_Q
  rw [WeierstrassCurve.twoTorsionPolynomial, h2, h4, h6]
  simp only [Cubic.toPoly]
  norm_num

/-- The discriminant of the landed curve over ℚ. -/
theorem BSD_E143_delta_Q : BSD_E143.Δ = -1859 := by
  norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, BSD_E143]

/-- Δ ≠ 0 for the landed curve in the base change. -/
theorem BSD_E143_baseChange_delta_ne_zero_Q :
    (BSD_E143.baseChange BSD_KbarQ).Δ ≠ 0 := by
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ,
    BSD_E143_delta_Q]
  have hne : (algebraMap ℚ BSD_KbarQ) (-1859)
      ≠ algebraMap ℚ BSD_KbarQ 0 :=
    (algebraMap ℚ BSD_KbarQ).injective.ne (by norm_num)
  rwa [map_zero] at hne

/-- The scaling identity over ℚ: f(4X) = 16 · T, as a
    ring identity of polynomials. -/
theorem BSD_schaeferCubic_comp_four_Q :
    BSD_SchaeferCubic_Q.comp (C 4 * X)
      = C 16 * (C 4 * X ^ 3 + C (-4) * X ^ 2 + C (-4) * X
        + C (-7)) := by
  have hf : BSD_SchaeferCubic_Q
      = X ^ 3 + C (-4) * X ^ 2 + C (-16) * X + C (-112) := by
    simp only [BSD_SchaeferCubic_Q, Polynomial.C_ofNat, map_neg]
    ring
  rw [hf]
  simp only [Polynomial.add_comp, Polynomial.mul_comp,
    Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.C_ofNat, map_neg, Polynomial.ofNat_comp,
    Polynomial.neg_comp]
  ring

/-- Evaluation of the two-torsion polynomial. -/
theorem BSD_eval_twoTorsion_Q (x : BSD_KbarQ) :
    (BSD_E143.baseChange BSD_KbarQ).twoTorsionPolynomial.toPoly.eval x
      = 4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7 := by
  obtain ⟨h2, h4, h6⟩ := BSD_E143_baseChange_bvals_Q
  rw [WeierstrassCurve.eval_toPoly_twoTorsionPolynomial, h2,
    h4, h6]
  ring

/-- The aeval transport identity: evaluating f at 4x is
    16 times the two-torsion expression at x. -/
theorem BSD_aeval_schaeferCubic_four_Q (x : BSD_KbarQ) :
    Polynomial.aeval (4 * x) BSD_SchaeferCubic_Q
      = 16 * (4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7) := by
  simp only [BSD_SchaeferCubic_Q, map_sub, map_mul, map_pow,
    Polynomial.aeval_X, map_ofNat]
  ring

open Classical in
/-- The identification: a 2-torsion point is nonzero if
    and only if the scaled x-coordinate 4 · x P is a root
    of the Schaefer cubic. -/
theorem BSD_pointX_mem_E2_iff_Q (P : ↥BSD_E2_Q) :
    P ≠ 0 ↔ Polynomial.aeval (4 * BSD_pointX_Q P.1)
      BSD_SchaeferCubic_Q = 0 := by
  constructor
  · intro hP
    have hP2 : 2 • P.1 = 0 := BSD_mem_E2_Q.mp P.2
    have hP1 : P.1 ≠ 0 := fun hh => hP (Subtype.ext hh)
    cases hPc : P.1 with
    | zero => exact (hP1 hPc).elim
    | some x y h =>
      rw [hPc] at hP2
      rw [two_nsmul] at hP2
      have hroot := WeierstrassCurve.Affine.Point.isRoot_twoTorsionPolynomial_of_add_self h hP2
      rw [Polynomial.IsRoot.def, BSD_eval_twoTorsion_Q] at hroot
      rw [BSD_pointX_some_Q, BSD_aeval_schaeferCubic_four_Q,
        hroot, mul_zero]
  · intro h hP
    have h1 : P.1 = 0 := by rw [hP]; rfl
    rw [h1, BSD_pointX_zero_Q, BSD_aeval_schaeferCubic_four_Q]
      at h
    norm_num at h

open Classical in
/-- A nonzero 2-torsion point has y-coordinate −1/2: the
    point equation and the two-torsion condition force
    (2y + 1)² = 0. -/
theorem BSD_pointY_of_ne_zero_mem_E2_Q (P : ↥BSD_E2_Q)
    (hP : P ≠ 0) : BSD_pointY_Q P.1 = -1 / 2 := by
  have hP2 : 2 • P.1 = 0 := BSD_mem_E2_Q.mp P.2
  have hP1 : P.1 ≠ 0 := fun hh => hP (Subtype.ext hh)
  cases hPc : P.1 with
  | zero => exact (hP1 hPc).elim
  | some x y h =>
    rw [hPc] at hP2
    rw [two_nsmul] at hP2
    have heq : y ^ 2 + y = x ^ 3 - x ^ 2 - x - 2 := by
      have h1 := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
      simp only [WeierstrassCurve.baseChange,
        WeierstrassCurve.map, BSD_E143] at h1
      norm_num at h1
      linear_combination h1
    have hroot := WeierstrassCurve.Affine.Point.isRoot_twoTorsionPolynomial_of_add_self h hP2
    rw [Polynomial.IsRoot.def, BSD_eval_twoTorsion_Q] at hroot
    have hsq : (2 * y + 1) ^ 2
        = 4 * x ^ 3 - 4 * x ^ 2 - 4 * x - 7 := by
      linear_combination 4 * heq
    rw [hroot] at hsq
    have h2y : 2 * y + 1 = 0 :=
      pow_eq_zero_iff (show (2 : ℕ) ≠ 0 by norm_num) |>.mp
        (by simpa using hsq)
    rw [BSD_pointY_some_Q]
    linear_combination h2y / 2

open Classical in
/-- The point of a root: a root t of f gives the nonzero
    2-torsion point with x-coordinate t/4 and y-coordinate
    −1/2 (Mathlib's form (−a₁x − a₃)/2 specialized:
    a₁ = 0, a₃ = 1). -/
noncomputable def BSD_pointOfRoot_Q (t : BSD_KbarQ)
    (ht : Polynomial.aeval t BSD_SchaeferCubic_Q = 0) :
    ↥BSD_E2_Q :=
  let ht' : t ^ 3 - 4 * t ^ 2 - 16 * t - 112 = 0 := by
    have hfm : BSD_SchaeferCubic_Q.map (algebraMap ℚ BSD_KbarQ)
        = X ^ 3 - 4 * X ^ 2 - 16 * X - 112 := by
      simp [BSD_SchaeferCubic_Q]
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
      hfm] at ht
    simpa [Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X] using ht
  let hns : WeierstrassCurve.Affine.Nonsingular
      (BSD_E143.baseChange BSD_KbarQ) (t / 4) (-1 / 2) :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
      BSD_E143_baseChange_delta_ne_zero_Q).mp (by
      rw [WeierstrassCurve.Affine.equation_iff]
      simp only [WeierstrassCurve.baseChange,
        WeierstrassCurve.map, BSD_E143]
      norm_num
      linear_combination -ht' / 64)
  ⟨WeierstrassCurve.Affine.Point.some (t / 4) (-1 / 2) hns,
    BSD_mem_E2_Q.mpr (by
      rw [two_nsmul]
      apply WeierstrassCurve.Affine.Point.add_self_of_Y_eq
      simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange,
        WeierstrassCurve.map, BSD_E143]
      norm_num)⟩

/-- The point of a root is nonzero. -/
theorem BSD_pointOfRoot_ne_zero_Q (t : BSD_KbarQ)
    (ht : Polynomial.aeval t BSD_SchaeferCubic_Q = 0) :
    BSD_pointOfRoot_Q t ht ≠ 0 := by
  intro hh
  have hv : (BSD_pointOfRoot_Q t ht).1 = 0 := by rw [hh]; rfl
  exact WeierstrassCurve.Affine.Point.some_ne_zero _ hv

/-- The x-coordinate of the point of a root t is t/4. -/
theorem BSD_pointOfRoot_pointX_Q (t : BSD_KbarQ)
    (ht : Polynomial.aeval t BSD_SchaeferCubic_Q = 0) :
    BSD_pointX_Q (BSD_pointOfRoot_Q t ht).1 = t / 4 :=
  BSD_pointX_some_Q _

/-- Four times the x-coordinate of the point of a root t
    is t. -/
theorem BSD_pointOfRoot_four_mul_pointX_Q (t : BSD_KbarQ)
    (ht : Polynomial.aeval t BSD_SchaeferCubic_Q = 0) :
    4 * BSD_pointX_Q (BSD_pointOfRoot_Q t ht).1 = t := by
  rw [BSD_pointOfRoot_pointX_Q]
  ring

/-- The y-coordinate of the point of a root is −1/2. -/
theorem BSD_pointOfRoot_pointY_Q (t : BSD_KbarQ)
    (ht : Polynomial.aeval t BSD_SchaeferCubic_Q = 0) :
    BSD_pointY_Q (BSD_pointOfRoot_Q t ht).1 = -1 / 2 :=
  BSD_pointY_some_Q _

/-- The Schaefer cubic has exactly three roots in
    `BSD_KbarQ`. -/
theorem BSD_rootSet_card_Q :
    Fintype.card ↑(BSD_SchaeferCubic_Q.rootSet BSD_KbarQ)
      = 3 := by
  rw [Polynomial.card_rootSet_eq_natDegree
    (BSD_SchaeferCubic_irreducible_Q.separable)
    (IsAlgClosed.splits _), BSD_SchaeferCubic_natDegree_Q]

/-- The point of a root is the point it came from: if
    t = 4 · x Q for a nonzero 2-torsion point Q, the
    point of the root t is Q. -/
theorem BSD_pointOfRoot_val_eq_Q (t : BSD_KbarQ)
    (ht : Polynomial.aeval t BSD_SchaeferCubic_Q = 0)
    (Q : BSD_E143Points BSD_KbarQ) (hQ : Q ∈ BSD_E2_Q)
    (hQ0 : Q ≠ 0) (htQ : t = 4 * BSD_pointX_Q Q) :
    (BSD_pointOfRoot_Q t ht).1 = Q := by
  obtain ⟨hns, hval⟩ : ∃ hns : WeierstrassCurve.Affine.Nonsingular
      (BSD_E143.baseChange BSD_KbarQ) (t / 4) (-1 / 2),
      (BSD_pointOfRoot_Q t ht).1
        = WeierstrassCurve.Affine.Point.some (t / 4) (-1 / 2)
          hns := ⟨_, rfl⟩
  rw [hval]
  cases hPc : Q with
  | zero => exact (hQ0 hPc).elim
  | some x y hns' =>
    have hfy : BSD_pointY_Q Q = -1 / 2 :=
      BSD_pointY_of_ne_zero_mem_E2_Q ⟨Q, hQ⟩
        (fun hh => hQ0 (congrArg Subtype.val hh))
    rw [hPc, BSD_pointY_some_Q] at hfy
    rw [hPc, BSD_pointX_some_Q] at htQ
    rw [WeierstrassCurve.Affine.Point.some.injEq]
    refine ⟨?_, hfy.symm⟩
    rw [htQ, show (4 * x) / 4 = x from by ring]

/-- The chosen bijection between the roots of f and the
    nonzero 2-torsion points. -/
noncomputable def BSD_rootsEquivPoints_Q :
    ↥(BSD_SchaeferCubic_Q.rootSet BSD_KbarQ)
      ≃ {P : ↥BSD_E2_Q // P ≠ 0} where
  toFun t := ⟨BSD_pointOfRoot_Q t.1
    (Polynomial.mem_rootSet.mp t.2).2,
    BSD_pointOfRoot_ne_zero_Q _ _⟩
  invFun P := ⟨4 * BSD_pointX_Q P.1.1,
    Polynomial.mem_rootSet.mpr
      ⟨BSD_SchaeferCubic_monic_Q.ne_zero,
        (BSD_pointX_mem_E2_iff_Q P.1).mp P.2⟩⟩
  left_inv t := by
    apply Subtype.ext
    dsimp only
    exact BSD_pointOfRoot_four_mul_pointX_Q _ _
  right_inv P := by
    apply Subtype.ext
    apply Subtype.ext
    dsimp only
    exact BSD_pointOfRoot_val_eq_Q _ _ P.1.1 P.1.2
      (fun hh => P.2 (Subtype.ext hh)) rfl

open Classical in
/-- E[2] split as zero plus the nonzero points. -/
noncomputable def BSD_E2_equiv_option_Q :
    ↥BSD_E2_Q ≃ Option {P : ↥BSD_E2_Q // P ≠ 0} where
  toFun P := if h : P = 0 then none else some ⟨P, h⟩
  invFun o := o.rec 0 Subtype.val
  left_inv P := by by_cases h : P = 0 <;> simp [h]
  right_inv o := by
    cases o with
    | none => simp
    | some P => simp [P.2]

open Classical in
/-- The Fintype structure on E[2], transported along the
    root enumeration; it yields `Finite ↥BSD_E2_Q`
    (probe5's finiteness form) by the library instance. -/
noncomputable instance : Fintype ↥BSD_E2_Q :=
  Fintype.ofEquiv _ ((Equiv.optionCongr
    BSD_rootsEquivPoints_Q).trans BSD_E2_equiv_option_Q.symm)

/-- E[2] has exactly four elements. -/
theorem BSD_E2_card_Q : Fintype.card ↥BSD_E2_Q = 4 := by
  rw [Fintype.card_congr (BSD_E2_equiv_option_Q.trans
      (Equiv.optionCongr BSD_rootsEquivPoints_Q.symm)),
    Fintype.card_option, BSD_rootSet_card_Q]

/-- E[2] is in bijection with `Fin 4` (probe5's
    enumeration form). -/
theorem BSD_E2_equiv_fin_four_Q :
    Nonempty (↥BSD_E2_Q ≃ Fin 4) :=
  ⟨Fintype.equivFinOfCardEq BSD_E2_card_Q⟩

end Towers.BSD
