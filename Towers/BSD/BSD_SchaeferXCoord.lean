import Towers.BSD.BSD_Step2aModelQ
import Mathlib.FieldTheory.Minpoly.IsConjRoot

/-!
# AT-1: the x-coordinate API (attachment programme, route A)

Attachment brick AT-1 of 6, scoped by
SCOPING-ATTACHMENT-2026-12-20.md §3 (route A). Supplies the
coordinate layer the Schaefer transport consumes: x- and
y-coordinates of points of the landed curve model, their
equivariance under base-change maps and the model's Galois
action, rationality of coordinates of fixed points, and the
ℚ-valued coordinates on the global Kummer domain (the form
δ_alg consumes at AT-6). The y-coordinate is included
because AT-6's ker(N) computation for δ_alg runs through
the point equation in the form (2y(P) + 1)².

NOT in this brick: E[2]↔roots identification (AT-2),
embeddings of L (AT-3), any transport, Φ, or δ_alg.

Devices: four `open Classical in` lines on the equivariance
pairs — Mathlib's Point map/group machinery synthesizes
`DecidableEq` on the coordinate field at this pin, supplied
classically per declaration, the grounding's own pattern
for `BSD_galoisAction_Q` itself. The rationality theorem
and the definitions need none. The IsConjRoot import
supplies the conjugate-root automorphism of the
rationality proof; it is not in the grounding's closure.

Model-internal. Identification OPEN. (KLG)/(GEN₂) OPEN
both directions; bypassed, not decided. Old abstract
Selmer stands. Φ, δ_alg, closed algSelmer owed.
No Sel² = 0 / Ш[2] = 0 claim.
-/

namespace Towers.BSD

/-- The x-coordinate of a point of 143a1 over `F`, by cases
    on the Point inductive: the affine coordinate at
    `some x y h`, and 0 at the point at infinity. -/
def BSD_pointX_Q {F : Type} [Field F] [Algebra ℚ F]
    (P : BSD_E143Points F) : F :=
  match P with
  | .zero => 0
  | .some x _ _ => x

/-- The y-coordinate, by the same cases. Consumed by
    AT-6's point-equation computation for δ_alg. -/
def BSD_pointY_Q {F : Type} [Field F] [Algebra ℚ F]
    (P : BSD_E143Points F) : F :=
  match P with
  | .zero => 0
  | .some _ y _ => y

/-- The x-coordinate of the point at infinity is 0. -/
theorem BSD_pointX_zero_Q {F : Type} [Field F] [Algebra ℚ F] :
    BSD_pointX_Q (0 : BSD_E143Points F) = 0 := rfl

/-- The y-coordinate of the point at infinity is 0. -/
theorem BSD_pointY_zero_Q {F : Type} [Field F] [Algebra ℚ F] :
    BSD_pointY_Q (0 : BSD_E143Points F) = 0 := rfl

/-- The x-coordinate of an affine point is its first
    coordinate. -/
theorem BSD_pointX_some_Q {F : Type} [Field F] [Algebra ℚ F]
    {x y : F} (h : WeierstrassCurve.Affine.Nonsingular
      (BSD_E143.baseChange F) x y) :
    BSD_pointX_Q (WeierstrassCurve.Affine.Point.some x y h)
      = x := rfl

/-- The y-coordinate of an affine point is its second
    coordinate. -/
theorem BSD_pointY_some_Q {F : Type} [Field F] [Algebra ℚ F]
    {x y : F} (h : WeierstrassCurve.Affine.Nonsingular
      (BSD_E143.baseChange F) x y) :
    BSD_pointY_Q (WeierstrassCurve.Affine.Point.some x y h)
      = y := rfl

open Classical in
/-- Equivariance of the x-coordinate under base-change maps
    of points: x (Point.map φ P) = φ (x P). -/
theorem BSD_pointX_map_Q {F K : Type} [Field F] [Field K]
    [Algebra ℚ F] [Algebra ℚ K] (φ : F →ₐ[ℚ] K)
    (P : BSD_E143Points F) :
    BSD_pointX_Q (WeierstrassCurve.Affine.Point.map φ P)
      = φ (BSD_pointX_Q P) := by
  cases P with
  | zero =>
    show BSD_pointX_Q (WeierstrassCurve.Affine.Point.map φ
        (0 : BSD_E143Points F))
      = φ (BSD_pointX_Q (0 : BSD_E143Points F))
    rw [WeierstrassCurve.Affine.Point.map_zero,
      BSD_pointX_zero_Q, BSD_pointX_zero_Q, map_zero]
  | some x y h =>
    rw [WeierstrassCurve.Affine.Point.map_some]
    rfl

open Classical in
/-- Equivariance of the y-coordinate under base-change
    maps of points. -/
theorem BSD_pointY_map_Q {F K : Type} [Field F] [Field K]
    [Algebra ℚ F] [Algebra ℚ K] (φ : F →ₐ[ℚ] K)
    (P : BSD_E143Points F) :
    BSD_pointY_Q (WeierstrassCurve.Affine.Point.map φ P)
      = φ (BSD_pointY_Q P) := by
  cases P with
  | zero =>
    show BSD_pointY_Q (WeierstrassCurve.Affine.Point.map φ
        (0 : BSD_E143Points F))
      = φ (BSD_pointY_Q (0 : BSD_E143Points F))
    rw [WeierstrassCurve.Affine.Point.map_zero,
      BSD_pointY_zero_Q, BSD_pointY_zero_Q, map_zero]
  | some x y h =>
    rw [WeierstrassCurve.Affine.Point.map_some]
    rfl

open Classical in
/-- The x-coordinate is Galois-equivariant — probe3's
    ProbeXEquivForm, discharged: x (σP) = σ (x P). -/
theorem BSD_pointX_galois_Q (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)
    (P : BSD_E143Points BSD_KbarQ) :
    BSD_pointX_Q (BSD_galoisAction_Q σ P)
      = σ (BSD_pointX_Q P) := by
  cases P with
  | zero =>
    show BSD_pointX_Q (BSD_galoisAction_Q σ
        (0 : BSD_E143Points BSD_KbarQ))
      = σ (BSD_pointX_Q (0 : BSD_E143Points BSD_KbarQ))
    rw [map_zero, BSD_pointX_zero_Q, map_zero]
  | some x y h =>
    show BSD_pointX_Q (WeierstrassCurve.Affine.Point.map
      σ.toAlgHom (WeierstrassCurve.Affine.Point.some x y h))
      = σ x
    rw [WeierstrassCurve.Affine.Point.map_some]
    rfl

open Classical in
/-- The y-coordinate is Galois-equivariant. -/
theorem BSD_pointY_galois_Q (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)
    (P : BSD_E143Points BSD_KbarQ) :
    BSD_pointY_Q (BSD_galoisAction_Q σ P)
      = σ (BSD_pointY_Q P) := by
  cases P with
  | zero =>
    show BSD_pointY_Q (BSD_galoisAction_Q σ
        (0 : BSD_E143Points BSD_KbarQ))
      = σ (BSD_pointY_Q (0 : BSD_E143Points BSD_KbarQ))
    rw [map_zero, BSD_pointY_zero_Q, map_zero]
  | some x y h =>
    show BSD_pointY_Q (WeierstrassCurve.Affine.Point.map
      σ.toAlgHom (WeierstrassCurve.Affine.Point.some x y h))
      = σ y
    rw [WeierstrassCurve.Affine.Point.map_some]
    rfl

/-- Rationality: an element of `BSD_KbarQ` fixed by every
    ℚ-automorphism lies in the image of ℚ. Minpoly
    argument, as scoped: a non-rational element's minpoly
    has degree ≥ 2, hence a second root in the algebraic
    closure (separable, split), and a conjugate root is
    moved by some automorphism
    (`IsConjRoot.exists_algEquiv`) — contradiction. -/
theorem BSD_fixed_mem_range_algebraMap_Q (a : BSD_KbarQ)
    (hfix : ∀ σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ, σ a = a) :
    ∃ q : ℚ, algebraMap ℚ BSD_KbarQ q = a := by
  by_contra h
  have hrange : a ∉ (algebraMap ℚ BSD_KbarQ).range := by
    rw [RingHom.mem_range]
    exact fun ⟨q, hq⟩ => h ⟨q, hq⟩
  have hint : IsIntegral ℚ a :=
    Algebra.IsIntegral.isIntegral a
  have hdeg : 2 ≤ (minpoly ℚ a).natDegree :=
    (minpoly.two_le_natDegree_iff hint).mpr hrange
  have hsep : (minpoly ℚ a).Separable :=
    (minpoly.irreducible hint).separable
  have hsplit : ((minpoly ℚ a).map
      (algebraMap ℚ BSD_KbarQ)).Splits := IsAlgClosed.splits _
  have hcard : Fintype.card ↑((minpoly ℚ a).rootSet
      BSD_KbarQ) = (minpoly ℚ a).natDegree :=
    Polynomial.card_rootSet_eq_natDegree hsep hsplit
  have ha : a ∈ (minpoly ℚ a).rootSet BSD_KbarQ := by
    rw [Polynomial.mem_rootSet]
    exact ⟨minpoly.ne_zero hint, minpoly.aeval ℚ a⟩
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp
    (show 1 < Fintype.card ↑((minpoly ℚ a).rootSet
      BSD_KbarQ) by rw [hcard]; exact hdeg)
  obtain ⟨b, hb, hba⟩ : ∃ b ∈ (minpoly ℚ a).rootSet
      BSD_KbarQ, b ≠ a := by
    by_cases hu : u.1 = a
    · exact ⟨v.1, v.2, fun hh => huv (Subtype.ext
        (hu.trans hh.symm))⟩
    · exact ⟨u.1, u.2, hu⟩
  have hb0 : Polynomial.aeval b (minpoly ℚ a) = 0 := by
    rw [Polynomial.mem_rootSet] at hb
    exact hb.2
  have hconj : IsConjRoot ℚ a b :=
    isConjRoot_of_aeval_eq_zero hint hb0
  obtain ⟨s, hs⟩ := hconj.symm.exists_algEquiv
  exact hba (hs.symm.trans (hfix s))

/-- The x-coordinate of a global Kummer-domain point is
    rational: the point is fixed by every automorphism, so
    its x-coordinate is, by equivariance. This is the
    ℚ-valued x on the domain δ_alg consumes (probe6). -/
theorem BSD_pointX_mem_range_of_mem_kummerDomain_Q
    (P : ↥(BSD_kummerDomain_Q ⊤)) :
    ∃ q : ℚ, algebraMap ℚ BSD_KbarQ q = BSD_pointX_Q P.1 := by
  apply BSD_fixed_mem_range_algebraMap_Q
  intro σ
  have hσ := (BSD_mem_kummerDomain_Q.mp P.2).1
    ⟨σ, Subgroup.mem_top σ⟩
  rw [← BSD_pointX_galois_Q, hσ]

/-- The y-coordinate of a global Kummer-domain point is
    rational, by the same argument. -/
theorem BSD_pointY_mem_range_of_mem_kummerDomain_Q
    (P : ↥(BSD_kummerDomain_Q ⊤)) :
    ∃ q : ℚ, algebraMap ℚ BSD_KbarQ q = BSD_pointY_Q P.1 := by
  apply BSD_fixed_mem_range_algebraMap_Q
  intro σ
  have hσ := (BSD_mem_kummerDomain_Q.mp P.2).1
    ⟨σ, Subgroup.mem_top σ⟩
  rw [← BSD_pointY_galois_Q, hσ]

/-- The ℚ-valued x-coordinate on the global Kummer domain,
    chosen from the rationality witness. -/
noncomputable def BSD_pointXrat_Q
    (P : ↥(BSD_kummerDomain_Q ⊤)) : ℚ :=
  Classical.choose (BSD_pointX_mem_range_of_mem_kummerDomain_Q P)

/-- The chosen rational is the point's x-coordinate. -/
theorem BSD_pointXrat_spec_Q (P : ↥(BSD_kummerDomain_Q ⊤)) :
    algebraMap ℚ BSD_KbarQ (BSD_pointXrat_Q P)
      = BSD_pointX_Q P.1 :=
  Classical.choose_spec (BSD_pointX_mem_range_of_mem_kummerDomain_Q P)

/-- The ℚ-valued y-coordinate on the global Kummer domain,
    chosen from the rationality witness. -/
noncomputable def BSD_pointYrat_Q
    (P : ↥(BSD_kummerDomain_Q ⊤)) : ℚ :=
  Classical.choose (BSD_pointY_mem_range_of_mem_kummerDomain_Q P)

/-- The chosen rational is the point's y-coordinate. -/
theorem BSD_pointYrat_spec_Q (P : ↥(BSD_kummerDomain_Q ⊤)) :
    algebraMap ℚ BSD_KbarQ (BSD_pointYrat_Q P)
      = BSD_pointY_Q P.1 :=
  Classical.choose_spec (BSD_pointY_mem_range_of_mem_kummerDomain_Q P)

end Towers.BSD
