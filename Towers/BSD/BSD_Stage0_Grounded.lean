import Mathlib.RingTheory.AdjoinRoot
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# BSD_Stage0_Grounded — Stage 0 grounded definitions for 143a1 over K = ℚ(√−43)

Fired under the signed Stage 0 order (Amended 2, SHA-256
1ec17598…ee229), David's plain-word approval 2026-12-03 14:14 PST,
storage ruling (a) 2026-12-03 14:23 PST. Pinned head:
9b23b71279f79d630cb48e743dec178ed8f5eede (origin/formalize-e1-bounds).

## What this module is

The grounded half of Stage 0: the real objects, defined with the
mathematics Mathlib v4.12.0 (the tree pin) actually has.

- `K43` — the Heegner field K = ℚ(√−43), as `AdjoinRoot (X² + 43)`
  with irreducibility proved in-file (the BSD_NumberField pattern),
  so the Field / NumberField instances are genuinely inherited.
  Named `K43`, NOT `K`: the tree's existing `Towers.BSD.K` is
  ℚ(√−143), a different field, and is not touched.
- `E143K` — the curve 143a1 base-changed to K43: the Weierstrass
  curve [0, −1, 1, −1, −2] over K43 (the model y² + y = x³ − x² − x − 2
  of GZ-STATEMENT-143A1.md).
- `E143KPoints` — E(K) as Mathlib's `WeierstrassCurve.Affine.Point`
  group (a genuine AddCommGroup).
- `rank_EK` — the Mordell–Weil rank over K, defined WITHOUT assuming
  finite generation (order A5): the ℚ-dimension (Module.rank-valued,
  a Cardinal) of E(K) ⊗[ℤ] ℚ. Finiteness of the rank is an assertion
  for the K12 layer, never part of this definition.
- `yK` — the Heegner point (2, 0) ∈ E(K), a genuine point object
  (its Heegner provenance is K9's cited content; the point itself
  is constructed here, and `yK ≠ 0` is proved).

## The §0.2 boundary — outcome (iii), on the record

Ш(E/K) and Sel⁽ᵖ⁾(E/K) as cohomological objects are NOT defined in
this module, and no substitute object is coined. Mathlib v4.12.0 has
no continuous Galois cohomology and no Tate–Shafarevich group for an
elliptic curve (STAGE0-RESURVEY-2026-12-03: upstream master has the
Galois-module version only, behind an upgrade decision that is
David's). Grounding Ш/Selmer is DEFERRED TO STAGE 3. In the Stage 0
socket layer (BSD_Stage0_Sockets), Sha therefore enters only in
boundary form: an abstract AddCommGroup carrying its defining
exact-sequence property (`ShaSelmerExactSequence` below) as a stated
hypothesis inside the sockets — never as a definition of Ш, and
never as an opaque/fiat object here. This module itself contains
no Sha at all beyond that property statement.

## Heegner datum — checkable lemmas, honestly typed

`HeegnerDatum_143a1` states the discriminant and class-number facts
(disc K = −43, h(K) = 1) as named, checkable equations. They are
hypotheses of the K9 socket (the ledger's (H1)), NOT theorems of
this module: the degree [K : ℚ] = 2 IS proved below
(`finrank_K43`), but disc = −43 and h(K) = 1 are carried as the
datum's stated content in Stage 0 — their in-Lean discharge is
priced work (Stage 5 line), and no status is upgraded here.

No `axiom`, no `opaque`, no `sorry` in this file.
-/

namespace Towers.BSD

open Polynomial

/-! ### The field K = ℚ(√−43) -/

/-- X² + 43 is irreducible over ℚ. Any monic degree-1 divisor
    supplies a rational root r with r² = −43, impossible.
    (The BSD_NumberField proof pattern, for 43.) -/
theorem X_sq_add_43_irred : Irreducible (X ^ 2 + C (43 : ℚ)) := by
  have hmonic : (X ^ 2 + C (43 : ℚ)).Monic :=
    monic_X_pow_add (degree_C_le.trans_lt (by decide))
  have hne1 : X ^ 2 + C (43 : ℚ) ≠ 1 := by
    intro h
    have h2 := congr_arg (AddMonoidAlgebra.coeff · 2) h
    simp only [coeff_add, coeff_X_pow, coeff_C, coeff_one, if_true, if_false] at h2
    norm_num at h2
  rw [hmonic.irreducible_iff_lt_natDegree_lt hne1]
  intro q hqm hqdeg hqdvd
  have hnd2 : (X ^ 2 + C (43 : ℚ)).natDegree = 2 := by compute_degree!
  have hq1 : q.natDegree = 1 := by
    simp only [hnd2, show (2 : ℕ) / 2 = 1 from rfl, Finset.mem_Ioc] at hqdeg
    omega
  have hqdeg1 : q.degree = 1 := by
    rw [degree_eq_natDegree hqm.ne_zero, hq1]; norm_cast
  obtain ⟨r, hr⟩ := exists_root_of_degree_eq_one hqdeg1
  have hroot : IsRoot (X ^ 2 + C (43 : ℚ)) r :=
    dvd_iff_isRoot.mp (dvd_trans (dvd_iff_isRoot.mpr hr) hqdvd)
  simp only [IsRoot, eval_add, eval_pow, eval_X, eval_C] at hroot
  linarith [sq_nonneg r]

instance instFactIrred43 : Fact (Irreducible (X ^ 2 + C (43 : ℚ))) :=
  ⟨X_sq_add_43_irred⟩

/-- **K = ℚ(√−43)**, the Heegner field for 143a1.
    `abbrev` (not `def`) so the Field / NumberField instances for
    `AdjoinRoot` are transparently inherited — the same pattern as
    the tree's ℚ(√−143) field, and a different field from it. -/
abbrev K43 : Type := AdjoinRoot (X ^ 2 + C (43 : ℚ))

/-- √−43, the generator of K43: `α43 ^ 2 = -43`. -/
noncomputable def α43 : K43 := AdjoinRoot.root _

theorem α43_sq : α43 ^ 2 = -43 := by
  have h : (aeval α43) (X ^ 2 + C (43 : ℚ)) = 0 :=
    (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  have h2 : α43 ^ 2 + (43 : K43) = 0 := by
    have h3 := h
    simp only [map_add, map_pow, aeval_X, aeval_C, map_ofNat] at h3
    exact h3
  exact eq_neg_of_add_eq_zero_left h2

/-- PROVED: [K : ℚ] = 2, via the AdjoinRoot power basis. -/
theorem finrank_K43 : Module.finrank ℚ K43 = 2 := by
  have hne : (X ^ 2 + C (43 : ℚ)) ≠ 0 := by
    intro h
    have := congr_arg (AddMonoidAlgebra.coeff · 2) h
    simp [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C] at this
  rw [(AdjoinRoot.powerBasis hne).finrank]
  simp [AdjoinRoot.powerBasis, Polynomial.natDegree_X_pow_add_C]

/-! ### The curve 143a1 over K, its points, and its rank -/

/-- **143a1 base-changed to K**: the Weierstrass curve
    [a₁, a₂, a₃, a₄, a₆] = [0, −1, 1, −1, −2] over K43,
    i.e. y² + y = x³ − x² − x − 2 (GZ-STATEMENT-143A1.md). -/
noncomputable def E143K : WeierstrassCurve K43 := ⟨0, -1, 1, -1, -2⟩

/-- **E(K)** — the Mordell–Weil group of 143a1 over K, as Mathlib's
    affine-point group. A genuine AddCommGroup; no finite generation
    is assumed anywhere in this module. -/
abbrev E143KPoints : Type := WeierstrassCurve.Affine.Point E143K

/-- **The Mordell–Weil rank of E over K**, grounded (order A5):
    `Module.rank ℚ (ℚ ⊗[ℤ] E(K))`, Cardinal-valued — the ℚ-dimension
    of the rationalization of E(K) (ℚ ⊗[ℤ] E(K) ≅ E(K) ⊗[ℤ] ℚ by
    `TensorProduct.comm`; the left form is the one Mathlib's
    `TensorProduct.leftModule` equips with a ℚ-module structure).
    Defined without assuming E(K) is finitely generated — finite
    generation is the Mordell–Weil theorem, which Mathlib does not
    have; the assertion `rank_EK = 1` lives in the K12 socket
    layer, not here. -/
noncomputable def rank_EK : Cardinal := Module.rank ℚ (TensorProduct ℤ ℚ E143KPoints)

/-- **The Heegner point y_K = (2, 0) ∈ E(K)** (Step 3 of the
    calculator build: y_K = φ(x_𝔫), exact, in E(ℚ) ⊆ E(K)).
    Constructed as a genuine affine point: the Weierstrass equation
    at (2, 0) is 0 = 0, and the point is nonsingular since
    2y + a₁x + a₃ = 1 ≠ 0 there. Its Heegner provenance is K9's
    cited content; the point object is real. -/
noncomputable def yK : E143KPoints :=
  WeierstrassCurve.Affine.Point.some (x := (2 : K43)) (y := (0 : K43)) (by
    rw [WeierstrassCurve.Affine.nonsingular_iff']
    refine ⟨?_, Or.inr ?_⟩
    · rw [WeierstrassCurve.Affine.equation_iff']; norm_num [E143K]
    · simp [E143K])

/-- PROVED: y_K ≠ 0 in E(K) — the point (2, 0) is not the point
    at infinity, by the inductive type's constructor disjointness. -/
theorem yK_ne_zero : yK ≠ 0 := by
  intro h
  have h2 : yK = WeierstrassCurve.Affine.Point.zero := h
  unfold yK at h2
  cases h2

/-! ### Heegner datum — checkable statements (hypotheses of K9) -/

/-- **The Heegner datum for (143a1, K)**, as checkable equations:
    disc K = −43 and the class number h(K) = 1 (so the Heegner point
    is the full trace, H_K = K — GZ-STATEMENT-143A1.md factor table).
    Stated here as the named hypothesis the K9 socket consumes.
    NOT proved in Stage 0: disc = −43 and h(K) = 1 are carried as
    the datum's content, their discharge priced to the Stage 5
    line. The degree [K : ℚ] = 2, by contrast, is proved above
    (`finrank_K43`). -/
def HeegnerDatum_143a1 : Prop :=
  NumberField.discr K43 = -43 ∧ NumberField.classNumber K43 = 1

/-! ### The §0.2(iii) boundary form for Selmer / Sha -/

/-- **The defining exact sequence of Selmer and Sha, in boundary
    form** (the §0.2(iii) record): `Sha` and `Sel` are abstract
    AddCommGroups, tied to the grounded E(K) by maps `f`, `g`
    satisfying exactly the clauses of

        0 → E(K)/3E(K) → Sel⁽³⁾(E/K) → Ш(E/K)[3^∞] → 0 :

    (i) ker f = 3E(K) (f is E(K) → Sel with exactly that kernel —
    the E(K)/3E(K) ↪ Sel inclusion, stated without forming the
    quotient); (ii) ker g = im f; (iii) every 3-primary torsion
    element of Sha is in the image of g.
    This is a property statement used inside the Stage 0 sockets.
    It is NOT a definition of Ш or of the Selmer group — those
    objects are deferred to Stage 3, on the record. -/
def ShaSelmerExactSequence (Sha Sel : Type) [AddCommGroup Sha] [AddCommGroup Sel] :
    Prop :=
  ∃ (f : E143KPoints →+ Sel) (g : Sel →+ Sha),
    (∀ x : E143KPoints, f x = 0 ↔ ∃ z : E143KPoints, 3 • z = x) ∧
    (∀ x : Sel, g x = 0 ↔ ∃ y : E143KPoints, f y = x) ∧
    (∀ s : Sha, (∃ n : ℕ, (3 ^ n) • s = 0) → ∃ x : Sel, g x = s)

/-- **Sha in boundary form**: some abstract AddCommGroup `Sha`,
    with some Selmer-side group, satisfies the defining exact
    sequence against the grounded E(K). The existential is the
    Stage 0 boundary form of "Ш(E/K) with its Selmer sequence";
    the object itself is Stage 3's to construct. -/
def ShaBoundaryForm : Prop :=
  ∃ (Sha Sel : Type) (_ : AddCommGroup Sha) (_ : AddCommGroup Sel),
    ShaSelmerExactSequence Sha Sel

end Towers.BSD
