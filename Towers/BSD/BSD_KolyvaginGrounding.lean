import Towers.BSD.BSD_KolyvaginDescent
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# BSD_KolyvaginGrounding — the grounded K12 model (formalize port)

This module is the formalize-tree port of the build-head module
`Towers/BSD/BSD_KolyvaginGrounding.lean` (build-head
ef69f99fff9e6962920dd74aa240be39df0ab5ad, pin v4.12.0),
re-gated at this tree's pin v4.36.0. It is ported in eight
fires (APORT-1…APORT-8) per SCOPING-A-PORT-2026-12-19
(referee-audit-2026-12-19/): one grounding, not forked — the
same model the build-head ℚ-side statements are about.

APORT-1 (this landing) carries: the imports verbatim, §1
complete (the field K = ℚ(√−43) and the curve 143a1), and
the §2 fragment (`BSD_groundedRank` only). Later fires
append, in dependency order: the K-side model (§§5–9), the
ℚ-side instance (§10, where `BSD_Sha_Q` lands), the
restriction between closures (§11), the kernel coordinate
(§12), and the grounded K14 bridge (§13).

Excluded from the port, per the scoping: §§3–4 (the
rank-descent bridge: `h_mono` and `BSD_K13_grounded`), the
§2 tail (`BSD_KolyvaginConclusion_K_grounded`, the rank-half
socket def alone), `BSD_galoisAction_one`, and
`BSD_K13_grounded_full`.

The grounded socket stays a socket: Sha finiteness here is
CONDITIONAL at `BSD_KolyvaginConclusion_K_grounded_full`.
Grounding corrects the statement's home, not its truth.

BSD: OPEN (Clay). Classical trio. No Clay claim.
-/

namespace Towers.BSD

open Polynomial WeierstrassCurve

-- ============================================================
-- §1. The field K = ℚ(√−43) and the curve 143a1
-- ============================================================

/-- X² + 43 is irreducible over ℚ.
    Any monic degree-1 divisor supplies a rational root r
    with r² = −43, impossible. (Proof pattern: this tree's
    `X_sq_add_143_irred_BSD` in `BSD_NumberField.lean`.) -/
theorem X_sq_add_43_irred_BSD : Irreducible (X ^ 2 + C (43 : ℚ)) := by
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

instance : Fact (Irreducible (X ^ 2 + C (43 : ℚ))) := ⟨X_sq_add_43_irred_BSD⟩

/-- **K = ℚ(√−43)**, as `AdjoinRoot (X² + 43)`. An `abbrev`,
    so the field and number-field instances for `AdjoinRoot`
    are inherited transparently (the pattern of this tree's
    `BSD_NumberField.lean`). -/
noncomputable abbrev BSD_K43 : Type := AdjoinRoot (X ^ 2 + C (43 : ℚ))

/-- **The curve 143a1**: the Weierstrass model
    `[0, −1, 1, −1, −2]` over ℚ (Δ = −1859, conductor 143) —
    the tree's model for 143a1, verified against PARI. -/
def BSD_E143 : WeierstrassCurve ℚ := ⟨0, -1, 1, -1, -2⟩

/-- The nonsingular `F`-rational points of 143a1 base-changed
    to `F` — the Mordell–Weil group E(F) at this pin, with
    Mathlib's `WeierstrassCurve.Affine.Point` group law. -/
abbrev BSD_E143Points (F : Type) [Field F] [Algebra ℚ F] : Type :=
  WeierstrassCurve.Affine.Point (BSD_E143.baseChange F)

-- ============================================================
-- §2. G1 — the grounded rank; the grounded socket (rank half)
-- ============================================================

/-- **G1 — the grounded Mordell–Weil rank**: the torsion-free
    rank of E(F), defined as the ℤ-module rank of the point
    group read as a natural number. No finite-generation
    hypothesis is used or needed: `Module.rank ℤ` is defined
    for every abelian group, and torsion contributes 0 to it. -/
noncomputable def BSD_groundedRank (F : Type) [Field F] [Algebra ℚ F] : ℕ :=
  by classical exact Cardinal.toNat (Module.rank ℤ (BSD_E143Points F))

-- ============================================================
-- §5. G2 — the statement layer for Ш(E/K): the global term
-- ============================================================

/-- An algebraic closure of K = ℚ(√−43). An `abbrev`, so
    the field and algebra instances are inherited. -/
noncomputable abbrev BSD_Kbar43 : Type := AlgebraicClosure BSD_K43

open Classical in
/-- The Galois action on E(K̄): a K-automorphism σ of K̄
    acts on points through Mathlib's `Affine.Point.map`
    along σ as a K-algebra hom. (The type
    `BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43` is, by definition,
    `Field.absoluteGaloisGroup BSD_K43`.) -/
noncomputable def BSD_galoisAction
    (σ : BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43) :
    BSD_E143Points BSD_Kbar43 →+ BSD_E143Points BSD_Kbar43 :=
  WeierstrassCurve.Affine.Point.map σ.toAlgHom

open Classical in
/-- The Galois action is a left action: acting by τ then
    by σ is acting by σ * τ (`Affine.Point.map_map`, plus
    the algebra-hom composition law for `AlgEquiv`). -/
theorem BSD_galoisAction_mul
    (σ τ : BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43) (P : BSD_E143Points BSD_Kbar43) :
    BSD_galoisAction σ (BSD_galoisAction τ P) = BSD_galoisAction (σ * τ) P := by
  have h : (σ * τ).toAlgHom = σ.toAlgHom.comp τ.toAlgHom := rfl
  simp only [BSD_galoisAction, ← WeierstrassCurve.Affine.Point.map_map, h]

open Classical in
/-- **The 1-cocycles** Z¹(G_K, E(K̄)) as an explicit
    subgroup of the function group: functions satisfying
    the inhomogeneous cocycle identity against the Galois
    action of §5. This is the global term of the G2
    statement layer, built from explicit terms only. It is
    the cocycle group of the absolute Galois group taken as
    a discrete group — the continuity restriction (cocycles
    factoring through finite Galois quotients) is a G3
    brick, named in the header, and is NOT imposed here. -/
noncomputable def BSD_cocycleSubgroup :
    AddSubgroup ((BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43) → BSD_E143Points BSD_Kbar43) where
  carrier := { f | ∀ σ τ, f (σ * τ) = f σ + BSD_galoisAction σ (f τ) }
  zero_mem' := by
    intro σ τ
    simp
  add_mem' := by
    intro f g hf hg σ τ
    simp only [Set.mem_setOf_eq] at hf hg
    simp only [Pi.add_apply, hf σ τ, hg σ τ, map_add]
    abel
  neg_mem' := by
    intro f hf σ τ
    simp only [Set.mem_setOf_eq] at hf
    simp only [Pi.neg_apply, hf σ τ, map_neg]
    abel

open Classical in
/-- **The 1-coboundary hom** B¹: a point P of E(K̄) maps to
    the cocycle σ ↦ σP − P. That its values are cocycles is
    the standard computation from the action laws of §5. -/
noncomputable def BSD_coboundary :
    BSD_E143Points BSD_Kbar43 →+ BSD_cocycleSubgroup where
  toFun := fun P => ⟨fun σ => BSD_galoisAction σ P - P, by
    intro σ τ
    simp only [map_sub, BSD_galoisAction_mul]
    abel⟩
  map_zero' := by
    ext σ
    simp
  map_add' := by
    intro P Q
    ext σ
    simp only [map_add, AddSubgroup.coe_add, Pi.add_apply]
    abel

open Classical in
/-- **The global H¹ term of the statement layer**:
    H¹_model(G_K, E(K̄)) := Z¹ ⧸ B¹, the quotient of the
    explicit cocycle subgroup of §5 by the range of the
    coboundary hom. An explicitly constructed group — no
    anchor. Ш(E/K) is the localization kernel inside this
    term; the kernel IS constructed in §9 of this module
    (`BSD_Sha_K`), over the decomposition groups of §6
    and the local terms of §7. This term is the statement
    layer's global half. -/
noncomputable def BSD_H1_model : Type :=
  BSD_cocycleSubgroup ⧸ AddMonoidHom.range BSD_coboundary

open Classical in
/-- The H¹ model term is an abelian group (quotient of the
    abelian cocycle group by the coboundary subgroup). -/
noncomputable instance : AddCommGroup BSD_H1_model :=
  inferInstanceAs (AddCommGroup (BSD_cocycleSubgroup ⧸ AddMonoidHom.range BSD_coboundary))

-- ============================================================
-- §6. G2, brick 1 — decomposition groups, built at this pin
-- ============================================================

/-- The ring of integers of K̄: the integral closure of ℤ in
    `BSD_Kbar43`, as a type. Its nonzero prime ideals are the
    finite places of K̄ over K (§8). -/
abbrev BSD_IntClosureK : Type := ↥(integralClosure ℤ BSD_Kbar43)

/-- A K-automorphism of K̄ preserves integrality over ℤ: it
    fixes ℤ pointwise (it is, in particular, a ring hom), so
    it carries monic integral equations over ℤ to monic
    integral equations over ℤ. Proved here from
    `isIntegral_algHom_iff`, applied to σ as a ℤ-algebra
    hom — not assumed. -/
theorem BSD_isIntegral_algEquiv (σ : BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43)
    {x : BSD_Kbar43} (hx : IsIntegral ℤ x) : IsIntegral ℤ (σ x) :=
  (isIntegral_algHom_iff σ.toRingEquiv.toRingHom.toIntAlgHom σ.injective).mpr hx

/-- The action of G_K on the ring of integers of K̄: σ
    restricts to a ring equivalence of `BSD_IntClosureK`,
    by `BSD_isIntegral_algEquiv`. -/
noncomputable def BSD_intClosureEquiv (σ : BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43) :
    BSD_IntClosureK ≃+* BSD_IntClosureK where
  toFun := fun x => ⟨σ x.1, BSD_isIntegral_algEquiv σ x.2⟩
  invFun := fun x => ⟨σ.symm x.1, BSD_isIntegral_algEquiv σ.symm x.2⟩
  left_inv := fun x => Subtype.ext (AlgEquiv.symm_apply_apply σ x.1)
  right_inv := fun x => Subtype.ext (AlgEquiv.apply_symm_apply σ x.1)
  map_mul' := fun x y => Subtype.ext (map_mul σ x.1 y.1)
  map_add' := fun x y => Subtype.ext (map_add σ x.1 y.1)

/-- The ring equivalence of §6 at the identity is the
    identity ring hom. -/
theorem BSD_intClosureEquiv_toRingHom_one :
    (BSD_intClosureEquiv 1).toRingHom = RingHom.id BSD_IntClosureK := by
  ext x
  rfl

/-- The ring equivalence of §6 respects the group law:
    the equivalence at `σ * τ` is the composite of the
    equivalences at `τ` and at `σ`, as ring homs. -/
theorem BSD_intClosureEquiv_toRingHom_mul
    (σ τ : BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43) :
    (BSD_intClosureEquiv (σ * τ)).toRingHom =
      (BSD_intClosureEquiv σ).toRingHom.comp (BSD_intClosureEquiv τ).toRingHom := by
  ext x
  exact AlgEquiv.mul_apply σ τ x.1

/-- **Brick 1 — the decomposition group** at a prime 𝔓 of
    the ring of integers of K̄: the stabilizer of 𝔓 under
    the G_K-action of §6. This is the classical
    decomposition group, built here from definitions —
    Mathlib v4.12.0 has none. Its elements are the
    K-automorphisms of K̄ preserving 𝔓; the local Galois
    group at the place below 𝔓 is this group, and §7's
    local term at 𝔓 is cohomology of it. The subgroup
    laws are proved from the `Ideal.map` composition
    laws and §6's equiv laws — the stabilizer is a
    subgroup by proof, not by fiat. -/
noncomputable def BSD_decompGroup (𝔓 : Ideal BSD_IntClosureK) :
    Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43) where
  carrier := {σ | Ideal.map (BSD_intClosureEquiv σ).toRingHom 𝔓 = 𝔓}
  one_mem' := by
    show Ideal.map (BSD_intClosureEquiv 1).toRingHom 𝔓 = 𝔓
    rw [BSD_intClosureEquiv_toRingHom_one, Ideal.map_id]
  mul_mem' := by
    intro σ τ hσ hτ
    show Ideal.map (BSD_intClosureEquiv (σ * τ)).toRingHom 𝔓 = 𝔓
    rw [BSD_intClosureEquiv_toRingHom_mul, ← Ideal.map_map, hτ, hσ]
  inv_mem' := by
    intro σ hσ
    show Ideal.map (BSD_intClosureEquiv σ⁻¹).toRingHom 𝔓 = 𝔓
    calc Ideal.map (BSD_intClosureEquiv σ⁻¹).toRingHom 𝔓
        = Ideal.map (BSD_intClosureEquiv σ⁻¹).toRingHom
            (Ideal.map (BSD_intClosureEquiv σ).toRingHom 𝔓) := by rw [hσ]
      _ = Ideal.map ((BSD_intClosureEquiv σ⁻¹).toRingHom.comp
            (BSD_intClosureEquiv σ).toRingHom) 𝔓 := by rw [Ideal.map_map]
      _ = Ideal.map (BSD_intClosureEquiv (σ⁻¹ * σ)).toRingHom 𝔓 := by
            rw [BSD_intClosureEquiv_toRingHom_mul]
      _ = Ideal.map (RingHom.id BSD_IntClosureK) 𝔓 := by
            rw [inv_mul_cancel, BSD_intClosureEquiv_toRingHom_one]
      _ = 𝔓 := Ideal.map_id 𝔓

-- ============================================================
