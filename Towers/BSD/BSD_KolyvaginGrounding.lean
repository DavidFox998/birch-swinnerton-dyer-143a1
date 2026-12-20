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
-- §7. G2, brick 2 — the local terms: cohomology of a subgroup
-- ============================================================

open Classical in
/-- **Brick 2, the fragment G2 needs** — the 1-cocycles of a
    subgroup `D ≤ G_K`, against the same Galois action of §5
    restricted to `D`: an explicit subgroup of the function
    group `D → E(K̄)`, by the same formula as
    `BSD_cocycleSubgroup`. This is the local term's numerator
    at every place (with `D = BSD_decompGroup 𝔓`). The full
    continuous-cochain theory is not built at this pin (see
    the header): the fragment the localization kernel needs
    is exactly this — subgroup cocycles, subgroup
    coboundaries, their quotient, and §8's restriction maps,
    each with its group structure. -/
noncomputable def BSD_cocycleSubgroupOf
    (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43)) :
    AddSubgroup (D → BSD_E143Points BSD_Kbar43) where
  carrier := { f | ∀ σ τ : D, f (σ * τ) = f σ + BSD_galoisAction σ.1 (f τ) }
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
/-- The 1-coboundary hom for a subgroup `D ≤ G_K`: a point
    `P` of `E(K̄)` maps to the `D`-cocycle `σ ↦ σP − P`.
    Same computation as `BSD_coboundary`, from §5's action
    laws. -/
noncomputable def BSD_coboundaryOf
    (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43)) :
    BSD_E143Points BSD_Kbar43 →+ BSD_cocycleSubgroupOf D where
  toFun := fun P => ⟨fun σ => BSD_galoisAction σ.1 P - P, by
    intro σ τ
    simp only [Subgroup.coe_mul, map_sub, BSD_galoisAction_mul]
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
/-- **The local H¹ term** at a subgroup `D ≤ G_K`:
    `Z¹(D, E(K̄)) ⧸ B¹(D, E(K̄))`, an explicitly constructed
    group — with `D = BSD_decompGroup 𝔓` this is the local
    term at the place 𝔓 that the localization map of §9
    targets. -/
noncomputable def BSD_H1_local
    (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43)) : Type :=
  BSD_cocycleSubgroupOf D ⧸ AddMonoidHom.range (BSD_coboundaryOf D)

open Classical in
/-- The local H¹ term is an abelian group (quotient of the
    abelian cocycle group by the coboundary subgroup). -/
noncomputable instance (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43)) :
    AddCommGroup (BSD_H1_local D) :=
  inferInstanceAs (AddCommGroup (BSD_cocycleSubgroupOf D ⧸
    AddMonoidHom.range (BSD_coboundaryOf D)))

-- ============================================================
-- §8. G2, brick 3 — restriction, hence the localization map
-- ============================================================

open Classical in
/-- **Restriction of cocycles** to a subgroup `D ≤ G_K`:
    a global cocycle restricts to a `D`-cocycle by
    restricting its domain. A hom of the cocycle groups. -/
noncomputable def BSD_restrictCocycle
    (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43)) :
    BSD_cocycleSubgroup →+ BSD_cocycleSubgroupOf D where
  toFun := fun f => ⟨fun σ => f.1 σ.1, by
    intro σ τ
    simp only [Subgroup.coe_mul]
    exact f.2 σ.1 τ.1⟩
  map_zero' := by
    ext σ
    rfl
  map_add' := by
    intro f g
    ext σ
    rfl

/-- Restriction carries global coboundaries to local
    coboundaries, on the nose: both are `σ ↦ σP − P`. -/
theorem BSD_restrictCocycle_coboundary
    (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43))
    (P : BSD_E143Points BSD_Kbar43) :
    BSD_restrictCocycle D (BSD_coboundary P) = BSD_coboundaryOf D P := by
  ext σ
  rfl

open Classical in
/-- The range condition for restriction to descend to the
    quotients of §5 and §7: the range of the global
    coboundary hom maps into the range of the local one. -/
theorem BSD_restrict_range_le
    (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43)) :
    AddMonoidHom.range BSD_coboundary ≤
      (AddMonoidHom.range (BSD_coboundaryOf D)).comap (BSD_restrictCocycle D) := by
  intro x hx
  rw [AddMonoidHom.mem_range] at hx
  obtain ⟨P, hP⟩ := hx
  rw [AddSubgroup.mem_comap, ← hP, BSD_restrictCocycle_coboundary]
  exact AddMonoidHom.mem_range.mpr ⟨P, rfl⟩

open Classical in
/-- **Brick 3 (at one place) — the restriction map on H¹**:
    the global H¹ term of §5 maps to the local H¹ term at
    `D`, induced by `BSD_restrictCocycle` via
    `QuotientAddGroup.map` and the range condition above.
    With `D = BSD_decompGroup 𝔓` this is localization at
    the place 𝔓. A defined hom — not a card. -/
noncomputable def BSD_restriction
    (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43)) :
    BSD_H1_model →+ BSD_H1_local D :=
  QuotientAddGroup.map (AddMonoidHom.range BSD_coboundary)
    (AddMonoidHom.range (BSD_coboundaryOf D))
    (BSD_restrictCocycle D) (BSD_restrict_range_le D)

-- ============================================================
-- §9. G2, bricks 4–5 — the localization kernel; the full socket
-- ============================================================

/-- **A finite place of K**, at the statement layer: a
    nonzero prime ideal 𝔓 of the ring of integers of K̄.
    Every such 𝔓 lies over a unique finite prime of K
    (its contraction to the ring of integers of K; a
    nonzero prime of the integral closure contracts to a
    nonzero prime below), and its decomposition group
    (§6) is the local Galois group at that prime. The
    zero ideal is excluded: it is the generic point, not
    a place — its decomposition group is all of G_K, and
    including it would collapse the kernel of §9 to zero.
    The archimedean places are not indexed here; see the
    header for why that costs nothing for K = ℚ(√−43). -/
abbrev BSD_PlaceK : Type :=
  {𝔓 : Ideal BSD_IntClosureK // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥}

/-- **Brick 3 — the localization map**: the global H¹ term
    of §5 maps to the product of the local H¹ terms at
    every finite place, componentwise by §8's restriction
    at the place's decomposition group. A defined hom —
    not a card. -/
noncomputable def BSD_localizationMap :
    BSD_H1_model →+ ∀ 𝔓 : BSD_PlaceK, BSD_H1_local (BSD_decompGroup 𝔓.1) where
  toFun := fun x 𝔓 => BSD_restriction (BSD_decompGroup 𝔓.1) x
  map_zero' := by
    funext 𝔓
    exact map_zero _
  map_add' := by
    intro x y
    funext 𝔓
    exact map_add _ _ _

/-- **Brick 4 — Ш(E/K), the localization kernel, DEFINED**:
    the kernel of the localization map, as a subgroup of
    the global H¹ term of §5. It is a subgroup because it
    is the kernel of a hom (`AddMonoidHom.ker`) — proved
    by construction, in exactly the form the grounded
    socket below and (later) bridge-K14 consume: the
    subgroup itself, whose coercion `↥BSD_Sha_K` is the
    Sha type, and whose finiteness the socket asserts.
    Nothing in this definition is an anchor: every symbol
    in it is a term built in §§5–9. -/
noncomputable def BSD_Sha_K : AddSubgroup BSD_H1_model :=
  AddMonoidHom.ker BSD_localizationMap

/-- **Brick 5 (proved part) — the kernel's membership
    characterization**, the property any consumer of
    `BSD_Sha_K` uses: a global class lies in Ш(E/K) if
    and only if its restriction to the decomposition
    group at every finite place vanishes — i.e. the class
    is everywhere locally trivial, which is what Sha is. -/
theorem BSD_mem_sha_iff (x : BSD_H1_model) :
    x ∈ BSD_Sha_K ↔ ∀ 𝔓 : BSD_PlaceK,
      BSD_restriction (BSD_decompGroup 𝔓.1) x = 0 := by
  constructor
  · intro h 𝔓
    have h0 : BSD_localizationMap x = 0 := AddMonoidHom.mem_ker.mp h
    have h1 := congrFun h0 𝔓
    exact h1
  · intro h
    have h' : x ∈ AddMonoidHom.ker BSD_localizationMap := by
      rw [AddMonoidHom.mem_ker]
      funext 𝔓
      exact h 𝔓
    exact h'

/-- **The grounded K12 socket — FULL STATEMENT.** The
    grounded form of `BSD_KolyvaginConclusion_K`, both
    halves, over defined quantities: the rank of E(K) is
    1 (G1, §2) and Ш(E/K) — the localization kernel of
    §9, a defined subgroup of a defined group — is
    finite. This SUPERSEDES the opaque socket of the
    descent module (see the header); it is a statement,
    not a proof: discharging it remains K9–K11's job,
    exactly as the descent module's own docstring says.
    The rank half alone is
    `BSD_KolyvaginConclusion_K_grounded` (§2). -/
def BSD_KolyvaginConclusion_K_grounded_full : Prop :=
  BSD_groundedRank BSD_K43 = 1 ∧ Finite ↥BSD_Sha_K

/-- **Brick 5 (proved part) — the socket's Sha half in the
    form bridge-K14's core consumes**: from the full
    grounded socket, the finiteness of the Sha type
    `↥BSD_Sha_K`, citable as the `[Finite S_K]` input of
    `BSD_sha_descent_general`. (What bridge-K14 needs
    beyond the kernel is named in the header, not built
    here.) -/
theorem BSD_sha_finite_grounded
    (hK : BSD_KolyvaginConclusion_K_grounded_full) :
    Finite ↥BSD_Sha_K :=
  hK.2

-- §10. Bridge-K14, brick (i) — the ℚ-side instance of §§5–9
-- ============================================================

/-- An algebraic closure of ℚ — the ℚ-side ambient closure,
    paralleling `BSD_Kbar43` on the K-side. An `abbrev`, so
    the field and algebra instances are inherited. -/
noncomputable abbrev BSD_KbarQ : Type := AlgebraicClosure ℚ

open Classical in
/-- The Galois action on E(ℚ̄): a ℚ-automorphism σ of ℚ̄
    acts on points through Mathlib's `Affine.Point.map`
    along σ as a ℚ-algebra hom. (The type
    `BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ` is, by definition,
    `Field.absoluteGaloisGroup ℚ`.) -/
noncomputable def BSD_galoisAction_Q
    (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ) :
    BSD_E143Points BSD_KbarQ →+ BSD_E143Points BSD_KbarQ :=
  WeierstrassCurve.Affine.Point.map σ.toAlgHom

/-- The Galois action of the identity is the identity. -/
theorem BSD_galoisAction_Q_one (P : BSD_E143Points BSD_KbarQ) :
    BSD_galoisAction_Q 1 P = P := by
  cases P <;> rfl

open Classical in
/-- The Galois action is a left action: acting by τ then
    by σ is acting by σ * τ (`Affine.Point.map_map`, plus
    the algebra-hom composition law for `AlgEquiv`). -/
theorem BSD_galoisAction_Q_mul
    (σ τ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ) (P : BSD_E143Points BSD_KbarQ) :
    BSD_galoisAction_Q σ (BSD_galoisAction_Q τ P) = BSD_galoisAction_Q (σ * τ) P := by
  have h : (σ * τ).toAlgHom = σ.toAlgHom.comp τ.toAlgHom := rfl
  simp only [BSD_galoisAction_Q, ← WeierstrassCurve.Affine.Point.map_map, h]

open Classical in
/-- **The ℚ-side 1-cocycles** Z¹(G_ℚ, E(ℚ̄)) as an explicit
    subgroup of the function group: functions satisfying
    the inhomogeneous cocycle identity against the Galois
    action above. The ℚ-side global term of the statement
    layer, in the same discrete-cocycle model as §5 (the
    continuity restriction is G3's brick, named in the
    header, and is NOT imposed here either). -/
noncomputable def BSD_cocycleSubgroup_Q :
    AddSubgroup ((BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ) → BSD_E143Points BSD_KbarQ) where
  carrier := { f | ∀ σ τ, f (σ * τ) = f σ + BSD_galoisAction_Q σ (f τ) }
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
/-- **The ℚ-side 1-coboundary hom** B¹: a point P of E(ℚ̄)
    maps to the cocycle σ ↦ σP − P. That its values are
    cocycles is the standard computation from the action
    laws above. -/
noncomputable def BSD_coboundary_Q :
    BSD_E143Points BSD_KbarQ →+ BSD_cocycleSubgroup_Q where
  toFun := fun P => ⟨fun σ => BSD_galoisAction_Q σ P - P, by
    intro σ τ
    simp only [map_sub, BSD_galoisAction_Q_mul]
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
/-- **The ℚ-side global H¹ term of the statement layer**:
    H¹_model(G_ℚ, E(ℚ̄)) := Z¹ ⧸ B¹, the quotient of the
    explicit cocycle subgroup above by the range of the
    coboundary hom. An explicitly constructed group — no
    anchor. Ш(E/ℚ) is the localization kernel inside this
    term (`BSD_Sha_Q`, below). -/
noncomputable def BSD_H1_model_Q : Type :=
  BSD_cocycleSubgroup_Q ⧸ AddMonoidHom.range BSD_coboundary_Q

open Classical in
/-- The ℚ-side H¹ model term is an abelian group (quotient
    of the abelian cocycle group by the coboundary
    subgroup). -/
noncomputable instance : AddCommGroup BSD_H1_model_Q :=
  inferInstanceAs (AddCommGroup (BSD_cocycleSubgroup_Q ⧸ AddMonoidHom.range BSD_coboundary_Q))

/-- The ring of integers of ℚ̄: the integral closure of ℤ
    in `BSD_KbarQ`, as a type. Its nonzero prime ideals are
    the finite places of ℚ̄ over ℚ. -/
abbrev BSD_IntClosureQ : Type := ↥(integralClosure ℤ BSD_KbarQ)

/-- A ℚ-automorphism of ℚ̄ preserves integrality over ℤ: it
    fixes ℤ pointwise (it is, in particular, a ring hom),
    so it carries monic integral equations over ℤ to monic
    integral equations over ℤ. Proved here from
    `isIntegral_algHom_iff`, applied to σ as a ℤ-algebra
    hom — not assumed. (The ℚ-side form of
    `BSD_isIntegral_algEquiv`.) -/
theorem BSD_isIntegral_algEquiv_Q (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)
    {x : BSD_KbarQ} (hx : IsIntegral ℤ x) : IsIntegral ℤ (σ x) :=
  (isIntegral_algHom_iff σ.toRingEquiv.toRingHom.toIntAlgHom σ.injective).mpr hx

/-- The action of G_ℚ on the ring of integers of ℚ̄: σ
    restricts to a ring equivalence of `BSD_IntClosureQ`,
    by `BSD_isIntegral_algEquiv_Q`. -/
noncomputable def BSD_intClosureEquiv_Q (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ) :
    BSD_IntClosureQ ≃+* BSD_IntClosureQ where
  toFun := fun x => ⟨σ x.1, BSD_isIntegral_algEquiv_Q σ x.2⟩
  invFun := fun x => ⟨σ.symm x.1, BSD_isIntegral_algEquiv_Q σ.symm x.2⟩
  left_inv := fun x => Subtype.ext (AlgEquiv.symm_apply_apply σ x.1)
  right_inv := fun x => Subtype.ext (AlgEquiv.apply_symm_apply σ x.1)
  map_mul' := fun x y => Subtype.ext (map_mul σ x.1 y.1)
  map_add' := fun x y => Subtype.ext (map_add σ x.1 y.1)

/-- The ring equivalence above at the identity is the
    identity ring hom. -/
theorem BSD_intClosureEquiv_Q_toRingHom_one :
    (BSD_intClosureEquiv_Q 1).toRingHom = RingHom.id BSD_IntClosureQ := by
  ext x
  rfl

/-- The ring equivalence above respects the group law:
    the equivalence at `σ * τ` is the composite of the
    equivalences at `τ` and at `σ`, as ring homs. -/
theorem BSD_intClosureEquiv_Q_toRingHom_mul
    (σ τ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ) :
    (BSD_intClosureEquiv_Q (σ * τ)).toRingHom =
      (BSD_intClosureEquiv_Q σ).toRingHom.comp (BSD_intClosureEquiv_Q τ).toRingHom := by
  ext x
  exact AlgEquiv.mul_apply σ τ x.1

/-- **The ℚ-side decomposition group** at a prime 𝔮 of
    the ring of integers of ℚ̄: the stabilizer of 𝔮 under
    the G_ℚ-action above. Built from definitions, exactly
    as in §6 — Mathlib v4.12.0 has no decomposition groups
    on either side. The subgroup laws are proved from the
    `Ideal.map` composition laws and the equiv laws. -/
noncomputable def BSD_decompGroup_Q (𝔮 : Ideal BSD_IntClosureQ) :
    Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ) where
  carrier := {σ | Ideal.map (BSD_intClosureEquiv_Q σ).toRingHom 𝔮 = 𝔮}
  one_mem' := by
    show Ideal.map (BSD_intClosureEquiv_Q 1).toRingHom 𝔮 = 𝔮
    rw [BSD_intClosureEquiv_Q_toRingHom_one, Ideal.map_id]
  mul_mem' := by
    intro σ τ hσ hτ
    show Ideal.map (BSD_intClosureEquiv_Q (σ * τ)).toRingHom 𝔮 = 𝔮
    rw [BSD_intClosureEquiv_Q_toRingHom_mul, ← Ideal.map_map, hτ, hσ]
  inv_mem' := by
    intro σ hσ
    show Ideal.map (BSD_intClosureEquiv_Q σ⁻¹).toRingHom 𝔮 = 𝔮
    calc Ideal.map (BSD_intClosureEquiv_Q σ⁻¹).toRingHom 𝔮
        = Ideal.map (BSD_intClosureEquiv_Q σ⁻¹).toRingHom
            (Ideal.map (BSD_intClosureEquiv_Q σ).toRingHom 𝔮) := by rw [hσ]
      _ = Ideal.map ((BSD_intClosureEquiv_Q σ⁻¹).toRingHom.comp
            (BSD_intClosureEquiv_Q σ).toRingHom) 𝔮 := by rw [Ideal.map_map]
      _ = Ideal.map (BSD_intClosureEquiv_Q (σ⁻¹ * σ)).toRingHom 𝔮 := by
            rw [BSD_intClosureEquiv_Q_toRingHom_mul]
      _ = Ideal.map (RingHom.id BSD_IntClosureQ) 𝔮 := by
            rw [inv_mul_cancel, BSD_intClosureEquiv_Q_toRingHom_one]
      _ = 𝔮 := Ideal.map_id 𝔮

open Classical in
/-- **The ℚ-side local cocycles**: the 1-cocycles of a
    subgroup `D ≤ G_ℚ`, against the same Galois action
    restricted to `D`: an explicit subgroup of the function
    group `D → E(ℚ̄)`, by the same formula as
    `BSD_cocycleSubgroup_Q`. This is the ℚ-side local
    term's numerator at every place (with
    `D = BSD_decompGroup_Q 𝔮`). -/
noncomputable def BSD_cocycleSubgroupOf_Q
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)) :
    AddSubgroup (D → BSD_E143Points BSD_KbarQ) where
  carrier := { f | ∀ σ τ : D, f (σ * τ) = f σ + BSD_galoisAction_Q σ.1 (f τ) }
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
/-- The 1-coboundary hom for a subgroup `D ≤ G_ℚ`: a point
    `P` of `E(ℚ̄)` maps to the `D`-cocycle `σ ↦ σP − P`.
    Same computation as `BSD_coboundary_Q`, from the
    action laws. -/
noncomputable def BSD_coboundaryOf_Q
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)) :
    BSD_E143Points BSD_KbarQ →+ BSD_cocycleSubgroupOf_Q D where
  toFun := fun P => ⟨fun σ => BSD_galoisAction_Q σ.1 P - P, by
    intro σ τ
    simp only [Subgroup.coe_mul, map_sub, BSD_galoisAction_Q_mul]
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
/-- **The ℚ-side local H¹ term** at a subgroup `D ≤ G_ℚ`:
    `Z¹(D, E(ℚ̄)) ⧸ B¹(D, E(ℚ̄))`, an explicitly constructed
    group — with `D = BSD_decompGroup_Q 𝔮` this is the
    local term at the place 𝔮 that the ℚ-side localization
    map targets. -/
noncomputable def BSD_H1_local_Q
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)) : Type :=
  BSD_cocycleSubgroupOf_Q D ⧸ AddMonoidHom.range (BSD_coboundaryOf_Q D)

open Classical in
/-- The ℚ-side local H¹ term is an abelian group (quotient
    of the abelian cocycle group by the coboundary
    subgroup). -/
noncomputable instance (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)) :
    AddCommGroup (BSD_H1_local_Q D) :=
  inferInstanceAs (AddCommGroup (BSD_cocycleSubgroupOf_Q D ⧸
    AddMonoidHom.range (BSD_coboundaryOf_Q D)))

open Classical in
/-- **Restriction of ℚ-side cocycles** to a subgroup
    `D ≤ G_ℚ`: a global cocycle restricts to a `D`-cocycle
    by restricting its domain. A hom of the cocycle
    groups. -/
noncomputable def BSD_restrictCocycle_Q
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)) :
    BSD_cocycleSubgroup_Q →+ BSD_cocycleSubgroupOf_Q D where
  toFun := fun f => ⟨fun σ => f.1 σ.1, by
    intro σ τ
    simp only [Subgroup.coe_mul]
    exact f.2 σ.1 τ.1⟩
  map_zero' := by
    ext σ
    rfl
  map_add' := by
    intro f g
    ext σ
    rfl

/-- Restriction carries ℚ-side global coboundaries to
    ℚ-side local coboundaries, on the nose: both are
    `σ ↦ σP − P`. -/
theorem BSD_restrictCocycle_Q_coboundary
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (P : BSD_E143Points BSD_KbarQ) :
    BSD_restrictCocycle_Q D (BSD_coboundary_Q P) = BSD_coboundaryOf_Q D P := by
  ext σ
  rfl

open Classical in
/-- The range condition for ℚ-side restriction to descend
    to the quotients: the range of the global coboundary
    hom maps into the range of the local one. -/
theorem BSD_restrict_range_le_Q
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)) :
    AddMonoidHom.range BSD_coboundary_Q ≤
      (AddMonoidHom.range (BSD_coboundaryOf_Q D)).comap (BSD_restrictCocycle_Q D) := by
  intro x hx
  rw [AddMonoidHom.mem_range] at hx
  obtain ⟨P, hP⟩ := hx
  rw [AddSubgroup.mem_comap, ← hP, BSD_restrictCocycle_Q_coboundary]
  exact AddMonoidHom.mem_range.mpr ⟨P, rfl⟩

open Classical in
/-- **The ℚ-side restriction map on H¹** (at one place):
    the global H¹ term maps to the local H¹ term at `D`,
    induced by `BSD_restrictCocycle_Q` via
    `QuotientAddGroup.map` and the range condition above.
    With `D = BSD_decompGroup_Q 𝔮` this is localization at
    the place 𝔮. A defined hom — not a card. -/
noncomputable def BSD_restriction_Q
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)) :
    BSD_H1_model_Q →+ BSD_H1_local_Q D :=
  QuotientAddGroup.map (AddMonoidHom.range BSD_coboundary_Q)
    (AddMonoidHom.range (BSD_coboundaryOf_Q D))
    (BSD_restrictCocycle_Q D) (BSD_restrict_range_le_Q D)

/-- **A finite place of ℚ**, at the statement layer: a
    nonzero prime ideal 𝔮 of the ring of integers of ℚ̄.
    The zero ideal is excluded for the same reason as in
    §9: it is the generic point, its decomposition group
    is all of G_ℚ, and including it would collapse the
    kernel below to zero. The archimedean place of ℚ is
    not indexed — named here as on the K-side: at the real
    place the local Galois group is the order-2 group of
    complex conjugation on ℚ̄; its local term is a further
    brick, not built here and not smuggled into the
    definition. -/
abbrev BSD_PlaceQ : Type :=
  {𝔮 : Ideal BSD_IntClosureQ // 𝔮.IsPrime ∧ 𝔮 ≠ ⊥}

/-- **The ℚ-side localization map**: the global H¹ term
    maps to the product of the local H¹ terms at every
    finite place, componentwise by the restriction above
    at the place's decomposition group. A defined hom —
    not a card. -/
noncomputable def BSD_localizationMap_Q :
    BSD_H1_model_Q →+ ∀ 𝔮 : BSD_PlaceQ, BSD_H1_local_Q (BSD_decompGroup_Q 𝔮.1) where
  toFun := fun x 𝔮 => BSD_restriction_Q (BSD_decompGroup_Q 𝔮.1) x
  map_zero' := by
    funext 𝔮
    exact map_zero _
  map_add' := by
    intro x y
    funext 𝔮
    exact map_add _ _ _

/-- **Brick (i) — Ш(E/ℚ), the ℚ-side localization kernel,
    DEFINED**: the kernel of the ℚ-side localization map,
    as a subgroup of the global H¹ term. A subgroup because
    it is the kernel of a hom (`AddMonoidHom.ker`) — proved
    by construction, in exactly the form bridge-K14
    consumes: the subgroup itself, whose coercion
    `↥BSD_Sha_Q` is the Sha type over ℚ. Nothing in this
    definition is an anchor: every symbol in it is a term
    built in this section. -/
noncomputable def BSD_Sha_Q : AddSubgroup BSD_H1_model_Q :=
  AddMonoidHom.ker BSD_localizationMap_Q

/-- **The ℚ-side kernel's membership characterization**:
    a global class lies in Ш(E/ℚ) if and only if its
    restriction to the decomposition group at every finite
    place vanishes — i.e. the class is everywhere locally
    trivial, which is what Sha is. -/
theorem BSD_mem_sha_iff_Q (x : BSD_H1_model_Q) :
    x ∈ BSD_Sha_Q ↔ ∀ 𝔮 : BSD_PlaceQ,
      BSD_restriction_Q (BSD_decompGroup_Q 𝔮.1) x = 0 := by
  constructor
  · intro h 𝔮
    have h0 : BSD_localizationMap_Q x = 0 := AddMonoidHom.mem_ker.mp h
    have h1 := congrFun h0 𝔮
    exact h1
  · intro h
    have h' : x ∈ AddMonoidHom.ker BSD_localizationMap_Q := by
      rw [AddMonoidHom.mem_ker]
      funext 𝔮
      exact h 𝔮
    exact h'

-- ============================================================
-- §11. Bridge-K14, brick (ii) — restriction between closures
-- ============================================================

/-- **The chosen identification of the two ambient
    closures.** Any two algebraic closures of ℚ are
    isomorphic as ℚ-algebras — K̄ is an algebraic closure
    of K, and K is algebraic over ℚ, so K̄ is an algebraic
    closure of ℚ — and `IsAlgClosure.equivOfAlgebraic`
    supplies one such isomorphism. The choice is fixed
    once, here; everything in this section is built
    relative to it, and the restriction map of §11 does
    not depend on the choice for its kernel-preservation
    property (the proof below uses only that it is a
    ℚ-algebra isomorphism). -/
noncomputable def BSD_closureEquiv : BSD_Kbar43 ≃ₐ[ℚ] BSD_KbarQ :=
  IsAlgClosure.equivOfAlgebraic ℚ BSD_K43 BSD_Kbar43 BSD_KbarQ

/-- A K-automorphism of K̄, viewed as a ℚ-automorphism of
    K̄ (restriction of scalars along ℚ ⊆ K). Its underlying
    function is σ itself. -/
noncomputable def BSD_asQEquiv (σ : BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43) :
    BSD_Kbar43 ≃ₐ[ℚ] BSD_Kbar43 :=
  AlgEquiv.restrictScalars ℚ σ

/-- The ℚ-view of σ applies as σ. -/
theorem BSD_asQEquiv_apply (σ : BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43)
    (x : BSD_Kbar43) : BSD_asQEquiv σ x = σ x :=
  rfl

/-- **The restriction group hom** G_K →* G_ℚ: conjugation
    by the chosen identification of the closures. An
    element σ of G_K — a K-automorphism of K̄ — goes to
    the ℚ-automorphism of ℚ̄ that is σ transported along
    `BSD_closureEquiv`. This is the group-level
    restriction of the classical theory (G_K is, via the
    identification, the subgroup of G_ℚ fixing K). -/
noncomputable def BSD_resGroupHom :
    (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43) →* (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ) where
  toFun := fun σ =>
    (BSD_closureEquiv.symm.trans (BSD_asQEquiv σ)).trans BSD_closureEquiv
  map_one' := by
    ext x
    simp only [AlgEquiv.trans_apply, BSD_asQEquiv_apply, AlgEquiv.one_apply,
      AlgEquiv.apply_symm_apply]
  map_mul' := by
    intro σ τ
    ext x
    simp only [AlgEquiv.trans_apply, BSD_asQEquiv_apply, AlgEquiv.mul_apply,
      AlgEquiv.symm_apply_apply]

/-- The restriction hom applies by conjugation: at a
    point `x` of ℚ̄ it is σ, transported along the chosen
    identification. -/
theorem BSD_resGroupHom_apply (σ : BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43)
    (x : BSD_KbarQ) :
    BSD_resGroupHom σ x = BSD_closureEquiv (σ (BSD_closureEquiv.symm x)) :=
  rfl

open Classical in
/-- The point transport along the chosen identification:
    E(ℚ̄) →+ E(K̄), `Affine.Point.map` along the inverse
    identification as a ℚ-algebra hom. -/
noncomputable def BSD_ptsMap : BSD_E143Points BSD_KbarQ →+ BSD_E143Points BSD_Kbar43 :=
  WeierstrassCurve.Affine.Point.map BSD_closureEquiv.symm.toAlgHom

open Classical in
/-- `Affine.Point.map` along two algebra homs with the
    same underlying function — over possibly different
    base rings — is the same map: the point map applies
    the function to the coordinates, and nothing else
    about the hom enters. -/
theorem BSD_pointMap_congr {F T : Type} [Field F] [Field T] [Algebra ℚ F] [Algebra ℚ T]
    {S₁ S₂ : Type} [CommRing S₁] [CommRing S₂] [Algebra ℚ S₁] [Algebra ℚ S₂]
    [Algebra S₁ F] [Algebra S₁ T] [Algebra S₂ F] [Algebra S₂ T]
    [IsScalarTower ℚ S₁ F] [IsScalarTower ℚ S₁ T]
    [IsScalarTower ℚ S₂ F] [IsScalarTower ℚ S₂ T]
    (f : F →ₐ[S₁] T) (g : F →ₐ[S₂] T) (h : ∀ x, f x = g x)
    (P : BSD_E143Points F) :
    WeierstrassCurve.Affine.Point.map f P =
      WeierstrassCurve.Affine.Point.map g P := by
  cases P with
  | zero => rfl
  | some x y hn => simp only [WeierstrassCurve.Affine.Point.map_some, h]

open Classical in
/-- **The master compatibility**: transporting a
    ℚ-side point along the identification, after acting
    by the restricted automorphism, is acting by σ after
    transporting. In formulas:
    `e_* (res(σ) P) = σ (e_* P)`. This is the identity
    every restriction computation in this section runs
    on; it is the definitional content of conjugation,
    pushed through `Affine.Point.map_map`. -/
theorem BSD_res_action_compat (σ : BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43)
    (P : BSD_E143Points BSD_KbarQ) :
    BSD_ptsMap (BSD_galoisAction_Q (BSD_resGroupHom σ) P) =
      BSD_galoisAction σ (BSD_ptsMap P) := by
  have hcomp : (BSD_closureEquiv.symm.toAlgHom).comp (BSD_resGroupHom σ).toAlgHom =
      (BSD_asQEquiv σ).toAlgHom.comp BSD_closureEquiv.symm.toAlgHom := by
    apply AlgHom.ext
    intro x
    show BSD_closureEquiv.symm (BSD_resGroupHom σ x) =
      BSD_asQEquiv σ (BSD_closureEquiv.symm x)
    rw [BSD_resGroupHom_apply, AlgEquiv.symm_apply_apply, BSD_asQEquiv_apply]
  calc BSD_ptsMap (BSD_galoisAction_Q (BSD_resGroupHom σ) P)
      = WeierstrassCurve.Affine.Point.map
          ((BSD_closureEquiv.symm.toAlgHom).comp (BSD_resGroupHom σ).toAlgHom) P := by
        rw [BSD_ptsMap, BSD_galoisAction_Q, WeierstrassCurve.Affine.Point.map_map]
    _ = WeierstrassCurve.Affine.Point.map
          ((BSD_asQEquiv σ).toAlgHom.comp BSD_closureEquiv.symm.toAlgHom) P := by
        rw [hcomp]
    _ = BSD_galoisAction σ (BSD_ptsMap P) := by
        rw [← WeierstrassCurve.Affine.Point.map_map]
        exact BSD_pointMap_congr _ _ (fun x => rfl) _

open Classical in
/-- **Restriction of cocycles along the identification**:
    a ℚ-side global cocycle restricts to a K-side global
    cocycle by precomposition with `BSD_resGroupHom` and
    transport of values along `BSD_ptsMap`. That the
    result is a cocycle is the master compatibility: the
    transported action of the restricted automorphism is
    the K-side action of σ. A hom of the cocycle groups. -/
noncomputable def BSD_resCocycle : BSD_cocycleSubgroup_Q →+ BSD_cocycleSubgroup where
  toFun := fun f => ⟨fun σ => BSD_ptsMap (f.1 (BSD_resGroupHom σ)), by
    intro σ τ
    have hf : f.1 (BSD_resGroupHom (σ * τ)) =
        f.1 (BSD_resGroupHom σ) +
          BSD_galoisAction_Q (BSD_resGroupHom σ) (f.1 (BSD_resGroupHom τ)) := by
      rw [map_mul]
      exact f.2 _ _
    show BSD_ptsMap (f.1 (BSD_resGroupHom (σ * τ))) =
      BSD_ptsMap (f.1 (BSD_resGroupHom σ)) +
        BSD_galoisAction σ (BSD_ptsMap (f.1 (BSD_resGroupHom τ)))
    rw [hf, map_add, BSD_res_action_compat]⟩
  map_zero' := by
    ext σ
    simp
  map_add' := by
    intro f g
    ext σ
    simp only [AddSubgroup.coe_add, Pi.add_apply, map_add]

open Classical in
/-- Restriction carries ℚ-side coboundaries to K-side
    coboundaries, with the point transported along the
    identification: both are `σ ↦ σ(e_*P) − e_*P`, by the
    master compatibility. -/
theorem BSD_resCocycle_coboundary (P : BSD_E143Points BSD_KbarQ) :
    BSD_resCocycle (BSD_coboundary_Q P) = BSD_coboundary (BSD_ptsMap P) := by
  ext σ
  show BSD_ptsMap (BSD_galoisAction_Q (BSD_resGroupHom σ) P - P) =
    BSD_galoisAction σ (BSD_ptsMap P) - BSD_ptsMap P
  rw [map_sub, BSD_res_action_compat]

open Classical in
/-- The range condition for restriction along the
    identification to descend to the H¹ quotients: the
    range of the ℚ-side coboundary hom maps into the
    range of the K-side one. -/
theorem BSD_res_range_le :
    AddMonoidHom.range BSD_coboundary_Q ≤
      (AddMonoidHom.range BSD_coboundary).comap BSD_resCocycle := by
  intro x hx
  rw [AddMonoidHom.mem_range] at hx
  obtain ⟨P, hP⟩ := hx
  rw [AddSubgroup.mem_comap, ← hP, BSD_resCocycle_coboundary]
  exact AddMonoidHom.mem_range.mpr ⟨BSD_ptsMap P, rfl⟩

open Classical in
/-- **The restriction map on H¹** along the chosen
    identification: the ℚ-side global H¹ term maps to the
    K-side global H¹ term, induced by `BSD_resCocycle`
    via `QuotientAddGroup.map` and the range condition
    above. A defined hom — not a card. -/
noncomputable def BSD_res_H1 : BSD_H1_model_Q →+ BSD_H1_model :=
  QuotientAddGroup.map (AddMonoidHom.range BSD_coboundary_Q)
    (AddMonoidHom.range BSD_coboundary)
    BSD_resCocycle BSD_res_range_le

open Classical in
/-- **Restriction of ℚ-side cocycles from one subgroup to
    a smaller one**: a `D'`-cocycle restricts to a
    `D`-cocycle along an inclusion `D ≤ D'`, by
    restricting its domain. A hom of the cocycle groups.
    (The ℚ-side form of the further restriction the
    localization argument composes.) -/
noncomputable def BSD_restrictCocycleOf_Q
    {D D' : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)} (h : D ≤ D') :
    BSD_cocycleSubgroupOf_Q D' →+ BSD_cocycleSubgroupOf_Q D where
  toFun := fun f => ⟨fun σ => f.1 ⟨σ.1, h σ.2⟩, by
    intro σ τ
    exact f.2 ⟨σ.1, h σ.2⟩ ⟨τ.1, h τ.2⟩⟩
  map_zero' := by
    ext σ
    rfl
  map_add' := by
    intro f g
    ext σ
    rfl

/-- Further restriction carries ℚ-side local coboundaries
    to ℚ-side local coboundaries, on the nose: both are
    `σ ↦ σP − P`. -/
theorem BSD_restrictCocycleOf_Q_coboundary
    {D D' : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)} (h : D ≤ D')
    (P : BSD_E143Points BSD_KbarQ) :
    BSD_restrictCocycleOf_Q h (BSD_coboundaryOf_Q D' P) = BSD_coboundaryOf_Q D P := by
  ext σ
  rfl

/-- Restricting a global ℚ-side cocycle to a subgroup in
    two steps — first to `D'`, then along `D ≤ D'` — is
    restricting it to `D` directly: both are `σ ↦ f σ`,
    on the nose. -/
theorem BSD_restrictCocycle_Q_comp
    {D D' : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)} (h : D ≤ D')
    (f : BSD_cocycleSubgroup_Q) :
    BSD_restrictCocycleOf_Q h (BSD_restrictCocycle_Q D' f) =
      BSD_restrictCocycle_Q D f := by
  ext σ
  rfl

/-- Integrality over ℤ transports along the chosen
    identification, forward: a ℚ̄-element integral over ℤ
    goes to a K̄-element integral over ℤ. Proved from
    `isIntegral_algHom_iff`, applied to the identification
    as a ℤ-algebra hom — not assumed. -/
theorem BSD_isIntegral_closureEquiv {x : BSD_KbarQ} (hx : IsIntegral ℤ x) :
    IsIntegral ℤ (BSD_closureEquiv.symm x) :=
  (isIntegral_algHom_iff BSD_closureEquiv.symm.toRingEquiv.toRingHom.toIntAlgHom
    BSD_closureEquiv.symm.injective).mpr hx

/-- Integrality over ℤ transports along the chosen
    identification, backward: a K̄-element integral over
    ℤ comes from a ℚ̄-element integral over ℤ. -/
theorem BSD_isIntegral_closureEquiv_symm {y : BSD_Kbar43} (hy : IsIntegral ℤ y) :
    IsIntegral ℤ (BSD_closureEquiv y) :=
  (isIntegral_algHom_iff BSD_closureEquiv.toRingEquiv.toRingHom.toIntAlgHom
    BSD_closureEquiv.injective).mpr hy

/-- **The induced isomorphism of the rings of integers**:
    the chosen identification of the closures restricts
    to a ring isomorphism `BSD_IntClosureQ ≃+*
    BSD_IntClosureK`, by the integrality transports
    above. This is the map along which places contract
    in the kernel-preservation proof. -/
noncomputable def BSD_intClosureEquivAcross : BSD_IntClosureQ ≃+* BSD_IntClosureK where
  toFun := fun x => ⟨BSD_closureEquiv.symm x.1, BSD_isIntegral_closureEquiv x.2⟩
  invFun := fun y => ⟨BSD_closureEquiv y.1, BSD_isIntegral_closureEquiv_symm y.2⟩
  left_inv := fun x => Subtype.ext (AlgEquiv.apply_symm_apply BSD_closureEquiv x.1)
  right_inv := fun x => Subtype.ext (AlgEquiv.symm_apply_apply BSD_closureEquiv x.1)
  map_mul' := fun x y => Subtype.ext (map_mul BSD_closureEquiv.symm x.1 y.1)
  map_add' := fun x y => Subtype.ext (map_add BSD_closureEquiv.symm x.1 y.1)

/-- **The contracted prime**: a finite place 𝔓 of K
    contracts along the isomorphism of the rings of
    integers to a finite place of ℚ. The contraction of
    a prime ideal along a ring hom is prime; it is
    nonzero because the isomorphism is surjective and
    𝔓 is nonzero (a nonzero element of 𝔓 pulls back to
    a nonzero element of the contraction). -/
noncomputable def BSD_contractedPrime (𝔓 : BSD_PlaceK) : BSD_PlaceQ := by
  haveI : 𝔓.1.IsPrime := 𝔓.2.1
  refine ⟨Ideal.comap BSD_intClosureEquivAcross.toRingHom 𝔓.1,
    Ideal.IsPrime.comap _, ?_⟩
  intro hcon
  obtain ⟨y, hyP, hy0⟩ : ∃ y ∈ 𝔓.1, y ≠ 0 := by
    by_contra hneg
    push_neg at hneg
    exact 𝔓.2.2 ((Submodule.eq_bot_iff _).mpr hneg)
  have hx : BSD_intClosureEquivAcross.symm y ∈
      Ideal.comap BSD_intClosureEquivAcross.toRingHom 𝔓.1 := by
    rw [Ideal.mem_comap]
    show BSD_intClosureEquivAcross (BSD_intClosureEquivAcross.symm y) ∈ 𝔓.1
    rw [RingEquiv.apply_symm_apply]
    exact hyP
  rw [hcon] at hx
  have h0 : BSD_intClosureEquivAcross.symm y = 0 := Ideal.mem_bot.mp hx
  have hy : y = 0 := by
    have h2 := congrArg BSD_intClosureEquivAcross h0
    rwa [RingEquiv.apply_symm_apply, map_zero] at h2
  exact hy0 hy

/-- The two integral-closure actions intertwine along
    the isomorphism of the rings of integers: acting on
    the ℚ-side by the restricted automorphism and then
    transporting is transporting and then acting on the
    K-side by σ. Pointwise, this is the master
    compatibility on elements. -/
theorem BSD_intClosureEquivAcross_intertwine
    (σ : BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43) (y : BSD_IntClosureQ) :
    BSD_intClosureEquivAcross (BSD_intClosureEquiv_Q (BSD_resGroupHom σ) y) =
      BSD_intClosureEquiv σ (BSD_intClosureEquivAcross y) :=
  Subtype.ext (by
    show BSD_closureEquiv.symm (BSD_resGroupHom σ y.1) = σ (BSD_closureEquiv.symm y.1)
    rw [BSD_resGroupHom_apply, AlgEquiv.symm_apply_apply])

/-- **The decomposition-group comparison**: the
    restriction of the decomposition group at a place 𝔓
    of K lands inside the decomposition group at the
    contracted place of ℚ. The proof transports the
    defining equation of the K-side decomposition group
    along the isomorphism of the rings of integers, using
    the intertwining above and the surjectivity of the
    isomorphism (contraction followed by extension is
    the identity). -/
theorem BSD_resGroupHom_decomp_le (𝔓 : BSD_PlaceK) :
    (BSD_decompGroup 𝔓.1).map BSD_resGroupHom ≤
      BSD_decompGroup_Q (BSD_contractedPrime 𝔓).1 := by
  intro τ hτ
  obtain ⟨σ, hσ, rfl⟩ := Subgroup.mem_map.mp hτ
  have hσ' : Ideal.map (BSD_intClosureEquiv σ).toRingHom 𝔓.1 = 𝔓.1 := hσ
  have ha_surj : Function.Surjective BSD_intClosureEquivAcross.toRingHom :=
    fun y => ⟨BSD_intClosureEquivAcross.symm y,
      BSD_intClosureEquivAcross.apply_symm_apply y⟩
  have hhom : BSD_intClosureEquivAcross.toRingHom.comp
        (BSD_intClosureEquiv_Q (BSD_resGroupHom σ)).toRingHom =
      (BSD_intClosureEquiv σ).toRingHom.comp BSD_intClosureEquivAcross.toRingHom :=
    RingHom.ext fun y => BSD_intClosureEquivAcross_intertwine σ y
  have hinj : Function.Injective
      (Ideal.map BSD_intClosureEquivAcross.toRingHom) := by
    intro I J hIJ
    have hid : BSD_intClosureEquivAcross.symm.toRingHom.comp
        BSD_intClosureEquivAcross.toRingHom = RingHom.id BSD_IntClosureQ :=
      RingHom.ext fun y => BSD_intClosureEquivAcross.symm_apply_apply y
    have h2 := congrArg (Ideal.map BSD_intClosureEquivAcross.symm.toRingHom) hIJ
    simp only [Ideal.map_map, hid, Ideal.map_id] at h2
    exact h2
  show Ideal.map (BSD_intClosureEquiv_Q (BSD_resGroupHom σ)).toRingHom
      (BSD_contractedPrime 𝔓).1 = (BSD_contractedPrime 𝔓).1
  apply hinj
  calc Ideal.map BSD_intClosureEquivAcross.toRingHom
        (Ideal.map (BSD_intClosureEquiv_Q (BSD_resGroupHom σ)).toRingHom
          (Ideal.comap BSD_intClosureEquivAcross.toRingHom 𝔓.1))
      = Ideal.map (BSD_intClosureEquivAcross.toRingHom.comp
          (BSD_intClosureEquiv_Q (BSD_resGroupHom σ)).toRingHom)
          (Ideal.comap BSD_intClosureEquivAcross.toRingHom 𝔓.1) := by
        rw [Ideal.map_map]
    _ = Ideal.map ((BSD_intClosureEquiv σ).toRingHom.comp
          BSD_intClosureEquivAcross.toRingHom)
          (Ideal.comap BSD_intClosureEquivAcross.toRingHom 𝔓.1) := by
        rw [hhom]
    _ = Ideal.map (BSD_intClosureEquiv σ).toRingHom
          (Ideal.map BSD_intClosureEquivAcross.toRingHom
            (Ideal.comap BSD_intClosureEquivAcross.toRingHom 𝔓.1)) := by
        rw [← Ideal.map_map]
    _ = Ideal.map (BSD_intClosureEquiv σ).toRingHom 𝔓.1 := by
        rw [Ideal.map_comap_of_surjective _ ha_surj]
    _ = 𝔓.1 := hσ'
    _ = Ideal.map BSD_intClosureEquivAcross.toRingHom
          (Ideal.comap BSD_intClosureEquivAcross.toRingHom 𝔓.1) := by
        rw [Ideal.map_comap_of_surjective _ ha_surj]

open Classical in
/-- Computation of the ℚ-side restriction on a quotient
    representative: it is the quotient of the restricted
    cocycle (`QuotientAddGroup.map_mk'` at the definition
    of `BSD_restriction_Q`). -/
theorem BSD_restriction_Q_mk' (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (f : BSD_cocycleSubgroup_Q) :
    BSD_restriction_Q D (QuotientAddGroup.mk' _ f) =
      QuotientAddGroup.mk' _ (BSD_restrictCocycle_Q D f) :=
  QuotientAddGroup.map_mk' _ _ _ _ _

open Classical in
/-- Computation of the K-side restriction on a quotient
    representative: it is the quotient of the restricted
    cocycle (`QuotientAddGroup.map_mk'` at the definition
    of `BSD_restriction`). -/
theorem BSD_restriction_mk' (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43))
    (f : BSD_cocycleSubgroup) :
    BSD_restriction D (QuotientAddGroup.mk' _ f) =
      QuotientAddGroup.mk' _ (BSD_restrictCocycle D f) :=
  QuotientAddGroup.map_mk' _ _ _ _ _

open Classical in
/-- Computation of restriction along the identification
    on a quotient representative: it is the quotient of
    the restricted cocycle (`QuotientAddGroup.map_mk'`
    at the definition of `BSD_res_H1`). -/
theorem BSD_res_H1_mk' (f : BSD_cocycleSubgroup_Q) :
    BSD_res_H1 (QuotientAddGroup.mk' _ f) =
      QuotientAddGroup.mk' _ (BSD_resCocycle f) :=
  QuotientAddGroup.map_mk' _ _ _ _ _

open Classical in
/-- **Kernel preservation** — the heart of brick (ii):
    H¹ restriction along the identification carries the
    ℚ-side localization kernel into the K-side one. A
    class over ℚ that is trivial at every finite place of
    ℚ restricts to a class over K trivial at every finite
    place of K: at a place 𝔓 of K, the restricted class
    is computed from a cocycle representative; its
    vanishing at the decomposition group of 𝔓 follows
    from the class's vanishing at the decomposition
    group of the contracted place of ℚ, transported
    through the decomposition-group comparison and the
    master compatibility. -/
theorem BSD_res_H1_mem_sha (x : BSD_H1_model_Q) (hx : x ∈ BSD_Sha_Q) :
    BSD_res_H1 x ∈ BSD_Sha_K := by
  rw [BSD_mem_sha_iff_Q] at hx
  rw [BSD_mem_sha_iff]
  obtain ⟨f, hf⟩ := QuotientAddGroup.mk'_surjective
    (AddMonoidHom.range BSD_coboundary_Q) x
  intro 𝔓
  have hle : (BSD_decompGroup 𝔓.1).map BSD_resGroupHom ≤
      BSD_decompGroup_Q (BSD_contractedPrime 𝔓).1 := BSD_resGroupHom_decomp_le 𝔓
  have hstep1 : BSD_restrictCocycle_Q ((BSD_decompGroup 𝔓.1).map BSD_resGroupHom) f ∈
      AddMonoidHom.range
        (BSD_coboundaryOf_Q ((BSD_decompGroup 𝔓.1).map BSD_resGroupHom)) := by
    have h𝔮 := hx (BSD_contractedPrime 𝔓)
    rw [← hf, BSD_restriction_Q_mk'] at h𝔮
    have hmem : BSD_restrictCocycle_Q (BSD_decompGroup_Q (BSD_contractedPrime 𝔓).1) f ∈
        AddMonoidHom.range
          (BSD_coboundaryOf_Q (BSD_decompGroup_Q (BSD_contractedPrime 𝔓).1)) :=
      (QuotientAddGroup.eq_zero_iff _).mp h𝔮
    obtain ⟨P₀, hP₀⟩ := hmem
    refine ⟨P₀, ?_⟩
    calc BSD_coboundaryOf_Q ((BSD_decompGroup 𝔓.1).map BSD_resGroupHom) P₀
        = BSD_restrictCocycleOf_Q hle
            (BSD_coboundaryOf_Q (BSD_decompGroup_Q (BSD_contractedPrime 𝔓).1) P₀) :=
          (BSD_restrictCocycleOf_Q_coboundary hle P₀).symm
      _ = BSD_restrictCocycleOf_Q hle
            (BSD_restrictCocycle_Q (BSD_decompGroup_Q (BSD_contractedPrime 𝔓).1) f) := by
          rw [hP₀]
      _ = BSD_restrictCocycle_Q ((BSD_decompGroup 𝔓.1).map BSD_resGroupHom) f :=
          BSD_restrictCocycle_Q_comp hle f
  rw [← hf, BSD_res_H1_mk', BSD_restriction_mk']
  refine (QuotientAddGroup.eq_zero_iff _).mpr ?_
  obtain ⟨P, hP⟩ := hstep1
  refine ⟨BSD_ptsMap P, ?_⟩
  ext σ
  have hPt : BSD_galoisAction_Q (BSD_resGroupHom σ.1) P - P =
      f.1 (BSD_resGroupHom σ.1) := by
    have h2 := congrFun (congrArg Subtype.val hP)
      (⟨BSD_resGroupHom σ.1, Subgroup.mem_map.mpr ⟨σ.1, σ.2, rfl⟩⟩ :
        (BSD_decompGroup 𝔓.1).map BSD_resGroupHom)
    exact h2
  show BSD_galoisAction σ.1 (BSD_ptsMap P) - BSD_ptsMap P =
    BSD_ptsMap (f.1 (BSD_resGroupHom σ.1))
  rw [← hPt, map_sub, BSD_res_action_compat]

/-- **Brick (ii) — the restriction map on Sha**:
    `BSD_res_H1`, restricted to the kernels by the
    kernel-preservation theorem above. This is the `res`
    the descent core `BSD_sha_descent_general` consumes —
    a defined hom between the two DEFINED Sha types,
    `↥BSD_Sha_Q →+ ↥BSD_Sha_K`. Where the landed opaque
    K14 assumes its restriction map, bridge-K14 builds
    it. -/
noncomputable def BSD_res : ↥BSD_Sha_Q →+ ↥BSD_Sha_K :=
  (BSD_res_H1.comp BSD_Sha_Q.subtype).codRestrict BSD_Sha_K
    (fun x => BSD_res_H1_mem_sha x.1 x.2)

/-- The restriction map on Sha applies as the H¹
    restriction map, under the coercions. -/
theorem BSD_res_apply (x : ↥BSD_Sha_Q) :
    (BSD_res x : BSD_H1_model) = BSD_res_H1 x.1 :=
  rfl

-- ============================================================
-- §12. Bridge-K14, brick (iii) — the kernel coordinate:
-- the part that builds at this pin (see the header for
-- the named residue: finiteness, and inflation-restriction
-- exactness at the kernel)
-- ============================================================

/-- Evaluation of `X² + 43` under `aeval`: at any point
    `x` of K it is `x² + 43`, with 43 read through the
    algebra map. -/
theorem BSD_aeval_X_sq_add_43 (x : BSD_K43) :
    aeval x (X ^ 2 + C (43 : ℚ)) = x ^ 2 + algebraMap ℚ BSD_K43 43 := by
  simp only [map_add, map_pow, aeval_X, aeval_C]

/-- The adjoined root is a root: `aeval` of `X² + 43` at
    `root` vanishes (`AdjoinRoot.aeval_eq` and
    `AdjoinRoot.mk_self`). -/
theorem BSD_root_aeval :
    aeval (AdjoinRoot.root (X ^ 2 + C (43 : ℚ))) (X ^ 2 + C (43 : ℚ)) = 0 := by
  exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self

/-- The square of the adjoined root is −43, read through
    the algebra map. -/
theorem BSD_root_sq :
    (AdjoinRoot.root (X ^ 2 + C (43 : ℚ))) ^ 2 = algebraMap ℚ BSD_K43 (-43) := by
  have h := BSD_aeval_X_sq_add_43 (AdjoinRoot.root (X ^ 2 + C (43 : ℚ)))
  rw [BSD_root_aeval] at h
  calc (AdjoinRoot.root (X ^ 2 + C (43 : ℚ))) ^ 2
      = -(algebraMap ℚ BSD_K43 43) := eq_neg_of_add_eq_zero_left h.symm
    _ = algebraMap ℚ BSD_K43 (-43) := (map_neg _ _).symm

/-- The adjoined root is nonzero: were it zero, `X² + 43`
    would evaluate to 43 at it, not to 0. -/
theorem BSD_root_ne_zero :
    (AdjoinRoot.root (X ^ 2 + C (43 : ℚ))) ≠ 0 := by
  intro h
  have h2 : aeval (AdjoinRoot.root (X ^ 2 + C (43 : ℚ))) (X ^ 2 + C (43 : ℚ)) = 0 :=
    BSD_root_aeval
  rw [h] at h2
  simp at h2

/-- The negated root is also a root of `X² + 43`: its
    square is the root's square. -/
theorem BSD_neg_root_aeval :
    aeval (-AdjoinRoot.root (X ^ 2 + C (43 : ℚ))) (X ^ 2 + C (43 : ℚ)) = 0 := by
  rw [BSD_aeval_X_sq_add_43, neg_sq, ← BSD_aeval_X_sq_add_43, BSD_root_aeval]

/-- **Complex conjugation on K, as a ℚ-algebra hom**:
    the hom sending the adjoined root to its negative
    (`AdjoinRoot.liftHom` at the second root of `X² + 43`). -/
noncomputable def BSD_conjHom : BSD_K43 →ₐ[ℚ] BSD_K43 :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ BSD_K43) _ BSD_neg_root_aeval

/-- Conjugation sends the adjoined root to its negative. -/
theorem BSD_conjHom_root :
    BSD_conjHom (AdjoinRoot.root (X ^ 2 + C (43 : ℚ))) =
      -AdjoinRoot.root (X ^ 2 + C (43 : ℚ)) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- Conjugation is an involution, at the hom level:
    its composite with itself is the identity hom
    (both agree at the adjoined root, and homs out of
    `AdjoinRoot` are determined there). -/
theorem BSD_conjHom_comp :
    BSD_conjHom.comp BSD_conjHom = AlgHom.id ℚ BSD_K43 := by
  apply AdjoinRoot.algHom_ext
  show BSD_conjHom (BSD_conjHom (AdjoinRoot.root (X ^ 2 + C (43 : ℚ)))) =
    AdjoinRoot.root (X ^ 2 + C (43 : ℚ))
  rw [BSD_conjHom_root, map_neg, BSD_conjHom_root, neg_neg]

/-- **Complex conjugation on K, as a ℚ-algebra
    equivalence** Gal(K/ℚ)'s nontrivial element: the
    involution of `BSD_conjHom`, packaged as an
    equivalence by `AlgEquiv.ofAlgHom`. -/
noncomputable def BSD_conj : BSD_K43 ≃ₐ[ℚ] BSD_K43 :=
  AlgEquiv.ofAlgHom BSD_conjHom BSD_conjHom BSD_conjHom_comp BSD_conjHom_comp

/-- Conjugation, as an equivalence, sends the adjoined
    root to its negative. -/
theorem BSD_conj_root :
    BSD_conj (AdjoinRoot.root (X ^ 2 + C (43 : ℚ))) =
      -AdjoinRoot.root (X ^ 2 + C (43 : ℚ)) :=
  BSD_conjHom_root

/-- Conjugation is not the identity: it moves the
    adjoined root, and the root is not zero (in
    characteristic zero, `−r = r` would force `r = 0`). -/
theorem BSD_conj_ne_one : BSD_conj ≠ 1 := by
  intro h
  have h1 : BSD_conj (AdjoinRoot.root (X ^ 2 + C (43 : ℚ))) =
      AdjoinRoot.root (X ^ 2 + C (43 : ℚ)) := by
    rw [h]
    rfl
  rw [BSD_conj_root] at h1
  have h2 : (2 : BSD_K43) * AdjoinRoot.root (X ^ 2 + C (43 : ℚ)) = 0 := by
    have h3 : AdjoinRoot.root (X ^ 2 + C (43 : ℚ)) +
        AdjoinRoot.root (X ^ 2 + C (43 : ℚ)) = 0 := by
      have h4 : -AdjoinRoot.root (X ^ 2 + C (43 : ℚ)) +
          AdjoinRoot.root (X ^ 2 + C (43 : ℚ)) = 0 := neg_add_cancel _
      rwa [h1] at h4
    rw [two_mul]
    exact h3
  rcases mul_eq_zero.mp h2 with h4 | h4
  · exact two_ne_zero h4
  · exact BSD_root_ne_zero h4

/-- Conjugation is an involution in the equivalence
    group: `conj * conj = 1`. -/
theorem BSD_conj_mul_self : BSD_conj * BSD_conj = 1 := by
  apply AlgEquiv.ext
  intro x
  show BSD_conjHom (BSD_conjHom x) = x
  have h2 := AlgHom.congr_fun BSD_conjHom_comp x
  simpa using h2

/-- **Conjugation's action on E(K)**: `Affine.Point.map`
    along conjugation as a ℚ-algebra hom. -/
noncomputable def BSD_conjAction : BSD_E143Points BSD_K43 →+ BSD_E143Points BSD_K43 :=
  WeierstrassCurve.Affine.Point.map BSD_conj.toAlgHom

/-- Conjugation's action is an involution on points:
    acting twice is the identity (`Affine.Point.map_map`,
    the hom-level involution, and `Affine.Point.map_id`
    across the base rings via `BSD_pointMap_congr`). -/
theorem BSD_conjAction_conjAction (P : BSD_E143Points BSD_K43) :
    BSD_conjAction (BSD_conjAction P) = P := by
  calc BSD_conjAction (BSD_conjAction P)
      = WeierstrassCurve.Affine.Point.map
          (BSD_conj.toAlgHom.comp BSD_conj.toAlgHom) P := by
        show WeierstrassCurve.Affine.Point.map BSD_conj.toAlgHom
            (WeierstrassCurve.Affine.Point.map BSD_conj.toAlgHom P) = _
        rw [WeierstrassCurve.Affine.Point.map_map]
    _ = WeierstrassCurve.Affine.Point.map
          (Algebra.ofId BSD_K43 BSD_K43) P := by
        apply BSD_pointMap_congr
        intro x
        show BSD_conjHom (BSD_conjHom x) = x
        have h2 := AlgHom.congr_fun BSD_conjHom_comp x
        simpa using h2
    _ = P := by
        cases P <;> rfl

/-- **The chosen embedding of K into ℚ̄**: the algebra
    map `K → K̄`, read along the chosen identification of
    the closures. Through it, E(K) sits inside E(ℚ̄), and
    G_ℚ acts on the embedded copy through the quotient
    map `BSD_pi` below. -/
noncomputable def BSD_jEmbed : BSD_K43 →ₐ[ℚ] BSD_KbarQ :=
  BSD_closureEquiv.toAlgHom.comp
    ((Algebra.ofId BSD_K43 BSD_Kbar43).restrictScalars ℚ)

/-- The embedding applies as the identification on the
    algebra map into K̄. -/
theorem BSD_jEmbed_apply (x : BSD_K43) :
    BSD_jEmbed x = BSD_closureEquiv (algebraMap BSD_K43 BSD_Kbar43 x) :=
  rfl

open Classical in
/-- The point map along the embedding: E(K) →+ E(ℚ̄). -/
noncomputable def BSD_jPointMap : BSD_E143Points BSD_K43 →+ BSD_E143Points BSD_KbarQ :=
  WeierstrassCurve.Affine.Point.map BSD_jEmbed

/-- Two ℚ-algebra equivalences of K that agree after
    composition with the embedding agree outright: homs
    out of `AdjoinRoot` are determined at the root, and
    the embedding is injective. -/
theorem BSD_equiv_ext_of_jEmbed {u v : BSD_K43 ≃ₐ[ℚ] BSD_K43}
    (h : BSD_jEmbed.comp u.toAlgHom = BSD_jEmbed.comp v.toAlgHom) : u = v := by
  have h2 : u.toAlgHom = v.toAlgHom := by
    apply AdjoinRoot.algHom_ext
    have h3 := AlgHom.congr_fun h (AdjoinRoot.root _)
    exact BSD_jEmbed.injective h3
  exact AlgEquiv.ext fun x => AlgHom.congr_fun h2 x

open Classical in
/-- **The quotient map** G_ℚ → Gal(K/ℚ), as a function
    into the equivalence group of K: `BSD_pi τ` is the
    unique element of {1, conj} with `τ ∘ j = j ∘ BSD_pi τ`
    — it is 1 when τ fixes the embedded K pointwise, and
    conjugation otherwise (the two cases are told apart
    by the defining equation). -/
noncomputable def BSD_pi (τ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ) : BSD_K43 ≃ₐ[ℚ] BSD_K43 :=
  if τ.toAlgHom.comp BSD_jEmbed = BSD_jEmbed then 1 else BSD_conj

/-- **The quotient map's defining property**:
    `j ∘ BSD_pi τ = τ ∘ j` as ℚ-algebra homs — restriction
    of τ to the embedded K is `BSD_pi τ`. The proof is
    the root computation: `τ (j (root))` is a root of
    `X² + 43` in ℚ̄, hence `±j (root)`; the `+` case is
    the defining equation of the `1` branch, and the `−`
    case is conjugation at the root. -/
theorem BSD_pi_spec (τ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ) :
    BSD_jEmbed.comp (BSD_pi τ).toAlgHom = τ.toAlgHom.comp BSD_jEmbed := by
  classical
  by_cases h : τ.toAlgHom.comp BSD_jEmbed = BSD_jEmbed
  · have hpi : BSD_pi τ = 1 := by
      show (if τ.toAlgHom.comp BSD_jEmbed = BSD_jEmbed
        then (1 : BSD_K43 ≃ₐ[ℚ] BSD_K43) else BSD_conj) = 1
      exact if_pos h
    rw [hpi]
    have h1 : (1 : BSD_K43 ≃ₐ[ℚ] BSD_K43).toAlgHom = AlgHom.id ℚ BSD_K43 :=
      AlgHom.ext fun x => rfl
    rw [h1, AlgHom.comp_id]
    exact h.symm
  · have hpi : BSD_pi τ = BSD_conj := by
      show (if τ.toAlgHom.comp BSD_jEmbed = BSD_jEmbed
        then (1 : BSD_K43 ≃ₐ[ℚ] BSD_K43) else BSD_conj) = BSD_conj
      exact if_neg h
    rw [hpi]
    have hsq : (τ (BSD_jEmbed (AdjoinRoot.root (X ^ 2 + C (43 : ℚ))))) ^ 2 =
        (BSD_jEmbed (AdjoinRoot.root (X ^ 2 + C (43 : ℚ)))) ^ 2 := by
      have e1 : (BSD_jEmbed (AdjoinRoot.root (X ^ 2 + C (43 : ℚ)))) ^ 2 =
          algebraMap ℚ BSD_KbarQ (-43) := by
        rw [← map_pow, BSD_root_sq]
        exact BSD_jEmbed.commutes _
      have e2 : (τ (BSD_jEmbed (AdjoinRoot.root (X ^ 2 + C (43 : ℚ))))) ^ 2 =
          algebraMap ℚ BSD_KbarQ (-43) := by
        rw [← map_pow, e1]
        exact AlgEquiv.commutes τ _
      rw [e2, e1]
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsq) with hcase | hcase
    · exfalso
      apply h
      apply AdjoinRoot.algHom_ext
      show τ (BSD_jEmbed (AdjoinRoot.root (X ^ 2 + C (43 : ℚ)))) =
        BSD_jEmbed (AdjoinRoot.root (X ^ 2 + C (43 : ℚ)))
      exact hcase
    · apply AdjoinRoot.algHom_ext
      show BSD_jEmbed (BSD_conj (AdjoinRoot.root (X ^ 2 + C (43 : ℚ)))) =
        τ (BSD_jEmbed (AdjoinRoot.root (X ^ 2 + C (43 : ℚ))))
      rw [BSD_conj_root, map_neg]
      exact hcase.symm

/-- The quotient map lands in {1, conj}: by its
    definition, each value is one of the two. -/
theorem BSD_pi_mem (τ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ) :
    BSD_pi τ = 1 ∨ BSD_pi τ = BSD_conj := by
  classical
  by_cases h : τ.toAlgHom.comp BSD_jEmbed = BSD_jEmbed
  · left
    show (if τ.toAlgHom.comp BSD_jEmbed = BSD_jEmbed
      then (1 : BSD_K43 ≃ₐ[ℚ] BSD_K43) else BSD_conj) = 1
    exact if_pos h
  · right
    show (if τ.toAlgHom.comp BSD_jEmbed = BSD_jEmbed
      then (1 : BSD_K43 ≃ₐ[ℚ] BSD_K43) else BSD_conj) = BSD_conj
    exact if_neg h

/-- The quotient map sends the identity to the identity:
    its defining equation holds trivially there. -/
theorem BSD_pi_one : BSD_pi 1 = 1 := by
  classical
  have hcond : (1 : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ).toAlgHom.comp BSD_jEmbed =
      BSD_jEmbed := by
    have h1 : (1 : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ).toAlgHom = AlgHom.id ℚ BSD_KbarQ :=
      AlgHom.ext fun x => rfl
    rw [h1, AlgHom.id_comp]
  show (if (1 : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ).toAlgHom.comp BSD_jEmbed = BSD_jEmbed
    then (1 : BSD_K43 ≃ₐ[ℚ] BSD_K43) else BSD_conj) = 1
  rw [if_pos hcond]

/-- The quotient map is multiplicative: `BSD_pi (σ * τ) =
    BSD_pi σ * BSD_pi τ` — both sides have the same
    composite with the embedding (by the defining
    property, twice on each side), and equivalences are
    determined by that composite. -/
theorem BSD_pi_mul (σ τ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ) :
    BSD_pi (σ * τ) = BSD_pi σ * BSD_pi τ := by
  apply BSD_equiv_ext_of_jEmbed
  calc BSD_jEmbed.comp (BSD_pi (σ * τ)).toAlgHom
      = (σ * τ).toAlgHom.comp BSD_jEmbed := BSD_pi_spec _
    _ = (σ.toAlgHom.comp τ.toAlgHom).comp BSD_jEmbed := rfl
    _ = σ.toAlgHom.comp (τ.toAlgHom.comp BSD_jEmbed) := AlgHom.comp_assoc _ _ _
    _ = σ.toAlgHom.comp (BSD_jEmbed.comp (BSD_pi τ).toAlgHom) := by
        rw [BSD_pi_spec]
    _ = (σ.toAlgHom.comp BSD_jEmbed).comp (BSD_pi τ).toAlgHom :=
        (AlgHom.comp_assoc _ _ _).symm
    _ = (BSD_jEmbed.comp (BSD_pi σ).toAlgHom).comp (BSD_pi τ).toAlgHom := by
        rw [BSD_pi_spec]
    _ = BSD_jEmbed.comp ((BSD_pi σ).toAlgHom.comp (BSD_pi τ).toAlgHom) :=
        AlgHom.comp_assoc _ _ _
    _ = BSD_jEmbed.comp (BSD_pi σ * BSD_pi τ).toAlgHom := rfl

/-! ### §12b. The finite kernel coordinate, fragment:
    H¹ of the quotient group and the inflation map

The classical inflation–restriction sequence for
K/ℚ identifies ker (res) with H¹(⟨conj⟩, E(K)) =
ker(1 + conj) ⧸ range(conj − 1) (Tate cohomology of
the cyclic group of order 2). That group and the
inflation map into `BSD_H1_model_Q` are built here.
What is NOT built — carried as the named hypotheses
of `BSD_K14_grounded` in §13, exactly as `h_lb` is
carried in `BSD_K13_grounded` — is the coordinate
package (ι, g, hinj) with `[Finite ι]`: finiteness of
H¹(⟨conj⟩, E(K)) rests on finite generation of E(K)
(programme wall B2, absent at this pin), and the
identification ker res = range (inflation) rests on
the fixed-field theorem for the embedded K, also
absent at this pin in usable form. -/

/-- (1 + conj) as an endomorphism of E(K): the norm
    endomorphism of the quotient group ⟨conj⟩. -/
noncomputable def BSD_oneAddConj :
    BSD_E143Points BSD_K43 →+ BSD_E143Points BSD_K43 :=
  AddMonoidHom.id (BSD_E143Points BSD_K43) + BSD_conjAction

/-- (conj − 1) as an endomorphism of E(K). -/
noncomputable def BSD_conjSub :
    BSD_E143Points BSD_K43 →+ BSD_E143Points BSD_K43 :=
  BSD_conjAction - AddMonoidHom.id (BSD_E143Points BSD_K43)

/-- (1 + conj) applies as P + conj P. -/
theorem BSD_oneAddConj_apply (P : BSD_E143Points BSD_K43) :
    BSD_oneAddConj P = P + BSD_conjAction P := by
  simp [BSD_oneAddConj]

/-- (conj − 1) applies as conj P − P. -/
theorem BSD_conjSub_apply (P : BSD_E143Points BSD_K43) :
    BSD_conjSub P = BSD_conjAction P - P := by
  simp [BSD_conjSub]

/-- (conj − 1), landed in the kernel of (1 + conj):
    (1 + conj)(conj P − P) = 0 by conj² = 1. -/
noncomputable def BSD_conjDiff :
    BSD_E143Points BSD_K43 →+ ↥(AddMonoidHom.ker BSD_oneAddConj) :=
  BSD_conjSub.codRestrict _ (fun P => by
    have hQ : BSD_conjAction (BSD_conjSub P) = P - BSD_conjAction P := by
      rw [BSD_conjSub_apply, map_sub, BSD_conjAction_conjAction]
    rw [AddMonoidHom.mem_ker, BSD_oneAddConj_apply, hQ, BSD_conjSub_apply]
    abel)

/-- The landed (conj − 1) applies as conj P − P. -/
theorem BSD_conjDiff_apply (P : BSD_E143Points BSD_K43) :
    (BSD_conjDiff P).1 = BSD_conjAction P - P :=
  BSD_conjSub_apply P

/-- **H¹(⟨conj⟩, E(K))** in the discrete model:
    ker(1 + conj) ⧸ range(conj − 1) — the Tate
    cohomology group of the quotient group Gal(K/ℚ)
    with coefficients in E(K). A defined group. -/
noncomputable def BSD_H1_conj : Type :=
  ↥(AddMonoidHom.ker BSD_oneAddConj) ⧸ AddMonoidHom.range BSD_conjDiff

/-- H¹(⟨conj⟩, E(K)) is an abelian group. -/
noncomputable instance : AddCommGroup BSD_H1_conj :=
  inferInstanceAs (AddCommGroup
    (↥(AddMonoidHom.ker BSD_oneAddConj) ⧸ AddMonoidHom.range BSD_conjDiff))

/-- The point map along the identity equivalence of K
    is the identity on E(K). -/
theorem BSD_pointMap_one (P : BSD_E143Points BSD_K43) :
    WeierstrassCurve.Affine.Point.map
      (1 : BSD_K43 ≃ₐ[ℚ] BSD_K43).toAlgHom P = P := by
  cases P <;> rfl

open Classical in
/-- **The action through the embedding**: the G_ℚ-action
    on an embedded point is the embedding of the
    projected action — `σ · j(P) = j (BSD_pi σ · P)`.
    This is the quotient map's defining property read
    on points. -/
theorem BSD_actionQ_jPointMap (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)
    (P : BSD_E143Points BSD_K43) :
    BSD_galoisAction_Q σ (BSD_jPointMap P) =
      BSD_jPointMap (WeierstrassCurve.Affine.Point.map
        (BSD_pi σ).toAlgHom P) := by
  show WeierstrassCurve.Affine.Point.map σ.toAlgHom
      (WeierstrassCurve.Affine.Point.map BSD_jEmbed P) =
    WeierstrassCurve.Affine.Point.map BSD_jEmbed
      (WeierstrassCurve.Affine.Point.map (BSD_pi σ).toAlgHom P)
  rw [WeierstrassCurve.Affine.Point.map_map, ← BSD_pi_spec,
    WeierstrassCurve.Affine.Point.map_map]

open Classical in
/-- **The inflation cocycle map**: an anti-invariant
    point `a` (with (1 + conj) a = 0) gives the
    G_ℚ-cocycle `τ ↦ j(a)` when `BSD_pi τ = conj`, and
    `τ ↦ 0` otherwise. That it is a cocycle is the
    four-case computation against the quotient map's
    multiplicativity, using (1 + conj) a = 0 in the
    conj·conj case. -/
noncomputable def BSD_inflationCocycle :
    ↥(AddMonoidHom.ker BSD_oneAddConj) →+ BSD_cocycleSubgroup_Q where
  toFun a := ⟨fun τ => if BSD_pi τ = BSD_conj then BSD_jPointMap a.1 else 0, by
    have ha : BSD_oneAddConj a.1 = 0 := AddMonoidHom.mem_ker.mp a.2
    intro σ τ
    show (if BSD_pi (σ * τ) = BSD_conj then BSD_jPointMap a.1 else 0) =
      (if BSD_pi σ = BSD_conj then BSD_jPointMap a.1 else 0) +
        BSD_galoisAction_Q σ
          (if BSD_pi τ = BSD_conj then BSD_jPointMap a.1 else 0)
    rcases BSD_pi_mem σ with hσ | hσ <;> rcases BSD_pi_mem τ with hτ | hτ
    · have hστ : BSD_pi (σ * τ) = 1 := by
        rw [BSD_pi_mul, hσ, hτ, mul_one]
      rw [if_neg (by rw [hστ]; exact fun hh => BSD_conj_ne_one hh.symm),
        if_neg (by rw [hσ]; exact fun hh => BSD_conj_ne_one hh.symm),
        if_neg (by rw [hτ]; exact fun hh => BSD_conj_ne_one hh.symm),
        map_zero, add_zero]
    · have hστ : BSD_pi (σ * τ) = BSD_conj := by
        rw [BSD_pi_mul, hσ, hτ, one_mul]
      rw [if_pos hστ,
        if_neg (by rw [hσ]; exact fun hh => BSD_conj_ne_one hh.symm),
        if_pos hτ, BSD_actionQ_jPointMap, hσ, BSD_pointMap_one, zero_add]
    · have hστ : BSD_pi (σ * τ) = BSD_conj := by
        rw [BSD_pi_mul, hσ, hτ, mul_one]
      rw [if_pos hστ, if_pos hσ,
        if_neg (by rw [hτ]; exact fun hh => BSD_conj_ne_one hh.symm),
        map_zero, add_zero]
    · have hστ : BSD_pi (σ * τ) = 1 := by
        rw [BSD_pi_mul, hσ, hτ, BSD_conj_mul_self]
      rw [if_neg (by rw [hστ]; exact fun hh => BSD_conj_ne_one hh.symm),
        if_pos hσ, if_pos hτ, BSD_actionQ_jPointMap, hσ]
      show (0 : BSD_E143Points BSD_KbarQ) = BSD_jPointMap a.1 +
        BSD_jPointMap (BSD_conjAction a.1)
      rw [← map_add, ← BSD_oneAddConj_apply, ha, map_zero]⟩
  map_zero' := by
    classical
    ext τ
    show (if BSD_pi τ = BSD_conj
      then BSD_jPointMap (0 : ↥(AddMonoidHom.ker BSD_oneAddConj)).1
      else 0) = 0
    by_cases h : BSD_pi τ = BSD_conj
    · rw [if_pos h]
      simp
    · rw [if_neg h]
  map_add' := by
    classical
    intro a b
    ext τ
    show (if BSD_pi τ = BSD_conj then BSD_jPointMap (a + b).1 else 0) =
      (if BSD_pi τ = BSD_conj then BSD_jPointMap a.1 else 0) +
        (if BSD_pi τ = BSD_conj then BSD_jPointMap b.1 else 0)
    by_cases h : BSD_pi τ = BSD_conj
    · rw [if_pos h, if_pos h, if_pos h]
      simp only [AddSubgroup.coe_add, map_add]
    · rw [if_neg h, if_neg h, if_neg h]
      exact (add_zero (0 : BSD_E143Points BSD_KbarQ)).symm

open Classical in
/-- The inflation cocycle map applies as stated. -/
theorem BSD_inflationCocycle_apply
    (a : ↥(AddMonoidHom.ker BSD_oneAddConj))
    (τ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ) :
    (BSD_inflationCocycle a).1 τ =
      if BSD_pi τ = BSD_conj then BSD_jPointMap a.1 else 0 :=
  rfl

/-- **The inflation of a (conj − 1)-boundary is a
    coboundary**: inflation sends `conjDiff b` to the
    coboundary of the embedded point `j(b)` — the
    computation is the quotient map's two values read
    against the action-through-embedding lemma. Hence
    the inflation cocycle map descends to H¹. -/
theorem BSD_inflationCocycle_conjDiff (b : BSD_E143Points BSD_K43) :
    BSD_inflationCocycle (BSD_conjDiff b) =
      BSD_coboundary_Q (BSD_jPointMap b) := by
  classical
  ext τ
  show (if BSD_pi τ = BSD_conj then BSD_jPointMap (BSD_conjDiff b).1
      else 0) =
    BSD_galoisAction_Q τ (BSD_jPointMap b) - BSD_jPointMap b
  rcases BSD_pi_mem τ with hτ | hτ
  · rw [if_neg (by rw [hτ]; exact fun hh => BSD_conj_ne_one hh.symm),
      BSD_actionQ_jPointMap, hτ, BSD_pointMap_one, sub_self]
  · rw [if_pos hτ, BSD_actionQ_jPointMap, hτ]
    show BSD_jPointMap (BSD_conjDiff b).1 =
      BSD_jPointMap (BSD_conjAction b) - BSD_jPointMap b
    rw [BSD_conjDiff_apply, ← map_sub]

open Classical in
/-- The inflation cocycle map carries the range of
    (conj − 1) into the range of the ℚ-side coboundary
    hom — the range condition for the quotient map. -/
theorem BSD_inflation_range_le :
    AddMonoidHom.range BSD_conjDiff ≤
      (AddMonoidHom.range BSD_coboundary_Q).comap BSD_inflationCocycle := by
  intro x hx
  rcases hx with ⟨b, rfl⟩
  exact ⟨BSD_jPointMap b, (BSD_inflationCocycle_conjDiff b).symm⟩

open Classical in
/-- **The inflation map** H¹(⟨conj⟩, E(K)) →+
    H¹_model(G_ℚ, E(ℚ̄)): induced by the inflation
    cocycle map via `QuotientAddGroup.map` and the
    range condition above. A defined hom. -/
noncomputable def BSD_inflation : BSD_H1_conj →+ BSD_H1_model_Q :=
  QuotientAddGroup.map (AddMonoidHom.range BSD_conjDiff)
    (AddMonoidHom.range BSD_coboundary_Q) BSD_inflationCocycle
    BSD_inflation_range_le

/-! ### §13. Bridge K14: the grounded Sha descent

The grounded companion of the landed opaque K14:
Sha finiteness over ℚ, from the FULL grounded socket
over K (`BSD_KolyvaginConclusion_K_grounded_full`),
through the built restriction hom `BSD_res` (§11),
reusing the descent file's anchor-free core
`BSD_sha_descent_general` verbatim — exactly as
bridge-K13 (§4, and its full form in §9) reused
`BSD_rank_descent_general`. The coordinate package
(ι, g, hinj) with `[Finite ι]` is carried as named
inputs, for the reasons stated in §12b's headnote:
its classical supplier is H¹(⟨conj⟩, E(K)) with the
inflation map (§12b, built), and closing it needs
finiteness of that H¹ (wall B2) and the
inflation–restriction identification of ker res —
both named, neither smuggled. -/

/-- **Bridge K14 (grounded Sha descent).** If the full
    grounded Kolyvagin conclusion holds over
    K = ℚ(√−43) (§9), and a finite coordinate type `ι`
    with a map `g` jointly injective with the built
    restriction `BSD_res` is supplied, then
    Ш(E/ℚ) — the kernel type `↥BSD_Sha_Q` of §10 — is
    finite. The proof is the descent file's anchor-free
    core `BSD_sha_descent_general`, applied verbatim;
    the finiteness of `↥BSD_Sha_K` it consumes is the
    socket's own Sha half, read off by
    `BSD_sha_finite_grounded` (§9). -/
theorem BSD_K14_grounded
    (hK : BSD_KolyvaginConclusion_K_grounded_full)
    (ι : Type) [Finite ι]
    (g : ↥BSD_Sha_Q → ι)
    (hinj : Function.Injective (fun x => (BSD_res x, g x))) :
    Finite ↥BSD_Sha_Q := by
  haveI : Finite ↥BSD_Sha_K := BSD_sha_finite_grounded hK
  exact BSD_sha_descent_general BSD_res g hinj

end Towers.BSD
