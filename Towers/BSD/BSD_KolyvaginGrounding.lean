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

