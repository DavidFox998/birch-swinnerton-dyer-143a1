import Towers.BSD.BSD_KolyvaginGrounding
import Towers.BSD.BSD_KolyvaginGroundingSupp

/-!
# BSD_HMW_Step2a_Model — hMW programme, step 2a, stage 1:
the descent H¹ model with local conditions

Programme fire: David's word 2026-12-11 ("Fire", 14:25 PST),
firing step 2a of the hMW programme as scoped in
`HMW-PROGRAMME-SCOPING-2026-12-11.md`. BUILD + GATE only,
under the programme constitution: this module is banked in
the programme's bank, NOT landed; no landed file is edited
by it; the pin is v4.12.0 (build-head tree); no calculator
record is cited as a theorem anywhere below.

## What this stage builds (the scoping's §2a, file (2)+(3))

The descent H¹ model for the 2-descent of the tree's curve
143a1 over K = ℚ(√−43), in the SAME discrete-cocycle model
the landed grounding carries (`BSD_KolyvaginGrounding`
§§5–9), extended — not rebuilt — to the finite coefficient
module E[2]:

* `BSD_E2`: E[2], the 2-torsion subgroup of E(K̄), as the
  kernel of multiplication-by-2 on the point group, with
  the Galois action of §5 of the grounding restricted to
  it (`BSD_galoisActionE2`).
* `BSD_H1_E2`: H¹(G_K, E[2]) := Z¹ ⧸ B¹ in the model, with
  the inclusion into the landed `BSD_H1_model`
  (`BSD_H1_inclE2`) — the E[2]-classes are genuine classes
  of the landed global term.
* At each subgroup `D ≤ G_K`: the local term
  `BSD_H1_localE2 D` and the restriction map
  `BSD_restrictionE2 D`, mirroring §§7–8 of the grounding.
* The Kummer boundary in the model: for a subgroup `D`,
  `BSD_fixedPoints D` is the model's local point group
  (the D-fixed points of E(K̄) — at `D = BSD_decompGroup 𝔓`
  this is the model's E(K_𝔓)); `BSD_kummer D` is the
  Kummer map on the intrinsic domain of D-fixed points
  that admit a halving in E(K̄), and the LOCAL CONDITION
  at `D` is its range (`BSD_localCond D`).
* `BSD_Selmer2`: the 2-Selmer group of E/K as a DEFINED
  subgroup of `BSD_H1_E2` — the classes whose restriction
  at every finite place of the landed model lies in the
  local condition — with its membership characterization
  (`BSD_mem_selmer2_iff`), and the theorem that the
  global Kummer image lies in it
  (`BSD_kummer_range_le_selmer2`).

## Modeling choices, stated plainly

* Places are the landed model's: `BSD_PlaceK`, the nonzero
  primes of the integral closure of ℤ in K̄, with local
  Galois group the decomposition group. The archimedean
  place is not indexed, exactly as in §9 of the grounding
  (K = ℚ(√−43) has one complex place; the landed header
  records why that costs nothing there, and the same
  applies here). The Selmer condition is imposed at EVERY
  finite place, in the classical form of Sel⁽²⁾(E/K); the
  finite set S of the scoping enters at the finiteness
  stage, not in the definition.
* The local point group at `D` is modeled by D-fixed
  points of E(K̄). This is the discrete model's analogue
  of E(K_𝔓); the identification of ⊤-fixed points with
  E(K) itself (a fixed-field statement) is NOT asserted
  in this stage — the global Kummer domain is the
  intrinsic fixed-and-halvable subgroup. Named residue,
  §"What this stage does NOT do" in the receipt.

## What this stage does NOT do

No finiteness claim for `BSD_Selmer2` (that is 2a's later
stages, consuming the class-group / unit / Hermite inputs
the census found at the pin). No weak-MW statement. No
identification of the Kummer domain with all fixed points
(surjectivity of [2] on E(K̄) is not asserted), and no
factorization of `BSD_kummer` through E(F)/2E(F) or its
injectivity (Kummer exactness) — the local condition is
the Kummer IMAGE, which is what the Selmer definition
consumes. No heights (2b), no descent (2c).

PORT NOTE (Route 1 S2, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim.
Repairs: (1) one added import, `Towers.BSD.BSD_KolyvaginGroundingSupp`
— the supplement carrying `BSD_galoisAction_one` verbatim from
build-head `BSD_KolyvaginGrounding` §5, the one A-PORT-excluded
grounding lemma this file's proof of `BSD_galoisActionE2_one`
consumes; no other excluded grounding declaration is used;
(2) `open Classical in` prefixed to every declaration — at this
pin Mathlib's `WeierstrassCurve.Affine.Point` group instance
carries a `[DecidableEq F]` argument (Affine/Point.lean, the
open Classical in
instance the build-head tree took from EllipticCurve/Group),
and the in-tree grounding's own convention at this pin is the
per-declaration `open Classical in` prefix; statements and
proofs unchanged; (3) the two-step calc in
`BSD_restrictionE2_mk'_kummerCocycleGlobal` replaced by
`rw [BSD_restrictionE2_mk']; exact
QuotientAddGroup.eq_iff_sub_mem.mpr …` on the same argument:
at this pin `QuotientAddGroup.eq_iff_sub_mem` is stated for
the coercion `↑x` rather than `QuotientAddGroup.mk'`, so the
bare term no longer elaborates as a calc step (Trans instance
synthesis fails on the coercion form); the same two lemmas
applied to the same arguments.
Original header above carried verbatim.
-/

namespace Towers.BSD

-- ============================================================
-- §A. The coefficient object E[2] and its Galois action
-- ============================================================

open Classical in
/-- Multiplication by 2 on E(K̄), as a hom of the point
    group. The coefficient object E[2] is its kernel. -/
noncomputable def BSD_twoHom :
    BSD_E143Points BSD_Kbar43 →+ BSD_E143Points BSD_Kbar43 where
  toFun := fun P => 2 • P
  map_zero' := by simp
  map_add' := by
    intro P Q
    simp only [two_nsmul]
    abel

open Classical in
/-- **E[2]**, the 2-torsion of E(K̄): the kernel of
    multiplication-by-2 on the point group. This is the
    coefficient object of the 2-descent, in the form the
    model consumes — a subgroup of the landed point group,
    stable under the Galois action (§A below). -/
noncomputable def BSD_E2 : AddSubgroup (BSD_E143Points BSD_Kbar43) :=
  AddMonoidHom.ker BSD_twoHom

open Classical in
/-- Membership in E[2] is the 2-torsion condition. -/
theorem BSD_mem_E2 {P : BSD_E143Points BSD_Kbar43} :
    P ∈ BSD_E2 ↔ 2 • P = 0 :=
  AddMonoidHom.mem_ker

open Classical in
/-- The Galois action of §5 of the grounding preserves
    E[2]: the action is a hom of the point group, so it
    commutes with multiplication by 2. -/
theorem BSD_galoisAction_mem_E2
    (σ : BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43)
    {P : BSD_E143Points BSD_Kbar43} (hP : P ∈ BSD_E2) :
    BSD_galoisAction σ P ∈ BSD_E2 := by
  rw [BSD_mem_E2] at hP ⊢
  rw [← map_nsmul, hP, map_zero]

open Classical in
/-- The Galois action restricted to E[2]. -/
noncomputable def BSD_galoisActionE2
    (σ : BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43) : BSD_E2 →+ BSD_E2 where
  toFun := fun P => ⟨BSD_galoisAction σ P.1, BSD_galoisAction_mem_E2 σ P.2⟩
  map_zero' := by
    apply Subtype.ext
    simp
  map_add' := by
    intro P Q
    apply Subtype.ext
    simp only [AddSubgroup.coe_add]
    exact map_add _ _ _

open Classical in
/-- The restricted action, read in the ambient point group,
    is the Galois action. -/
theorem BSD_galoisActionE2_apply
    (σ : BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43) (P : BSD_E2) :
    (BSD_galoisActionE2 σ P).1 = BSD_galoisAction σ P.1 :=
  rfl

open Classical in
/-- The restricted action at the identity is the identity. -/
theorem BSD_galoisActionE2_one (P : BSD_E2) :
    BSD_galoisActionE2 1 P = P := by
  apply Subtype.ext
  show BSD_galoisAction 1 P.1 = P.1
  exact BSD_galoisAction_one P.1

open Classical in
/-- The restricted action is a left action, from
    `BSD_galoisAction_mul`. -/
theorem BSD_galoisActionE2_mul
    (σ τ : BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43) (P : BSD_E2) :
    BSD_galoisActionE2 σ (BSD_galoisActionE2 τ P) =
      BSD_galoisActionE2 (σ * τ) P := by
  apply Subtype.ext
  show BSD_galoisAction σ (BSD_galoisAction τ P.1) =
    BSD_galoisAction (σ * τ) P.1
  exact BSD_galoisAction_mul σ τ P.1

-- ============================================================
-- §B. The global H¹ with E[2] coefficients, and its
-- inclusion into the landed global term
-- ============================================================

open Classical in
/-- **The 1-cocycles** Z¹(G_K, E[2]): functions satisfying
    the inhomogeneous cocycle identity against the
    restricted Galois action — the landed §5 construction
    with coefficients in the finite module E[2]. -/
noncomputable def BSD_cocycleSubgroupE2 :
    AddSubgroup ((BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43) → BSD_E2) where
  carrier := { f | ∀ σ τ, f (σ * τ) = f σ + BSD_galoisActionE2 σ (f τ) }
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
/-- **The 1-coboundary hom** B¹ for E[2] coefficients: a
    point P of E[2] maps to the cocycle σ ↦ σP − P, by the
    same computation as the landed `BSD_coboundary`. -/
noncomputable def BSD_coboundaryE2 : BSD_E2 →+ BSD_cocycleSubgroupE2 where
  toFun := fun P => ⟨fun σ => BSD_galoisActionE2 σ P - P, by
    intro σ τ
    simp only [map_sub, BSD_galoisActionE2_mul]
    abel⟩
  map_zero' := by
    ext σ
    simp
  map_add' := by
    intro P Q
    ext σ
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, Pi.add_apply,
      BSD_galoisActionE2_apply, map_add, map_sub]
    abel

open Classical in
/-- **The global H¹ term with E[2] coefficients**:
    H¹(G_K, E[2]) := Z¹(G_K, E[2]) ⧸ B¹(G_K, E[2]), an
    explicitly constructed group in the landed model's
    style — no anchor. -/
noncomputable def BSD_H1_E2 : Type :=
  BSD_cocycleSubgroupE2 ⧸ AddMonoidHom.range BSD_coboundaryE2

open Classical in
/-- The H¹ term with E[2] coefficients is an abelian group
    (quotient of the abelian cocycle group by the
    coboundary subgroup). -/
noncomputable instance : AddCommGroup BSD_H1_E2 :=
  inferInstanceAs (AddCommGroup
    (BSD_cocycleSubgroupE2 ⧸ AddMonoidHom.range BSD_coboundaryE2))

open Classical in
/-- **Inclusion of cocycles**: an E[2]-valued cocycle is a
    cocycle of the landed global term, by composing with
    the inclusion E[2] ⊆ E(K̄). The cocycle identity is the
    E[2] identity read in the ambient group, since the
    restricted action coerces to the Galois action. -/
noncomputable def BSD_cocycleInclE2 :
    BSD_cocycleSubgroupE2 →+ BSD_cocycleSubgroup where
  toFun := fun f => ⟨fun σ => (f.1 σ).1, by
    intro σ τ
    have hf := congrArg Subtype.val (f.2 σ τ)
    simpa only [AddSubgroup.coe_add, BSD_galoisActionE2_apply] using hf⟩
  map_zero' := by
    ext σ
    rfl
  map_add' := by
    intro f g
    ext σ
    rfl

open Classical in
/-- The inclusion carries E[2]-coboundaries to landed
    coboundaries, on the nose: both are σ ↦ σP − P. -/
theorem BSD_cocycleInclE2_coboundary (P : BSD_E2) :
    BSD_cocycleInclE2 (BSD_coboundaryE2 P) = BSD_coboundary P.1 := by
  ext σ
  rfl

open Classical in
/-- The range condition for the inclusion to descend to
    the quotients: the range of the E[2] coboundary hom
    maps into the range of the landed one. -/
theorem BSD_incl_range_le :
    AddMonoidHom.range BSD_coboundaryE2 ≤
      (AddMonoidHom.range BSD_coboundary).comap BSD_cocycleInclE2 := by
  intro x hx
  rw [AddMonoidHom.mem_range] at hx
  obtain ⟨P, hP⟩ := hx
  rw [AddSubgroup.mem_comap, ← hP, BSD_cocycleInclE2_coboundary]
  exact AddMonoidHom.mem_range.mpr ⟨P.1, rfl⟩

open Classical in
/-- **The inclusion on H¹**: H¹(G_K, E[2]) maps to the
    landed global term `BSD_H1_model`, induced by
    `BSD_cocycleInclE2` via `QuotientAddGroup.map` and the
    range condition above. The E[2]-classes of this stage
    are genuine classes of the landed model, not a parallel
    construction. -/
noncomputable def BSD_H1_inclE2 : BSD_H1_E2 →+ BSD_H1_model :=
  QuotientAddGroup.map (AddMonoidHom.range BSD_coboundaryE2)
    (AddMonoidHom.range BSD_coboundary)
    BSD_cocycleInclE2 BSD_incl_range_le

-- ============================================================
-- §C. The local terms at a subgroup D ≤ G_K, and restriction
-- ============================================================

open Classical in
/-- **The local 1-cocycles** Z¹(D, E[2]) for a subgroup
    `D ≤ G_K`: the landed §7 construction with coefficients
    in E[2]. With `D = BSD_decompGroup 𝔓` this is the local
    term at the place 𝔓. -/
noncomputable def BSD_cocycleSubgroupOfE2
    (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43)) :
    AddSubgroup (D → BSD_E2) where
  carrier := { f | ∀ σ τ : D, f (σ * τ) = f σ + BSD_galoisActionE2 σ.1 (f τ) }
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
/-- **The local 1-coboundary hom** for E[2] coefficients:
    a point P of E[2] maps to the D-cocycle σ ↦ σP − P. -/
noncomputable def BSD_coboundaryOfE2
    (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43)) :
    BSD_E2 →+ BSD_cocycleSubgroupOfE2 D where
  toFun := fun P => ⟨fun σ => BSD_galoisActionE2 σ.1 P - P, by
    intro σ τ
    simp only [Subgroup.coe_mul, map_sub, BSD_galoisActionE2_mul]
    abel⟩
  map_zero' := by
    ext σ
    simp
  map_add' := by
    intro P Q
    ext σ
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, Pi.add_apply,
      BSD_galoisActionE2_apply, map_add, map_sub]
    abel

open Classical in
/-- The local coboundary, read in the ambient point group. -/
theorem BSD_coboundaryOfE2_apply
    (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43)) (P : BSD_E2)
    (σ : D) :
    ((BSD_coboundaryOfE2 D P).1 σ).1 =
      BSD_galoisAction σ.1 P.1 - P.1 :=
  rfl

open Classical in
/-- **The local H¹ term with E[2] coefficients** at a
    subgroup `D ≤ G_K`: Z¹(D, E[2]) ⧸ B¹(D, E[2]). -/
noncomputable def BSD_H1_localE2
    (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43)) : Type :=
  BSD_cocycleSubgroupOfE2 D ⧸ AddMonoidHom.range (BSD_coboundaryOfE2 D)

open Classical in
/-- The local H¹ term with E[2] coefficients is an abelian
    group. -/
noncomputable instance (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43)) :
    AddCommGroup (BSD_H1_localE2 D) :=
  inferInstanceAs (AddCommGroup (BSD_cocycleSubgroupOfE2 D ⧸
    AddMonoidHom.range (BSD_coboundaryOfE2 D)))

open Classical in
/-- **Restriction of E[2]-cocycles** to a subgroup `D`:
    the landed §8 construction with E[2] coefficients. -/
noncomputable def BSD_restrictCocycleE2
    (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43)) :
    BSD_cocycleSubgroupE2 →+ BSD_cocycleSubgroupOfE2 D where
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

open Classical in
/-- The restricted cocycle, read in the ambient point
    group, is the global cocycle at the same automorphism. -/
theorem BSD_restrictCocycleE2_apply
    (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43))
    (f : BSD_cocycleSubgroupE2) (σ : D) :
    ((BSD_restrictCocycleE2 D f).1 σ).1 = (f.1 σ.1).1 :=
  rfl

open Classical in
/-- Restriction carries E[2]-coboundaries to local
    E[2]-coboundaries, on the nose. -/
theorem BSD_restrictCocycleE2_coboundary
    (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43)) (P : BSD_E2) :
    BSD_restrictCocycleE2 D (BSD_coboundaryE2 P) =
      BSD_coboundaryOfE2 D P := by
  ext σ
  rfl

open Classical in
/-- The range condition for restriction of E[2]-classes
    to descend to the quotients. -/
theorem BSD_restrict_range_le_E2
    (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43)) :
    AddMonoidHom.range BSD_coboundaryE2 ≤
      (AddMonoidHom.range (BSD_coboundaryOfE2 D)).comap
        (BSD_restrictCocycleE2 D) := by
  intro x hx
  rw [AddMonoidHom.mem_range] at hx
  obtain ⟨P, hP⟩ := hx
  rw [AddSubgroup.mem_comap, ← hP, BSD_restrictCocycleE2_coboundary]
  exact AddMonoidHom.mem_range.mpr ⟨P, rfl⟩

open Classical in
/-- **The restriction map on H¹ with E[2] coefficients**:
    H¹(G_K, E[2]) → H¹(D, E[2]), induced by
    `BSD_restrictCocycleE2` via `QuotientAddGroup.map`.
    With `D = BSD_decompGroup 𝔓` this is localization at
    the place 𝔓, in the model. -/
noncomputable def BSD_restrictionE2
    (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43)) :
    BSD_H1_E2 →+ BSD_H1_localE2 D :=
  QuotientAddGroup.map (AddMonoidHom.range BSD_coboundaryE2)
    (AddMonoidHom.range (BSD_coboundaryOfE2 D))
    (BSD_restrictCocycleE2 D) (BSD_restrict_range_le_E2 D)

open Classical in
/-- Restriction of a quotient class is the quotient of the
    restricted cocycle. -/
theorem BSD_restrictionE2_mk'
    (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43))
    (ξ : BSD_cocycleSubgroupE2) :
    BSD_restrictionE2 D (QuotientAddGroup.mk' _ ξ) =
      QuotientAddGroup.mk' _ (BSD_restrictCocycleE2 D ξ) :=
  rfl

-- ============================================================
-- §D. Fixed points, halvings, and the Kummer boundary
-- ============================================================

open Classical in
/-- **The D-fixed points** of E(K̄): the model's local
    point group at a subgroup `D ≤ G_K` — at
    `D = BSD_decompGroup 𝔓`, the model's E(K_𝔓); at
    `D = ⊤`, the model's E(K). A subgroup of the point
    group because the action is by homs. -/
noncomputable def BSD_fixedPoints
    (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43)) :
    AddSubgroup (BSD_E143Points BSD_Kbar43) where
  carrier := { P | ∀ σ : D, BSD_galoisAction σ.1 P = P }
  zero_mem' := by
    intro σ
    exact map_zero _
  add_mem' := by
    intro P Q hP hQ σ
    simp only [Set.mem_setOf_eq] at hP hQ
    rw [map_add, hP σ, hQ σ]
  neg_mem' := by
    intro P hP σ
    simp only [Set.mem_setOf_eq] at hP
    rw [map_neg, hP σ]

open Classical in
/-- Membership in the fixed points is the fixed-point
    condition. -/
theorem BSD_mem_fixedPoints
    {D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43)}
    {P : BSD_E143Points BSD_Kbar43} :
    P ∈ BSD_fixedPoints D ↔
      ∀ σ : D, BSD_galoisAction σ.1 P = P :=
  Iff.rfl

open Classical in
/-- Doubling distributes over subtraction on the point
    group. -/
theorem BSD_two_smul_sub (a b : BSD_E143Points BSD_Kbar43) :
    2 • (a - b) = 2 • a - 2 • b := by
  simp only [two_nsmul]
  abel

open Classical in
/-- Doubling distributes over addition on the point
    group. -/
theorem BSD_two_smul_add (a b : BSD_E143Points BSD_Kbar43) :
    2 • (a + b) = 2 • a + 2 • b := by
  simp only [two_nsmul]
  abel

open Classical in
/-- Doubling a coboundary value: the doubling of
    σQ − Q is σ(2Q) − 2Q. -/
theorem BSD_two_smul_galois_sub
    (σ : BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43)
    (Q : BSD_E143Points BSD_Kbar43) :
    2 • (BSD_galoisAction σ Q - Q) =
      BSD_galoisAction σ (2 • Q) - 2 • Q := by
  rw [BSD_two_smul_sub, ← map_nsmul]

open Classical in
/-- **A chosen halving**: for a point in the range of
    doubling, a chosen point Q with 2 • Q = P (classical
    choice; the Kummer class below is independent of the
    choice, since two halvings differ by an E[2] point and
    the cocycles differ by its coboundary — the content of
    `BSD_kummerCocycle_add_sub_mem` and of the
    two-halvings step in `BSD_restrictionE2_kummerClass`). -/
noncomputable def BSD_halving (P : AddMonoidHom.range BSD_twoHom) :
    BSD_E143Points BSD_Kbar43 :=
  Classical.choose (AddMonoidHom.mem_range.mp P.2)

open Classical in
/-- The chosen halving halves its point. -/
theorem BSD_two_smul_halving (P : AddMonoidHom.range BSD_twoHom) :
    2 • BSD_halving P = P.1 := by
  have h := Classical.choose_spec (AddMonoidHom.mem_range.mp P.2)
  exact h

open Classical in
/-- **The Kummer domain at `D`**: the D-fixed points of
    E(K̄) that admit a halving in E(K̄). The Kummer map is
    defined on this intrinsic domain; that every D-fixed
    point admits a halving (surjectivity of [2] on
    E(K̄)-points) is NOT asserted in this stage. -/
noncomputable def BSD_kummerDomain
    (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43)) :
    AddSubgroup (BSD_E143Points BSD_Kbar43) :=
  BSD_fixedPoints D ⊓ AddMonoidHom.range BSD_twoHom

open Classical in
/-- Membership in the Kummer domain: fixed, and halvable. -/
theorem BSD_mem_kummerDomain
    {D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43)}
    {P : BSD_E143Points BSD_Kbar43} :
    P ∈ BSD_kummerDomain D ↔
      (∀ σ : D, BSD_galoisAction σ.1 P = P) ∧ (∃ Q, 2 • Q = P) := by
  constructor
  · intro h
    rw [BSD_kummerDomain, AddSubgroup.mem_inf] at h
    refine ⟨BSD_mem_fixedPoints.mp h.1, ?_⟩
    obtain ⟨Q, hQ⟩ := AddMonoidHom.mem_range.mp h.2
    exact ⟨Q, hQ⟩
  · intro h
    rw [BSD_kummerDomain, AddSubgroup.mem_inf]
    refine ⟨BSD_mem_fixedPoints.mpr h.1, AddMonoidHom.mem_range.mpr ?_⟩
    obtain ⟨Q, hQ⟩ := h.2
    exact ⟨Q, hQ⟩

open Classical in
/-- The chosen halving of a Kummer-domain point. -/
noncomputable def BSD_kummerHalving
    (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43))
    (P : BSD_kummerDomain D) :
    BSD_E143Points BSD_Kbar43 :=
  BSD_halving ⟨P.1, (AddSubgroup.mem_inf.mp P.2).2⟩

open Classical in
/-- The chosen Kummer halving halves its point. -/
theorem BSD_two_smul_kummerHalving
    (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43))
    (P : BSD_kummerDomain D) :
    2 • BSD_kummerHalving D P = P.1 :=
  BSD_two_smul_halving _

open Classical in
/-- **The Kummer cocycle from a chosen halving**: for a
    D-fixed point P and a halving Q (2 • Q = P), the
    D-cocycle with E[2] coefficients σ ↦ σQ − Q. Its
    values lie in E[2] because 2 • (σQ − Q) = σP − P = 0,
    and it satisfies the cocycle identity by the action
    laws — the standard Kummer computation, in the model. -/
noncomputable def BSD_kummerCocycleOf
    (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43))
    (P : BSD_E143Points BSD_Kbar43)
    (hP : ∀ σ : D, BSD_galoisAction σ.1 P = P)
    (Q : BSD_E143Points BSD_Kbar43) (hQ : 2 • Q = P) :
    BSD_cocycleSubgroupOfE2 D :=
  ⟨fun σ => ⟨BSD_galoisAction σ.1 Q - Q, by
      rw [BSD_mem_E2, BSD_two_smul_galois_sub, hQ, hP σ]
      exact sub_self P⟩, by
    intro σ τ
    apply Subtype.ext
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, BSD_galoisActionE2_apply,
      Subgroup.coe_mul, map_sub, ← BSD_galoisAction_mul]
    abel⟩

open Classical in
/-- The Kummer cocycle from a halving, read in the ambient
    point group. -/
theorem BSD_kummerCocycleOf_apply
    (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43))
    (P : BSD_E143Points BSD_Kbar43)
    (hP : ∀ σ : D, BSD_galoisAction σ.1 P = P)
    (Q : BSD_E143Points BSD_Kbar43) (hQ : 2 • Q = P) (σ : D) :
    ((BSD_kummerCocycleOf D P hP Q hQ).1 σ).1 =
      BSD_galoisAction σ.1 Q - Q :=
  rfl

open Classical in
/-- **The Kummer cocycle** of a Kummer-domain point, from
    its chosen halving. -/
noncomputable def BSD_kummerCocycle
    (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43))
    (P : BSD_kummerDomain D) :
    BSD_cocycleSubgroupOfE2 D :=
  BSD_kummerCocycleOf D P.1
    (BSD_mem_fixedPoints.mp (AddSubgroup.mem_inf.mp P.2).1)
    (BSD_kummerHalving D P) (BSD_two_smul_kummerHalving D P)

open Classical in
/-- The Kummer cocycle, read in the ambient point group. -/
theorem BSD_kummerCocycle_apply
    (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43))
    (P : BSD_kummerDomain D) (σ : D) :
    ((BSD_kummerCocycle D P).1 σ).1 =
      BSD_galoisAction σ.1 (BSD_kummerHalving D P) -
        BSD_kummerHalving D P :=
  rfl

open Classical in
/-- The Kummer cocycle at 0 is a coboundary: it is the
    coboundary of the chosen halving of 0, which is an
    E[2] point. -/
theorem BSD_kummerCocycle_zero_mem
    (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43)) :
    BSD_kummerCocycle D 0 ∈
      AddMonoidHom.range (BSD_coboundaryOfE2 D) := by
  refine ⟨⟨BSD_kummerHalving D 0, by
    rw [BSD_mem_E2]
    have h := BSD_two_smul_kummerHalving D (0 : BSD_kummerDomain D)
    simpa using h⟩, ?_⟩
  ext σ
  simp only [BSD_coboundaryOfE2_apply, BSD_kummerCocycle_apply]

open Classical in
/-- The Kummer cocycle of a sum differs from the sum of
    the Kummer cocycles by a coboundary: the coboundary
    of the difference of the chosen halvings, which is
    an E[2] point since both halve the same point. -/
theorem BSD_kummerCocycle_add_sub_mem
    (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43))
    (P P' : BSD_kummerDomain D) :
    BSD_kummerCocycle D (P + P') -
        (BSD_kummerCocycle D P + BSD_kummerCocycle D P') ∈
      AddMonoidHom.range (BSD_coboundaryOfE2 D) := by
  refine ⟨⟨BSD_kummerHalving D (P + P') -
      (BSD_kummerHalving D P + BSD_kummerHalving D P'), by
    rw [BSD_mem_E2, BSD_two_smul_sub, BSD_two_smul_add,
      BSD_two_smul_kummerHalving D (P + P'),
      BSD_two_smul_kummerHalving D P,
      BSD_two_smul_kummerHalving D P', AddSubgroup.coe_add]
    exact sub_self _⟩, ?_⟩
  ext σ
  simp only [BSD_coboundaryOfE2_apply, AddSubgroup.coe_sub, AddSubgroup.coe_add,
    Pi.sub_apply, Pi.add_apply, BSD_kummerCocycle_apply, map_sub, map_add]
  abel

open Classical in
/-- **The Kummer class at `D`**: a Kummer-domain point
    maps to H¹(D, E[2]) by the class of its Kummer
    cocycle. This is the Kummer map, carried as a plain
    function: `BSD_kummerClass_zero` and
    `BSD_kummerClass_add` prove it is a homomorphism.
    (The bundled `AddMonoidHom` term is NOT constructed:
    at this pin, elaborating any `AddMonoidHom`-typed
    term into these H¹ quotient types — structure
    literal, `AddMonoidHom.mk'`, or `map_add` with the
    hom left implicit — blows the elaborator heartbeat
    budget at `whnf`/typeclass synthesis; three
    constructions were attempted and timed out. The
    unbundled class assignment with its proved laws
    carries the same content; the local condition of §E
    is the subgroup it generates.) -/
noncomputable def BSD_kummerClass
    (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43))
    (P : BSD_kummerDomain D) : BSD_H1_localE2 D :=
  QuotientAddGroup.mk' _ (BSD_kummerCocycle D P)

open Classical in
/-- The Kummer class of 0 is 0. -/
theorem BSD_kummerClass_zero
    (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43)) :
    BSD_kummerClass D 0 = 0 := by
  show QuotientAddGroup.mk' _ (BSD_kummerCocycle D 0) = 0
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact BSD_kummerCocycle_zero_mem D

open Classical in
/-- The Kummer class of a sum is the sum of the Kummer
    classes: the class assignment is additive. -/
theorem BSD_kummerClass_add
    (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43))
    (P P' : BSD_kummerDomain D) :
    BSD_kummerClass D (P + P') =
      BSD_kummerClass D P + BSD_kummerClass D P' := by
  show QuotientAddGroup.mk' _ (BSD_kummerCocycle D (P + P')) =
    QuotientAddGroup.mk' _ (BSD_kummerCocycle D P) +
      QuotientAddGroup.mk' _ (BSD_kummerCocycle D P')
  calc QuotientAddGroup.mk' _ (BSD_kummerCocycle D (P + P'))
      = QuotientAddGroup.mk' _
          (BSD_kummerCocycle D P + BSD_kummerCocycle D P') :=
        QuotientAddGroup.eq_iff_sub_mem.mpr
          (BSD_kummerCocycle_add_sub_mem D P P')
    _ = QuotientAddGroup.mk' _ (BSD_kummerCocycle D P) +
          QuotientAddGroup.mk' _ (BSD_kummerCocycle D P') :=
        map_add (QuotientAddGroup.mk'
          (AddMonoidHom.range (BSD_coboundaryOfE2 D))) _ _

open Classical in
/-- The global coboundary, read in the ambient point
    group. -/
theorem BSD_coboundaryE2_apply (P : BSD_E2)
    (σ : BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43) :
    ((BSD_coboundaryE2 P).1 σ).1 = BSD_galoisAction σ P.1 - P.1 :=
  rfl

open Classical in
/-- **The global Kummer cocycle from a chosen halving**:
    for a G_K-fixed point P and a halving Q, the global
    cocycle with E[2] coefficients σ ↦ σQ − Q — the §D
    construction at the whole group, landing in the
    global cocycle group of §B. -/
noncomputable def BSD_kummerCocycleOfGlobal
    (P : BSD_E143Points BSD_Kbar43)
    (hP : ∀ σ : BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43,
      BSD_galoisAction σ P = P)
    (Q : BSD_E143Points BSD_Kbar43) (hQ : 2 • Q = P) :
    BSD_cocycleSubgroupE2 :=
  ⟨fun σ => ⟨BSD_galoisAction σ Q - Q, by
      rw [BSD_mem_E2, BSD_two_smul_galois_sub, hQ, hP σ]
      exact sub_self P⟩, by
    intro σ τ
    apply Subtype.ext
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, BSD_galoisActionE2_apply,
      map_sub, ← BSD_galoisAction_mul]
    abel⟩

open Classical in
/-- **The global Kummer cocycle** of a global Kummer-domain
    point, from its chosen halving. -/
noncomputable def BSD_kummerCocycleGlobal (P : BSD_kummerDomain ⊤) :
    BSD_cocycleSubgroupE2 :=
  BSD_kummerCocycleOfGlobal P.1
    (fun σ => BSD_mem_fixedPoints.mp
      (AddSubgroup.mem_inf.mp P.2).1 ⟨σ, Subgroup.mem_top σ⟩)
    (BSD_kummerHalving ⊤ P) (BSD_two_smul_kummerHalving ⊤ P)

open Classical in
/-- The global Kummer cocycle, read in the ambient point
    group. -/
theorem BSD_kummerCocycleGlobal_apply (P : BSD_kummerDomain ⊤)
    (σ : BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43) :
    ((BSD_kummerCocycleGlobal P).1 σ).1 =
      BSD_galoisAction σ (BSD_kummerHalving ⊤ P) -
        BSD_kummerHalving ⊤ P :=
  rfl

open Classical in
/-- The global Kummer cocycle at 0 is a coboundary: it
    is the coboundary of the chosen halving of 0. -/
theorem BSD_kummerCocycleGlobal_zero_mem :
    BSD_kummerCocycleGlobal 0 ∈
      AddMonoidHom.range BSD_coboundaryE2 := by
  refine ⟨⟨BSD_kummerHalving ⊤ 0, by
    rw [BSD_mem_E2]
    have h := BSD_two_smul_kummerHalving ⊤ (0 : BSD_kummerDomain ⊤)
    simpa using h⟩, ?_⟩
  ext σ
  simp only [BSD_coboundaryE2_apply, BSD_kummerCocycleGlobal_apply]

open Classical in
/-- The global Kummer cocycle of a sum differs from the
    sum of the cocycles by a coboundary, as in
    `BSD_kummerCocycle_add_sub_mem`. -/
theorem BSD_kummerCocycleGlobal_add_sub_mem
    (P P' : BSD_kummerDomain ⊤) :
    BSD_kummerCocycleGlobal (P + P') -
        (BSD_kummerCocycleGlobal P + BSD_kummerCocycleGlobal P') ∈
      AddMonoidHom.range BSD_coboundaryE2 := by
  refine ⟨⟨BSD_kummerHalving ⊤ (P + P') -
      (BSD_kummerHalving ⊤ P + BSD_kummerHalving ⊤ P'), by
    rw [BSD_mem_E2, BSD_two_smul_sub, BSD_two_smul_add,
      BSD_two_smul_kummerHalving ⊤ (P + P'),
      BSD_two_smul_kummerHalving ⊤ P,
      BSD_two_smul_kummerHalving ⊤ P', AddSubgroup.coe_add]
    exact sub_self _⟩, ?_⟩
  ext σ
  simp only [BSD_coboundaryE2_apply, AddSubgroup.coe_sub, AddSubgroup.coe_add,
    Pi.sub_apply, Pi.add_apply, BSD_kummerCocycleGlobal_apply, map_sub, map_add]
  abel

open Classical in
/-- **The global Kummer class**: a global Kummer-domain
    point (a model E(K)-point that admits a halving) maps
    to H¹(G_K, E[2]) by the class of its global Kummer
    cocycle. The global Kummer map, carried as a plain
    function for the reason recorded at `BSD_kummerClass`;
    `BSD_kummerClassGlobal_zero` and
    `BSD_kummerClassGlobal_add` prove it is a
    homomorphism. -/
noncomputable def BSD_kummerClassGlobal (P : BSD_kummerDomain ⊤) :
    BSD_H1_E2 :=
  QuotientAddGroup.mk' _ (BSD_kummerCocycleGlobal P)

open Classical in
/-- The global Kummer class of 0 is 0. -/
theorem BSD_kummerClassGlobal_zero :
    BSD_kummerClassGlobal 0 = 0 := by
  show QuotientAddGroup.mk' _ (BSD_kummerCocycleGlobal 0) = 0
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact BSD_kummerCocycleGlobal_zero_mem

open Classical in
/-- The global Kummer class of a sum is the sum of the
    global Kummer classes. -/
theorem BSD_kummerClassGlobal_add (P P' : BSD_kummerDomain ⊤) :
    BSD_kummerClassGlobal (P + P') =
      BSD_kummerClassGlobal P + BSD_kummerClassGlobal P' := by
  show QuotientAddGroup.mk' _ (BSD_kummerCocycleGlobal (P + P')) =
    QuotientAddGroup.mk' _ (BSD_kummerCocycleGlobal P) +
      QuotientAddGroup.mk' _ (BSD_kummerCocycleGlobal P')
  calc QuotientAddGroup.mk' _ (BSD_kummerCocycleGlobal (P + P'))
      = QuotientAddGroup.mk' _
          (BSD_kummerCocycleGlobal P + BSD_kummerCocycleGlobal P') :=
        QuotientAddGroup.eq_iff_sub_mem.mpr
          (BSD_kummerCocycleGlobal_add_sub_mem P P')
    _ = QuotientAddGroup.mk' _ (BSD_kummerCocycleGlobal P) +
          QuotientAddGroup.mk' _ (BSD_kummerCocycleGlobal P') :=
        map_add (QuotientAddGroup.mk'
          (AddMonoidHom.range BSD_coboundaryE2)) _ _

-- ============================================================
-- §E. The local conditions and the 2-Selmer group
-- ============================================================

open Classical in
/-- **The local condition at `D`**: the subgroup of the
    local H¹ term H¹(D, E[2]) generated by the Kummer
    classes at `D`. Since the class assignment is
    additive (`BSD_kummerClass_add`) and sends 0 to 0,
    this is the image of the Kummer map at `D`. At
    `D = BSD_decompGroup 𝔓` this is the Selmer condition
    at the place 𝔓, in the model: the classes that come
    from local points. -/
noncomputable def BSD_localCond
    (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43)) :
    AddSubgroup (BSD_H1_localE2 D) :=
  AddSubgroup.closure (Set.range (BSD_kummerClass D))

open Classical in
/-- Every Kummer class at `D` satisfies the local
    condition at `D`. -/
theorem BSD_kummerClass_mem_localCond
    (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43))
    (P : BSD_kummerDomain D) :
    BSD_kummerClass D P ∈ BSD_localCond D :=
  AddSubgroup.subset_closure ⟨P, rfl⟩

open Classical in
/-- **The 2-Selmer group of E/K, DEFINED**: the subgroup
    of H¹(G_K, E[2]) of classes whose restriction to the
    decomposition group at every finite place of K lies
    in the local condition at that place — the classical
    Sel⁽²⁾(E/K), as an explicitly defined subgroup of the
    model's global H¹ term. No finiteness is claimed for
    it in this stage. -/
noncomputable def BSD_Selmer2 : AddSubgroup BSD_H1_E2 :=
  ⨅ 𝔓 : BSD_PlaceK, (BSD_localCond (BSD_decompGroup 𝔓.1)).comap
    (BSD_restrictionE2 (BSD_decompGroup 𝔓.1))

open Classical in
/-- **Membership characterization of the Selmer group**:
    a global E[2]-class lies in Sel⁽²⁾(E/K) if and only if
    its localization at every finite place lies in the
    local condition there — the property any consumer of
    `BSD_Selmer2` uses. -/
theorem BSD_mem_selmer2_iff (x : BSD_H1_E2) :
    x ∈ BSD_Selmer2 ↔ ∀ 𝔓 : BSD_PlaceK,
      BSD_restrictionE2 (BSD_decompGroup 𝔓.1) x ∈
        BSD_localCond (BSD_decompGroup 𝔓.1) := by
  simp only [BSD_Selmer2, AddSubgroup.mem_iInf, AddSubgroup.mem_comap]

open Classical in
/-- The restricted global Kummer cocycle and the local
    Kummer cocycle of the same point differ by a
    coboundary: the coboundary of the difference of the
    two chosen halvings (an E[2] point, since both halve
    the same point). The computational core of
    `BSD_restrictionE2_kummerClass`. -/
theorem BSD_restrict_kummerCocycleGlobal_sub_mem
    (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43))
    (P : BSD_kummerDomain ⊤) (P_D : BSD_kummerDomain D)
    (hPD : P_D.1 = P.1) :
    BSD_restrictCocycleE2 D (BSD_kummerCocycleGlobal P) -
        BSD_kummerCocycle D P_D ∈
      AddMonoidHom.range (BSD_coboundaryOfE2 D) := by
  refine ⟨⟨BSD_kummerHalving ⊤ P - BSD_kummerHalving D P_D, by
    rw [BSD_mem_E2, BSD_two_smul_sub, BSD_two_smul_kummerHalving,
      BSD_two_smul_kummerHalving, hPD]
    exact sub_self _⟩, ?_⟩
  ext σ
  simp only [BSD_coboundaryOfE2_apply, AddSubgroup.coe_sub, Pi.sub_apply,
    BSD_restrictCocycleE2_apply, BSD_kummerCocycleGlobal_apply,
    BSD_kummerCocycle_apply, map_sub]
  abel

open Classical in
/-- A global Kummer-domain point, read in the Kummer
    domain at `D`: D-fixedness follows from ⊤-fixedness,
    and the halving range membership is unchanged. -/
noncomputable def BSD_kummerDomain_of_global
    (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43))
    (P : BSD_kummerDomain ⊤) : BSD_kummerDomain D :=
  ⟨P.1, AddSubgroup.mem_inf.mpr
    ⟨BSD_mem_fixedPoints.mpr
      (fun σ => BSD_mem_fixedPoints.mp
        (AddSubgroup.mem_inf.mp P.2).1 ⟨σ.1, Subgroup.mem_top σ.1⟩),
      (AddSubgroup.mem_inf.mp P.2).2⟩⟩

open Classical in
/-- The underlying point of `BSD_kummerDomain_of_global`
    is the point itself. -/
theorem BSD_kummerDomain_of_global_val
    (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43))
    (P : BSD_kummerDomain ⊤) :
    (BSD_kummerDomain_of_global D P).1 = P.1 :=
  rfl

open Classical in
/-- **Restriction is compatible with the Kummer class
    assignment**: localizing a global Kummer class at `D`
    satisfies the local condition at `D`. In fact it is
    the Kummer class of the same point read in the Kummer
    domain at `D`, by
    `BSD_restrict_kummerCocycleGlobal_sub_mem`. -/
theorem BSD_restrictionE2_mk'_kummerCocycleGlobal
    (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43))
    (P : BSD_kummerDomain ⊤) :
    BSD_restrictionE2 D
        (QuotientAddGroup.mk' _ (BSD_kummerCocycleGlobal P)) =
      QuotientAddGroup.mk' _
        (BSD_kummerCocycle D (BSD_kummerDomain_of_global D P)) := by
  rw [BSD_restrictionE2_mk']
  exact QuotientAddGroup.eq_iff_sub_mem.mpr
    (BSD_restrict_kummerCocycleGlobal_sub_mem D P
      (BSD_kummerDomain_of_global D P)
      (BSD_kummerDomain_of_global_val D P))

open Classical in
theorem BSD_restrictionE2_kummerClassGlobal_eq
    (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43))
    (P : BSD_kummerDomain ⊤) :
    BSD_restrictionE2 D (BSD_kummerClassGlobal P) =
      BSD_kummerClass D (BSD_kummerDomain_of_global D P) :=
  BSD_restrictionE2_mk'_kummerCocycleGlobal D P

open Classical in
theorem BSD_restrictionE2_kummerClass
    (D : Subgroup (BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43))
    (P : BSD_kummerDomain ⊤) :
    BSD_restrictionE2 D (BSD_kummerClassGlobal P) ∈
      BSD_localCond D := by
  rw [BSD_restrictionE2_kummerClassGlobal_eq]
  exact BSD_kummerClass_mem_localCond D (BSD_kummerDomain_of_global D P)

open Classical in
/-- **Every global Kummer class lies in the Selmer
    group**: a global Kummer class localizes at every
    place into the local condition there, by
    `BSD_restrictionE2_kummerClass`. The Kummer classes
    therefore land in Sel⁽²⁾(E/K) — the left half of the
    descent exact sequence, in the model. -/
theorem BSD_kummerClassGlobal_mem_selmer2
    (P : BSD_kummerDomain ⊤) :
    BSD_kummerClassGlobal P ∈ BSD_Selmer2 := by
  rw [BSD_mem_selmer2_iff]
  exact fun 𝔓 => BSD_restrictionE2_kummerClass _ P

end Towers.BSD
