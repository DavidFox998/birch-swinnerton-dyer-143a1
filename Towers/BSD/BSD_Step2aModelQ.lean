import Towers.BSD.BSD_KolyvaginGrounding

/-!
# BSD_Step2aModelQ — B-ANTECEDENT bricks B-D1 + B-D2:
the ℚ-side E[2] model, Kummer layer and 2-Selmer group
(mirror-port of `BSD_HMW_Step2a_Model` §§A–E)

Bricks B-D1 and B-D2 of the B-ANTECEDENT programme
(`SCOPING-B-ANTECEDENT-2026-12-20.md` §7), each fired by
David Fox's word 2026-12-20 (B-D2 appended under its own
fire). The ℚ-side instance of the K-side Step2a model's
E[2] layer, mirror-ported onto the ℚ-side sections the
A-PORT landed in `BSD_KolyvaginGrounding` §10, at this
tree's pin (Mathlib v4.36.0). The template is
build-head's `BSD_HMW_Step2a_Model.lean` (907 lines,
sha256 e5614928e0ec3d7d58910916b738f21ecac31126f0934c17
8efd9de5f2647379), §§A–E — the file's own section
letters; the bricks' declaration lists in the scoping
are what govern, and they name the local E[2] terms and
restriction of the file's §C alongside §§A–B (B-D1),
and the file's Kummer and Selmer sections after line
401 (B-D2).

## What B-D1 builds (§§A–C)

* `BSD_E2_Q`: E[2], the 2-torsion subgroup of E(ℚ̄), as
  the kernel of multiplication-by-2 (`BSD_twoHom_Q`),
  with the §10 Galois action restricted to it
  (`BSD_galoisActionE2_Q`).
* `BSD_H1_E2_Q`: H¹(G_ℚ, E[2]) := Z¹ ⧸ B¹ in the model,
  with the inclusion into the landed `BSD_H1_model_Q`
  (`BSD_H1_inclE2_Q`) — the E[2]-classes are genuine
  classes of the landed global term, and the inclusion
  is computed on representatives
  (`BSD_H1_inclE2_Q_mk'`).
* At each subgroup `D ≤ G_ℚ`: the local term
  `BSD_H1_localE2_Q D` and the restriction map
  `BSD_restrictionE2_Q D`, computed on representatives
  (`BSD_restrictionE2_Q_mk'`).

## What B-D2 builds (§§D–E)

* `BSD_kummerDomain_Q`: the intrinsic Kummer domain at
  `D` — the D-fixed points of E(ℚ̄) that admit a
  halving. That every D-fixed point admits a halving is
  NOT asserted in this stage (the halving assertion is
  B-L1's, not this brick's).
* The Kummer boundary: `BSD_kummerClass_Q` at each `D`
  and `BSD_kummerClassGlobal_Q`, carried as plain
  functions with proved zero/add laws, exactly as the
  template carries them — no bundled `AddMonoidHom`
  term is constructed (the template's recorded design,
  kept).
* `BSD_localCond_Q D`: the local condition at `D`;
  `BSD_Selmer2_Q`: the 2-Selmer group, DEFINED as a
  subgroup of `BSD_H1_E2_Q`, with its membership
  characterization `BSD_mem_selmer2_iff_Q`.
* `BSD_kummer_range_le_selmer2_Q`: the Kummer image
  lies in the Selmer group — the easy inclusion only.

## What these bricks do NOT do

Definition bricks, content-free by design: no Sel²
computation, no dimension claim, no Sel² = Kummer image
(only the easy inclusion above), no antecedent claim,
no halving-surjectivity assertion.

## Honesty lines

Every B-ANTECEDENT conclusion is model-internal until
B-I1 (the G3 identification — open, unscoped) lands.
Finiteness stays conditional at the K12 socket.
Ш[2^∞] = 0 is cashable only when B-ANTECEDENT completes
behind C-DEFLEMMA.
-/

namespace Towers.BSD

-- ============================================================
-- §A. The coefficient object E[2] and its Galois action
-- ============================================================

open Classical in
/-- Multiplication by 2 on E(ℚ̄), as a hom of the point
    group. The coefficient object E[2] is its kernel. -/
noncomputable def BSD_twoHom_Q :
    BSD_E143Points BSD_KbarQ →+ BSD_E143Points BSD_KbarQ where
  toFun := fun P => 2 • P
  map_zero' := by simp
  map_add' := by
    intro P Q
    simp only [two_nsmul]
    abel

open Classical in
/-- **E[2]**, the 2-torsion of E(ℚ̄): the kernel of
    multiplication-by-2 on the point group. This is the
    coefficient object of the 2-descent, in the form the
    model consumes — a subgroup of the landed point group,
    stable under the Galois action (§A below). -/
noncomputable def BSD_E2_Q : AddSubgroup (BSD_E143Points BSD_KbarQ) :=
  AddMonoidHom.ker BSD_twoHom_Q

open Classical in
/-- Membership in E[2] is the 2-torsion condition. -/
theorem BSD_mem_E2_Q {P : BSD_E143Points BSD_KbarQ} :
    P ∈ BSD_E2_Q ↔ 2 • P = 0 :=
  AddMonoidHom.mem_ker

open Classical in
/-- The Galois action of §10 of the grounding preserves
    E[2]: the action is a hom of the point group, so it
    commutes with multiplication by 2. -/
theorem BSD_galoisAction_mem_E2_Q
    (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)
    {P : BSD_E143Points BSD_KbarQ} (hP : P ∈ BSD_E2_Q) :
    BSD_galoisAction_Q σ P ∈ BSD_E2_Q := by
  rw [BSD_mem_E2_Q] at hP ⊢
  rw [← map_nsmul, hP, map_zero]

open Classical in
/-- The Galois action restricted to E[2]. -/
noncomputable def BSD_galoisActionE2_Q
    (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ) : BSD_E2_Q →+ BSD_E2_Q where
  toFun := fun P => ⟨BSD_galoisAction_Q σ P.1, BSD_galoisAction_mem_E2_Q σ P.2⟩
  map_zero' := by
    apply Subtype.ext
    simp
  map_add' := by
    intro P Q
    apply Subtype.ext
    simp only [AddSubgroup.coe_add]
    exact map_add _ _ _

/-- The restricted action, read in the ambient point group,
    is the Galois action. -/
theorem BSD_galoisActionE2_Q_apply
    (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ) (P : BSD_E2_Q) :
    (BSD_galoisActionE2_Q σ P).1 = BSD_galoisAction_Q σ P.1 :=
  rfl

/-- The restricted action at the identity is the identity. -/
theorem BSD_galoisActionE2_Q_one (P : BSD_E2_Q) :
    BSD_galoisActionE2_Q 1 P = P := by
  apply Subtype.ext
  show BSD_galoisAction_Q 1 P.1 = P.1
  exact BSD_galoisAction_Q_one P.1

/-- The restricted action is a left action, from
    `BSD_galoisAction_Q_mul`. -/
theorem BSD_galoisActionE2_Q_mul
    (σ τ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ) (P : BSD_E2_Q) :
    BSD_galoisActionE2_Q σ (BSD_galoisActionE2_Q τ P) =
      BSD_galoisActionE2_Q (σ * τ) P := by
  apply Subtype.ext
  show BSD_galoisAction_Q σ (BSD_galoisAction_Q τ P.1) =
    BSD_galoisAction_Q (σ * τ) P.1
  exact BSD_galoisAction_Q_mul σ τ P.1

-- ============================================================
-- §B. The global H¹ with E[2] coefficients, and its
-- inclusion into the landed global term
-- ============================================================

open Classical in
/-- **The 1-cocycles** Z¹(G_ℚ, E[2]): functions satisfying
    the inhomogeneous cocycle identity against the
    restricted Galois action — the landed §10 construction
    with coefficients in the finite module E[2]. -/
noncomputable def BSD_cocycleSubgroupE2_Q :
    AddSubgroup ((BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ) → BSD_E2_Q) where
  carrier := { f | ∀ σ τ, f (σ * τ) = f σ + BSD_galoisActionE2_Q σ (f τ) }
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
    same computation as the landed `BSD_coboundary_Q`. -/
noncomputable def BSD_coboundaryE2_Q : BSD_E2_Q →+ BSD_cocycleSubgroupE2_Q where
  toFun := fun P => ⟨fun σ => BSD_galoisActionE2_Q σ P - P, by
    intro σ τ
    simp only [map_sub, BSD_galoisActionE2_Q_mul]
    abel⟩
  map_zero' := by
    ext σ
    simp
  map_add' := by
    intro P Q
    ext σ
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, Pi.add_apply,
      BSD_galoisActionE2_Q_apply, map_add, map_sub]
    abel

open Classical in
/-- **The global H¹ term with E[2] coefficients**:
    H¹(G_ℚ, E[2]) := Z¹(G_ℚ, E[2]) ⧸ B¹(G_ℚ, E[2]), an
    explicitly constructed group in the landed model's
    style — no anchor. -/
noncomputable def BSD_H1_E2_Q : Type :=
  BSD_cocycleSubgroupE2_Q ⧸ AddMonoidHom.range BSD_coboundaryE2_Q

open Classical in
/-- The H¹ term with E[2] coefficients is an abelian group
    (quotient of the abelian cocycle group by the
    coboundary subgroup). -/
noncomputable instance : AddCommGroup BSD_H1_E2_Q :=
  inferInstanceAs (AddCommGroup
    (BSD_cocycleSubgroupE2_Q ⧸ AddMonoidHom.range BSD_coboundaryE2_Q))

/-- **Inclusion of cocycles**: an E[2]-valued cocycle is a
    cocycle of the landed global term, by composing with
    the inclusion E[2] ⊆ E(ℚ̄). The cocycle identity is the
    E[2] identity read in the ambient group, since the
    restricted action coerces to the Galois action. -/
noncomputable def BSD_cocycleInclE2_Q :
    BSD_cocycleSubgroupE2_Q →+ BSD_cocycleSubgroup_Q where
  toFun := fun f => ⟨fun σ => (f.1 σ).1, by
    intro σ τ
    have hf := congrArg Subtype.val (f.2 σ τ)
    simpa only [AddSubgroup.coe_add, BSD_galoisActionE2_Q_apply] using hf⟩
  map_zero' := by
    ext σ
    rfl
  map_add' := by
    intro f g
    ext σ
    rfl

/-- The inclusion carries E[2]-coboundaries to landed
    coboundaries, on the nose: both are σ ↦ σP − P. -/
theorem BSD_cocycleInclE2_Q_coboundary (P : BSD_E2_Q) :
    BSD_cocycleInclE2_Q (BSD_coboundaryE2_Q P) = BSD_coboundary_Q P.1 := by
  ext σ
  rfl

open Classical in
/-- The range condition for the inclusion to descend to
    the quotients: the range of the E[2] coboundary hom
    maps into the range of the landed one. -/
theorem BSD_incl_range_le_E2_Q :
    AddMonoidHom.range BSD_coboundaryE2_Q ≤
      (AddMonoidHom.range BSD_coboundary_Q).comap BSD_cocycleInclE2_Q := by
  intro x hx
  rw [AddMonoidHom.mem_range] at hx
  obtain ⟨P, hP⟩ := hx
  rw [AddSubgroup.mem_comap, ← hP, BSD_cocycleInclE2_Q_coboundary]
  exact AddMonoidHom.mem_range.mpr ⟨P.1, rfl⟩

open Classical in
/-- **The inclusion on H¹**: H¹(G_ℚ, E[2]) maps to the
    landed global term `BSD_H1_model_Q`, induced by
    `BSD_cocycleInclE2_Q` via `QuotientAddGroup.map` and the
    range condition above. The E[2]-classes of this stage
    are genuine classes of the landed model, not a parallel
    construction. -/
noncomputable def BSD_H1_inclE2_Q : BSD_H1_E2_Q →+ BSD_H1_model_Q :=
  QuotientAddGroup.map (AddMonoidHom.range BSD_coboundaryE2_Q)
    (AddMonoidHom.range BSD_coboundary_Q)
    BSD_cocycleInclE2_Q BSD_incl_range_le_E2_Q


open Classical in
/-- Computation of the inclusion on a quotient
    representative: it is the quotient of the included
    cocycle (`QuotientAddGroup.map_mk'` at the definition
    of `BSD_H1_inclE2_Q`, in the form of the landed
    `BSD_restriction_Q_mk'`). The incl half of this
    brick's restriction/incl compatibility. -/
theorem BSD_H1_inclE2_Q_mk' (f : BSD_cocycleSubgroupE2_Q) :
    BSD_H1_inclE2_Q (QuotientAddGroup.mk' _ f) =
      QuotientAddGroup.mk' _ (BSD_cocycleInclE2_Q f) :=
  QuotientAddGroup.map_mk' _ _ _ _ _

-- ============================================================
-- §C. The local terms at a subgroup D ≤ G_ℚ, and restriction
-- ============================================================

open Classical in
/-- **The local 1-cocycles** Z¹(D, E[2]) for a subgroup
    `D ≤ G_ℚ`: the landed §10 local construction with coefficients
    in E[2]. With `D = BSD_decompGroup_Q 𝔮` this is the local
    term at the place 𝔮. -/
noncomputable def BSD_cocycleSubgroupOfE2_Q
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)) :
    AddSubgroup (D → BSD_E2_Q) where
  carrier := { f | ∀ σ τ : D, f (σ * τ) = f σ + BSD_galoisActionE2_Q σ.1 (f τ) }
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
noncomputable def BSD_coboundaryOfE2_Q
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)) :
    BSD_E2_Q →+ BSD_cocycleSubgroupOfE2_Q D where
  toFun := fun P => ⟨fun σ => BSD_galoisActionE2_Q σ.1 P - P, by
    intro σ τ
    simp only [Subgroup.coe_mul, map_sub, BSD_galoisActionE2_Q_mul]
    abel⟩
  map_zero' := by
    ext σ
    simp
  map_add' := by
    intro P Q
    ext σ
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, Pi.add_apply,
      BSD_galoisActionE2_Q_apply, map_add, map_sub]
    abel

open Classical in
/-- The local coboundary, read in the ambient point group. -/
theorem BSD_coboundaryOfE2_Q_apply
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)) (P : BSD_E2_Q)
    (σ : D) :
    ((BSD_coboundaryOfE2_Q D P).1 σ).1 =
      BSD_galoisAction_Q σ.1 P.1 - P.1 :=
  rfl

open Classical in
/-- **The local H¹ term with E[2] coefficients** at a
    subgroup `D ≤ G_ℚ`: Z¹(D, E[2]) ⧸ B¹(D, E[2]). -/
noncomputable def BSD_H1_localE2_Q
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)) : Type :=
  BSD_cocycleSubgroupOfE2_Q D ⧸ AddMonoidHom.range (BSD_coboundaryOfE2_Q D)

open Classical in
/-- The local H¹ term with E[2] coefficients is an abelian
    group. -/
noncomputable instance (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)) :
    AddCommGroup (BSD_H1_localE2_Q D) :=
  inferInstanceAs (AddCommGroup (BSD_cocycleSubgroupOfE2_Q D ⧸
    AddMonoidHom.range (BSD_coboundaryOfE2_Q D)))

open Classical in
/-- **Restriction of E[2]-cocycles** to a subgroup `D`:
    the landed §10 local construction with E[2] coefficients. -/
noncomputable def BSD_restrictCocycleE2_Q
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)) :
    BSD_cocycleSubgroupE2_Q →+ BSD_cocycleSubgroupOfE2_Q D where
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

/-- The restricted cocycle, read in the ambient point
    group, is the global cocycle at the same automorphism. -/
theorem BSD_restrictCocycleE2_Q_apply
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (f : BSD_cocycleSubgroupE2_Q) (σ : D) :
    ((BSD_restrictCocycleE2_Q D f).1 σ).1 = (f.1 σ.1).1 :=
  rfl

/-- Restriction carries E[2]-coboundaries to local
    E[2]-coboundaries, on the nose. -/
theorem BSD_restrictCocycleE2_Q_coboundary
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)) (P : BSD_E2_Q) :
    BSD_restrictCocycleE2_Q D (BSD_coboundaryE2_Q P) =
      BSD_coboundaryOfE2_Q D P := by
  ext σ
  rfl

open Classical in
/-- The range condition for restriction of E[2]-classes
    to descend to the quotients. -/
theorem BSD_restrict_range_le_E2_Q
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)) :
    AddMonoidHom.range BSD_coboundaryE2_Q ≤
      (AddMonoidHom.range (BSD_coboundaryOfE2_Q D)).comap
        (BSD_restrictCocycleE2_Q D) := by
  intro x hx
  rw [AddMonoidHom.mem_range] at hx
  obtain ⟨P, hP⟩ := hx
  rw [AddSubgroup.mem_comap, ← hP, BSD_restrictCocycleE2_Q_coboundary]
  exact AddMonoidHom.mem_range.mpr ⟨P, rfl⟩

open Classical in
/-- **The restriction map on H¹ with E[2] coefficients**:
    H¹(G_ℚ, E[2]) → H¹(D, E[2]), induced by
    `BSD_restrictCocycleE2_Q` via `QuotientAddGroup.map`.
    With `D = BSD_decompGroup_Q 𝔮` this is localization at
    the place 𝔮, in the model. -/
noncomputable def BSD_restrictionE2_Q
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)) :
    BSD_H1_E2_Q →+ BSD_H1_localE2_Q D :=
  QuotientAddGroup.map (AddMonoidHom.range BSD_coboundaryE2_Q)
    (AddMonoidHom.range (BSD_coboundaryOfE2_Q D))
    (BSD_restrictCocycleE2_Q D) (BSD_restrict_range_le_E2_Q D)

open Classical in
/-- Restriction of a quotient class is the quotient of the
    restricted cocycle. -/
theorem BSD_restrictionE2_Q_mk'
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (ξ : BSD_cocycleSubgroupE2_Q) :
    BSD_restrictionE2_Q D (QuotientAddGroup.mk' _ ξ) =
      QuotientAddGroup.mk' _ (BSD_restrictCocycleE2_Q D ξ) :=
  rfl

-- §D. Fixed points, halvings, and the Kummer boundary
-- ============================================================

open Classical in
/-- **The D-fixed points** of E(ℚ̄): the model's local
    point group at a subgroup `D ≤ G_ℚ` — at
    `D = BSD_decompGroup_Q 𝔮`, the model's E(ℚ_𝔮); at
    `D = ⊤`, the model's E(ℚ). A subgroup of the point
    group because the action is by homs. -/
noncomputable def BSD_fixedPoints_Q
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)) :
    AddSubgroup (BSD_E143Points BSD_KbarQ) where
  carrier := { P | ∀ σ : D, BSD_galoisAction_Q σ.1 P = P }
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

/-- Membership in the fixed points is the fixed-point
    condition. -/
theorem BSD_mem_fixedPoints_Q
    {D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)}
    {P : BSD_E143Points BSD_KbarQ} :
    P ∈ BSD_fixedPoints_Q D ↔
      ∀ σ : D, BSD_galoisAction_Q σ.1 P = P :=
  Iff.rfl

open Classical in
/-- Doubling distributes over subtraction on the point
    group. -/
theorem BSD_two_smul_sub_Q (a b : BSD_E143Points BSD_KbarQ) :
    2 • (a - b) = 2 • a - 2 • b := by
  simp only [two_nsmul]
  abel

open Classical in
/-- Doubling distributes over addition on the point
    group. -/
theorem BSD_two_smul_add_Q (a b : BSD_E143Points BSD_KbarQ) :
    2 • (a + b) = 2 • a + 2 • b := by
  simp only [two_nsmul]
  abel

open Classical in
/-- Doubling a coboundary value: the doubling of
    σQ − Q is σ(2Q) − 2Q. -/
theorem BSD_two_smul_galois_sub_Q
    (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)
    (Q : BSD_E143Points BSD_KbarQ) :
    2 • (BSD_galoisAction_Q σ Q - Q) =
      BSD_galoisAction_Q σ (2 • Q) - 2 • Q := by
  rw [BSD_two_smul_sub_Q, ← map_nsmul]

open Classical in
/-- **A chosen halving**: for a point in the range of
    doubling, a chosen point Q with 2 • Q = P (classical
    choice; the Kummer class below is independent of the
    choice, since two halvings differ by an E[2] point and
    the cocycles differ by its coboundary — the content of
    `BSD_kummerCocycle_Q_add_sub_mem` and of the
    two-halvings step in `BSD_restrictionE2_Q_kummerClass_Q`). -/
noncomputable def BSD_halving_Q (P : AddMonoidHom.range BSD_twoHom_Q) :
    BSD_E143Points BSD_KbarQ :=
  Classical.choose (AddMonoidHom.mem_range.mp P.2)

open Classical in
/-- The chosen halving halves its point. -/
theorem BSD_two_smul_halving_Q (P : AddMonoidHom.range BSD_twoHom_Q) :
    2 • BSD_halving_Q P = P.1 := by
  have h := Classical.choose_spec (AddMonoidHom.mem_range.mp P.2)
  exact h

open Classical in
/-- **The Kummer domain at `D`**: the D-fixed points of
    E(ℚ̄) that admit a halving in E(ℚ̄). The Kummer map is
    defined on this intrinsic domain; that every D-fixed
    point admits a halving (surjectivity of [2] on
    E(ℚ̄)-points) is NOT asserted in this stage. -/
noncomputable def BSD_kummerDomain_Q
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)) :
    AddSubgroup (BSD_E143Points BSD_KbarQ) :=
  BSD_fixedPoints_Q D ⊓ AddMonoidHom.range BSD_twoHom_Q

open Classical in
/-- Membership in the Kummer domain: fixed, and halvable. -/
theorem BSD_mem_kummerDomain_Q
    {D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)}
    {P : BSD_E143Points BSD_KbarQ} :
    P ∈ BSD_kummerDomain_Q D ↔
      (∀ σ : D, BSD_galoisAction_Q σ.1 P = P) ∧ (∃ Q, 2 • Q = P) := by
  constructor
  · intro h
    rw [BSD_kummerDomain_Q, AddSubgroup.mem_inf] at h
    refine ⟨BSD_mem_fixedPoints_Q.mp h.1, ?_⟩
    obtain ⟨Q, hQ⟩ := AddMonoidHom.mem_range.mp h.2
    exact ⟨Q, hQ⟩
  · intro h
    rw [BSD_kummerDomain_Q, AddSubgroup.mem_inf]
    refine ⟨BSD_mem_fixedPoints_Q.mpr h.1, AddMonoidHom.mem_range.mpr ?_⟩
    obtain ⟨Q, hQ⟩ := h.2
    exact ⟨Q, hQ⟩

open Classical in
/-- The chosen halving of a Kummer-domain point. -/
noncomputable def BSD_kummerHalving_Q
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (P : BSD_kummerDomain_Q D) :
    BSD_E143Points BSD_KbarQ :=
  BSD_halving_Q ⟨P.1, (AddSubgroup.mem_inf.mp P.2).2⟩

open Classical in
/-- The chosen Kummer halving halves its point. -/
theorem BSD_two_smul_kummerHalving_Q
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (P : BSD_kummerDomain_Q D) :
    2 • BSD_kummerHalving_Q D P = P.1 :=
  BSD_two_smul_halving_Q _

open Classical in
/-- **The Kummer cocycle from a chosen halving**: for a
    D-fixed point P and a halving Q (2 • Q = P), the
    D-cocycle with E[2] coefficients σ ↦ σQ − Q. Its
    values lie in E[2] because 2 • (σQ − Q) = σP − P = 0,
    and it satisfies the cocycle identity by the action
    laws — the standard Kummer computation, in the model. -/
noncomputable def BSD_kummerCocycleOf_Q
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (P : BSD_E143Points BSD_KbarQ)
    (hP : ∀ σ : D, BSD_galoisAction_Q σ.1 P = P)
    (Q : BSD_E143Points BSD_KbarQ) (hQ : 2 • Q = P) :
    BSD_cocycleSubgroupOfE2_Q D :=
  ⟨fun σ => ⟨BSD_galoisAction_Q σ.1 Q - Q, by
      rw [BSD_mem_E2_Q, BSD_two_smul_galois_sub_Q, hQ, hP σ]
      exact sub_self P⟩, by
    intro σ τ
    apply Subtype.ext
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, BSD_galoisActionE2_Q_apply,
      Subgroup.coe_mul, map_sub, ← BSD_galoisAction_Q_mul]
    abel⟩

open Classical in
/-- The Kummer cocycle from a halving, read in the ambient
    point group. -/
theorem BSD_kummerCocycleOf_Q_apply
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (P : BSD_E143Points BSD_KbarQ)
    (hP : ∀ σ : D, BSD_galoisAction_Q σ.1 P = P)
    (Q : BSD_E143Points BSD_KbarQ) (hQ : 2 • Q = P) (σ : D) :
    ((BSD_kummerCocycleOf_Q D P hP Q hQ).1 σ).1 =
      BSD_galoisAction_Q σ.1 Q - Q :=
  rfl

open Classical in
/-- **The Kummer cocycle** of a Kummer-domain point, from
    its chosen halving. -/
noncomputable def BSD_kummerCocycle_Q
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (P : BSD_kummerDomain_Q D) :
    BSD_cocycleSubgroupOfE2_Q D :=
  BSD_kummerCocycleOf_Q D P.1
    (BSD_mem_fixedPoints_Q.mp (AddSubgroup.mem_inf.mp P.2).1)
    (BSD_kummerHalving_Q D P) (BSD_two_smul_kummerHalving_Q D P)

open Classical in
/-- The Kummer cocycle, read in the ambient point group. -/
theorem BSD_kummerCocycle_Q_apply
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (P : BSD_kummerDomain_Q D) (σ : D) :
    ((BSD_kummerCocycle_Q D P).1 σ).1 =
      BSD_galoisAction_Q σ.1 (BSD_kummerHalving_Q D P) -
        BSD_kummerHalving_Q D P :=
  rfl

open Classical in
/-- The Kummer cocycle at 0 is a coboundary: it is the
    coboundary of the chosen halving of 0, which is an
    E[2] point. -/
theorem BSD_kummerCocycle_Q_zero_mem
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)) :
    BSD_kummerCocycle_Q D 0 ∈
      AddMonoidHom.range (BSD_coboundaryOfE2_Q D) := by
  refine ⟨⟨BSD_kummerHalving_Q D 0, by
    rw [BSD_mem_E2_Q]
    have h := BSD_two_smul_kummerHalving_Q D (0 : BSD_kummerDomain_Q D)
    simpa using h⟩, ?_⟩
  ext σ
  simp only [BSD_coboundaryOfE2_Q_apply, BSD_kummerCocycle_Q_apply]

open Classical in
/-- The Kummer cocycle of a sum differs from the sum of
    the Kummer cocycles by a coboundary: the coboundary
    of the difference of the chosen halvings, which is
    an E[2] point since both halve the same point. -/
theorem BSD_kummerCocycle_Q_add_sub_mem
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (P P' : BSD_kummerDomain_Q D) :
    BSD_kummerCocycle_Q D (P + P') -
        (BSD_kummerCocycle_Q D P + BSD_kummerCocycle_Q D P') ∈
      AddMonoidHom.range (BSD_coboundaryOfE2_Q D) := by
  refine ⟨⟨BSD_kummerHalving_Q D (P + P') -
      (BSD_kummerHalving_Q D P + BSD_kummerHalving_Q D P'), by
    rw [BSD_mem_E2_Q, BSD_two_smul_sub_Q, BSD_two_smul_add_Q,
      BSD_two_smul_kummerHalving_Q D (P + P'),
      BSD_two_smul_kummerHalving_Q D P,
      BSD_two_smul_kummerHalving_Q D P', AddSubgroup.coe_add]
    exact sub_self _⟩, ?_⟩
  ext σ
  simp only [BSD_coboundaryOfE2_Q_apply, AddSubgroup.coe_sub, AddSubgroup.coe_add,
    Pi.sub_apply, Pi.add_apply, BSD_kummerCocycle_Q_apply, map_sub, map_add]
  abel

/-- **The Kummer class at `D`**: a Kummer-domain point
    maps to H¹(D, E[2]) by the class of its Kummer
    cocycle. This is the Kummer map, carried as a plain
    function: `BSD_kummerClass_Q_zero` and
    `BSD_kummerClass_Q_add` prove it is a homomorphism.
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
noncomputable def BSD_kummerClass_Q
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (P : BSD_kummerDomain_Q D) : BSD_H1_localE2_Q D :=
  QuotientAddGroup.mk' _ (BSD_kummerCocycle_Q D P)

/-- The Kummer class of 0 is 0. -/
theorem BSD_kummerClass_Q_zero
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)) :
    BSD_kummerClass_Q D 0 = 0 := by
  show QuotientAddGroup.mk' _ (BSD_kummerCocycle_Q D 0) = 0
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact BSD_kummerCocycle_Q_zero_mem D

/-- The Kummer class of a sum is the sum of the Kummer
    classes: the class assignment is additive. -/
theorem BSD_kummerClass_Q_add
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (P P' : BSD_kummerDomain_Q D) :
    BSD_kummerClass_Q D (P + P') =
      BSD_kummerClass_Q D P + BSD_kummerClass_Q D P' := by
  show QuotientAddGroup.mk' _ (BSD_kummerCocycle_Q D (P + P')) =
    QuotientAddGroup.mk' _ (BSD_kummerCocycle_Q D P) +
      QuotientAddGroup.mk' _ (BSD_kummerCocycle_Q D P')
  calc QuotientAddGroup.mk' _ (BSD_kummerCocycle_Q D (P + P'))
      = QuotientAddGroup.mk' _
          (BSD_kummerCocycle_Q D P + BSD_kummerCocycle_Q D P') :=
        QuotientAddGroup.eq_iff_sub_mem.mpr
          (BSD_kummerCocycle_Q_add_sub_mem D P P')
    _ = QuotientAddGroup.mk' _ (BSD_kummerCocycle_Q D P) +
          QuotientAddGroup.mk' _ (BSD_kummerCocycle_Q D P') :=
        map_add (QuotientAddGroup.mk'
          (AddMonoidHom.range (BSD_coboundaryOfE2_Q D))) _ _

open Classical in
/-- The global coboundary, read in the ambient point
    group. -/
theorem BSD_coboundaryE2_Q_apply (P : BSD_E2_Q)
    (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ) :
    ((BSD_coboundaryE2_Q P).1 σ).1 = BSD_galoisAction_Q σ P.1 - P.1 :=
  rfl

open Classical in
/-- **The global Kummer cocycle from a chosen halving**:
    for a G_ℚ-fixed point P and a halving Q, the global
    cocycle with E[2] coefficients σ ↦ σQ − Q — the §D
    construction at the whole group, landing in the
    global cocycle group of §B. -/
noncomputable def BSD_kummerCocycleOfGlobal_Q
    (P : BSD_E143Points BSD_KbarQ)
    (hP : ∀ σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ,
      BSD_galoisAction_Q σ P = P)
    (Q : BSD_E143Points BSD_KbarQ) (hQ : 2 • Q = P) :
    BSD_cocycleSubgroupE2_Q :=
  ⟨fun σ => ⟨BSD_galoisAction_Q σ Q - Q, by
      rw [BSD_mem_E2_Q, BSD_two_smul_galois_sub_Q, hQ, hP σ]
      exact sub_self P⟩, by
    intro σ τ
    apply Subtype.ext
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, BSD_galoisActionE2_Q_apply,
      map_sub, ← BSD_galoisAction_Q_mul]
    abel⟩

open Classical in
/-- **The global Kummer cocycle** of a global Kummer-domain
    point, from its chosen halving. -/
noncomputable def BSD_kummerCocycleGlobal_Q (P : BSD_kummerDomain_Q ⊤) :
    BSD_cocycleSubgroupE2_Q :=
  BSD_kummerCocycleOfGlobal_Q P.1
    (fun σ => BSD_mem_fixedPoints_Q.mp
      (AddSubgroup.mem_inf.mp P.2).1 ⟨σ, Subgroup.mem_top σ⟩)
    (BSD_kummerHalving_Q ⊤ P) (BSD_two_smul_kummerHalving_Q ⊤ P)

open Classical in
/-- The global Kummer cocycle, read in the ambient point
    group. -/
theorem BSD_kummerCocycleGlobal_Q_apply (P : BSD_kummerDomain_Q ⊤)
    (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ) :
    ((BSD_kummerCocycleGlobal_Q P).1 σ).1 =
      BSD_galoisAction_Q σ (BSD_kummerHalving_Q ⊤ P) -
        BSD_kummerHalving_Q ⊤ P :=
  rfl

open Classical in
/-- The global Kummer cocycle at 0 is a coboundary: it
    is the coboundary of the chosen halving of 0. -/
theorem BSD_kummerCocycleGlobal_Q_zero_mem :
    BSD_kummerCocycleGlobal_Q 0 ∈
      AddMonoidHom.range BSD_coboundaryE2_Q := by
  refine ⟨⟨BSD_kummerHalving_Q ⊤ 0, by
    rw [BSD_mem_E2_Q]
    have h := BSD_two_smul_kummerHalving_Q ⊤ (0 : BSD_kummerDomain_Q ⊤)
    simpa using h⟩, ?_⟩
  ext σ
  simp only [BSD_coboundaryE2_Q_apply, BSD_kummerCocycleGlobal_Q_apply]

open Classical in
/-- The global Kummer cocycle of a sum differs from the
    sum of the cocycles by a coboundary, as in
    `BSD_kummerCocycle_Q_add_sub_mem`. -/
theorem BSD_kummerCocycleGlobal_Q_add_sub_mem
    (P P' : BSD_kummerDomain_Q ⊤) :
    BSD_kummerCocycleGlobal_Q (P + P') -
        (BSD_kummerCocycleGlobal_Q P + BSD_kummerCocycleGlobal_Q P') ∈
      AddMonoidHom.range BSD_coboundaryE2_Q := by
  refine ⟨⟨BSD_kummerHalving_Q ⊤ (P + P') -
      (BSD_kummerHalving_Q ⊤ P + BSD_kummerHalving_Q ⊤ P'), by
    rw [BSD_mem_E2_Q, BSD_two_smul_sub_Q, BSD_two_smul_add_Q,
      BSD_two_smul_kummerHalving_Q ⊤ (P + P'),
      BSD_two_smul_kummerHalving_Q ⊤ P,
      BSD_two_smul_kummerHalving_Q ⊤ P', AddSubgroup.coe_add]
    exact sub_self _⟩, ?_⟩
  ext σ
  simp only [BSD_coboundaryE2_Q_apply, AddSubgroup.coe_sub, AddSubgroup.coe_add,
    Pi.sub_apply, Pi.add_apply, BSD_kummerCocycleGlobal_Q_apply, map_sub, map_add]
  abel

/-- **The global Kummer class**: a global Kummer-domain
    point (a model E(ℚ)-point that admits a halving) maps
    to H¹(G_ℚ, E[2]) by the class of its global Kummer
    cocycle. The global Kummer map, carried as a plain
    function for the reason recorded at `BSD_kummerClass_Q`;
    `BSD_kummerClassGlobal_Q_zero` and
    `BSD_kummerClassGlobal_Q_add` prove it is a
    homomorphism. -/
noncomputable def BSD_kummerClassGlobal_Q (P : BSD_kummerDomain_Q ⊤) :
    BSD_H1_E2_Q :=
  QuotientAddGroup.mk' _ (BSD_kummerCocycleGlobal_Q P)

/-- The global Kummer class of 0 is 0. -/
theorem BSD_kummerClassGlobal_Q_zero :
    BSD_kummerClassGlobal_Q 0 = 0 := by
  show QuotientAddGroup.mk' _ (BSD_kummerCocycleGlobal_Q 0) = 0
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact BSD_kummerCocycleGlobal_Q_zero_mem

/-- The global Kummer class of a sum is the sum of the
    global Kummer classes. -/
theorem BSD_kummerClassGlobal_Q_add (P P' : BSD_kummerDomain_Q ⊤) :
    BSD_kummerClassGlobal_Q (P + P') =
      BSD_kummerClassGlobal_Q P + BSD_kummerClassGlobal_Q P' := by
  show QuotientAddGroup.mk' _ (BSD_kummerCocycleGlobal_Q (P + P')) =
    QuotientAddGroup.mk' _ (BSD_kummerCocycleGlobal_Q P) +
      QuotientAddGroup.mk' _ (BSD_kummerCocycleGlobal_Q P')
  calc QuotientAddGroup.mk' _ (BSD_kummerCocycleGlobal_Q (P + P'))
      = QuotientAddGroup.mk' _
          (BSD_kummerCocycleGlobal_Q P + BSD_kummerCocycleGlobal_Q P') :=
        QuotientAddGroup.eq_iff_sub_mem.mpr
          (BSD_kummerCocycleGlobal_Q_add_sub_mem P P')
    _ = QuotientAddGroup.mk' _ (BSD_kummerCocycleGlobal_Q P) +
          QuotientAddGroup.mk' _ (BSD_kummerCocycleGlobal_Q P') :=
        map_add (QuotientAddGroup.mk'
          (AddMonoidHom.range BSD_coboundaryE2_Q)) _ _

-- ============================================================
-- §E. The local conditions and the 2-Selmer group
-- ============================================================

/-- **The local condition at `D`**: the subgroup of the
    local H¹ term H¹(D, E[2]) generated by the Kummer
    classes at `D`. Since the class assignment is
    additive (`BSD_kummerClass_Q_add`) and sends 0 to 0,
    this is the image of the Kummer map at `D`. At
    `D = BSD_decompGroup_Q 𝔮` this is the Selmer condition
    at the place 𝔮, in the model: the classes that come
    from local points. -/
noncomputable def BSD_localCond_Q
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)) :
    AddSubgroup (BSD_H1_localE2_Q D) :=
  AddSubgroup.closure (Set.range (BSD_kummerClass_Q D))

/-- Every Kummer class at `D` satisfies the local
    condition at `D`. -/
theorem BSD_kummerClass_Q_mem_localCond
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (P : BSD_kummerDomain_Q D) :
    BSD_kummerClass_Q D P ∈ BSD_localCond_Q D :=
  AddSubgroup.subset_closure ⟨P, rfl⟩

/-- **The 2-Selmer group of E/ℚ, DEFINED**: the subgroup
    of H¹(G_ℚ, E[2]) of classes whose restriction to the
    decomposition group at every finite place of ℚ lies
    in the local condition at that place — the classical
    Sel⁽²⁾(E/ℚ), as an explicitly defined subgroup of the
    model's global H¹ term. No finiteness is claimed for
    it in this stage. -/
noncomputable def BSD_Selmer2_Q : AddSubgroup BSD_H1_E2_Q :=
  ⨅ 𝔮 : BSD_PlaceQ, (BSD_localCond_Q (BSD_decompGroup_Q 𝔮.1)).comap
    (BSD_restrictionE2_Q (BSD_decompGroup_Q 𝔮.1))

/-- **Membership characterization of the Selmer group**:
    a global E[2]-class lies in Sel⁽²⁾(E/ℚ) if and only if
    its localization at every finite place lies in the
    local condition there — the property any consumer of
    `BSD_Selmer2_Q` uses. -/
theorem BSD_mem_selmer2_iff_Q (x : BSD_H1_E2_Q) :
    x ∈ BSD_Selmer2_Q ↔ ∀ 𝔮 : BSD_PlaceQ,
      BSD_restrictionE2_Q (BSD_decompGroup_Q 𝔮.1) x ∈
        BSD_localCond_Q (BSD_decompGroup_Q 𝔮.1) := by
  simp only [BSD_Selmer2_Q, AddSubgroup.mem_iInf, AddSubgroup.mem_comap]

open Classical in
/-- The restricted global Kummer cocycle and the local
    Kummer cocycle of the same point differ by a
    coboundary: the coboundary of the difference of the
    two chosen halvings (an E[2] point, since both halve
    the same point). The computational core of
    `BSD_restrictionE2_Q_kummerClass_Q`. -/
theorem BSD_restrict_kummerCocycleGlobal_Q_sub_mem
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (P : BSD_kummerDomain_Q ⊤) (P_D : BSD_kummerDomain_Q D)
    (hPD : P_D.1 = P.1) :
    BSD_restrictCocycleE2_Q D (BSD_kummerCocycleGlobal_Q P) -
        BSD_kummerCocycle_Q D P_D ∈
      AddMonoidHom.range (BSD_coboundaryOfE2_Q D) := by
  refine ⟨⟨BSD_kummerHalving_Q ⊤ P - BSD_kummerHalving_Q D P_D, by
    rw [BSD_mem_E2_Q, BSD_two_smul_sub_Q, BSD_two_smul_kummerHalving_Q,
      BSD_two_smul_kummerHalving_Q, hPD]
    exact sub_self _⟩, ?_⟩
  ext σ
  simp only [BSD_coboundaryOfE2_Q_apply, AddSubgroup.coe_sub, Pi.sub_apply,
    BSD_restrictCocycleE2_Q_apply, BSD_kummerCocycleGlobal_Q_apply,
    BSD_kummerCocycle_Q_apply, map_sub]
  abel

open Classical in
/-- A global Kummer-domain point, read in the Kummer
    domain at `D`: D-fixedness follows from ⊤-fixedness,
    and the halving range membership is unchanged. -/
noncomputable def BSD_kummerDomain_of_global_Q
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (P : BSD_kummerDomain_Q ⊤) : BSD_kummerDomain_Q D :=
  ⟨P.1, AddSubgroup.mem_inf.mpr
    ⟨BSD_mem_fixedPoints_Q.mpr
      (fun σ => BSD_mem_fixedPoints_Q.mp
        (AddSubgroup.mem_inf.mp P.2).1 ⟨σ.1, Subgroup.mem_top σ.1⟩),
      (AddSubgroup.mem_inf.mp P.2).2⟩⟩

/-- The underlying point of `BSD_kummerDomain_of_global_Q`
    is the point itself. -/
theorem BSD_kummerDomain_of_global_Q_val
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (P : BSD_kummerDomain_Q ⊤) :
    (BSD_kummerDomain_of_global_Q D P).1 = P.1 :=
  rfl

/-- **Restriction is compatible with the Kummer class
    assignment**: localizing a global Kummer class at `D`
    satisfies the local condition at `D`. In fact it is
    the Kummer class of the same point read in the Kummer
    domain at `D`, by
    `BSD_restrict_kummerCocycleGlobal_Q_sub_mem`. -/
theorem BSD_restrictionE2_Q_mk'_kummerCocycleGlobal_Q
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (P : BSD_kummerDomain_Q ⊤) :
    BSD_restrictionE2_Q D
        (QuotientAddGroup.mk' _ (BSD_kummerCocycleGlobal_Q P)) =
      QuotientAddGroup.mk' _
        (BSD_kummerCocycle_Q D (BSD_kummerDomain_of_global_Q D P)) := by
  rw [BSD_restrictionE2_Q_mk']
  exact QuotientAddGroup.eq_iff_sub_mem.mpr
    (BSD_restrict_kummerCocycleGlobal_Q_sub_mem D P
      (BSD_kummerDomain_of_global_Q D P)
      (BSD_kummerDomain_of_global_Q_val D P))

theorem BSD_restrictionE2_Q_kummerClassGlobal_Q_eq
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (P : BSD_kummerDomain_Q ⊤) :
    BSD_restrictionE2_Q D (BSD_kummerClassGlobal_Q P) =
      BSD_kummerClass_Q D (BSD_kummerDomain_of_global_Q D P) :=
  BSD_restrictionE2_Q_mk'_kummerCocycleGlobal_Q D P

theorem BSD_restrictionE2_Q_kummerClass_Q
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (P : BSD_kummerDomain_Q ⊤) :
    BSD_restrictionE2_Q D (BSD_kummerClassGlobal_Q P) ∈
      BSD_localCond_Q D := by
  rw [BSD_restrictionE2_Q_kummerClassGlobal_Q_eq]
  exact BSD_kummerClass_Q_mem_localCond D (BSD_kummerDomain_of_global_Q D P)

/-- **Every global Kummer class lies in the Selmer
    group**: a global Kummer class localizes at every
    place into the local condition there, by
    `BSD_restrictionE2_Q_kummerClass_Q`. The Kummer classes
    therefore land in Sel⁽²⁾(E/ℚ) — the left half of the
    descent exact sequence, in the model. -/
theorem BSD_kummerClassGlobal_Q_mem_selmer2
    (P : BSD_kummerDomain_Q ⊤) :
    BSD_kummerClassGlobal_Q P ∈ BSD_Selmer2_Q := by
  rw [BSD_mem_selmer2_iff_Q]
  exact fun 𝔮 => BSD_restrictionE2_Q_kummerClass_Q _ P

/-- **The Kummer image lies in the Selmer group**
    (B-D2's named form of
    `BSD_kummerClassGlobal_Q_mem_selmer2`): the range
    of the global Kummer class assignment — a plain
    function, as at `BSD_kummerClass_Q` — is contained
    in `BSD_Selmer2_Q`. The easy inclusion only: no
    Sel² computation and no reverse inclusion is
    asserted here. (Addition, disclosed: the template
    carries this content in the pointwise form
    `BSD_kummerClassGlobal_mem_selmer2`; the
    `Set.range` form is the template's own image
    idiom, cf. `BSD_localCond_Q`.) -/
theorem BSD_kummer_range_le_selmer2_Q :
    Set.range BSD_kummerClassGlobal_Q ⊆ ↑BSD_Selmer2_Q := by
  rintro x ⟨P, rfl⟩
  exact BSD_kummerClassGlobal_Q_mem_selmer2 P

end Towers.BSD
