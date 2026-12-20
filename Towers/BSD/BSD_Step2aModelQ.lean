import Towers.BSD.BSD_KolyvaginGrounding

/-!
# BSD_Step2aModelQ — B-ANTECEDENT brick B-D1: the ℚ-side
E[2] model (mirror-port of `BSD_HMW_Step2a_Model` §§A–C)

Brick B-D1 of the B-ANTECEDENT programme
(`SCOPING-B-ANTECEDENT-2026-12-20.md` §7), fired by David
Fox's word 2026-12-20. The ℚ-side instance of the K-side
Step2a model's E[2] layer, mirror-ported onto the ℚ-side
sections the A-PORT landed in `BSD_KolyvaginGrounding`
§10, at this tree's pin (Mathlib v4.36.0). The template is
build-head's `BSD_HMW_Step2a_Model.lean` (907 lines,
sha256 e5614928e0ec3d7d58910916b738f21ecac31126f0934c17
8efd9de5f2647379), §§A–C — the file's own section letters;
the brick's declaration list in the scoping is what
governs, and it names the local E[2] terms and restriction
of the file's §C alongside §§A–B.

## What this brick builds

* `BSD_E2_Q`: E[2], the 2-torsion subgroup of E(ℚ̄), as
  the kernel of multiplication-by-2 (`BSD_twoHom_Q`), with
  the §10 Galois action restricted to it
  (`BSD_galoisActionE2_Q`).
* `BSD_H1_E2_Q`: H¹(G_ℚ, E[2]) := Z¹ ⧸ B¹ in the model,
  with the inclusion into the landed `BSD_H1_model_Q`
  (`BSD_H1_inclE2_Q`) — the E[2]-classes are genuine
  classes of the landed global term, and the inclusion is
  computed on representatives (`BSD_H1_inclE2_Q_mk'`).
* At each subgroup `D ≤ G_ℚ`: the local term
  `BSD_H1_localE2_Q D` and the restriction map
  `BSD_restrictionE2_Q D`, computed on representatives
  (`BSD_restrictionE2_Q_mk'`).

## What this brick does NOT do

This is a definition brick, content-free by design: no
Sel² group is defined here (that is B-D2), no Sel² = 0 or
Ш[2] = 0 claim, no antecedent claim, no halving assertion.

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

end Towers.BSD
