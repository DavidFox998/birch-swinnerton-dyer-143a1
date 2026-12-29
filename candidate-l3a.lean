/-
# B-L3a — the local incl square and the local lift
  (local Kummer exactness)

Banked: `referee-audit-2026-12-19/landing-B-L3a/`.  Base head:
B-C1d (`f27bddc…`).  Scoped by `SCOPING-B-L-2026-12-21.md`
§B-L3 (gaps (a) and (b); severance pre-ruled there and in
David's orders of 2026-12-21/22/23): B-L3a = (a) + (b),
B-L3b = the assembly (c) at LC-T.

Content:
* (a) The local inclusion `H¹(D, E[2]) → H¹(D, E(ℚ̄))`,
  built exactly as the global `BSD_H1_inclE2_Q` was
  (cocycle inclusion + coboundary range condition +
  `QuotientAddGroup.map`), and the restriction/incl
  square: local incl ∘ restrictionE2 = restriction ∘ incl.
* (b) The local lift (local Kummer exactness): a local
  `E[2]`-class whose local incl-image vanishes lies in
  `BSD_localCond_Q D` — the closure of the local Kummer
  classes.  Proof: the incl-image vanishing gives a point
  `R` whose coboundary is the representative; `2R` is
  `D`-fixed, `R` halves it, and the resulting Kummer class
  at `D` equals the given class (two halvings of one point
  differ by an `E[2]`-coboundary).
* Assembly: an `E[2]`-class lifting a locally trivial
  model class is a model Selmer class; in continuous form,
  it lies in `BSD_localCondCont_Q` at every decomposition
  group.

Honesty lines:
- Model-internal, continuous part, global classes.
  B-I1 OPEN: the bridge (β) — B-L2's abstract lift is not
  asserted continuous here or anywhere; this brick's
  assembly is stated for the lift as given, and its
  continuous form for a continuous lift as given.
  Continuity is never carried as a hypothesis.
- (KLG)/(GEN₂) OPEN both directions; bypassed.
- No finiteness / `Sel² = 0` / `Ш[2] = 0` claim.
-/

import Towers.BSD.BSD_Step2aModelQ
import Towers.BSD.BSD_KolyvaginGrounding
import Towers.BSD.BSD_SchaeferHalving

namespace Towers.BSD

/-! ## (a) The local inclusion and the restriction square -/

open Classical in
/-- **Inclusion of local cocycles**: an `E[2]`-valued
    `D`-cocycle is a `D`-cocycle of the local term, by
    composing with the inclusion `E[2] ⊆ E(ℚ̄)`.  The
    local form of `BSD_cocycleInclE2_Q`. -/
noncomputable def BSD_cocycleInclE2Of_Q
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)) :
    BSD_cocycleSubgroupOfE2_Q D →+ BSD_cocycleSubgroupOf_Q D
    where
  toFun := fun f => ⟨fun σ => (f.1 σ).1, by
    intro σ τ
    have hf := congrArg Subtype.val (f.2 σ τ)
    simpa only [AddSubgroup.coe_add, BSD_galoisActionE2_Q_apply]
      using hf⟩
  map_zero' := by
    ext σ
    rfl
  map_add' := by
    intro f g
    ext σ
    rfl

/-- The local inclusion carries local `E[2]`-coboundaries
    to local coboundaries, on the nose. -/
theorem BSD_cocycleInclE2Of_Q_coboundary
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)) (P : BSD_E2_Q) :
    BSD_cocycleInclE2Of_Q D (BSD_coboundaryOfE2_Q D P)
      = BSD_coboundaryOf_Q D P.1 := by
  ext σ
  rfl

open Classical in
/-- The range condition for the local inclusion to
    descend to the quotients. -/
theorem BSD_incl_range_le_E2Of_Q
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)) :
    AddMonoidHom.range (BSD_coboundaryOfE2_Q D) ≤
      (AddMonoidHom.range (BSD_coboundaryOf_Q D)).comap
        (BSD_cocycleInclE2Of_Q D) := by
  intro x hx
  rw [AddMonoidHom.mem_range] at hx
  obtain ⟨P, hP⟩ := hx
  rw [AddSubgroup.mem_comap, ← hP,
    BSD_cocycleInclE2Of_Q_coboundary]
  exact AddMonoidHom.mem_range.mpr ⟨P.1, rfl⟩

open Classical in
/-- **The local inclusion on H¹**: `H¹(D, E[2])` maps to
    `H¹(D, E(ℚ̄))`, induced by the cocycle inclusion.  The
    local form of `BSD_H1_inclE2_Q`. -/
noncomputable def BSD_H1_localInclE2_Q
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)) :
    BSD_H1_localE2_Q D →+ BSD_H1_local_Q D :=
  QuotientAddGroup.map (AddMonoidHom.range (BSD_coboundaryOfE2_Q D))
    (AddMonoidHom.range (BSD_coboundaryOf_Q D))
    (BSD_cocycleInclE2Of_Q D) (BSD_incl_range_le_E2Of_Q D)

open Classical in
/-- Computation of the local inclusion on a quotient
    representative. -/
theorem BSD_H1_localInclE2_Q_mk'
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (f : BSD_cocycleSubgroupOfE2_Q D) :
    BSD_H1_localInclE2_Q D (QuotientAddGroup.mk' _ f) =
      QuotientAddGroup.mk' _ (BSD_cocycleInclE2Of_Q D f) :=
  QuotientAddGroup.map_mk' _ _ _ _ _

/-- The cocycle-level restriction/incl square: including
    then restricting is restricting then including. -/
theorem BSD_cocycleInclE2Of_restrict_Q
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (ξ : BSD_cocycleSubgroupE2_Q) :
    BSD_cocycleInclE2Of_Q D (BSD_restrictCocycleE2_Q D ξ)
      = BSD_restrictCocycle_Q D (BSD_cocycleInclE2_Q ξ) := by
  ext σ
  rfl

open Classical in
/-- **The restriction/incl square on H¹**: the local
    inclusion of the restriction is the restriction of
    the global inclusion. -/
theorem BSD_localInclE2_restrictionE2_Q
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (y : BSD_H1_E2_Q) :
    BSD_H1_localInclE2_Q D (BSD_restrictionE2_Q D y)
      = BSD_restriction_Q D (BSD_H1_inclE2_Q y) := by
  obtain ⟨ξ, rfl⟩ := QuotientAddGroup.mk'_surjective
    (AddMonoidHom.range BSD_coboundaryE2_Q) y
  rw [BSD_restrictionE2_Q_mk', BSD_H1_localInclE2_Q_mk',
    BSD_H1_inclE2_Q_mk', BSD_restriction_Q_mk',
    BSD_cocycleInclE2Of_restrict_Q]

/-! ## (b) The local lift: local Kummer exactness -/

open Classical in
/-- Two Kummer cocycles of the same `D`-fixed point, from
    two halvings, differ by a local `E[2]`-coboundary: the
    coboundary of the difference of the halvings. -/
theorem BSD_kummerCocycleOf_Q_sub_mem
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (P : BSD_E143Points BSD_KbarQ)
    (hP : ∀ σ : D, BSD_galoisAction_Q σ.1 P = P)
    (Q₁ Q₂ : BSD_E143Points BSD_KbarQ)
    (hQ₁ : 2 • Q₁ = P) (hQ₂ : 2 • Q₂ = P) :
    BSD_kummerCocycleOf_Q D P hP Q₁ hQ₁
      - BSD_kummerCocycleOf_Q D P hP Q₂ hQ₂
      ∈ AddMonoidHom.range (BSD_coboundaryOfE2_Q D) := by
  refine ⟨⟨Q₁ - Q₂, by
    rw [BSD_mem_E2_Q, BSD_two_smul_sub_Q, hQ₁, hQ₂]
    exact sub_self _⟩, ?_⟩
  ext σ
  simp only [BSD_coboundaryOfE2_Q_apply, AddSubgroup.coe_sub,
    Pi.sub_apply, BSD_kummerCocycleOf_Q_apply, map_sub]
  abel

/-- **The local lift (local Kummer exactness)**: a local
    `E[2]`-class at `D` whose local incl-image vanishes
    lies in the local condition at `D` — it is a local
    Kummer class. -/
theorem BSD_localCond_of_localIncl_eq_zero_Q
    (D : Subgroup (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ))
    (z : BSD_H1_localE2_Q D)
    (hz : BSD_H1_localInclE2_Q D z = 0) :
    z ∈ BSD_localCond_Q D := by
  classical
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk'_surjective
    (AddMonoidHom.range (BSD_coboundaryOfE2_Q D)) z
  rw [BSD_H1_localInclE2_Q_mk'] at hz
  have hz2 : BSD_cocycleInclE2Of_Q D f
      ∈ AddMonoidHom.range (BSD_coboundaryOf_Q D) :=
    (QuotientAddGroup.eq_zero_iff _).mp hz
  obtain ⟨R, hR⟩ := hz2
  have hpt : ∀ σ : D, BSD_galoisAction_Q σ.1 R - R
      = (f.1 σ).1 :=
    fun σ => congrFun (congrArg Subtype.val hR) σ
  have hfix : ∀ σ : D, BSD_galoisAction_Q σ.1 (2 • R)
      = 2 • R := by
    intro σ
    have h3 : (2 : ℕ) • (BSD_galoisAction_Q σ.1 R - R) = 0 := by
      rw [hpt σ]
      exact BSD_mem_E2_Q.mp (f.1 σ).2
    have h5 : BSD_galoisAction_Q σ.1 (2 • R)
        = 2 • BSD_galoisAction_Q σ.1 R := map_nsmul _ _ _
    rw [h5]
    have h6 : (2 : ℕ) • BSD_galoisAction_Q σ.1 R - 2 • R
        = 0 := by
      rw [← BSD_two_smul_sub_Q]
      exact h3
    exact sub_eq_zero.mp h6
  have hclass : QuotientAddGroup.mk'
        (AddMonoidHom.range (BSD_coboundaryOfE2_Q D)) f
      = BSD_kummerClass_Q D ⟨2 • R, by
          rw [BSD_mem_kummerDomain_Q]
          exact ⟨(BSD_mem_fixedPoints_Q).mpr hfix,
            ⟨R, rfl⟩⟩⟩ := by
    have hgf : f = BSD_kummerCocycleOf_Q D (2 • R) hfix R rfl := by
      ext σ
      rw [BSD_kummerCocycleOf_Q_apply]
      exact (hpt σ).symm
    rw [hgf]
    show QuotientAddGroup.mk'
        (AddMonoidHom.range (BSD_coboundaryOfE2_Q D))
        (BSD_kummerCocycleOf_Q D (2 • R) hfix R rfl)
      = QuotientAddGroup.mk'
        (AddMonoidHom.range (BSD_coboundaryOfE2_Q D))
        (BSD_kummerCocycle_Q D ⟨2 • R, by
          rw [BSD_mem_kummerDomain_Q]
          exact ⟨(BSD_mem_fixedPoints_Q).mpr hfix,
            ⟨R, rfl⟩⟩⟩)
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    exact BSD_kummerCocycleOf_Q_sub_mem D (2 • R) hfix R
      (BSD_kummerHalving_Q D _) rfl
      (BSD_two_smul_kummerHalving_Q D _)
  rw [hclass]
  exact BSD_kummerClass_Q_mem_localCond D _

/-! ## Assembly: locally trivial lifts are Selmer classes -/

/-- **B-L3a headline**: an `E[2]`-class lifting a locally
    trivial model class restricts, at every place, into
    the local condition there. -/
theorem BSD_restrictionE2_mem_localCond_Q
    (x : BSD_H1_model_Q)
    (hx : ∀ 𝔮 : BSD_PlaceQ,
      BSD_restriction_Q (BSD_decompGroup_Q 𝔮.1) x = 0)
    (y : BSD_H1_E2_Q) (hy : BSD_H1_inclE2_Q y = x)
    (𝔮 : BSD_PlaceQ) :
    BSD_restrictionE2_Q (BSD_decompGroup_Q 𝔮.1) y
      ∈ BSD_localCond_Q (BSD_decompGroup_Q 𝔮.1) := by
  apply BSD_localCond_of_localIncl_eq_zero_Q
  rw [BSD_localInclE2_restrictionE2_Q, hy, hx]

/-- The lift of a locally trivial class is a model Selmer
    class. -/
theorem BSD_mem_selmer2_of_inclE2_Q
    (x : BSD_H1_model_Q)
    (hx : ∀ 𝔮 : BSD_PlaceQ,
      BSD_restriction_Q (BSD_decompGroup_Q 𝔮.1) x = 0)
    (y : BSD_H1_E2_Q) (hy : BSD_H1_inclE2_Q y = x) :
    y ∈ BSD_Selmer2_Q :=
  (BSD_mem_selmer2_iff_Q y).mpr
    (fun 𝔮 => BSD_restrictionE2_mem_localCond_Q x hx y hy 𝔮)

/-- Continuous form: a continuous lift of a locally
    trivial class lies in the continuous local condition
    at every decomposition group. -/
theorem BSD_mem_localCondCont_of_inclE2_Q
    (x : BSD_H1_model_Q)
    (hx : ∀ 𝔮 : BSD_PlaceQ,
      BSD_restriction_Q (BSD_decompGroup_Q 𝔮.1) x = 0)
    (y : BSD_H1_contQ) (hy : BSD_H1_inclE2_Q y.1 = x)
    (𝔮 : BSD_PlaceQ) :
    y ∈ BSD_localCondCont_Q (BSD_decompGroup_Q 𝔮.1) :=
  (BSD_mem_localCondCont_Q _ _).mpr
    (BSD_restrictionE2_mem_localCond_Q x hx y.1 hy 𝔮)

end Towers.BSD
