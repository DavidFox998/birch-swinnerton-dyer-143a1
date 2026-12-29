import Towers.BSD.BSD_SchaeferContAssembly
import Towers.BSD.BSD_SchaeferContinuous
import Towers.BSD.BSD_SchaeferContinuousEigen
import Towers.BSD.BSD_KLGDecision

/-!
# (β) bridge: extraction on classes and the continuity
bridge (B-I1(β), parts (a) + (b1))

The extracted Fix(E[2])-hom of a cocycle
(`BSD_extractedHom_Q`, ContAssembly) descends to
classes: coboundaries extract to 1, extraction is
additive, and the extracted hom is independent of the
representative. The identification
`BSD_fixE2_of_fix_K0_Q`: an automorphism fixing K0
pointwise fixes every E[2] point (coordinates of an
E[2] point lie in K0). Bridge: if the extracted hom
of a cocycle is continuous (`BSD_ContQ`), the cocycle
itself is a continuous cocycle, so its class lies in
`BSD_H1_contQ` — the cocycle is its own continuous
representative.
Honesty: model-internal. (b2) — continuity of the
extracted hom for Selmer representatives — is NOT
proved here. No (KLG)/(GEN₂) content: the
KLGDecision import is only where `BSD_FixSubgroup_Q`
is defined; no fenced statement is referenced.
-/


namespace Towers.BSD

/-- (a): the extracted Fix-hom of a coboundary is
    trivial — coboundaries vanish on Fix. -/
theorem BSD_extractedHom_coboundary_Q (P : BSD_E2_Q) :
    BSD_extractedHom_Q (BSD_coboundaryE2_Q P) = 1 := by
  ext σ
  have h0 : Multiplicative.toAdd
      (BSD_extractedHom_Q (BSD_coboundaryE2_Q P) σ) = 0 := by
    show (BSD_restrictCocycleE2_Q BSD_FixSubgroup_Q
      (BSD_coboundaryE2_Q P)).1 σ = 0
    rw [BSD_restrictCocycleE2_Q_coboundary]
    show BSD_galoisActionE2_Q σ.1 P - P = 0
    rw [σ.2 P, sub_self]
  have h1 : Multiplicative.toAdd
      ((1 : BSD_FixSubgroup_Q →* Multiplicative BSD_E2_Q)
        σ) = 0 := by simp
  exact congrArg Subtype.val (h0.trans h1.symm)

/-- (a): extraction is additive in the cocycle. -/
theorem BSD_extractedHom_add_Q
    (f g : BSD_cocycleSubgroupE2_Q) :
    BSD_extractedHom_Q (f + g)
      = BSD_extractedHom_Q f * BSD_extractedHom_Q g := by
  ext σ
  have key : Multiplicative.toAdd
        (BSD_extractedHom_Q (f + g) σ)
      = Multiplicative.toAdd
        ((BSD_extractedHom_Q f * BSD_extractedHom_Q g) σ) := by
    rw [MonoidHom.mul_apply]
    show (BSD_restrictCocycleE2_Q BSD_FixSubgroup_Q
          (f + g)).1 σ
        = (BSD_restrictCocycleE2_Q BSD_FixSubgroup_Q f).1 σ
          + (BSD_restrictCocycleE2_Q BSD_FixSubgroup_Q
            g).1 σ
    rw [map_add]
    rfl
  exact congrArg Subtype.val key

/-- (a): the extracted Fix-hom of a class is independent
    of the representative. -/
theorem BSD_extractedHom_indep_Q
    {f g : BSD_cocycleSubgroupE2_Q}
    (h : f - g ∈ AddMonoidHom.range BSD_coboundaryE2_Q) :
    BSD_extractedHom_Q f = BSD_extractedHom_Q g := by
  obtain ⟨P, hP⟩ := h
  have hf : f = g + BSD_coboundaryE2_Q P := by
    rw [hP]
    exact (add_sub_cancel g f).symm
  rw [hf, BSD_extractedHom_add_Q,
    BSD_extractedHom_coboundary_Q, mul_one]

/-- (b1) identification: an automorphism fixing K0
    pointwise fixes every E[2] point. -/
theorem BSD_fixE2_of_fix_K0_Q
    {σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ}
    (hσ : ∀ z ∈ BSD_K0_Q, σ z = z) (P : BSD_E2_Q) :
    BSD_galoisActionE2_Q σ P = P := by
  have hequiv : (∀ z ∈ BSD_K0_Q, σ.toAlgHom z = z) ↔
      (∀ z ∈ BSD_K0_Q, σ z = z) :=
    ⟨fun h z hz => h z hz, fun h z hz => h z hz⟩
  have hσ' : ∀ z ∈ BSD_K0_Q, σ.toAlgHom z = z :=
    hequiv.mpr hσ
  have hcoords : ∀ τ : BSD_FixSubgroup_Q,
      BSD_galoisAction_Q τ.1 P.1 = P.1 := by
    intro τ
    have h := congrArg Subtype.val (τ.2 P)
    rwa [BSD_galoisActionE2_Q_apply] at h
  apply Subtype.ext
  rw [BSD_galoisActionE2_Q_apply]
  cases hP : P.1 with
  | zero => exact map_zero _
  | some x y hxy =>
    have hx : x ∈ BSD_K0_Q := by
      rw [BSD_mem_K0_Q]
      intro τ
      have h := hcoords τ
      rw [hP] at h
      simp only [BSD_galoisAction_Q,
        WeierstrassCurve.Affine.Point.map_some] at h
      exact (WeierstrassCurve.Affine.Point.some.injEq
        _ _ _ _ _ _).mp h |>.1
    have hy : y ∈ BSD_K0_Q := by
      rw [BSD_mem_K0_Q]
      intro τ
      have h := hcoords τ
      rw [hP] at h
      simp only [BSD_galoisAction_Q,
        WeierstrassCurve.Affine.Point.map_some] at h
      exact (WeierstrassCurve.Affine.Point.some.injEq
        _ _ _ _ _ _).mp h |>.2
    simp only [BSD_galoisAction_Q,
      WeierstrassCurve.Affine.Point.map_some,
      hσ' x hx, hσ' y hy]

/-- (b1) Bridge: if the extracted Fix-hom of a cocycle
    is continuous, the cocycle itself is continuous —
    its class lies in H1_cont. -/
theorem BSD_mem_H1_cont_of_cont_extractedHom_Q
    (f : BSD_cocycleSubgroupE2_Q)
    (hf : BSD_ContQ (BSD_extractedHom_Q f))
    (c : BSD_H1_E2_Q)
    (hc : (QuotientAddGroup.mk'
      (AddMonoidHom.range BSD_coboundaryE2_Q)) f
      = c) :
    c ∈ BSD_H1_contQ := by
  obtain ⟨N, hfin, hgal, hK0N, hvan⟩ := hf
  refine BSD_mem_H1_contQ.mpr ⟨f, ?_, hc⟩
  show BSD_ContCocycle_Q f
  refine ⟨N, hfin, hgal, ?_⟩
  intro σ hσ
  have hFix : BSD_FixE2_Q σ := fun P =>
    BSD_fixE2_of_fix_K0_Q
      (fun z hz => hσ z (hK0N hz)) P
  have h1 := hvan ⟨σ, hFix⟩ hσ
  have h2 : (BSD_restrictCocycleE2_Q BSD_FixSubgroup_Q
      f).1 ⟨σ, hFix⟩ = 0 := by
    have hinj : Multiplicative.ofAdd
        ((BSD_restrictCocycleE2_Q BSD_FixSubgroup_Q f).1
          ⟨σ, hFix⟩) = Multiplicative.ofAdd 0 := by
      rw [ofAdd_zero]
      exact h1
    exact Multiplicative.ofAdd.injective hinj
  apply Subtype.ext
  have h3 := congrArg Subtype.val h2
  rw [BSD_restrictCocycleE2_Q_apply] at h3
  exact h3

/-- (b1) Bridge, original mk'-form, as corollary of the
    typed-class form above. The membership instance is
    spelled out: at this pin the plain ascribed form
    elaborates the membership at the raw quotient type
    (see the two banked red logs). -/
theorem BSD_mem_H1_cont_of_cont_extractedHom_Q_mk'
    (f : BSD_cocycleSubgroupE2_Q)
    (hf : BSD_ContQ (BSD_extractedHom_Q f)) :
    @Membership.mem BSD_H1_E2_Q
      (AddSubgroup BSD_H1_E2_Q) SetLike.instMembership
      BSD_H1_contQ
      ((QuotientAddGroup.mk'
        (AddMonoidHom.range BSD_coboundaryE2_Q)) f) :=
  BSD_mem_H1_cont_of_cont_extractedHom_Q f hf _ rfl

end Towers.BSD
