import Towers.BSD.BSD_VAN_ResHC

/-!
# BSD_VAN_ResHCLayers — VAN programme, Lane A, brick A2:
# the layer decomposition of (RES-HC)

Programme: VAN-SOCKETS (David's T-MEP FIRE VAN-SOCKETS
PROGRAMME, 2026-12-31); brick A2 under David's T-MEP
FIRE A1 CHI-KILL ROUTE (2026-12-31, A2 first). Record:
`k12-grounding/k14/van/VAN-PROGRAMME-RECORD-2026-12-31.md`
§A4 (Route A2, priced 80–180) and §A6 (statement frozen
verbatim before build, truth probe).

Content: the membership `ρ ∈ F_𝔓̃.fixingSubgroup` for
β1's *constructed* field at a coordinate finset `s` —
the normal closure of `adjoin ↑s`, exactly the field
`BSD_localCond_vanishing_field` builds — decomposes as

* **layer (a)** at `ρ`: `ρ` fixes `s` pointwise
  (generator-wise Kummer vanishing at `ρ`, by β1's
  coordinate-fixing lemma), and
* **layer (a) at every conjugate** `g⁻¹ρg`: the price
  of the field being the *normal* closure.

The two layers are separately the pointwise content
and the normal-closure content of the residual
(SCOPE-HALVING-CONTROL-RECORD-2026-12-31 §1); this
brick is the decomposition, not a discharge of
`(RES-HC)`: the frozen `BSD_ResHC` quantifies its
field over all β1 fields, and §A1's identification of
that form with the constructed-field form is not
re-proved here.
-/

namespace Towers.BSD

/-- **Layer (a)** of the (RES-HC) decomposition: `τ`
fixes the coordinate finset `s` pointwise. For `s`
the halving-coordinate finset of β1's construction,
this is generator-wise Kummer vanishing at `τ`
(SCOPE-HALVING-CONTROL §1). -/
def BSD_fixesFinset (τ : BSD_GK) (s : Finset BSD_Kbar43) :
    Prop :=
  ∀ z ∈ s, τ z = z

/-- **β1's constructed field** at a coordinate finset
`s`: the normal closure of the adjoin of `s` — the
field `BSD_localCond_vanishing_field`
(SelmerContinuity) builds from its finset, named. -/
noncomputable def BSD_beta1Field (s : Finset BSD_Kbar43) :
    IntermediateField BSD_K43 BSD_Kbar43 :=
  IntermediateField.normalClosure BSD_K43
    (IntermediateField.adjoin BSD_K43 (↑s : Set BSD_Kbar43))
    BSD_Kbar43

/-- Transport: conjugation moves the fixing condition
across `g`. `(g⁻¹ρg) w = w` iff `ρ (g w) = g w`. -/
theorem BSD_conj_fixes_iff {ρ g : BSD_GK} {w : BSD_Kbar43} :
    (g⁻¹ * ρ * g) w = w ↔ ρ (g w) = g w := by
  have e : (g⁻¹ * ρ * g) w = g⁻¹ (ρ (g w)) := by
    simp [AlgEquiv.mul_apply]
  rw [e]
  constructor
  · intro h
    have h2 := congrArg (fun u => g u) h
    simpa using h2
  · intro h
    rw [h]
    simp

/-- Fixing the generating finset pointwise gives
fixing the whole adjoin pointwise (the adjoin form of
Lane E's lemma). -/
theorem BSD_fixes_adjoin_of_fixesFinset {τ : BSD_GK}
    {s : Finset BSD_Kbar43} (hτ : BSD_fixesFinset τ s) :
    ∀ x ∈ IntermediateField.adjoin BSD_K43
      (↑s : Set BSD_Kbar43), τ x = x := by
  intro x hx
  have h := (IntermediateField.forall_mem_adjoin_smul_eq_self_iff
    BSD_K43 (S := (↑s : Set BSD_Kbar43)) τ).mpr ?_ x hx
  · rwa [AlgEquiv.smul_def] at h
  · intro z hz
    rw [AlgEquiv.smul_def]
    exact hτ z (Finset.mem_coe.mp hz)

/-- **Brick A2 — the layer decomposition.** `ρ` lies
in the fixing subgroup of β1's constructed field at
`s` iff layer (a) holds at `ρ` and at every
`BSD_GK`-conjugate of `ρ`. -/
theorem BSD_mem_fixingSubgroup_beta1Field_iff
    (s : Finset BSD_Kbar43) (ρ : BSD_GK) :
    ρ ∈ (BSD_beta1Field s).fixingSubgroup ↔
      BSD_fixesFinset ρ s ∧
        ∀ g : BSD_GK, BSD_fixesFinset (g⁻¹ * ρ * g) s := by
  classical
  constructor
  · intro hρ
    rw [IntermediateField.mem_fixingSubgroup_iff] at hρ
    refine ⟨fun z hz => hρ z ?_, fun g z hz => ?_⟩
    · exact IntermediateField.le_normalClosure _
        (IntermediateField.subset_adjoin _ _
          (Finset.mem_coe.mpr hz))
    · rw [BSD_conj_fixes_iff]
      apply hρ
      have hmem : g z ∈ (IntermediateField.adjoin BSD_K43
          (↑s : Set BSD_Kbar43)).map
            (g : BSD_Kbar43 →ₐ[BSD_K43] BSD_Kbar43) := by
        exact ⟨z, IntermediateField.subset_adjoin _ _
          (Finset.mem_coe.mpr hz), rfl⟩
      have hle : (IntermediateField.adjoin BSD_K43
          (↑s : Set BSD_Kbar43)).map
            (g : BSD_Kbar43 →ₐ[BSD_K43] BSD_Kbar43)
            ≤ BSD_beta1Field s := by
        show _ ≤ IntermediateField.normalClosure BSD_K43
          (IntermediateField.adjoin BSD_K43
            (↑s : Set BSD_Kbar43)) BSD_Kbar43
        rw [IntermediateField.normalClosure_def'']
        exact le_iSup (fun f : Gal(BSD_Kbar43/BSD_K43) =>
          (IntermediateField.adjoin BSD_K43
            (↑s : Set BSD_Kbar43)).map
            (f : BSD_Kbar43 →ₐ[BSD_K43] BSD_Kbar43)) g
      exact hle hmem
  · rintro ⟨h1, h2⟩
    have hle : BSD_beta1Field s ≤
        IntermediateField.fixedField (Subgroup.zpowers ρ) := by
      show IntermediateField.normalClosure BSD_K43
          (IntermediateField.adjoin BSD_K43
            (↑s : Set BSD_Kbar43)) BSD_Kbar43 ≤ _
      rw [IntermediateField.normalClosure_def'']
      apply iSup_le
      intro g
      intro x hx
      obtain ⟨y, hyA, rfl⟩ := Iff.mp (IntermediateField.mem_map _) hx
      rw [IntermediateField.mem_fixedField_iff]
      intro u hu
      have hρgy : ρ (g y) = g y :=
        BSD_conj_fixes_iff.mp
          (BSD_fixes_adjoin_of_fixesFinset (h2 g) y hyA)
      have hstab : Subgroup.zpowers ρ ≤
          MulAction.stabilizer BSD_GK (g y) := by
        rw [Subgroup.zpowers_le, MulAction.mem_stabilizer_iff,
          AlgEquiv.smul_def]
        exact hρgy
      have hu' := hstab hu
      rwa [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
        at hu'
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have hxE := hle hx
    rw [IntermediateField.mem_fixedField_iff] at hxE
    exact hxE ρ (Subgroup.mem_zpowers ρ)

/-- **Brick A2, conjugated-finset form.** `ρ` lies in
the fixing subgroup of β1's constructed field at `s`
iff `ρ` fixes every conjugated finset `g • s`
pointwise (the `g = 1` case is layer (a) at `ρ`). -/
theorem BSD_mem_fixingSubgroup_beta1Field_iff_image
    (s : Finset BSD_Kbar43) (ρ : BSD_GK) :
    ρ ∈ (BSD_beta1Field s).fixingSubgroup ↔
      ∀ g : BSD_GK,
        BSD_fixesFinset ρ (s.map ⟨⇑g, EquivLike.injective g⟩) := by
  rw [BSD_mem_fixingSubgroup_beta1Field_iff]
  constructor
  · rintro ⟨h1, h2⟩ g z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
    exact BSD_conj_fixes_iff.mp (h2 g w hw)
  · intro h
    refine ⟨fun z hz => ?_, fun g z hz => ?_⟩
    · exact h 1 z (Finset.mem_map.mpr ⟨z, hz, by simp⟩)
    · exact BSD_conj_fixes_iff.mpr
        (h g (g z) (Finset.mem_map.mpr ⟨z, hz, rfl⟩))

end Towers.BSD
