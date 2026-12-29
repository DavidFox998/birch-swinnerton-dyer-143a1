import Towers.BSD.BSD_SchaeferKummerOf
import Towers.BSD.BSD_SchaeferContNorm
import Towers.BSD.BSD_SchaeferDecompRel

/-!
# G3b: local assembly at a decomposition group (restriction form)

The (T1)-shadow of an E[2]-cocycle exists at every
subgroup: the tensor sign map `BSD_signMu2_Q` is a
homomorphism and is Galois-equivariant, so its pointwise
image of a cocycle is a μ₂-cocycle. This is
`BSD_T1Of_Q`. At `Fix` it recovers the landed
`BSD_inclCocycleFix_Q` of the extracted hom.

**Local assembly (LA-FD)**: a global continuous class's
shadow at `Fix ⊓ D` (D the decomposition group at a
place 𝔮) assembles: the SAME unit `a : Lˣ` given by the
global assembly `BSD_assembly_cont_norm_Q` satisfies
`δ_{Fix ⊓ D}([a]) = (T1-shadow of the restricted class)`
and `N([a]) = 1`. Proof: the global equality at `Fix`,
restricted along `Fix ⊓ D ≤ Fix` (G3a: δ commutes with
restriction).

## Honesty lines

Model-internal. Assembly is for global-origin continuous
classes only, read at `Fix ⊓ D`; nothing here assembles
an arbitrary local class at `D`, and no local uniqueness
is asserted: the ported ker(N)-uniqueness (LU-D) and the
assembly at `D` itself (LA-D) are STOPPED, with exact
gaps banked in STATED-G3B-RECORD-2026-12-23.md
(landing-gamma/layer/). The only uniqueness in the tree
remains the global R2(i) at `Fix`. B-I1 OPEN.
(KLG)/(GEN₂) OPEN both directions; bypassed.
No finiteness / Sel² = 0 / Ш[2] = 0 claim.
-/

namespace Towers.BSD

/-- **The (T1)-shadow at an arbitrary subgroup** `H`: the
    pointwise tensor-sign of an E[2]-cocycle over `H`.
    The sign map is a homomorphism
    (`BSD_signMu2_mul_Q`) and Galois-equivariant
    (`BSD_mu2Act_signMu2_Q`), so the pointwise image of
    a cocycle is a μ₂-cocycle over `H`. -/
noncomputable def BSD_T1Of_Q (H : Subgroup BSD_galoisGroup_Q)
    (g : BSD_cocycleSubgroupOfE2_Q H) :
    BSD_cocycleSubgroupMu2Of_Q H :=
  ⟨fun σ => BSD_signMu2_Q (g.1 σ), by
    intro σ τ
    show BSD_signMu2_Q (g.1 (σ * τ))
      = BSD_signMu2_Q (g.1 σ)
        * BSD_mu2Act_Q σ.1 (BSD_signMu2_Q (g.1 τ))
    rw [g.2 σ τ, BSD_signMu2_mul_Q, BSD_mu2Act_signMu2_Q]⟩

/-- The (T1)-shadow, evaluated: it is the pointwise
    tensor-sign. -/
theorem BSD_T1Of_apply_Q (H : Subgroup BSD_galoisGroup_Q)
    (g : BSD_cocycleSubgroupOfE2_Q H) (σ : ↥H) :
    (BSD_T1Of_Q H g).1 σ = BSD_signMu2_Q (g.1 σ) :=
  rfl

/-- **Restriction of (T1) to `Fix ⊓ D`**: the restriction
    of the Fix-side (T1)-cocycle of a global cocycle `f`
    to `Fix ⊓ D` is the (T1)-shadow of the E[2]-cocycle
    restricted to `Fix ⊓ D`. Pointwise both sides are
    `BSD_signMu2_Q (f.1 τ.1)`: on the left by the
    definition of extraction, on the right by the
    definition of cocycle restriction. -/
theorem BSD_restrictCocycleMu2Res_T1Of_Q (𝔮 : BSD_PlaceQ)
    (f : BSD_cocycleSubgroupE2_Q) :
    BSD_restrictCocycleMu2Res_Q
        (inf_le_left :
          BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1
            ≤ BSD_FixSubgroup_Q)
        (BSD_inclCocycleFix_Q (BSD_extractedHom_Q f))
      = BSD_T1Of_Q _
          (BSD_restrictCocycleE2_Q
            (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1)
            f) := by
  ext τ
  show ((BSD_signMu2_Q (Multiplicative.toAdd
        (BSD_extractedHom_Q f
          ⟨τ.1, (Subgroup.mem_inf.mp τ.2).1⟩))).1
      : BSD_SchaeferTensor_Q)
    = ((BSD_signMu2_Q ((BSD_restrictCocycleE2_Q
        (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1)
        f).1 τ)).1
      : BSD_SchaeferTensor_Q)
  have hAB : Multiplicative.toAdd
        (BSD_extractedHom_Q f
          ⟨τ.1, (Subgroup.mem_inf.mp τ.2).1⟩)
      = (BSD_restrictCocycleE2_Q
          (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1)
          f).1 τ := by
    apply Subtype.ext
    show ((BSD_restrictCocycleE2_Q BSD_FixSubgroup_Q f).1
        ⟨τ.1, (Subgroup.mem_inf.mp τ.2).1⟩).1
      = ((BSD_restrictCocycleE2_Q
          (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1)
          f).1 τ).1
    rw [BSD_restrictCocycleE2_Q_apply,
      BSD_restrictCocycleE2_Q_apply]
  rw [hAB]

/-- **(LA-FD), local assembly at `Fix ⊓ D`**: for a place
    `𝔮` and a global continuous class `f`, the unit `a`
    of the global assembly at `Fix`
    (`BSD_assembly_cont_norm_Q`) also assembles the
    (T1)-shadow of `f` restricted to
    `Fix ⊓ BSD_decompGroup_Q 𝔮.1`, with the same norm
    conjunct `N([a]) = 1`. The assembling class, its
    field `L`, and the norm condition are the global
    ones; only the cohomology group moves, `Fix` to
    `Fix ⊓ D`, by restriction (G3a:
    `BSD_restrictionMu2Res_kummerDelta_Q`). -/
theorem BSD_assembly_local_Q (𝔮 : BSD_PlaceQ)
    (f : BSD_cocycleSubgroupContE2_Q) :
    ∃ a : BSD_SchaeferL_Qˣ,
      BSD_kummerDeltaOf_Q
          (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1)
          (BSD_SchaeferClassOf_Q a)
        = BSD_H1Mu2Of_mk'_Q _
            (BSD_T1Of_Q _
              (BSD_restrictCocycleE2_Q
                (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1)
                f.1))
      ∧ BSD_SchaeferNormSq_Q (BSD_SchaeferClassOf_Q a)
        = 1 := by
  obtain ⟨a, hδ, hN⟩ := BSD_assembly_cont_norm_Q f
  refine ⟨a, ?_, hN⟩
  have hδ' : BSD_kummerDeltaOf_Q BSD_FixSubgroup_Q
        (BSD_SchaeferClassOf_Q a) = BSD_T1_Q f.1 := hδ
  calc BSD_kummerDeltaOf_Q
          (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1)
          (BSD_SchaeferClassOf_Q a)
      = BSD_restrictionMu2Res_Q inf_le_left
          (BSD_T1_Q f.1) := by
        rw [← BSD_restrictionMu2Res_kummerDelta_Q
          inf_le_left a, hδ']
    _ = BSD_H1Mu2Of_mk'_Q _
          (BSD_restrictCocycleMu2Res_Q inf_le_left
            (BSD_inclCocycleFix_Q
              (BSD_extractedHom_Q f))) :=
        BSD_restrictionMu2Res_mk'_Q _ _
    _ = BSD_H1Mu2Of_mk'_Q _
          (BSD_T1Of_Q _
            (BSD_restrictCocycleE2_Q
              (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1)
              f.1)) := by
        rw [BSD_restrictCocycleMu2Res_T1Of_Q]

end Towers.BSD
