import Towers.BSD.BSD_SchaeferDecompAssembly
import Towers.BSD.BSD_SchaeferKummerComp
import Towers.BSD.BSD_SchaeferComparison

namespace Towers.BSD

/-! # (K), δ-half: the kernel step at `Fix ⊓ D`, δ side

(K) is the kernel step of the (A) channel identity's
closure induction (READOUT-RECORD-2026-12-24 §R1.1,
§R1-η.5): at a place `𝔮`, `D := BSD_decompGroup_Q 𝔮.1`,

  ∀ c : BSD_H1_contQ, BSD_restrictionE2_Q D c.1 = 0
    → BSD_resSq_Q 𝔮 (BSD_comparison_Q c).

Its proof decomposes (§R1-η.5) into the δ-half — landed
here — and the η-half (the local criteria of §R1-η.2/η.4
transported into the model; separate brick).

The δ-half: `δ_{Fix⊓D}(Φ c) = T1Shadow(res_D c.1)`,
formally, from the landed pieces: δ commutes with
restriction (`BSD_restrictionMu2Res_kummerDelta_Q`),
the assembly unit's δ_Fix-value is `(T1)` of the
continuous representative (`BSD_PhiContUnit_spec_Q`),
and restriction of `(T1)` to `Fix ⊓ D` is the
(T1)-shadow of the restricted class
(`BSD_restrictCocycleMu2Res_T1Of_Q` +
`BSD_T1Shadow_mk'_Q`). Hence `res_D c.1 = 0` gives
`δ_{Fix⊓D}(Φ c) = 1`, since the shadow of the zero
class is `1` (`BSD_T1Shadow_zero_Q`).

## Honesty lines

Model-internal. This is step (1) of the (K) spec only:
no resSq conclusion is claimed here — that is the
η-half's content, on top of this vanishing. (A-gen)'s
bare form is FALSE in general and is not used.
No finiteness / Sel² = 0 / Ш[2] = 0 claim.
(KLG)/(GEN₂) OPEN both directions; bypassed. -/

/-- **δ at `Fix ⊓ D` is the restriction of δ at `Fix`**,
    at the level of square classes: restriction along
    `inf_le_left : Fix ⊓ D ≤ Fix` commutes with the
    Kummer connecting hom. -/
theorem BSD_kummerDeltaOf_inf_eq_restriction_Q
    (D : Subgroup BSD_galoisGroup_Q)
    (x : BSD_SchaeferSqClasses_Q) :
    BSD_kummerDeltaOf_Q (BSD_FixSubgroup_Q ⊓ D) x
      = BSD_restrictionMu2Res_Q inf_le_left
          (BSD_kummerDeltaOf_Q BSD_FixSubgroup_Q x) := by
  obtain ⟨a, rfl⟩ :=
    QuotientGroup.mk'_surjective BSD_SchaeferSqSub_Q x
  exact (BSD_restrictionMu2Res_kummerDelta_Q
    inf_le_left a).symm

/-- Restricting a global E[2]-cocycle first to `D` and
    then along `Fix ⊓ D ≤ D` is restricting it to
    `Fix ⊓ D` directly: both are `f.1 σ.1` at
    `σ : Fix ⊓ D`. -/
theorem BSD_restrictCocycleOfE2Res_restrict_Q
    (𝔮 : BSD_PlaceQ) (f : BSD_cocycleSubgroupE2_Q) :
    BSD_restrictCocycleOfE2Res_Q inf_le_right
        (BSD_restrictCocycleE2_Q (BSD_decompGroup_Q 𝔮.1) f)
      = BSD_restrictCocycleE2_Q
          (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1) f := by
  ext σ
  rfl

/-- **Restriction of `(T1)` is the (T1)-shadow of the
    restriction**: restricting the Fix-side (T1)-class
    of a global E[2]-cocycle `f` to `Fix ⊓ D` gives the
    (T1)-shadow at `𝔮` of the class of `f` restricted
    to `D`. -/
theorem BSD_restrictionMu2Res_T1_shadow_Q (𝔮 : BSD_PlaceQ)
    (f : BSD_cocycleSubgroupE2_Q) :
    BSD_restrictionMu2Res_Q inf_le_left (BSD_T1_Q f)
      = BSD_T1Shadow_Q 𝔮
          (BSD_restrictionE2_Q (BSD_decompGroup_Q 𝔮.1)
            (QuotientAddGroup.mk' _ f)) := by
  calc BSD_restrictionMu2Res_Q inf_le_left (BSD_T1_Q f)
      = BSD_H1Mu2Of_mk'_Q _
          (BSD_restrictCocycleMu2Res_Q inf_le_left
            (BSD_inclCocycleFix_Q
              (BSD_extractedHom_Q f))) :=
        BSD_restrictionMu2Res_mk'_Q _ _
    _ = BSD_H1Mu2Of_mk'_Q _
          (BSD_T1Of_Q _
            (BSD_restrictCocycleE2_Q
              (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1)
              f)) :=
        congrArg _ (BSD_restrictCocycleMu2Res_T1Of_Q 𝔮 f)
    _ = BSD_H1Mu2Of_mk'_Q _
          (BSD_T1ShadowCocycle_Q 𝔮
            (BSD_restrictCocycleE2_Q
              (BSD_decompGroup_Q 𝔮.1) f)) :=
        congrArg _
          (congrArg (BSD_T1Of_Q _)
            (BSD_restrictCocycleOfE2Res_restrict_Q 𝔮 f).symm)
    _ = BSD_T1Shadow_Q 𝔮
          (QuotientAddGroup.mk' _
            (BSD_restrictCocycleE2_Q
              (BSD_decompGroup_Q 𝔮.1) f)) :=
        (BSD_T1Shadow_mk'_Q 𝔮 _).symm
    _ = BSD_T1Shadow_Q 𝔮
          (BSD_restrictionE2_Q (BSD_decompGroup_Q 𝔮.1)
            (QuotientAddGroup.mk' _ f)) :=
        congrArg _
          (BSD_restrictionE2_Q_mk'
            (BSD_decompGroup_Q 𝔮.1) f).symm

/-- **(K), δ-half**: if the restriction of a continuous
    class `c` to the decomposition group at `𝔮` vanishes,
    then the Kummer class of the comparison value
    `Φ c` at `Fix ⊓ D` is `1`:
    `δ_{Fix⊓D}(Φ c) = T1Shadow(0) = 1`. -/
theorem BSD_kummerDeltaOf_comparison_eq_one_of_restriction_eq_zero_Q
    (𝔮 : BSD_PlaceQ) (c : BSD_H1_contQ)
    (hc : BSD_restrictionE2_Q (BSD_decompGroup_Q 𝔮.1) c.1
      = 0) :
    BSD_kummerDeltaOf_Q
        (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1)
        (Additive.toMul (BSD_comparison_Q c)) = 1 := by
  have hval : Additive.toMul (BSD_comparison_Q c)
      = BSD_SchaeferClassOf_Q (BSD_PhiContUnit_Q c) := rfl
  have h2 : BSD_kummerDeltaOf_Q BSD_FixSubgroup_Q
        (BSD_SchaeferClassOf_Q (BSD_PhiContUnit_Q c))
      = BSD_T1_Q (BSD_PhiContRep_Q c).1 := by
    rw [BSD_kummerDeltaOf_fix_Q]
    exact (BSD_PhiContUnit_spec_Q c).1
  have h3 : BSD_kummerDeltaOf_Q
        (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1)
        (Additive.toMul (BSD_comparison_Q c))
      = BSD_T1Shadow_Q 𝔮
          (BSD_restrictionE2_Q (BSD_decompGroup_Q 𝔮.1)
            c.1) := by
    calc BSD_kummerDeltaOf_Q
          (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1)
          (Additive.toMul (BSD_comparison_Q c))
        = BSD_restrictionMu2Res_Q inf_le_left
            (BSD_T1_Q (BSD_PhiContRep_Q c).1) := by
          rw [hval]
          exact (BSD_kummerDeltaOf_inf_eq_restriction_Q
            _ _).trans (congrArg _ h2)
      _ = BSD_T1Shadow_Q 𝔮
            (BSD_restrictionE2_Q (BSD_decompGroup_Q 𝔮.1)
              (QuotientAddGroup.mk' _
                (BSD_PhiContRep_Q c).1)) :=
          BSD_restrictionMu2Res_T1_shadow_Q 𝔮 _
      _ = BSD_T1Shadow_Q 𝔮
            (BSD_restrictionE2_Q (BSD_decompGroup_Q 𝔮.1)
              c.1) := by
          rw [BSD_PhiContRep_spec_Q]
  rw [h3, hc, BSD_T1Shadow_zero_Q]

end Towers.BSD
