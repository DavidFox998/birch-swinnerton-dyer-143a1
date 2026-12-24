import Towers.BSD.BSD_SchaeferKummerEval

namespace Towers.BSD

/-! # (MISSING-3)′ component (iii), anchor half: the
    E[2]-regularized readout in the compositum

Brick 3 of the compositum-δ layer (`9aa3c9d`) landed
the eval anchor at generic local points:
`BSD_evalClassInv_readoutGen_Q` sends the `TA_D`
readout class of a local point `P` with
`2 • P.1 ≠ 0` to the compositum class of
`BSD_readoutCompUnitLocal_Q 𝔮 P`, the unit at
`4x(P) − ι₀θ`. At a 2-torsion local point
(`2 • P.1 = 0`, `P ≠ 0`) that element is `0` in the
compositum at the root `r_T = rootAt(4x(P))` — there
is no naive compositum readout unit — and the
`TA_D` side carries the regularized unit
`BSD_readoutInvUnitE2_Q` instead (the classical
`f'`-form of Brick 2, `51c387c`). This module lands
the anchor at those points: the compositum unit
below is the value of the regularized split form at
`r₀`, and the anchor identity is the exact parallel
of `BSD_evalClassInv_readoutGen_Q`.

This is the anchor half of component (iii) of
(MISSING-3)′ only. The transfer of this unit down
to `L` (a `BSD_normDown_Q` identity at local points)
and any row readout of it are NOT proved here; they
are components (i)/(ii) of (MISSING-3)′, stopped in
MISSING3-RECORD-2026-12-24. Model-internal. No
finiteness / Sel² = 0 / Ш[2] = 0 claim. -/

open Classical in
/-- **The E[2]-regularized compositum readout
    unit**: the unit of the compositum at the value
    of the regularized split form
    `BSD_readoutFunE2_Q` at the distinguished root
    `r₀`. At `r₀ ≠ r_T` the value is
    `4 * pointX P.1 − ι₀θ` read in the regularized
    branch; at `r₀ = r_T` it is the inverse product
    of the other components (the `f'`-value).
    Membership in the compositum: the value is the
    eval-at-`r₀` of the regularized unit of `TA_D`,
    and evaluation at `r₀` sends `TA_D` into the
    compositum (`BSD_tensorEvalAtRoot_mem_
    compositum_Q`). Nonvanishing is
    `BSD_readoutFunE2_ne_zero_Q`. -/
noncomputable def BSD_readoutCompUnitLocalE2_Q
    (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP : P ≠ 0) (hP2 : 2 • P.1 = 0) :
    (↥(BSD_compositum_Q 𝔮))ˣ :=
  Units.mk0
    ⟨BSD_readoutFunE2_Q (BSD_decompGroup_Q 𝔮.1) P hP hP2
        BSD_root0OfEmb_Q, by
      have h1 : BSD_readoutFunE2_Q (BSD_decompGroup_Q 𝔮.1)
            P hP hP2 BSD_root0OfEmb_Q
          = BSD_tensorEvalAtRoot_Q
              ((BSD_readoutInvUnitE2_Q
                  (BSD_decompGroup_Q 𝔮.1) P hP hP2).1 :
                BSD_SchaeferTensor_Q) := by
        rw [BSD_tensorEvalAtRoot_apply_Q,
          ← BSD_tensorSplit_apply_Q]
        have hval : ((BSD_readoutInvUnitE2_Q
                (BSD_decompGroup_Q 𝔮.1) P hP hP2).1 :
              BSD_SchaeferTensor_Q)
            = ((BSD_tensorInvIncl_Q _
                (BSD_readoutInvUnitE2_Q
                  (BSD_decompGroup_Q 𝔮.1) P hP hP2) :
              BSD_SchaeferTensor_Qˣ) :
              BSD_SchaeferTensor_Q) := rfl
        rw [hval, BSD_tensorSplit_readoutInvUnitE2_Q]
      rw [h1]
      exact BSD_tensorEvalAtRoot_mem_compositum_Q 𝔮 _⟩
    (by
      intro hcon
      have h2 := congrArg
        (fun x : ↥(BSD_compositum_Q 𝔮) =>
          (x : BSD_KbarQ)) hcon
      simp only [ZeroMemClass.coe_zero] at h2
      exact BSD_readoutFunE2_ne_zero_Q _ P hP hP2 _ h2)

open Classical in
/-- **The anchor at the E[2] readout**: the eval
    anchor sends the regularized readout class in
    `TA_D` to the class of the E[2]-regularized
    compositum readout unit. The exact parallel of
    `BSD_evalClassInv_readoutGen_Q` (generic points),
    with `BSD_tensorSplit_readoutInvUnitE2_Q` in
    place of the generic split lemma. -/
theorem BSD_evalClassInv_readoutE2_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1))
    (hP : P ≠ 0) (hP2 : 2 • P.1 = 0) :
    BSD_evalClassInv_Q 𝔮
        (BSD_classOfInv_Q _ (BSD_readoutInvUnit_Q 𝔮 P))
      = BSD_classOfComp_Q 𝔮
          (BSD_readoutCompUnitLocalE2_Q 𝔮 P hP hP2) := by
  rw [BSD_readoutInvUnit_of_E2_Q 𝔮 P hP hP2,
    BSD_evalClassInv_apply_Q]
  congr 1
  apply Units.ext
  apply Subtype.ext
  have hval : ((BSD_readoutInvUnitE2_Q
        (BSD_decompGroup_Q 𝔮.1) P hP hP2).1 :
      BSD_SchaeferTensor_Q)
    = ((BSD_tensorInvIncl_Q _
        (BSD_readoutInvUnitE2_Q
          (BSD_decompGroup_Q 𝔮.1) P hP hP2) :
      BSD_SchaeferTensor_Qˣ) : BSD_SchaeferTensor_Q) :=
    rfl
  rw [BSD_tensorInvEvalUnits_apply_Q,
    BSD_tensorEvalAtRoot_apply_Q, hval,
    ← BSD_tensorSplit_apply_Q,
    BSD_tensorSplit_readoutInvUnitE2_Q,
    BSD_readoutCompUnitLocalE2_Q, Units.val_mk0]

end Towers.BSD
