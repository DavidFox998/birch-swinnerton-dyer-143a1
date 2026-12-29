import Towers.BSD.BSD_SchaeferKStepDelta
import Towers.BSD.BSD_SchaeferKummerComp
import Towers.BSD.BSD_SchaeferKummerEvalE2

namespace Towers.BSD

/-! # (A)-core, SIGN-CARRYING form: the signed δ-square
    (SQ-δ)

David's RULING 1 (T-MEP 2026-12-25 00:00 PST): the
corrected, sign-carrying form of the (A)-core is
ADOPTED.  Record: READOUT-RECORD-2026-12-24
§R1-SIGNED (BEFORE/AFTER + consumer trace), probe
ACORE-COMPUTE-2026-12-25.py (TRUE on all house
data).

## BEFORE (dead, never restated as a mechanism)

The (A)-core's (J1) was routed through the
RelD-sign vanishing statement S(𝔮): for every
hc class c, every representative ρ of res_D c.1
and every σ ∈ RelD(𝔮), signVec(ρ(σ), r₀) = 1.
S(𝔮₁₃ₐ) is FALSE, refuted exactly (probe
S-COMPUTE-2026-12-24.py, record §R1-J.6): at
the certified class c₆₅ (Φ c = [16 − θ], mask
65) the sign is −1 (F₂ bit 1) at EVERY
σ ∈ RelD(𝔮₁₃ₐ) lifting (23), for every
representing ρ — forced by Frobenius on
M₁₃ = ℚ₁₃(√5) negating √(ι₀a), since
ι₀(16 − θ) ≡ 5 (mod 13) and 5 is a nonsquare
mod 13.  S(𝔮₁₁ₐ) is true on house data (the
sign at c₆₅ is +1: ι₀(16 − θ) ≡ 9, a square).
The per-generator resSq form at 𝔮₁₃ₐ is
likewise FALSE (§R1-J.4: leg13a(Φ c₆₅) = 1
with e 1 = 0).  Neither dead form is used
anywhere in this file: the sign is CARRIED,
not vanished.

## AFTER (this file): (SQ-δ), the signed
## δ-square

For x = res_D c.1 ∈ localCond D written as a
sum of local Kummer classes of points Pᵢ, the
transfer class Ψ = ∏ᵢ [transfer of the local
readout unit at Pᵢ] satisfies, in
H¹(Fix ⊓ D, μ₂(TA)),

  δ_{Fix⊓D}(Ψ) = T1Shadow(x) · ∏ᵢ discr_𝔮(Pᵢ),

where the discrepancy factor

  discr_𝔮(P) := δ_{Fix⊓D}([transfer(readout P)])
                / δ-inv_{Fix⊓D}([readoutInvUnit P])

is carried as an explicit group element — NO
factor is asserted to be 1.  Together with the
standalone δ identity δ_{Fix⊓D}(Φ c) =
T1Shadow(res_D c.1) (proved below), the
discrepancy class Φ c / Ψ has δ = (∏ discr)⁻¹,
carried exactly.  The row completion
(A-SIGNED α/β) — the signed criteria reading
the (par, leg) rows of a class off its
δ-components at general δ and general NormSq —
is priced at 1,200–2,000 lines (record
§R1-SIGNED, PRICE) and is NOT in this file;
this file is the (A)-core up to that joint.
(B+) is not consumed here.

## Honesty lines

Model-internal.  No S-vanishing, no
per-generator resSq, no (A-gen) (FALSE in
general).  The Λ* functional of the consumer
trace is SIGNED: Λ*(x) = leg11a + leg11b +
leg13a + leg13b = e 1 on the span, with the
forced −1 at 13a (leg13a(Φ c₆₅) = 1) carried
inside it and cancelled by leg13b(Φ c₆₅) = 1;
the consumed content e 1 = 0 is unchanged.
No finiteness / Sel² = 0 / Ш[2] = 0 claim.
(BRIDGE) is not consumed and is not described
as discharged.  (A10)-at-cut is not consumed
at this joint (its scope is site 1).
(hγ) state, exact: held at (★), carried as a
named hypothesis in {SUnitGen, (hγ),
(A10)-at-cut}, NOT discharged. -/

/-- **The δ identity, standalone** (the calc
    inside `BSD_kummerDeltaOf_comparison_eq_one_
    of_restriction_eq_zero_Q`, KStepDelta, lifted
    to a named identity): the `Fix ⊓ D` Kummer
    class of the comparison value `Φ c` is the
    T1-shadow of the restricted class. -/
theorem BSD_kummerDeltaOf_comparison_Q
    (𝔮 : BSD_PlaceQ) (c : BSD_H1_contQ) :
    BSD_kummerDeltaOf_Q
        (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1)
        (Additive.toMul (BSD_comparison_Q c))
      = BSD_T1Shadow_Q 𝔮
          (BSD_restrictionE2_Q (BSD_decompGroup_Q 𝔮.1)
            c.1) := by
  have hval : Additive.toMul (BSD_comparison_Q c)
      = BSD_SchaeferClassOf_Q (BSD_PhiContUnit_Q c) :=
    rfl
  have h2 : BSD_kummerDeltaOf_Q BSD_FixSubgroup_Q
        (BSD_SchaeferClassOf_Q (BSD_PhiContUnit_Q c))
      = BSD_T1_Q (BSD_PhiContRep_Q c).1 := by
    rw [BSD_kummerDeltaOf_fix_Q]
    exact (BSD_PhiContUnit_spec_Q c).1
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

open Classical in
/-- **The unified transfer class of a local
    point**: the square class in `L` of the
    transfer of the local compositum readout
    unit at `P` — the generic readout
    (`BSD_readoutCompUnitLocal_Q`) away from
    2-torsion, the E[2]-regularized readout
    (`BSD_readoutCompUnitLocalE2_Q`) at
    2-torsion points, and `1` at `P = 0`.  The
    case split mirrors `BSD_readoutInvUnit_Q`
    exactly, so the discrepancy below compares
    like with like. -/
noncomputable def BSD_readoutTransferClass_Q
    (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1)) :
    BSD_SchaeferSqClasses_Q :=
  if hP : P = 0 then 1
  else if h2 : 2 • P.1 = 0 then
    BSD_SchaeferClassOf_Q (BSD_transferComp_Q 𝔮
      (BSD_readoutCompUnitLocalE2_Q 𝔮 P hP h2))
  else
    BSD_SchaeferClassOf_Q (BSD_transferComp_Q 𝔮
      (BSD_readoutCompUnitLocal_Q 𝔮 P h2))

/-- **The discrepancy factor** `discr_𝔮(P)` of
    §R1-J.1 / §R1-SIGNED (SQ-δ): the ratio of the
    `Fix ⊓ D` Kummer class of the transferred
    readout class to the invariant-subalgebra
    Kummer class of the readout unit, in
    `H¹(Fix ⊓ D, μ₂(TA))`.  It is carried as an
    explicit group element; it is NOT asserted
    to be `1` (at 13a the sign it carries is
    the forced −1 of the c₆₅ refutation). -/
noncomputable def BSD_discr_Q (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1)) :
    BSD_H1Mu2Of_Q
      (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1) :=
  BSD_kummerDeltaOf_Q _
      (BSD_readoutTransferClass_Q 𝔮 P)
    * (BSD_kummerDeltaInv_Q
        (inf_le_right :
          BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1
            ≤ BSD_decompGroup_Q 𝔮.1)
        (BSD_classOfInv_Q _
          (BSD_readoutInvUnit_Q 𝔮 P)))⁻¹

/-- **The generator step of (SQ-δ)**: the
    `Fix ⊓ D` Kummer class of the transfer
    class at `P` is the T1-shadow of the local
    Kummer class of `P`, times the carried
    discrepancy `discr_𝔮(P)`.  Definitional
    given (D7)
    (`BSD_kummerDeltaInv_T1Shadow_Q`), which
    identifies the denominator of `discr`. -/
theorem BSD_kummerDeltaOf_readoutTransferClass_Q
    (𝔮 : BSD_PlaceQ)
    (P : BSD_kummerDomain_Q (BSD_decompGroup_Q 𝔮.1)) :
    BSD_kummerDeltaOf_Q
        (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1)
        (BSD_readoutTransferClass_Q 𝔮 P)
      = BSD_T1Shadow_Q 𝔮 (BSD_kummerClass_Q _ P)
        * BSD_discr_Q 𝔮 P := by
  have h1 : BSD_discr_Q 𝔮 P
      = BSD_kummerDeltaOf_Q _
          (BSD_readoutTransferClass_Q 𝔮 P)
        * (BSD_T1Shadow_Q 𝔮
            (BSD_kummerClass_Q _ P))⁻¹ := by
    unfold BSD_discr_Q
    rw [BSD_kummerDeltaInv_T1Shadow_Q]
  rw [h1,
    mul_comm (BSD_T1Shadow_Q 𝔮
      (BSD_kummerClass_Q _ P)) _,
    mul_assoc, inv_mul_cancel, mul_one]

/-- **(SQ-δ), the signed δ-square**: for every
    class `x` in the local condition at `D`
    there are a transfer class `Ψ` and a
    discrepancy `Δ` in the subgroup generated
    by the values `discr_𝔮(P)` with

      δ_{Fix⊓D}(Ψ) = T1Shadow(x) · Δ.

    No factor is asserted to be `1`: `Δ` is
    the carried sign content of the (A)-core.
    Proof: closure induction on the local
    condition; the generator step is
    `BSD_kummerDeltaOf_readoutTransferClass_Q`,
    additivity of the shadow is
    `BSD_T1Shadow_add_Q`. -/
theorem BSD_signedSquare_of_mem_localCond_Q
    (𝔮 : BSD_PlaceQ)
    {x : BSD_H1_localE2_Q (BSD_decompGroup_Q 𝔮.1)}
    (hx : x ∈ BSD_localCond_Q
      (BSD_decompGroup_Q 𝔮.1)) :
    ∃ Ψ : BSD_SchaeferSqClasses_Q,
      ∃ Δ : BSD_H1Mu2Of_Q
          (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1),
        BSD_kummerDeltaOf_Q
            (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1)
            Ψ
          = BSD_T1Shadow_Q 𝔮 x * Δ
        ∧ Δ ∈ Subgroup.closure
            (Set.range (BSD_discr_Q 𝔮)) := by
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
      obtain ⟨P, rfl⟩ := hy
      exact ⟨BSD_readoutTransferClass_Q 𝔮 P,
        BSD_discr_Q 𝔮 P,
        BSD_kummerDeltaOf_readoutTransferClass_Q 𝔮 P,
        Subgroup.subset_closure ⟨P, rfl⟩⟩
  | zero =>
      refine ⟨1, 1, ?_, Subgroup.one_mem _⟩
      rw [map_one, BSD_T1Shadow_zero_Q, mul_one]
  | add y z _ _ ihy ihz =>
      obtain ⟨Ψ₁, Δ₁, h₁, hΔ₁⟩ := ihy
      obtain ⟨Ψ₂, Δ₂, h₂, hΔ₂⟩ := ihz
      refine ⟨Ψ₁ * Ψ₂, Δ₁ * Δ₂, ?_,
        Subgroup.mul_mem _ hΔ₁ hΔ₂⟩
      rw [map_mul, h₁, h₂, BSD_T1Shadow_add_Q,
        mul_mul_mul_comm]
  | neg y _ ihy =>
      obtain ⟨Ψ, Δ, h, hΔ⟩ := ihy
      have hT : BSD_T1Shadow_Q 𝔮 (-y)
          = (BSD_T1Shadow_Q 𝔮 y)⁻¹ := by
        have hsum := BSD_T1Shadow_add_Q 𝔮 y (-y)
        rw [add_neg_cancel, BSD_T1Shadow_zero_Q]
          at hsum
        have hmul : BSD_T1Shadow_Q 𝔮 (-y)
            * BSD_T1Shadow_Q 𝔮 y = 1 := by
          rw [mul_comm]
          exact hsum.symm
        exact eq_inv_of_mul_eq_one_left hmul
      refine ⟨Ψ⁻¹, Δ⁻¹, ?_, Subgroup.inv_mem _ hΔ⟩
      rw [map_inv, h, hT, mul_inv_rev, mul_comm]

/-- **(SQ-δ) at a continuous class**: if
    `res_D c.1` lies in the local condition at
    `D`, there are `Ψ` and a carried discrepancy
    `Δ` (in the subgroup generated by the
    `discr_𝔮` values) with
    `δ_{Fix⊓D}(Ψ) = T1Shadow(res_D c.1) · Δ`,
    and the discrepancy class `Φ c / Ψ` has

      δ_{Fix⊓D}(Φ c / Ψ) = Δ⁻¹,

    by the standalone δ identity.  This is the
    exact interface the row completion
    (A-SIGNED) consumes: the rows of `Φ c` are
    read off `Ψ` and the carried `Δ⁻¹`, with
    the sign inside `Δ` explicit — never
    vanished. -/
theorem BSD_signedSquare_Q (𝔮 : BSD_PlaceQ)
    (c : BSD_H1_contQ)
    (hc : BSD_restrictionE2_Q (BSD_decompGroup_Q 𝔮.1)
        c.1
      ∈ BSD_localCond_Q (BSD_decompGroup_Q 𝔮.1)) :
    ∃ Ψ : BSD_SchaeferSqClasses_Q,
      ∃ Δ : BSD_H1Mu2Of_Q
          (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1),
        BSD_kummerDeltaOf_Q
            (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1)
            Ψ
          = BSD_T1Shadow_Q 𝔮
              (BSD_restrictionE2_Q
                (BSD_decompGroup_Q 𝔮.1) c.1) * Δ
        ∧ Δ ∈ Subgroup.closure
            (Set.range (BSD_discr_Q 𝔮))
        ∧ BSD_kummerDeltaOf_Q
            (BSD_FixSubgroup_Q ⊓ BSD_decompGroup_Q 𝔮.1)
            (Additive.toMul (BSD_comparison_Q c) / Ψ)
          = Δ⁻¹ := by
  obtain ⟨Ψ, Δ, hΨ, hΔ⟩ :=
    BSD_signedSquare_of_mem_localCond_Q 𝔮 hc
  refine ⟨Ψ, Δ, hΨ, hΔ, ?_⟩
  rw [map_div, BSD_kummerDeltaOf_comparison_Q, hΨ,
    div_eq_mul_inv, mul_inv_rev,
    mul_comm (Δ⁻¹) _, ← mul_assoc, mul_inv_cancel,
    one_mul]

end Towers.BSD
