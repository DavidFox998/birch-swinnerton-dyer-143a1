import Towers.BSD.BSD_HMW_Step2a_SelmerContinuity
import Towers.BSD.BSD_HMW_Step2a_FiniteBridge

/-!
# BSD_VAN_ResHC — VAN programme, Lane A: the (RES-HC) socket

Programme: VAN-SOCKETS (David's T-MEP FIRE VAN-SOCKETS
PROGRAMME, 2026-12-31). Lane A is (RES-HC), produced-prime
halving control: the T4 residual of the β2 trace
(SCOPE-HALVING-CONTROL-RECORD-2026-12-31 §1, §3;
SCOPE-R1-RECORD-2026-12-31 §3). Record:
`k12-grounding/k14/van/VAN-PROGRAMME-RECORD-2026-12-31.md`
§§A1–A5, where the statement below is frozen verbatim
before any build.

Content of this module:

* `BSD_isVanishingFieldAt` — β1's conclusion at a place,
  packaged as a predicate on the field
  (`BSD_selmer_chi_vanishes_on_fixingSubgroup` is the
  existence theorem for it).
* `BSD_ResHC` — **the frozen socket**: β1's existential
  at the produced place, strengthened to include a
  §D.4-shaped lift `ρ` of the ghost's finite shadow in
  the vanishing field's fixing subgroup. This is a
  named unproved `Prop` (house socket discipline: a
  statement, carried as a hypothesis argument wherever
  consumed, never an axiom or instance).
* `BSD_ChiKill` — Route A1's production target, frozen
  in the same shape: a produced prime at which `χ_ξ`
  vanishes on the whole decomposition∩`D₂` locus, with
  a lift of the shadow there.
* Bricks A-1a/A-1b/A-2a: at a `χ_ξ`-killing prime the
  bottom field is a β1 field, so `(CHI-KILL)` discharges
  `(RES-HC)`; and local-class vanishing at a place
  implies `χ_ξ`-vanishing on that place's whole
  decomposition∩`D₂` locus (the rep computation inside
  β1's own proof, extracted).

No part of `(RES-HC)` is proved here. The ∀-form (every
produced prime, every lift) is *not* the frozen form:
it is expected false (record §A2).
-/

namespace Towers.BSD

/-- **β1's conclusion at a place, as a predicate.**
`F` is a vanishing field for `ξ` at `𝔓` if it is a
finite Galois intermediate field such that `χ_ξ`
vanishes at every `σ ∈ BSD_D2 ∩ BSD_decompGroup 𝔓.1`
fixing `F` pointwise. This is the conclusion shape of
`BSD_selmer_chi_vanishes_on_fixingSubgroup`, verbatim. -/
def BSD_isVanishingFieldAt (ξ : BSD_H1_E2) (𝔓 : BSD_PlaceK)
    (F : IntermediateField BSD_K43 BSD_Kbar43) : Prop :=
  FiniteDimensional BSD_K43 F ∧ IsGalois BSD_K43 F ∧
    ∀ σ : BSD_GK, ∀ hσ2 : σ ∈ BSD_D2,
      σ ∈ BSD_decompGroup 𝔓.1 → σ ∈ F.fixingSubgroup →
      (⟨σ, hσ2⟩ : BSD_D2) ∈ MonoidHom.ker (BSD_chi ξ)

/-- **β1 restated through the predicate**: every Selmer
class has a vanishing field at every place. This is
`BSD_selmer_chi_vanishes_on_fixingSubgroup` itself. -/
theorem BSD_isVanishingFieldAt_exists (ξ : BSD_H1_E2)
    (hξ : ξ ∈ BSD_Selmer2) (𝔓 : BSD_PlaceK) :
    ∃ F : IntermediateField BSD_K43 BSD_Kbar43,
      BSD_isVanishingFieldAt ξ 𝔓 F :=
  BSD_selmer_chi_vanishes_on_fixingSubgroup ξ hξ 𝔓

/-- **(RES-HC) — produced-prime halving control, FROZEN**
(VAN programme record §A1). For every Selmer class `ξ`,
resolvent-side field `M`, pre-chosen place `𝔓₀` with
β1 field `F₀`, production field `N₀ ⊇ M ⊔ F₀`, and
ghost `σ ∈ BSD_D2 ∩ M.fixingSubgroup`: there exist a
place `𝔓₁`, a lift `ρ` of `σ`'s `N₀`-shadow lying in
`BSD_D2` and in the decomposition group at `𝔓₁`, and a
β1 vanishing field `F` at `𝔓₁` whose fixing subgroup
contains `ρ`. With this in hand, β1 at `𝔓₁` evaluates
`χ_ξ ρ = 0` (trace step T4). The statement is the
operative ∃-form of SCOPE-HALVING-CONTROL §1: no
Frobenius clause on `𝔓₁` (production data, not
evaluation data), `F` ranging over all β1 fields at
`𝔓₁` (the constructed one is the smallest, §A1). -/
def BSD_ResHC : Prop :=
  ∀ (ξ : BSD_H1_E2), ξ ∈ BSD_Selmer2 →
  ∀ (M : IntermediateField BSD_K43 BSD_Kbar43)
      [FiniteDimensional BSD_K43 M] [IsGalois BSD_K43 M]
    (𝔓₀ : BSD_PlaceK)
    (F₀ : IntermediateField BSD_K43 BSD_Kbar43)
      [FiniteDimensional BSD_K43 F₀] [IsGalois BSD_K43 F₀],
    BSD_isVanishingFieldAt ξ 𝔓₀ F₀ →
  ∀ (N₀ : IntermediateField BSD_K43 BSD_Kbar43)
      [FiniteDimensional BSD_K43 N₀] [IsGalois BSD_K43 N₀],
    M ≤ N₀ → F₀ ≤ N₀ →
  ∀ σ : BSD_GK, σ ∈ BSD_D2 → σ ∈ M.fixingSubgroup →
    ∃ (𝔓₁ : BSD_PlaceK) (ρ : BSD_GK)
        (F : IntermediateField BSD_K43 BSD_Kbar43),
      ρ ∈ BSD_D2 ∧
      ρ ∈ BSD_decompGroup 𝔓₁.1 ∧
      BSD_restrictHom N₀ ρ = BSD_restrictHom N₀ σ ∧
      BSD_isVanishingFieldAt ξ 𝔓₁ F ∧
      ρ ∈ F.fixingSubgroup

/-- **(CHI-KILL) — Route A1's production target, FROZEN**
(VAN programme record §A1). Same data as `BSD_ResHC`;
the existential asks for a place at which `χ_ξ`
vanishes on the *whole* decomposition∩`D₂` locus, with
a lift of the ghost's shadow there. Strictly stronger
production content than `(RES-HC)` at that prime (the
bottom field then serves as the β1 field), and the
form in which the census machinery of record §A4 aims
at the socket: the vanishing is a finite-level
condition on the produced prime. -/
def BSD_ChiKill : Prop :=
  ∀ (ξ : BSD_H1_E2), ξ ∈ BSD_Selmer2 →
  ∀ (M : IntermediateField BSD_K43 BSD_Kbar43)
      [FiniteDimensional BSD_K43 M] [IsGalois BSD_K43 M]
    (𝔓₀ : BSD_PlaceK)
    (F₀ : IntermediateField BSD_K43 BSD_Kbar43)
      [FiniteDimensional BSD_K43 F₀] [IsGalois BSD_K43 F₀],
    BSD_isVanishingFieldAt ξ 𝔓₀ F₀ →
  ∀ (N₀ : IntermediateField BSD_K43 BSD_Kbar43)
      [FiniteDimensional BSD_K43 N₀] [IsGalois BSD_K43 N₀],
    M ≤ N₀ → F₀ ≤ N₀ →
  ∀ σ : BSD_GK, σ ∈ BSD_D2 → σ ∈ M.fixingSubgroup →
    ∃ (𝔓₁ : BSD_PlaceK) (ρ : BSD_GK),
      ρ ∈ BSD_D2 ∧
      ρ ∈ BSD_decompGroup 𝔓₁.1 ∧
      BSD_restrictHom N₀ ρ = BSD_restrictHom N₀ σ ∧
      ∀ τ : BSD_GK, τ ∈ BSD_decompGroup 𝔓₁.1 →
        ∀ hτ2 : τ ∈ BSD_D2,
          (⟨τ, hτ2⟩ : BSD_D2) ∈ MonoidHom.ker (BSD_chi ξ)

/-- **Brick A-1a.** At a place where `χ_ξ` vanishes on
the whole decomposition∩`D₂` locus, the bottom field
is a β1 vanishing field: its fixing subgroup is `⊤`
(`IntermediateField.fixingSubgroup_bot`), so the
fixing hypothesis in β1's conclusion is vacuous and
the conclusion is the assumed vanishing itself. -/
theorem BSD_isVanishingFieldAt_bot_of_chi_vanishing
    (ξ : BSD_H1_E2) (𝔓 : BSD_PlaceK)
    (Hχ : ∀ τ : BSD_GK, τ ∈ BSD_decompGroup 𝔓.1 →
      ∀ hτ2 : τ ∈ BSD_D2,
        (⟨τ, hτ2⟩ : BSD_D2) ∈ MonoidHom.ker (BSD_chi ξ)) :
    BSD_isVanishingFieldAt ξ 𝔓 ⊥ := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro σ hσ2 hσD _hσF
  exact Hχ σ hσD hσ2

set_option maxHeartbeats 1600000 in
/-- **Brick A-2a.** If the local class of `ξ` at a
subgroup `D` vanishes (`BSD_restrictionE2 D ξ = 0`),
then `χ_ξ` vanishes on the whole of `D ∩ BSD_D2`:
a representing cocycle of `ξ` restricts to a
coboundary on `D`, coboundary values at `D₂` elements
are zero (`D₂` fixes `E[2]` pointwise), and `χ_ξ` at a
`D₂` element is that cocycle value
(`BSD_chi_eq_of_rep`) — the computation inside β1's
proof, extracted as the bridge from local-class
vanishing to character vanishing. -/
theorem BSD_chi_vanishing_of_restrictionE2_eq_zero
    (ξ : BSD_H1_E2) (D : Subgroup BSD_GK)
    (hη : BSD_restrictionE2 D ξ = 0) :
    ∀ τ : BSD_GK, τ ∈ D → ∀ hτ2 : τ ∈ BSD_D2,
      (⟨τ, hτ2⟩ : BSD_D2) ∈ MonoidHom.ker (BSD_chi ξ) := by
  classical
  intro τ hτD hτ2
  obtain ⟨z, hz⟩ := QuotientAddGroup.mk'_surjective
    (AddMonoidHom.range BSD_coboundaryE2) ξ
  have hmem : BSD_restrictCocycleE2 D z ∈
      AddMonoidHom.range (BSD_coboundaryOfE2 D) := by
    have h0 : QuotientAddGroup.mk'
        (AddMonoidHom.range (BSD_coboundaryOfE2 D))
        (BSD_restrictCocycleE2 D z) = 0 :=
      (BSD_restrictionE2_mk' D z).symm.trans
        ((congrArg (BSD_restrictionE2 D) hz).trans hη)
    have h0' : QuotientAddGroup.mk'
        (AddMonoidHom.range (BSD_coboundaryOfE2 D))
        (BSD_restrictCocycleE2 D z) =
        QuotientAddGroup.mk'
          (AddMonoidHom.range (BSD_coboundaryOfE2 D)) 0 := by
      rw [map_zero]; exact h0
    have hsub := QuotientAddGroup.eq_iff_sub_mem.mp h0'
    rwa [sub_zero] at hsub
  obtain ⟨S, hS⟩ := hmem
  have hz0 : z.1 τ = 0 := by
    have h1 : ((BSD_restrictCocycleE2 D z).1 ⟨τ, hτD⟩ :
        BSD_E2).1 = (z.1 τ : BSD_E2).1 :=
      BSD_restrictCocycleE2_apply D z ⟨τ, hτD⟩
    have h2 : ((BSD_restrictCocycleE2 D z).1 ⟨τ, hτD⟩ :
        BSD_E2).1 = ((0 : BSD_E2)).1 := by
      have hval : (BSD_restrictCocycleE2 D z).1 ⟨τ, hτD⟩ = 0 := by
        apply Subtype.ext
        show ((BSD_restrictCocycleE2 D z).1 ⟨τ, hτD⟩ :
            BSD_E2).1 = ((0 : BSD_E2)).1
        rw [← hS, BSD_coboundaryOfE2_apply]
        have hfix : BSD_galoisAction τ S.1 = S.1 := by
          have h7 := congrArg
            (fun P : BSD_E2 => (P : BSD_E143Points BSD_Kbar43))
            (BSD_mem_D2.mp hτ2 S)
          rwa [BSD_galoisActionE2_apply] at h7
        show BSD_galoisAction τ S.1 - S.1 = ((0 : BSD_E2)).1
        rw [hfix]; exact sub_self _
      exact congrArg Subtype.val hval
    exact Subtype.ext (h1.symm.trans h2)
  rw [MonoidHom.mem_ker, BSD_chi_eq_of_rep ξ z hz,
    BSD_cocycleD2_homFun_apply]
  have h3 : (BSD_restrictCocycleE2 BSD_D2 z).1 ⟨τ, hτ2⟩ = 0 := by
    apply Subtype.ext
    show ((BSD_restrictCocycleE2 BSD_D2 z).1 ⟨τ, hτ2⟩ :
        BSD_E2).1 = ((0 : BSD_E2)).1
    rw [BSD_restrictCocycleE2_apply]
    exact congrArg Subtype.val hz0
  rw [h3]; simp

/-- **Brick A-1b — `(CHI-KILL)` discharges `(RES-HC)`.**
At a `χ_ξ`-killing prime, the bottom field is a β1
vanishing field (brick A-1a) and every element —
in particular the produced lift `ρ` — lies in its
fixing subgroup. This is the reduction that turns
Route A1's remaining content into the single
production statement `(CHI-KILL)` (record §A4). -/
theorem BSD_ResHC_of_chiKill (H : BSD_ChiKill) : BSD_ResHC := by
  intro ξ hξ M _ _ 𝔓₀ F₀ _ _ hF₀ N₀ _ _ hMN₀ hF₀N₀ σ hσ2 hσM
  obtain ⟨𝔓₁, ρ, hρ2, hρD, hρlift, hχ⟩ :=
    H ξ hξ M 𝔓₀ F₀ hF₀ N₀ hMN₀ hF₀N₀ σ hσ2 hσM
  refine ⟨𝔓₁, ρ, ⊥, hρ2, hρD, hρlift,
    BSD_isVanishingFieldAt_bot_of_chi_vanishing ξ 𝔓₁ hχ, ?_⟩
  rw [IntermediateField.fixingSubgroup_bot]
  exact Subgroup.mem_top ρ

end Towers.BSD
