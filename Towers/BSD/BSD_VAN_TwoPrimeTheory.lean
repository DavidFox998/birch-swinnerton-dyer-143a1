import Towers.BSD.BSD_VAN_TwoPrimeJoint

/-!
# VAN — TWO-PRIME NEW-THEORY PROGRAMME (T-MEP 2027-01-01 19:17 PST)

Theory bricks around the frozen `BSD_TwoPrimeJoint` (produced-choice
∃ form, = `BSD_KappaPlaceExists` = SOCKET-B3).  This module does NOT
discharge `BSD_TwoPrimeJoint` and does NOT assert it.  It lands the
three pieces of the programme that stand on their own:

* §A. The degenerate Selmer class: `BSD_chi 0 = 0`, hence `F₀ = ⊥`
  is a β1 vanishing field at `ξ = 0` at every place.  The frozen
  statement quantifies over ALL Selmer classes, including `0`, and
  over `M = ⊥`, `F₀ = ⊥`; at that corner its hypotheses collapse to
  `σ ∈ BSD_D2`, a place outside `BSD_S43`, and a produced prime
  `𝔓N` with `τ₀` stabilizing it.  Nothing in the hypotheses at
  that corner sees `ξ`, `χ`, or the vanishing field.
* §B. The stage link (necessary condition): a closure-level joint
  witness `(𝔓t, d)` contracts, at every finite Galois stage
  `L ⊇ N₀`, to a stage element `BSD_restrictHom L d` lying in the
  stage decomposition group at `𝔓₀`, fixing `N₀` pointwise, and
  transporting the stage contraction of `𝔓t`.  Contraction is
  `BSD_GK`-equivariant (`BSD_contractedPrimeM_smul`), so a stage
  failure propagates UP: no larger stage repairs it.
* §C. The stage obstruction (the Klein ⟨a⟩ answer, in-tree form):
  if at some finite Galois stage `L ⊇ N₀` the kernel side collapses
  (every closure element of `BSD_decompGroup 𝔓₀.1` trivial on `N₀`
  is trivial on `L` — the stage form of
  `Gal(L/N₀) ∩ D_L(𝔓₀) = {e}`) and `BSD_restrictHom L σ` moves
  every stage contraction of a prime over `𝔓N`, then the joint
  conclusion at that configuration is FALSE.  The V4 stage of
  `van/out/TWOPRIME-REALIZE-PROBE.py` (7 PASS / 0 FAIL) realizes
  both stage hypotheses together with every other §14 hypothesis
  checkable at a finite stage.
-/

namespace Towers.BSD

open NumberField IntermediateField WeierstrassCurve Polynomial
open scoped Pointwise

noncomputable section

-- ============================================================
-- §A. The degenerate Selmer class ξ = 0
-- ============================================================

/-- **χ of the zero class is the trivial hom** (`1` in
`MonoidHom` notation: there is no `Zero` instance on
`BSD_D2 →* Multiplicative BSD_E2` at the pin).  The zero cocycle
represents `0`, and `BSD_chi` is representative-independent
(`BSD_chi_eq_of_rep`); the hom of the zero cocycle is trivial. -/
theorem BSD_chi_zero : BSD_chi 0 = 1 := by
  have hz : QuotientAddGroup.mk' (AddMonoidHom.range BSD_coboundaryE2)
      (0 : BSD_cocycleSubgroupE2) = (0 : BSD_H1_E2) := map_zero _
  rw [BSD_chi_eq_of_rep 0 0 hz]
  ext σ
  have h0 : BSD_restrictCocycleE2 BSD_D2 (0 : BSD_cocycleSubgroupE2) = 0 :=
    map_zero _
  simp [BSD_cocycleD2_homFun_apply, h0]

/-- **`F₀ = ⊥` at `ξ = 0`.** At the zero Selmer class the β1
vanishing-field predicate holds with the bottom field at every
place: `χ₀` vanishes on the whole decomposition∩`D₂` locus
because `χ₀ = 0` (`BSD_isVanishingFieldAt_bot_of_chi_vanishing`). -/
theorem BSD_isVanishingFieldAt_zero_bot (𝔓 : BSD_PlaceK) :
    BSD_isVanishingFieldAt 0 𝔓 ⊥ := by
  apply BSD_isVanishingFieldAt_bot_of_chi_vanishing
  intro τ _ hτ2
  rw [MonoidHom.mem_ker, BSD_chi_zero]
  exact MonoidHom.one_apply _

/-- `0` is a Selmer class (the Selmer group is a subgroup). -/
theorem BSD_zero_mem_selmer2 : (0 : BSD_H1_E2) ∈ BSD_Selmer2 :=
  zero_mem _

-- ============================================================
-- §B. The stage link: closure joint ⇒ stage joint at every L
-- ============================================================

/-- **Stage link (necessary condition for the joint
prescription).** Let `L ⊇ N₀` be finite Galois.  From a
closure-level joint witness — `d ∈ BSD_decompGroup 𝔓₀.1` with
`BSD_restrictHom N₀ d = 1` and `d⁻¹ • 𝔓t = σ⁻¹ • 𝔓t` at a
produced prime `𝔓t` — the stage element
`g := BSD_restrictHom L d` satisfies all three stage conditions
at once: it lies in the stage decomposition group (the
stabilizer of the `L`-contraction of `𝔓₀.1`, by §D.5), it fixes
`N₀` pointwise, and it transports the `L`-contraction of `𝔓t`
exactly as `BSD_restrictHom L σ` does.  Hence the frozen
statement implies its stage form at EVERY finite Galois stage;
a single stage at which the stage form fails refutes the
closure statement at that configuration. -/
theorem BSD_twoPrimeJoint_stage_link
    (N₀ L : IntermediateField BSD_K43 BSD_Kbar43)
    [FiniteDimensional BSD_K43 N₀] [IsGalois BSD_K43 N₀]
    [FiniteDimensional BSD_K43 L] [IsGalois BSD_K43 L]
    (_hNL : N₀ ≤ L)
    (σ : BSD_GK) (𝔓₀ : BSD_PlaceK) (𝔓t : Ideal BSD_IntClosureK)
    (d : BSD_GK) (hd0 : d ∈ BSD_decompGroup 𝔓₀.1)
    (hdN : BSD_restrictHom N₀ d = 1)
    (htrans : d⁻¹ • 𝔓t = σ⁻¹ • 𝔓t) :
    BSD_restrictHom L d ∈
        MulAction.stabilizer Gal(↥L/BSD_K43)
          (BSD_contractedPrimeM L 𝔓₀.1) ∧
      (∀ x : ↥N₀, ∀ hx : (x : BSD_Kbar43) ∈ L,
        BSD_restrictHom L d ⟨(x : BSD_Kbar43), hx⟩ =
          ⟨(x : BSD_Kbar43), hx⟩) ∧
      (BSD_restrictHom L d)⁻¹ • BSD_contractedPrimeM L 𝔓t =
        (BSD_restrictHom L σ)⁻¹ • BSD_contractedPrimeM L 𝔓t := by
  haveI : 𝔓₀.1.IsPrime := 𝔓₀.2.1
  refine ⟨?_, ?_, ?_⟩
  · rw [← BSD_Cheb_decompGroup_map_restrictHom L 𝔓₀.1]
    exact Subgroup.mem_map.mpr ⟨d, hd0, rfl⟩
  · intro x hx
    apply Subtype.ext
    have e1 : ((BSD_restrictHom L d ⟨(x : BSD_Kbar43), hx⟩ :
        ↥L) : BSD_Kbar43) = d (x : BSD_Kbar43) :=
      BSD_restrictHom_apply_coe L d ⟨(x : BSD_Kbar43), hx⟩
    have e2 : d (x : BSD_Kbar43) = (x : BSD_Kbar43) := by
      have h := BSD_restrictHom_apply_coe N₀ d x
      rw [hdN] at h
      rw [← h]
      rfl
    rw [e1, e2]
  · have e1 : BSD_contractedPrimeM L (d⁻¹ • 𝔓t) =
        (BSD_restrictHom L d)⁻¹ • BSD_contractedPrimeM L 𝔓t := by
      rw [BSD_contractedPrimeM_smul, map_inv]
    have e2 : BSD_contractedPrimeM L (σ⁻¹ • 𝔓t) =
        (BSD_restrictHom L σ)⁻¹ • BSD_contractedPrimeM L 𝔓t := by
      rw [BSD_contractedPrimeM_smul, map_inv]
    rw [htrans] at e1
    rw [e1] at e2
    exact e2

-- ============================================================
-- §C. The stage obstruction
-- ============================================================

/-- **Stage obstruction.** Fix a §14 configuration
`(σ, 𝔓₀, N₀, 𝔓N)`.  Suppose a finite Galois stage `L ⊇ N₀`
satisfies the two Klein-⟨a⟩ stage hypotheses:

* (H1, kernel side) every `d ∈ BSD_decompGroup 𝔓₀.1` with
  `BSD_restrictHom N₀ d = 1` already has
  `BSD_restrictHom L d = 1` — the stage form of
  `Gal(L/N₀) ∩ D_L(𝔓₀) = {e}`;
* (H2, transporter side) `BSD_restrictHom L σ` lies in the
  stabilizer of NO `L`-contraction of a closure prime over
  `𝔓N` — the stage form of "no `σ`-fixed prime in the produced
  fiber".

Then NO produced prime and NO kernel element realize the joint
prescription at this configuration: the conclusion of
`BSD_TwoPrimeJoint` at `(σ, 𝔓₀, N₀, 𝔓N)` is false.  The proof
is the stage link (§B) read contrapositively at this one stage:
the witness would contract to a stage element that is both `1`
(by H1) and a transporter (by §B), forcing
`BSD_restrictHom L σ` to stabilize the contraction, against H2.
Larger stages cannot repair this: any larger stage contracts
back to `L`. -/
theorem BSD_twoPrimeJoint_stage_obstruction
    (N₀ L : IntermediateField BSD_K43 BSD_Kbar43)
    [FiniteDimensional BSD_K43 N₀] [IsGalois BSD_K43 N₀]
    [FiniteDimensional BSD_K43 L] [IsGalois BSD_K43 L]
    (σ : BSD_GK) (𝔓₀ : BSD_PlaceK)
    (𝔓N : Ideal (NumberField.RingOfIntegers N₀))
    (H1 : ∀ d : BSD_GK, d ∈ BSD_decompGroup 𝔓₀.1 →
      BSD_restrictHom N₀ d = 1 → BSD_restrictHom L d = 1)
    (H2 : ∀ 𝔓t : Ideal BSD_IntClosureK, 𝔓t.IsPrime →
      BSD_contractedPrimeM N₀ 𝔓t = 𝔓N →
      BSD_restrictHom L σ ∉
        MulAction.stabilizer Gal(↥L/BSD_K43)
          (BSD_contractedPrimeM L 𝔓t)) :
    ¬ ∃ 𝔓t : Ideal BSD_IntClosureK, 𝔓t.IsPrime ∧
        BSD_contractedPrimeM N₀ 𝔓t = 𝔓N ∧
        ∃ d ∈ BSD_decompGroup 𝔓₀.1, BSD_restrictHom N₀ d = 1 ∧
          d⁻¹ • 𝔓t = σ⁻¹ • 𝔓t := by
  rintro ⟨𝔓t, hpr, hctr, d, hd0, hdN, htrans⟩
  have hdL : BSD_restrictHom L d = 1 := H1 d hd0 hdN
  have e1 : BSD_contractedPrimeM L (d⁻¹ • 𝔓t) =
      BSD_contractedPrimeM L 𝔓t := by
    rw [BSD_contractedPrimeM_smul, map_inv, hdL, inv_one, one_smul]
  have e2 : BSD_contractedPrimeM L (σ⁻¹ • 𝔓t) =
      (BSD_restrictHom L σ)⁻¹ • BSD_contractedPrimeM L 𝔓t := by
    rw [BSD_contractedPrimeM_smul, map_inv]
  rw [htrans] at e1
  have hP : (BSD_restrictHom L σ)⁻¹ • BSD_contractedPrimeM L 𝔓t =
      BSD_contractedPrimeM L 𝔓t := by rw [← e2, ← e1]
  have hstab : BSD_restrictHom L σ ∈
      MulAction.stabilizer Gal(↥L/BSD_K43)
        (BSD_contractedPrimeM L 𝔓t) := by
    rw [MulAction.mem_stabilizer_iff]
    have h := congrArg (fun P => (BSD_restrictHom L σ) • P) hP
    rw [smul_inv_smul] at h
    exact h.symm
  exact H2 𝔓t hpr hctr hstab

end

end Towers.BSD
