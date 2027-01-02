import Towers.BSD.BSD_VAN_KappaPlaceExists

/-!
# VAN — TWO-PRIME JOINT PRESCRIPTION (Item 2, T-MEP 2027-01-01 18:32 PST)

Freeze + consumption only.  This module does NOT discharge the
statement below, and does NOT assert it.

**The frozen statement** `BSD_TwoPrimeJoint`: at a §14 configuration
(the full `BSD_KappaPlaceExists` prefix), PRODUCE a closure prime
`𝔓t` over the given produced prime `𝔓N` carrying the JOINT
prescription simultaneously:

* stabilizer side (pre-chosen prime): the transporting element `d`
  lies in `BSD_decompGroup 𝔓₀.1`, i.e. it stabilizes the pre-chosen
  prime's closure prime;
* transporter side (produced prime): `d` lies in
  `ker (BSD_restrictHom N₀)` and `d⁻¹ • 𝔓t = σ⁻¹ • 𝔓t`.

It does NOT require `σ ∈ BSD_decompGroup 𝔓t`: the fixed-prime form
(`BSD_kappaPlaceExists_of_fixed_prime`'s hypothesis `hfix`) is
banked FALSE at the Klein control (record §16(d)/§20) and is not
restated here as a route.

**Consumption (exact).** `BSD_TwoPrimeJoint` is, by the landed
`BSD_kappaPlaceExists_iff_transporter`, logically equivalent to
`BSD_KappaPlaceExists` — which after record §19 IS
`BSD_SocketB3Joint`.  So the frozen statement is exactly strong
enough to discharge the named produced prime-existence input of
`BSD_VAN_KappaPlaceExists.lean`, neither stronger (it is the
transporter RHS verbatim) nor weaker, and the finite-stage form
below is the §9 shape a proof would have to supply at the produced
prime.

**Probe / STOP (record draft, TWOPRIME-RECORD-SECTIONS).**
Finite-stage probe `van/out/TWOPRIME_PROBE.py` (+ `.log`):
satisfiable at the A₃ stage (produced σ-fixed prime, `d = e`) and
at the Klein ⟨ab⟩ control (witness `d = ab`, where the fixed-prime
route fails outright); FAILS at the Klein ⟨a⟩ boundary stage
(candidates `ker ∩ D₀-stage = {e}` only, no σ-fixed prime in the
fiber, so `e` transports nowhere in the fiber).  The discharge is
therefore STOPPED: the stage-universal joint form is false, and no
input in stock (vendored Chebotarev: one chosen prime / one class;
house wrappers: same shape; B-2c: kernel transitivity on one fiber
alone) excludes or repairs that stage shape.
-/

namespace Towers.BSD

open NumberField IntermediateField WeierstrassCurve Polynomial
open scoped Pointwise

noncomputable section

/-- **TWO-PRIME JOINT PRESCRIPTION — FROZEN (produced-choice form).**
The §14 prefix verbatim; the conclusion produces `𝔓t` over `𝔓N`
and a single kernel element `d` meeting the pre-chosen prime's
stabilizer condition (`d ∈ BSD_decompGroup 𝔓₀.1`) and the produced
prime's transporter condition (`d⁻¹ • 𝔓t = σ⁻¹ • 𝔓t`)
simultaneously.  This is the transporter right-hand side of
`BSD_kappaPlaceExists_iff_transporter`, named. -/
def BSD_TwoPrimeJoint : Prop :=
  ∀ (ξ : BSD_H1_E2), ξ ∈ BSD_Selmer2 →
  ∀ (σ : BSD_GK), σ ∈ BSD_D2 →
  ∀ (M : IntermediateField BSD_K43 BSD_Kbar43)
      [FiniteDimensional BSD_K43 M] [IsGalois BSD_K43 M],
    σ ∈ M.fixingSubgroup →
  ∀ (𝔓₀ : BSD_PlaceK), BSD_contractedPrimeK43 𝔓₀.1 ∉ BSD_S43 →
  ∀ (F₀ : IntermediateField BSD_K43 BSD_Kbar43),
    BSD_isVanishingFieldAt ξ 𝔓₀ F₀ →
  ∀ (N₀ : IntermediateField BSD_K43 BSD_Kbar43)
      [FiniteDimensional BSD_K43 N₀] [IsGalois BSD_K43 N₀],
    M ≤ N₀ → F₀ ≤ N₀ →
  ∀ (𝔓N : Ideal (NumberField.RingOfIntegers N₀)),
    BSD_restrictHom N₀ σ ∈
      MulAction.stabilizer Gal(↥N₀/BSD_K43) 𝔓N →
    ∃ 𝔓t : Ideal BSD_IntClosureK, 𝔓t.IsPrime ∧
      BSD_contractedPrimeM N₀ 𝔓t = 𝔓N ∧
      ∃ d ∈ BSD_decompGroup 𝔓₀.1, BSD_restrictHom N₀ d = 1 ∧
        d⁻¹ • 𝔓t = σ⁻¹ • 𝔓t

/-- **Exactness of the freeze.** The two-prime joint prescription
is equivalent to `(κ-PLACE)∃` itself: it is its transporter form,
named.  Hence it discharges the named input of
`BSD_VAN_KappaPlaceExists` with no strength to spare and none
missing. -/
theorem BSD_twoPrimeJoint_iff_kappaPlaceExists :
    BSD_TwoPrimeJoint ↔ BSD_KappaPlaceExists :=
  BSD_kappaPlaceExists_iff_transporter.symm

/-- **Consumption.** The two-prime joint prescription discharges
`BSD_KappaPlaceExists` (after record §19: `BSD_SocketB3Joint`). -/
theorem BSD_kappaPlaceExists_of_twoPrimeJoint
    (h : BSD_TwoPrimeJoint) : BSD_KappaPlaceExists :=
  BSD_twoPrimeJoint_iff_kappaPlaceExists.mp h

/-- The converse: `(κ-PLACE)∃` is already in joint-prescription
form at its produced prime (B-1b, prime-by-prime). -/
theorem BSD_twoPrimeJoint_of_kappaPlaceExists
    (h : BSD_KappaPlaceExists) : BSD_TwoPrimeJoint :=
  BSD_twoPrimeJoint_iff_kappaPlaceExists.mpr h

/-- **Finite-stage form of the freeze.** The two-prime joint
prescription is equivalent to produced-prime finite-stage joint
satisfiability (§9 at the produced prime): the exact shape a
proof must supply — one kernel element per finite stage meeting
the `𝔓₀.1`-stabilizer conditions and the `𝔓t`-transporter
conditions at all stage elements simultaneously. -/
theorem BSD_twoPrimeJoint_iff_finite_stages :
    BSD_TwoPrimeJoint ↔
    ∀ (ξ : BSD_H1_E2), ξ ∈ BSD_Selmer2 →
    ∀ (σ : BSD_GK), σ ∈ BSD_D2 →
    ∀ (M : IntermediateField BSD_K43 BSD_Kbar43)
        [FiniteDimensional BSD_K43 M] [IsGalois BSD_K43 M],
      σ ∈ M.fixingSubgroup →
    ∀ (𝔓₀ : BSD_PlaceK), BSD_contractedPrimeK43 𝔓₀.1 ∉ BSD_S43 →
    ∀ (F₀ : IntermediateField BSD_K43 BSD_Kbar43),
      BSD_isVanishingFieldAt ξ 𝔓₀ F₀ →
    ∀ (N₀ : IntermediateField BSD_K43 BSD_Kbar43)
        [FiniteDimensional BSD_K43 N₀] [IsGalois BSD_K43 N₀],
      M ≤ N₀ → F₀ ≤ N₀ →
    ∀ (𝔓N : Ideal (NumberField.RingOfIntegers N₀)),
      BSD_restrictHom N₀ σ ∈
        MulAction.stabilizer Gal(↥N₀/BSD_K43) 𝔓N →
      ∃ 𝔓t : Ideal BSD_IntClosureK, 𝔓t.IsPrime ∧
        BSD_contractedPrimeM N₀ 𝔓t = 𝔓N ∧
        ∀ s : Finset BSD_IntClosureK, ∃ e : BSD_GK,
          BSD_restrictHom N₀ e = 1 ∧
          (∀ x ∈ s, (x ∈ 𝔓₀.1 → e • x ∈ 𝔓₀.1) ∧
            (x ∈ 𝔓₀.1 → e⁻¹ • x ∈ 𝔓₀.1)) ∧
          (∀ x ∈ s, (x ∈ 𝔓t → e • x ∈ σ⁻¹ • 𝔓t) ∧
            (x ∈ σ⁻¹ • 𝔓t → e⁻¹ • x ∈ 𝔓t)) :=
  BSD_twoPrimeJoint_iff_kappaPlaceExists.trans
    BSD_kappaPlaceExists_iff_finite_stages

end

end Towers.BSD
