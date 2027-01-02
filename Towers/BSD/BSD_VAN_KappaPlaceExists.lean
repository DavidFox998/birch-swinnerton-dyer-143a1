import Towers.BSD.BSD_VAN_KappaPlaceJoint
import Towers.BSD.BSD_VAN_ResHC
import Towers.BSD.BSD_HMW_Step2a_TorsionReduction

/-!
# VAN continuation — (κ-PLACE)∃: the produced-choice form

David Fox's ruling 1 (T-MEP 2027-01-01 17:39 PST);
build record `BUILD-COMPOSITION-RECORD-2027-01-01.md`
§§14–17. The ∀ form of (κ-PLACE) (VAN record §B.0)
is FALSE at the produced-configuration A₃ stage
(record §12; banked artifact `out/A3_STAGE_PROBE.py`,
record §16). David approved the re-type: the closure
prime `𝔓t` is PRODUCED (chosen over the (R1) data),
not universally quantified. This module freezes that
form in-tree and proves exactly what the landed
prime-by-prime iff's give at the produced prime:

* `BSD_KappaPlaceExists` — the re-typed statement,
  full §B.0 prefix, only the `𝔓t` quantifier changed
  (∀ → produced ∃);
* its transporter form (via B-1b at the produced
  prime) and its finite-stage form (via §9 at the
  produced prime) — the two shapes a two-prime joint
  prescription in produced-choice form would take;
* the fixed-prime sufficient route: if the produced
  data carries a closure prime fixed by `σ`, the
  lift is `ρ := σ` itself and `κ = 1` (the A₃ probe's
  witness, record §16(c)). The Klein control (§16(d))
  shows this route is sufficient, not necessary.

This module does NOT discharge the statement, and
it does NOT touch `BSD_SocketB3Joint`: the assembly's
socket as landed quantifies the ∀ form and does not
consume this one (record §15, STOP). Re-typing the
socket is David's further word, not this module's.
-/

namespace Towers.BSD

open NumberField IntermediateField WeierstrassCurve Polynomial
open scoped Pointwise

noncomputable section

/-- **(κ-PLACE)∃ — the produced-choice form, FROZEN**
(build record §14). The §B.0 prefix verbatim; the
single change against the ∀ form is the closure
prime: where §B.0 quantified *every* `𝔓t` over the
(R1)-produced data, this form asserts a *produced*
`𝔓t` over the data at which the §D.4-shaped lift
exists. `τ₀` is `BSD_restrictHom N₀ σ`, inlined as
in the freeze. -/
def BSD_KappaPlaceExists : Prop :=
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
      ∃ ρ : BSD_GK, BSD_restrictHom N₀ ρ = BSD_restrictHom N₀ σ ∧
        ρ ∈ BSD_decompGroup 𝔓t ∧
        ρ⁻¹ * σ ∈ BSD_decompGroup 𝔓₀.1

/-- **(κ-PLACE)∃, transporter form.** The re-typed
statement is equivalent to its produced-prime
transporter form: at the produced `𝔓t`, a kernel
element of `BSD_decompGroup 𝔓₀.1` transporting
`𝔓t` to `σ⁻¹ • 𝔓t`. Prime-by-prime from B-1b
(`BSD_exists_good_lift_iff_transporter`). -/
theorem BSD_kappaPlaceExists_iff_transporter :
    BSD_KappaPlaceExists ↔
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
          d⁻¹ • 𝔓t = σ⁻¹ • 𝔓t := by
  constructor
  · intro h ξ hξ σ hσ2 M _ _ hσM 𝔓₀ hS F₀ hF₀ N₀ _ _ hMN₀ hF₀N₀ 𝔓N hτ₀
    obtain ⟨𝔓t, hpr, hctr, hρ⟩ :=
      h ξ hξ σ hσ2 M hσM 𝔓₀ hS F₀ hF₀ N₀ hMN₀ hF₀N₀ 𝔓N hτ₀
    exact ⟨𝔓t, hpr, hctr,
      (BSD_exists_good_lift_iff_transporter N₀ σ
        (BSD_restrictHom N₀ σ) rfl 𝔓t 𝔓₀.1).mp hρ⟩
  · intro h ξ hξ σ hσ2 M _ _ hσM 𝔓₀ hS F₀ hF₀ N₀ _ _ hMN₀ hF₀N₀ 𝔓N hτ₀
    obtain ⟨𝔓t, hpr, hctr, hd⟩ :=
      h ξ hξ σ hσ2 M hσM 𝔓₀ hS F₀ hF₀ N₀ hMN₀ hF₀N₀ 𝔓N hτ₀
    exact ⟨𝔓t, hpr, hctr,
      (BSD_exists_good_lift_iff_transporter N₀ σ
        (BSD_restrictHom N₀ σ) rfl 𝔓t 𝔓₀.1).mpr hd⟩

/-- **(κ-PLACE)∃, finite-stage form.** The re-typed
statement is equivalent to: at the produced `𝔓t`,
every finite stage is jointly satisfiable (the §9
right-hand side at that prime). Prime-by-prime from
`BSD_exists_good_lift_iff_finite_stages`. This is
the exact shape in which a produced-choice two-prime
joint prescription would discharge the re-typed
socket. -/
theorem BSD_kappaPlaceExists_iff_finite_stages :
    BSD_KappaPlaceExists ↔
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
            (x ∈ σ⁻¹ • 𝔓t → e⁻¹ • x ∈ 𝔓t)) := by
  constructor
  · intro h ξ hξ σ hσ2 M _ _ hσM 𝔓₀ hS F₀ hF₀ N₀ _ _ hMN₀ hF₀N₀ 𝔓N hτ₀
    obtain ⟨𝔓t, hpr, hctr, hρ⟩ :=
      h ξ hξ σ hσ2 M hσM 𝔓₀ hS F₀ hF₀ N₀ hMN₀ hF₀N₀ 𝔓N hτ₀
    exact ⟨𝔓t, hpr, hctr,
      (BSD_exists_good_lift_iff_finite_stages N₀ σ
        (BSD_restrictHom N₀ σ) rfl 𝔓t 𝔓₀.1).mp hρ⟩
  · intro h ξ hξ σ hσ2 M _ _ hσM 𝔓₀ hS F₀ hF₀ N₀ _ _ hMN₀ hF₀N₀ 𝔓N hτ₀
    obtain ⟨𝔓t, hpr, hctr, hfin⟩ :=
      h ξ hξ σ hσ2 M hσM 𝔓₀ hS F₀ hF₀ N₀ hMN₀ hF₀N₀ 𝔓N hτ₀
    exact ⟨𝔓t, hpr, hctr,
      (BSD_exists_good_lift_iff_finite_stages N₀ σ
        (BSD_restrictHom N₀ σ) rfl 𝔓t 𝔓₀.1).mpr hfin⟩

/-- **The fixed-prime route (sufficient).** If a
closure prime over the produced data is fixed by
`σ` itself, the §D.4-shaped lift at that prime is
`ρ := σ`, with remainder `κ = ρ⁻¹ * σ = 1`. This is
the A₃ probe's witness (record §16(c)); the Klein
control (§16(d)) shows the route is sufficient,
not necessary. -/
theorem BSD_good_lift_of_fixed_prime
    (N₀ : IntermediateField BSD_K43 BSD_Kbar43)
    [FiniteDimensional BSD_K43 N₀] [IsGalois BSD_K43 N₀]
    (σ : BSD_GK) (𝔓t 𝔓₀ : Ideal BSD_IntClosureK)
    (hfix : σ ∈ BSD_decompGroup 𝔓t) :
    ∃ ρ : BSD_GK, BSD_restrictHom N₀ ρ = BSD_restrictHom N₀ σ ∧
      ρ ∈ BSD_decompGroup 𝔓t ∧ ρ⁻¹ * σ ∈ BSD_decompGroup 𝔓₀ :=
  ⟨σ, rfl, hfix, by rw [inv_mul_cancel]; exact one_mem _⟩

/-- **(κ-PLACE)∃ from produced fixed primes.** If
every configuration's produced data carries a
closure prime fixed by its `σ`, the re-typed
statement holds, by `BSD_good_lift_of_fixed_prime`
at the produced prime. The hypothesis is the exact
remaining prime-existence input on this route: a
produced-choice Chebotarev statement for the prime
whose decomposition group contains the given lift
of `τ₀`. -/
theorem BSD_kappaPlaceExists_of_fixed_prime
    (hfix : ∀ (N₀ : IntermediateField BSD_K43 BSD_Kbar43)
        [FiniteDimensional BSD_K43 N₀] [IsGalois BSD_K43 N₀]
      (σ : BSD_GK)
      (𝔓N : Ideal (NumberField.RingOfIntegers N₀)),
      BSD_restrictHom N₀ σ ∈
        MulAction.stabilizer Gal(↥N₀/BSD_K43) 𝔓N →
      ∃ 𝔓t : Ideal BSD_IntClosureK, 𝔓t.IsPrime ∧
        BSD_contractedPrimeM N₀ 𝔓t = 𝔓N ∧
        σ ∈ BSD_decompGroup 𝔓t) :
    BSD_KappaPlaceExists := by
  intro ξ _ σ _ M _ _ _ 𝔓₀ _ F₀ _ N₀ _ _ _ _ 𝔓N hτ₀
  obtain ⟨𝔓t, hpr, hctr, hσfix⟩ := hfix N₀ σ 𝔓N hτ₀
  exact ⟨𝔓t, hpr, hctr,
    BSD_good_lift_of_fixed_prime N₀ σ 𝔓t 𝔓₀.1 hσfix⟩

end

end Towers.BSD
