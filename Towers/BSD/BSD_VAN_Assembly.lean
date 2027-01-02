import Towers.BSD.BSD_VAN_ProduceInst
import Towers.BSD.BSD_VAN_ChiLevelClosure
import Towers.BSD.BSD_VAN_KappaPlaceJoint

/-!
# BSD_VAN_Assembly — composition wiring skeleton (PREP)

Lane 3 of David Fox's T-MEP, 2027-01-01 17:17 PST.
Record: `BUILD-COMPOSITION-RECORD-2027-01-01.md` §13.
This module is the skeleton that receives the two
open sockets when Lanes 1+2 land them. It proves
every downstream step that landed stock proves now,
and isolates every step that must wait behind the
exact statement that lane must deliver.

## The two sockets (exact statements)

* **SOCKET-χ** (`BSD_SocketChiLevel`): `∀ ξ,
  BSD_ChiLevel ξ` — the form brick A1-3 / the
  production actually consumes (`BSD_chiKill_of_compat`,
  `BSD_ResHC_of_compat`, `BSD_VAN_ProduceInst`), and
  the landed reduced form of build record §8. Its
  sufficient input form at the pin — `ker χ_ξ`
  Krull-closed in `BSD_D2` for every `ξ` — is wired
  in below (`BSD_assembly_chiLevel_of_kerClosed_all`,
  via §8's `BSD_chiLevel_of_ker_isClosed`).
* **SOCKET-B3** (`BSD_SocketB3Joint`): the finite-stage
  joint condition, verbatim the right-hand side of
  §9's `BSD_exists_good_lift_iff_finite_stages` — at
  every finite stage `s`, one kernel element meeting
  the `𝔓₀`-stabilizer conditions and the
  `𝔓t`-transporter conditions at once. This is the
  two-prime joint prescription in the exact form the
  composition consumes.

Hypotheses are arguments (house idiom): no axioms,
no `opaque`, no instances.

## What is NOT a socket here

* (COMPAT): no socket. Its per-instance consumption
  is already wired in §6 (`BSD_VAN_ProduceInst`);
  those bricks are wired in as landed below. At the
  global level the production consumes the
  ∀-coset form (§6, `BSD_chiKill_of_coset`); that
  form is carried below as the named argument
  `hCompatCoset` — a finite checkable condition per
  instance (`BSD_compat_iff`), not new theory.
* Phase C: no socket. The step `BSD_ResHC →
  Finite BSD_Selmer2` is the priced Phase C assembly
  (600–1,000 ln, park record; audit §4: it consumes
  (VAN)/(GAL) only). No landed theorem proves it, so
  the skeleton carries it as the named argument
  `hPhaseC` of the final theorem — the exact
  statement the Phase C build must deliver — rather
  than dressing an unbuilt step as proved.

## Section map, priced vs actual

* §A β2/κ segment (priced β2 assembly 150–350 ln
  once (RES-HC)+(κ-PLACE) stand): socket-B3 →
  good lift → κ package → T5 evaluation. Proved now.
* §B α segment (priced α 120–260 ln): χ socket in
  its consumption forms — (VAN) unfolding, the
  §3 inclusion form, the §8 ker-closed bridge.
  Proved now. NOTE (G28 honesty): the (VAN)
  unfolding is the socket restated in consumption
  form; the real α work is the inclusion equivalence
  (§3) and the ker-closed bridge (§8), both landed
  and wired here, not re-proved.
* §C production segment (§6 bricks, landed):
  per-instance and global (RES-HC) from the χ socket
  + the (COMPAT) coset obligation. Proved now.
* §D Phase C segment (priced 600–1,000 ln): the
  `ResHC → Finite` assembly itself is isolated
  behind `hPhaseC` in the final theorem. (The
  landed downstream K3 consumers of
  `Finite BSD_Selmer2` — `BSD_K3_finiteIndex`,
  `BSD_K3_finite_H1_conj` in
  `BSD_HMW_Step2a_KummerExact` — are NOT imported:
  that module's oleans are not in this clone's
  `.lake` at lane start, and the skeleton does not
  need them; the final theorem ends at
  `Finite BSD_Selmer2` itself.)

`Finite BSD_Selmer2` stays CONDITIONAL in every
statement below: the final theorem is conditional
on its face. Rank 1 / Ш[2]=0 stay CITED; no typing
is touched anywhere.
-/

namespace Towers.BSD

open NumberField IntermediateField WeierstrassCurve Polynomial
open scoped Pointwise

noncomputable section

/-- **SOCKET-χ, exact statement.** χ-LEVEL in the
∀-form the production (A1-3) consumes: for every
`ξ : BSD_H1_E2`, `BSD_ChiLevel ξ`. This is the
landed reduced form of build record §8 (the
ker-closed input form is wired to it in
`BSD_assembly_chiLevel_of_kerClosed_all`). -/
def BSD_SocketChiLevel : Prop :=
  ∀ ξ : BSD_H1_E2, BSD_ChiLevel ξ

/-- **SOCKET-B3, exact statement.** The two-prime
joint prescription in the exact form §9's
`BSD_exists_good_lift_iff_finite_stages` consumes:
its right-hand side, verbatim — at every finite
stage `s` of integral-closure elements, a single
element of `ker (BSD_restrictHom N₀)` meeting the
`𝔓₀`-stabilizer conditions and the
`𝔓t`-transporter conditions simultaneously. -/
def BSD_SocketB3Joint : Prop :=
  ∀ (N₀ : IntermediateField BSD_K43 BSD_Kbar43)
      [FiniteDimensional BSD_K43 N₀] [IsGalois BSD_K43 N₀]
    (σ : BSD_GK) (τ₀ : Gal(↥N₀/BSD_K43))
    (hσ : BSD_restrictHom N₀ σ = τ₀)
    (𝔓t 𝔓₀ : Ideal BSD_IntClosureK),
    ∀ s : Finset BSD_IntClosureK, ∃ e : BSD_GK,
      BSD_restrictHom N₀ e = 1 ∧
      (∀ x ∈ s, (x ∈ 𝔓₀ → e • x ∈ 𝔓₀) ∧
        (x ∈ 𝔓₀ → e⁻¹ • x ∈ 𝔓₀)) ∧
      (∀ x ∈ s, (x ∈ 𝔓t → e • x ∈ σ⁻¹ • 𝔓t) ∧
        (x ∈ σ⁻¹ • 𝔓t → e⁻¹ • x ∈ 𝔓t))

/-! ## §A β2/κ segment — proved now from SOCKET-B3 -/

/-- **β2, socket-B3 → good lift.** The §9 finite-stage
joint condition discharges (κ-PLACE)'s good-lift
existence, through the landed §9 equivalence
(`BSD_exists_good_lift_iff_finite_stages`, reverse
direction). -/
theorem BSD_assembly_goodLift_of_socketB3
    (hB3 : BSD_SocketB3Joint) :
    ∀ (N₀ : IntermediateField BSD_K43 BSD_Kbar43)
        [FiniteDimensional BSD_K43 N₀] [IsGalois BSD_K43 N₀]
      (σ : BSD_GK) (τ₀ : Gal(↥N₀/BSD_K43))
      (hσ : BSD_restrictHom N₀ σ = τ₀)
      (𝔓t 𝔓₀ : Ideal BSD_IntClosureK),
      ∃ ρ : BSD_GK, BSD_restrictHom N₀ ρ = τ₀ ∧
        ρ ∈ BSD_decompGroup 𝔓t ∧
        ρ⁻¹ * σ ∈ BSD_decompGroup 𝔓₀ :=
  fun N₀ _ _ σ τ₀ hσ 𝔓t 𝔓₀ =>
    (BSD_exists_good_lift_iff_finite_stages
      N₀ σ τ₀ hσ 𝔓t 𝔓₀).mpr (hB3 N₀ σ τ₀ hσ 𝔓t 𝔓₀)

/-- **β2, the κ package.** From SOCKET-B3: a good lift
`ρ` whose remainder `κ := ρ⁻¹ * σ` lies in
`BSD_decompGroup 𝔓₀` (the socket's content, via B-1b)
AND in `F₀.fixingSubgroup` for every `F₀ ≤ N₀` (the
free half, B-1c: `κ`'s `N₀`-restriction is trivial,
then antitonicity). These are exactly the two
memberships trace step T5 consumes. -/
theorem BSD_assembly_kappaPlace_of_socketB3
    (hB3 : BSD_SocketB3Joint) :
    ∀ (N₀ : IntermediateField BSD_K43 BSD_Kbar43)
        [FiniteDimensional BSD_K43 N₀] [IsGalois BSD_K43 N₀]
      (σ : BSD_GK) (τ₀ : Gal(↥N₀/BSD_K43))
      (hσ : BSD_restrictHom N₀ σ = τ₀)
      (𝔓t 𝔓₀ : Ideal BSD_IntClosureK)
      (F₀ : IntermediateField BSD_K43 BSD_Kbar43)
      (hF₀ : F₀ ≤ N₀),
      ∃ ρ : BSD_GK, BSD_restrictHom N₀ ρ = τ₀ ∧
        ρ ∈ BSD_decompGroup 𝔓t ∧
        ρ⁻¹ * σ ∈ BSD_decompGroup 𝔓₀ ∧
        ρ⁻¹ * σ ∈ F₀.fixingSubgroup := by
  intro N₀ _ _ σ τ₀ hσ 𝔓t 𝔓₀ F₀ hF₀
  obtain ⟨ρ, hρN, hρD, hκD⟩ :=
    BSD_assembly_goodLift_of_socketB3 hB3
      N₀ σ τ₀ hσ 𝔓t 𝔓₀
  exact ⟨ρ, hρN, hρD, hκD,
    BSD_kappa_mem_fixingSubgroup N₀ F₀ hF₀ σ ρ
      (hρN.trans hσ.symm)⟩

/-- **β2, trace step T5 evaluated.** β1's vanishing
field `F₀` at the pre-chosen place `𝔓₀` evaluates
`χ_ξ` to zero at the remainder `κ := ρ⁻¹ * σ`,
given the κ package's two memberships — which
`BSD_assembly_kappaPlace_of_socketB3` produces from
SOCKET-B3 — at `𝔓₀`. The one argument NOT supplied
by the socket or the package is `κ ∈ BSD_D2`
(`hκ2`): that is the audit's T1 side condition
(E[2]-detection, W1, 30–80 ln est., step-grade not
socket-grade), carried here as a named argument,
not silently assumed. -/
theorem BSD_assembly_chi_kappa
    (ξ : BSD_H1_E2) (σ ρ : BSD_GK)
    (𝔓₀ : BSD_PlaceK)
    (F₀ : IntermediateField BSD_K43 BSD_Kbar43)
    (hF₀ : BSD_isVanishingFieldAt ξ 𝔓₀ F₀)
    (hκD : ρ⁻¹ * σ ∈ BSD_decompGroup 𝔓₀.1)
    (hκF : ρ⁻¹ * σ ∈ F₀.fixingSubgroup)
    (hκ2 : ρ⁻¹ * σ ∈ BSD_D2) :
    (⟨ρ⁻¹ * σ, hκ2⟩ : BSD_D2) ∈ MonoidHom.ker (BSD_chi ξ) :=
  hF₀.2.2 _ hκ2 hκD hκF

/-! ## §B α segment — SOCKET-χ in consumption forms -/

/-- **α input bridge (§8, landed).** The ker-closed
form of the continuity input — `ker χ_ξ` Krull-closed
in `BSD_D2` for every `ξ` — discharges SOCKET-χ,
through `BSD_chiLevel_of_ker_isClosed`. This is the
exact statement Lane 1 must deliver if it lands the
socket in closed form. -/
theorem BSD_assembly_chiLevel_of_kerClosed_all
    (hker : ∀ ξ : BSD_H1_E2, IsClosed
      ((MonoidHom.ker (BSD_chi ξ) : Subgroup BSD_D2)
        : Set BSD_D2)) :
    BSD_SocketChiLevel :=
  fun ξ => BSD_chiLevel_of_ker_isClosed ξ (hker ξ)

/-- **α consumption form (VAN).** SOCKET-χ unfolded
at its witness field: every `σ ∈ BSD_D2` fixing the
χ-level field pointwise lies in `ker χ_ξ`. This is
`BSD_ChiLevel` in the form the 4a assembly consumes
(bridge (VAN)); it is the socket restated, and is
labelled as such — no new content is claimed here. -/
theorem BSD_assembly_van_of_socketChi
    (hChi : BSD_SocketChiLevel) (ξ : BSD_H1_E2) :
    ∀ σ : BSD_GK, ∀ hσ2 : σ ∈ BSD_D2,
      σ ∈ (BSD_chiLevelField ξ).fixingSubgroup →
      (⟨σ, hσ2⟩ : BSD_D2) ∈ MonoidHom.ker (BSD_chi ξ) :=
  hChi ξ

/-- **α inclusion form (§3, landed).** SOCKET-χ is
equivalent, ξ by ξ, to the single inclusion
`(BSD_chiLevelField ξ).fixingSubgroup ⊓ BSD_D2
≤ BSD_Hxi ξ` (`BSD_chiLevel_iff`). -/
theorem BSD_assembly_socketChi_iff_inclusion :
    BSD_SocketChiLevel ↔
      ∀ ξ : BSD_H1_E2,
        (BSD_chiLevelField ξ).fixingSubgroup ⊓ BSD_D2
          ≤ BSD_Hxi ξ := by
  constructor
  · intro h ξ
    exact (BSD_chiLevel_iff ξ).mp (h ξ)
  · intro h ξ
    exact (BSD_chiLevel_iff ξ).mpr (h ξ)

/-! ## §C production segment — §6 bricks wired as landed -/

/-- **Production, per instance (§6, landed).** At a
single instance `(ξ, N₀, σ)`: SOCKET-χ at `ξ` plus
the (COMPAT) obligation at that instance in its
finite checkable coset form (`BSD_compat_iff`)
produce the (RES-HC) existential at that instance.
This is `BSD_ResHC_instance_of_coset` with the
χ-level supplied by the socket — the exact shape an
assembly invoking production at its own constructed
instances consumes. -/
theorem BSD_assembly_ResHC_instance_of_socketChi
    (hChi : BSD_SocketChiLevel)
    (ξ : BSD_H1_E2) (hξ : ξ ∈ BSD_Selmer2)
    (M : IntermediateField BSD_K43 BSD_Kbar43)
      [FiniteDimensional BSD_K43 M] [IsGalois BSD_K43 M]
    (𝔓₀ : BSD_PlaceK)
    (F₀ : IntermediateField BSD_K43 BSD_Kbar43)
      [FiniteDimensional BSD_K43 F₀] [IsGalois BSD_K43 F₀]
    (hF₀ : BSD_isVanishingFieldAt ξ 𝔓₀ F₀)
    (N₀ : IntermediateField BSD_K43 BSD_Kbar43)
      [FiniteDimensional BSD_K43 N₀] [IsGalois BSD_K43 N₀]
    (hMN₀ : M ≤ N₀) (hF₀N₀ : F₀ ≤ N₀)
    (σ : BSD_GK) (hσ2 : σ ∈ BSD_D2)
    (hσM : σ ∈ M.fixingSubgroup)
    (hCoset : ∃ ε : BSD_D2, (ε : BSD_GK) ∈ N₀.fixingSubgroup ∧
        BSD_chi ξ (⟨σ, hσ2⟩ * ε) = 1) :
    ∃ (𝔓₁ : BSD_PlaceK) (ρ : BSD_GK)
        (F : IntermediateField BSD_K43 BSD_Kbar43),
      ρ ∈ BSD_D2 ∧
      ρ ∈ BSD_decompGroup 𝔓₁.1 ∧
      BSD_restrictHom N₀ ρ = BSD_restrictHom N₀ σ ∧
      BSD_isVanishingFieldAt ξ 𝔓₁ F ∧
      ρ ∈ F.fixingSubgroup :=
  BSD_ResHC_instance_of_coset ξ hξ M 𝔓₀ F₀ hF₀ N₀ hMN₀
    hF₀N₀ σ hσ2 hσM hCoset (hChi ξ)

/-- **Production, global form (§6, landed).**
`BSD_ResHC` from SOCKET-χ and the ∀-coset form of
the (COMPAT) obligation (`BSD_ResHC_of_coset`). The
coset hypothesis is (COMPAT) in its characterized
form (§2/§6), carried as an argument: per instance
it is the finite check `χ_ξ σ ∈ χ_ξ(fixingSubgroup
N₀ ∩ D₂)`; it is not one of the two sockets. -/
theorem BSD_assembly_ResHC_of_socketChi
    (hChi : BSD_SocketChiLevel)
    (hCompatCoset : ∀ (ξ : BSD_H1_E2), ξ ∈ BSD_Selmer2 →
      ∀ (N₀ : IntermediateField BSD_K43 BSD_Kbar43)
        [FiniteDimensional BSD_K43 N₀] [IsGalois BSD_K43 N₀]
        (σ : BSD_GK) (hσ : σ ∈ BSD_D2),
        ∃ ε : BSD_D2, (ε : BSD_GK) ∈ N₀.fixingSubgroup ∧
          BSD_chi ξ (⟨σ, hσ⟩ * ε) = 1) :
    BSD_ResHC :=
  BSD_ResHC_of_coset hCompatCoset hChi

/-! ## §D Phase C segment — assembly isolated behind `hPhaseC` -/

/-- **THE COMPOSITION, conditional on its face.**
The two sockets, the (COMPAT) coset obligation in
its §6 global form, and the Phase C assembly step
(`hPhaseC`: the exact statement the priced
600–1,000 ln Phase C build must deliver — it is a
priced build, not a socket, and no landed theorem
proves it today) compose to `Finite BSD_Selmer2`,
together with the κ-PLACE package of §A at every
configuration. Both sockets do real work in the
proof: SOCKET-χ feeds the production (§C) and
SOCKET-B3 feeds the κ package (§A). The conclusion
`Finite BSD_Selmer2` is CONDITIONAL — it is reached
only through the named arguments above, and no
statement in this module asserts it unconditionally.
Rank 1 / Ш[2]=0 stay CITED. -/
theorem BSD_assembly_composition_conditional
    (hChi : BSD_SocketChiLevel)
    (hB3 : BSD_SocketB3Joint)
    (hCompatCoset : ∀ (ξ : BSD_H1_E2), ξ ∈ BSD_Selmer2 →
      ∀ (N₀ : IntermediateField BSD_K43 BSD_Kbar43)
        [FiniteDimensional BSD_K43 N₀] [IsGalois BSD_K43 N₀]
        (σ : BSD_GK) (hσ : σ ∈ BSD_D2),
        ∃ ε : BSD_D2, (ε : BSD_GK) ∈ N₀.fixingSubgroup ∧
          BSD_chi ξ (⟨σ, hσ⟩ * ε) = 1)
    (hPhaseC : BSD_ResHC → Finite BSD_Selmer2) :
    Finite BSD_Selmer2 ∧
      ∀ (N₀ : IntermediateField BSD_K43 BSD_Kbar43)
          [FiniteDimensional BSD_K43 N₀]
          [IsGalois BSD_K43 N₀]
        (σ : BSD_GK) (τ₀ : Gal(↥N₀/BSD_K43))
        (hσ : BSD_restrictHom N₀ σ = τ₀)
        (𝔓t 𝔓₀ : Ideal BSD_IntClosureK)
        (F₀ : IntermediateField BSD_K43 BSD_Kbar43)
        (hF₀ : F₀ ≤ N₀),
        ∃ ρ : BSD_GK, BSD_restrictHom N₀ ρ = τ₀ ∧
          ρ ∈ BSD_decompGroup 𝔓t ∧
          ρ⁻¹ * σ ∈ BSD_decompGroup 𝔓₀ ∧
          ρ⁻¹ * σ ∈ F₀.fixingSubgroup :=
  ⟨hPhaseC (BSD_assembly_ResHC_of_socketChi
      hChi hCompatCoset),
    BSD_assembly_kappaPlace_of_socketB3 hB3⟩

end

end Towers.BSD
