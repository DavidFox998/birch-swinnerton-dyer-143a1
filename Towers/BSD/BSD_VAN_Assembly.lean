import Towers.BSD.BSD_VAN_ProduceInst
import Towers.BSD.BSD_VAN_ChiLevelClosure
import Towers.BSD.BSD_VAN_KappaPlaceJoint

/-!
# BSD_VAN_Assembly — composition wiring skeleton (PREP)

Lane 3 of David Fox's T-MEP, 2027-01-01 17:17 PST.
Record: `BUILD-COMPOSITION-RECORD-2027-01-01.md` §13.
This module is the skeleton that receives the one
open socket (SOCKET-χ) when its lane lands it, and —
since the §34 adoption — the proved κ bypass in
place of the closed SOCKET-B3. It proves every
downstream step that landed stock proves now, and
isolates every step that must wait behind the exact
statement that lane must deliver.

## The socket, and the closed κ side (exact statements)

* **SOCKET-χ** (`BSD_SocketChiLevel`): `∀ ξ,
  BSD_ChiLevel ξ` — the form brick A1-3 / the
  production actually consumes (`BSD_chiKill_of_compat`,
  `BSD_ResHC_of_compat`, `BSD_VAN_ProduceInst`), and
  the landed reduced form of build record §8. Its
  sufficient input form at the pin — `ker χ_ξ`
  Krull-closed in `BSD_D2` for every `ξ` — is wired
  in below (`BSD_assembly_chiLevel_of_kerClosed_all`,
  via §8's `BSD_chiLevel_of_ker_isClosed`). The
  socket rests on its named input, measured minimal
  in build record §31: **W-CORE** at Selmer classes
  (the named input `BSD_SelmerContE2`, named and
  not asserted anywhere).
* **SOCKET-B3: CLOSED FALSE; bypassed.** The
  produced-choice ∃ socket (`BSD_KappaPlaceExists`,
  build record §14) is FALSE in-tree,
  unconditionally: `BSD_not_kappaPlaceExists`
  (`BSD_VAN_CDisj`, build record §§29/33) — at
  `ξ = 0`, `M = F₀ = N₀ = ⊥`, no hypothesis. Its ∀
  predecessor is likewise FALSE (A₃ counterexample,
  build record §§12/16). By David Fox's ruling
  (2027-01-01 21:34 PST) the composition's second
  conjunct is re-typed to the bypass **theorem**
  `BSD_KappaBypassT5` (§A below; scope §30,
  P5-filter PASS §32, adoption §34): the §14 prefix
  with exactly the consumed κ facts as its
  conclusion, proved by `ρ := σ`. The socket
  definition is removed from this module and
  `BSD_KappaPlaceExists` is consumed nowhere; its
  statements stay in their own modules as record,
  beside the falsity theorems.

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

* §A β2/κ segment: the bypass theorem
  `BSD_KappaBypassT5` (adopted §34; its scope price
  sat inside the old β2 band) → T5 evaluation
  (`BSD_assembly_chi_kappa`, and its bypass-fed
  form `BSD_assembly_chi_kappa_of_bypass`).
  Proved now — no κ-side input remains.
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

/- **SOCKET-B3 — REMOVED (closed FALSE; bypassed,
build record §34).** The socket definition that
stood here (`BSD_SocketB3Joint :=
BSD_KappaPlaceExists`) is deleted: the statement
is FALSE in-tree, unconditionally
(`BSD_not_kappaPlaceExists`, `BSD_VAN_CDisj`), and
by David Fox's ruling (2027-01-01 21:34 PST) the
κ side is consumed through the bypass theorem
`BSD_KappaBypassT5` below. `BSD_KappaPlaceExists`
remains in its own module as record, beside its
falsity theorem; nothing consumes it. -/

/-! ## §A β2/κ segment — the bypass theorem (C-T5, adopted §34) -/

/-- **C-T5, the κ bypass — THEOREM (adopted
2027-01-01 21:34 PST, David Fox's ruling).** The
§14 prefix verbatim; at every configuration and
every `F' ≤ N₀` there is a lift `ρ` with the same
`N₀`-restriction as `σ` whose remainder
`κ := ρ⁻¹ * σ` lies in `BSD_decompGroup 𝔓₀.1`
(κD), in `F'.fixingSubgroup` (κF), and in `BSD_D2`
(W1) — exactly the facts T5
(`BSD_assembly_chi_kappa`) consumes. Proof: the
witness `ρ := σ` makes `κ = 1`, a member of every
subgroup in the list, with restriction equality
`rfl`. No joint prescription, no transporter, no
prime production. Axiom-Zero/G28 clean: an
existential conclusion, proved, not assumed — no
named input remains in it. It does NOT resurrect
the retired package conjunct (a produced `𝔓t`
over `𝔓N` with `ρ ∈ BSD_decompGroup 𝔓t`): that
statement is FALSE in-tree (§29) and stands
nowhere in the consumption path. Scope: build
record §30; P5-filter PASS: §32. -/
theorem BSD_KappaBypassT5 :
    ∀ (ξ : BSD_H1_E2), ξ ∈ BSD_Selmer2 →
    ∀ (σ : BSD_GK), σ ∈ BSD_D2 →
    ∀ (M : IntermediateField BSD_K43 BSD_Kbar43)
        [FiniteDimensional BSD_K43 M] [IsGalois BSD_K43 M],
      σ ∈ M.fixingSubgroup →
    ∀ (𝔓₀ : BSD_PlaceK),
      BSD_contractedPrimeK43 𝔓₀.1 ∉ BSD_S43 →
    ∀ (F₀ : IntermediateField BSD_K43 BSD_Kbar43),
      BSD_isVanishingFieldAt ξ 𝔓₀ F₀ →
    ∀ (N₀ : IntermediateField BSD_K43 BSD_Kbar43)
        [FiniteDimensional BSD_K43 N₀] [IsGalois BSD_K43 N₀],
      M ≤ N₀ → F₀ ≤ N₀ →
    ∀ (𝔓N : Ideal (NumberField.RingOfIntegers N₀)),
      BSD_restrictHom N₀ σ ∈
        MulAction.stabilizer Gal(↥N₀/BSD_K43) 𝔓N →
    ∀ (F' : IntermediateField BSD_K43 BSD_Kbar43),
      F' ≤ N₀ →
      ∃ ρ : BSD_GK,
        BSD_restrictHom N₀ ρ = BSD_restrictHom N₀ σ ∧
        ρ⁻¹ * σ ∈ BSD_decompGroup 𝔓₀.1 ∧
        ρ⁻¹ * σ ∈ F'.fixingSubgroup ∧
        ρ⁻¹ * σ ∈ BSD_D2 := by
  intro ξ _ σ _ M _ _ _ 𝔓₀ _ F₀ _ N₀ _ _ _ _ 𝔓N _ F' _
  exact ⟨σ, rfl, by rw [inv_mul_cancel]; exact one_mem _,
    by rw [inv_mul_cancel]; exact one_mem _,
    by rw [inv_mul_cancel]; exact one_mem _⟩

/-- **β2, trace step T5 evaluated.** β1's vanishing
field `F₀` at the pre-chosen place `𝔓₀` evaluates
`χ_ξ` to zero at the remainder `κ := ρ⁻¹ * σ`,
given the κ package's two memberships at `𝔓₀`.
Since the §34 adoption those memberships — and
the third argument `κ ∈ BSD_D2` (`hκ2`), the
audit's T1 side condition (E[2]-detection, W1) —
are all supplied by the bypass theorem
`BSD_KappaBypassT5` (see
`BSD_assembly_chi_kappa_of_bypass` below); they
remain named arguments of this standalone step,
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

/-- **T5 discharged along the bypass.** At a §14
configuration, the bypass supplies a `ρ` whose
remainder `κ` carries κD, κF (at `F' = F₀`), and
W1 — T5's three named arguments — so
`χ_ξ(κ) = 0`. This is `BSD_assembly_chi_kappa`
fed by `BSD_KappaBypassT5`; the socket route to
the same arguments is closed FALSE (§29). -/
theorem BSD_assembly_chi_kappa_of_bypass
    (ξ : BSD_H1_E2) (hξ : ξ ∈ BSD_Selmer2)
    (σ : BSD_GK) (hσ2 : σ ∈ BSD_D2)
    (M : IntermediateField BSD_K43 BSD_Kbar43)
        [FiniteDimensional BSD_K43 M] [IsGalois BSD_K43 M]
    (hσM : σ ∈ M.fixingSubgroup)
    (𝔓₀ : BSD_PlaceK)
    (hS : BSD_contractedPrimeK43 𝔓₀.1 ∉ BSD_S43)
    (F₀ : IntermediateField BSD_K43 BSD_Kbar43)
    (hF₀ : BSD_isVanishingFieldAt ξ 𝔓₀ F₀)
    (N₀ : IntermediateField BSD_K43 BSD_Kbar43)
        [FiniteDimensional BSD_K43 N₀] [IsGalois BSD_K43 N₀]
    (hMN₀ : M ≤ N₀) (hF₀N₀ : F₀ ≤ N₀)
    (𝔓N : Ideal (NumberField.RingOfIntegers N₀))
    (hτ₀ : BSD_restrictHom N₀ σ ∈
      MulAction.stabilizer Gal(↥N₀/BSD_K43) 𝔓N) :
    ∃ ρ : BSD_GK, ∃ hκ2 : ρ⁻¹ * σ ∈ BSD_D2,
      (⟨ρ⁻¹ * σ, hκ2⟩ : BSD_D2) ∈
        MonoidHom.ker (BSD_chi ξ) := by
  obtain ⟨ρ, -, hκD, hκF, hκ2⟩ :=
    BSD_KappaBypassT5 ξ hξ σ hσ2 M hσM 𝔓₀ hS F₀ hF₀ N₀
      hMN₀ hF₀N₀ 𝔓N hτ₀ F₀ hF₀N₀
  exact ⟨ρ, hκ2,
    BSD_assembly_chi_kappa ξ σ ρ 𝔓₀ F₀ hF₀ hκD hκF hκ2⟩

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
N₀ ∩ D₂)`; it is not the socket. -/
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
Its remaining named inputs are exactly:
(1) **SOCKET-χ** (`hChi`), resting on its named
input W-CORE / `BSD_SelmerContE2` (§31 — named,
not asserted); (2) the **(COMPAT) coset
argument** (`hCompatCoset`, §6 global form);
(3) **`hPhaseC`**: `BSD_ResHC → Finite
BSD_Selmer2`, the exact statement the priced
600–1,000 ln Phase C build must deliver — a
priced build, not a socket, and no landed theorem
proves it today; (4) the **W1-class facts**
(`κ ∈ BSD_D2` memberships), carried as named
arguments of the standalone T5 step and supplied
along the bypass by
`BSD_assembly_chi_kappa_of_bypass`. These compose
to `Finite BSD_Selmer2`, together with the κ
package of §A in its bypass form: at every §14
configuration and every `F' ≤ N₀`, a lift `ρ`
with `κ ∈ BSD_decompGroup 𝔓₀.1`,
`κ ∈ F'.fixingSubgroup`, and `κ ∈ BSD_D2`. The
second conjunct is a THEOREM
(`BSD_KappaBypassT5`), not a socket: SOCKET-B3 is
closed FALSE in-tree (§29) and consumed nowhere.
SOCKET-χ does its work in the proof through the
production (§C); the κ conjunct needs no input
at all. The conclusion `Finite BSD_Selmer2` is
CONDITIONAL — it is reached only through the
named arguments above, and no statement in this
module asserts it unconditionally.
Rank 1 / Ш[2]=0 stay CITED. -/
theorem BSD_assembly_composition_conditional
    (hChi : BSD_SocketChiLevel)
    (hCompatCoset : ∀ (ξ : BSD_H1_E2), ξ ∈ BSD_Selmer2 →
      ∀ (N₀ : IntermediateField BSD_K43 BSD_Kbar43)
        [FiniteDimensional BSD_K43 N₀] [IsGalois BSD_K43 N₀]
        (σ : BSD_GK) (hσ : σ ∈ BSD_D2),
        ∃ ε : BSD_D2, (ε : BSD_GK) ∈ N₀.fixingSubgroup ∧
          BSD_chi ξ (⟨σ, hσ⟩ * ε) = 1)
    (hPhaseC : BSD_ResHC → Finite BSD_Selmer2) :
    Finite BSD_Selmer2 ∧
      ∀ (ξ : BSD_H1_E2), ξ ∈ BSD_Selmer2 →
      ∀ (σ : BSD_GK), σ ∈ BSD_D2 →
      ∀ (M : IntermediateField BSD_K43 BSD_Kbar43)
          [FiniteDimensional BSD_K43 M] [IsGalois BSD_K43 M],
        σ ∈ M.fixingSubgroup →
      ∀ (𝔓₀ : BSD_PlaceK),
        BSD_contractedPrimeK43 𝔓₀.1 ∉ BSD_S43 →
      ∀ (F₀ : IntermediateField BSD_K43 BSD_Kbar43),
        BSD_isVanishingFieldAt ξ 𝔓₀ F₀ →
      ∀ (N₀ : IntermediateField BSD_K43 BSD_Kbar43)
          [FiniteDimensional BSD_K43 N₀]
          [IsGalois BSD_K43 N₀],
        M ≤ N₀ → F₀ ≤ N₀ →
      ∀ (𝔓N : Ideal (NumberField.RingOfIntegers N₀)),
        BSD_restrictHom N₀ σ ∈
          MulAction.stabilizer Gal(↥N₀/BSD_K43) 𝔓N →
      ∀ (F' : IntermediateField BSD_K43 BSD_Kbar43),
        F' ≤ N₀ →
        ∃ ρ : BSD_GK,
          BSD_restrictHom N₀ ρ = BSD_restrictHom N₀ σ ∧
          ρ⁻¹ * σ ∈ BSD_decompGroup 𝔓₀.1 ∧
          ρ⁻¹ * σ ∈ F'.fixingSubgroup ∧
          ρ⁻¹ * σ ∈ BSD_D2 :=
  ⟨hPhaseC (BSD_assembly_ResHC_of_socketChi
      hChi hCompatCoset),
    BSD_KappaBypassT5⟩

end

end Towers.BSD
