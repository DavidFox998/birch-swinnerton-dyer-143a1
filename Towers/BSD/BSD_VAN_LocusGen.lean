/-
VAN Lane A, brick A1-2 — locus generation (statement banked in
`k12-grounding/k14/van/VAN-PROGRAMME-RECORD-2026-12-31.md`,
Lane A BUILD A1 section, before building; §A4 scoping).

Contents: the χ-level notion (`BSD_IsChiLevel`: the
`N`-shadow determines the χ-value), shadow determination,
the χ-level field `BSD_chiLevelField ξ = fixedField
(normalCore H_ξ)` (finite-dimensional, Galois), the
conjugation identity for `χ_ξ`, and the locus reduction:
at a place outside `BSD_S43`, vanishing on
`decomp(𝔓₀) ∩ D₂` reduces to vanishing at one
Frobenius-direction element, modulo the named generation
hypothesis `hgen` (discharged at produced primes in
A1-3) and the named χ-level hypothesis `BSD_ChiLevel`
(brick A1-2b, see the note at its definition).
-/

import Towers.BSD.BSD_VAN_ChiDetect
import Towers.BSD.BSD_HMW_Step2a_LocalFactII
import Mathlib.FieldTheory.Galois.Infinite

namespace Towers.BSD

open IntermediateField

/-- **A1-2.** `N` is a χ-level for `ξ`: elements of `D₂`
in the fixing subgroup of `N` have vanishing χ-value —
the `N`-shadow determines the χ-value. -/
def BSD_IsChiLevel (ξ : BSD_H1_E2)
    (N : IntermediateField BSD_K43 BSD_Kbar43) : Prop :=
  ∀ σ : BSD_GK, ∀ hσ : σ ∈ BSD_D2, σ ∈ N.fixingSubgroup →
    (⟨σ, hσ⟩ : BSD_D2) ∈ MonoidHom.ker (BSD_chi ξ)

/-- **A1-2, shadow determination.** At a χ-level field,
equal shadows have equal χ-values: `τρ⁻¹` lies in the
kernel of restriction, which is the fixing subgroup. -/
theorem BSD_chi_eq_of_restrictHom_chiLevel_eq {ξ : BSD_H1_E2}
    {N : IntermediateField BSD_K43 BSD_Kbar43}
    [FiniteDimensional BSD_K43 N] [IsGalois BSD_K43 N]
    (hN : BSD_IsChiLevel ξ N) {τ ρ : BSD_GK} (hτ : τ ∈ BSD_D2)
    (hρ : ρ ∈ BSD_D2) (h : BSD_restrictHom N τ = BSD_restrictHom N ρ) :
    BSD_chi ξ ⟨τ, hτ⟩ = BSD_chi ξ ⟨ρ, hρ⟩ := by
  have hmem : τ * ρ⁻¹ ∈ N.fixingSubgroup := by
    rw [← BSD_restrictHom_ker, MonoidHom.mem_ker, map_mul, map_inv, h,
      mul_inv_cancel]
  have hD : τ * ρ⁻¹ ∈ BSD_D2 := mul_mem hτ (inv_mem hρ)
  have hχ := hN (τ * ρ⁻¹) hD hmem
  rw [MonoidHom.mem_ker] at hχ
  have hprod : (⟨τ * ρ⁻¹, hD⟩ : BSD_D2) = ⟨τ, hτ⟩ * ⟨ρ, hρ⟩⁻¹ := rfl
  rw [hprod, map_mul, map_inv] at hχ
  exact mul_inv_eq_one.mp hχ

/-- **A1-2.** The χ-level field: the fixed field of the
normal core of `H_ξ`. It is Galois over `BSD_K43`,
contains `L_ξ`, and its fixing subgroup is normal;
the identity `fixingSubgroup (chiLevelField ξ) =
normalCore H_ξ` is brick A1-2b (see `BSD_ChiLevel`). -/
noncomputable def BSD_chiLevelField (ξ : BSD_H1_E2) :
    IntermediateField BSD_K43 BSD_Kbar43 :=
  IntermediateField.fixedField (BSD_Hxi ξ).normalCore

instance (ξ : BSD_H1_E2) :
    FiniteDimensional BSD_K43 (BSD_chiLevelField ξ) := by
  haveI := BSD_Hxi_finiteIndex ξ
  exact BSD_finiteDimensional_fixedField_of_finiteIndex.1

/-- **A1-2.** The χ-level field is stable under the whole
Galois group: the normal core is normal, so conjugating a
fixed element stays fixed. -/
theorem BSD_chiLevelField_stable (ξ : BSD_H1_E2) (a : BSD_GK)
    {x : BSD_Kbar43} (hx : x ∈ BSD_chiLevelField ξ) :
    a x ∈ BSD_chiLevelField ξ := by
  rw [BSD_chiLevelField, IntermediateField.mem_fixedField_iff] at hx ⊢
  intro c hc
  have hconj : a⁻¹ * c * (a⁻¹)⁻¹ ∈ (BSD_Hxi ξ).normalCore :=
    (Subgroup.normalCore_normal _).conj_mem c hc a⁻¹
  rw [inv_inv] at hconj
  have h2 : (a⁻¹ * c * a) x = x := hx _ hconj
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply] at h2
  have h3 := congrArg (fun y => a y) h2
  rwa [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h3

/-- **A1-2.** The fixing subgroup of the χ-level field is
normal: conjugation preserves the field by stability. -/
theorem BSD_chiLevelField_fixingSubgroup_normal (ξ : BSD_H1_E2) :
    (BSD_chiLevelField ξ).fixingSubgroup.Normal := by
  constructor
  intro d hd g
  rw [IntermediateField.mem_fixingSubgroup_iff] at hd ⊢
  intro x hx
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hd _ (BSD_chiLevelField_stable ξ g⁻¹ hx),
    ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

instance (ξ : BSD_H1_E2) : IsGalois BSD_K43 (BSD_chiLevelField ξ) :=
  (InfiniteGalois.normal_iff_isGalois _).mp
    (BSD_chiLevelField_fixingSubgroup_normal ξ)

/-- **A1-2b — NAMED BRICK, not proved in A1-2.** The
χ-level at the χ-level field:
`fixingSubgroup (BSD_chiLevelField ξ) ∩ D₂ ⊆ ker χ_ξ`.
This is the closure identity
`fixingSubgroup (fixedField (normalCore H_ξ)) =
normalCore H_ξ` cut to `D₂`. The pin's Galois
correspondence covers closed subgroups
(`InfiniteGalois.fixingSubgroup_fixedField`, for
`ClosedSubgroup`) and finite fields only; no
finite-index ⟹ closed lemma exists at the pin
(census: `Mathlib/FieldTheory/KrullTopology.lean`,
`Mathlib/FieldTheory/Galois/Infinite.lean`). A1-3
consumes this as a named hypothesis, exactly as it
consumes (COMPAT). -/
def BSD_ChiLevel (ξ : BSD_H1_E2) : Prop :=
  BSD_IsChiLevel ξ (BSD_chiLevelField ξ)

/-- **A1-2.** The Galois action on `E[2]` detects zero. -/
theorem BSD_galoisActionE2_eq_zero_iff (σ : BSD_GK) (P : BSD_E2) :
    BSD_galoisActionE2 σ P = 0 ↔ P = 0 := by
  constructor
  · intro h
    have h2 : BSD_galoisActionE2 σ⁻¹ (BSD_galoisActionE2 σ P) =
        BSD_galoisActionE2 σ⁻¹ 0 := congrArg _ h
    rwa [BSD_galoisActionE2_mul, inv_mul_cancel, BSD_galoisActionE2_one,
      map_zero] at h2
  · intro h
    rw [h, map_zero]

/-- **A1-2, conjugation identity for `χ_ξ`.** From the
global cocycle identity: conjugating a `D₂` element by
`g` applies `g⁻¹`'s action to the χ-value. In
particular χ-vanishing is conjugation-invariant. -/
theorem BSD_chi_conj (ξ : BSD_H1_E2) (g : BSD_GK) (d : BSD_D2)
    (h : g⁻¹ * d.1 * g ∈ BSD_D2) :
    BSD_chi ξ ⟨g⁻¹ * d.1 * g, h⟩ =
      Multiplicative.ofAdd (BSD_galoisActionE2 g⁻¹ ((BSD_chi ξ d).toAdd)) := by
  classical
  set z := Classical.choose (BSD_exists_cocycle_rep ξ) with hz
  have hχ : ∀ (x : BSD_GK) (hx : x ∈ BSD_D2),
      BSD_chi ξ ⟨x, hx⟩ = Multiplicative.ofAdd (z.1 x) :=
    fun x hx => BSD_chi_apply ξ ⟨x, hx⟩
  rw [hχ, hχ d.1 d.2]
  congr 1
  show z.1 (g⁻¹ * d.1 * g) = BSD_galoisActionE2 g⁻¹ (z.1 d.1)
  -- the cocycle computation in `BSD_E2`
  have hz1 : z.1 1 = 0 := by
    have h := z.2 1 1
    rw [one_mul, BSD_galoisActionE2_one] at h
    have h' : z.1 1 + z.1 1 = z.1 1 + 0 := by
      rw [add_zero]; exact h.symm
    exact add_left_cancel h' 
  have hact : BSD_galoisActionE2 d.1 (z.1 g) = z.1 g :=
    BSD_mem_D2.mp d.2 _
  have e1 := z.2 g⁻¹ (d.1 * g)
  have e2 := z.2 d.1 g
  have e3 := z.2 g⁻¹ g
  rw [hact] at e2
  rw [e2, map_add] at e1
  rw [inv_mul_cancel, hz1] at e3
  -- e1 : z.1 (g⁻¹ * (d.1 * g)) = z.1 g⁻¹ + (act g⁻¹ (z.1 d.1) + act g⁻¹ (z.1 g))
  -- e3 : 0 = z.1 g⁻¹ + act g⁻¹ (z.1 g)
  rw [mul_assoc, e1, ← add_assoc, add_right_comm, ← e3, zero_add]

/-- **A1-2.** χ-vanishing is invariant under conjugation
by any element of `BSD_GK` (staying inside `D₂`). -/
theorem BSD_chi_eq_zero_of_conj (ξ : BSD_H1_E2) (g : BSD_GK) (d : BSD_D2)
    (h : g⁻¹ * d.1 * g ∈ BSD_D2)
    (hd : d ∈ MonoidHom.ker (BSD_chi ξ)) :
    (⟨g⁻¹ * d.1 * g, h⟩ : BSD_D2) ∈ MonoidHom.ker (BSD_chi ξ) := by
  rw [MonoidHom.mem_ker] at hd ⊢
  rw [BSD_chi_conj ξ g d h, hd]
  simp

/-- **A1-2, the locus reduction (§A4 form).** At a place
`𝔓₀` whose contracted prime avoids `BSD_S43`, vanishing
on `decomp(𝔓₀) ∩ D₂` reduces to vanishing at one
Frobenius-direction element `ρ₀`: the inertia leg is
killed by B6 (`BSD_chi_eq_zero_of_inertia`), the
Frobenius leg by the χ-value at `ρ₀`, and the two are
joined by shadow determination at the χ-level field.
The generation hypothesis `hgen` — every element of the
decomposition group has χ-level shadow
`(shadow ρ₀)^a · (shadow of an inertia element)` — is
the brick's named finite-level input; A1-3 discharges
it at produced primes. The χ-level itself is the named
hypothesis `hL` (brick A1-2b). -/
theorem BSD_chi_vanishing_on_decomp_of_frobenius {ξ : BSD_H1_E2}
    (hξ : ξ ∈ BSD_Selmer2) (hL : BSD_ChiLevel ξ)
    (𝔓₀ : BSD_PlaceK) (hS : BSD_contractedPrimeK43 𝔓₀.1 ∉ BSD_S43)
    (ρ₀ : BSD_GK) (hρ₀D : ρ₀ ∈ BSD_decompGroup 𝔓₀.1) (hρ₀2 : ρ₀ ∈ BSD_D2)
    (hχρ₀ : (⟨ρ₀, hρ₀2⟩ : BSD_D2) ∈ MonoidHom.ker (BSD_chi ξ))
    (hgen : ∀ τ : BSD_GK, τ ∈ BSD_decompGroup 𝔓₀.1 →
      ∃ (a : ℤ) (ι : BSD_GK), ι ∈ 𝔓₀.1.inertia BSD_GK ∧
        BSD_restrictHom (BSD_chiLevelField ξ) τ =
          (BSD_restrictHom (BSD_chiLevelField ξ) ρ₀) ^ a *
            BSD_restrictHom (BSD_chiLevelField ξ) ι) :
    ∀ τ : BSD_GK, τ ∈ BSD_decompGroup 𝔓₀.1 → ∀ hτ2 : τ ∈ BSD_D2,
      (⟨τ, hτ2⟩ : BSD_D2) ∈ MonoidHom.ker (BSD_chi ξ) := by
  intro τ hτ hτ2
  obtain ⟨a, ι, hι, hsh⟩ := hgen τ hτ
  haveI : 𝔓₀.1.IsPrime := 𝔓₀.2.1
  have hι2 : ι ∈ BSD_D2 := BSD_inertia_mem_D2_of_not_mem_S inferInstance hS hι
  have hχι : (⟨ι, hι2⟩ : BSD_D2) ∈ MonoidHom.ker (BSD_chi ξ) :=
    BSD_chi_eq_zero_of_inertia hξ 𝔓₀.2.1 𝔓₀.2.2 inferInstance hS hι
  have hρ₀a2 : ρ₀ ^ a ∈ BSD_D2 := zpow_mem hρ₀2 a
  have hχρ₀a : (⟨ρ₀ ^ a, hρ₀a2⟩ : BSD_D2) ∈ MonoidHom.ker (BSD_chi ξ) := by
    have hprod : (⟨ρ₀ ^ a, hρ₀a2⟩ : BSD_D2) = ⟨ρ₀, hρ₀2⟩ ^ a := rfl
    rw [hprod, MonoidHom.mem_ker, map_zpow, MonoidHom.mem_ker.mp hχρ₀,
      one_zpow]
  have hprod2 : ρ₀ ^ a * ι ∈ BSD_D2 := mul_mem hρ₀a2 hι2
  have hχprod : (⟨ρ₀ ^ a * ι, hprod2⟩ : BSD_D2) ∈
      MonoidHom.ker (BSD_chi ξ) := by
    have hprod : (⟨ρ₀ ^ a * ι, hprod2⟩ : BSD_D2) =
        ⟨ρ₀ ^ a, hρ₀a2⟩ * ⟨ι, hι2⟩ := rfl
    rw [hprod, MonoidHom.mem_ker, map_mul, MonoidHom.mem_ker.mp hχρ₀a,
      MonoidHom.mem_ker.mp hχι, mul_one]
  have hsh2 : BSD_restrictHom (BSD_chiLevelField ξ) τ =
      BSD_restrictHom (BSD_chiLevelField ξ) (ρ₀ ^ a * ι) := by
    rw [hsh, map_mul, map_zpow]
  have hEq := BSD_chi_eq_of_restrictHom_chiLevel_eq hL hτ2 hprod2 hsh2
  rw [MonoidHom.mem_ker, hEq]
  exact MonoidHom.mem_ker.mp hχprod

end Towers.BSD
