import Towers.BSD.BSD_ChebModelIdent

open scoped Pointwise

/-!
# BSD_VAN_KappaPlace — VAN-sockets programme, Lane B, brick B-1

Piece: (κ-PLACE) reduction (VAN-PROGRAMME-RECORD-2026-12-31
§B.3, Route A, brick B-1). The socket (κ-PLACE) is the
trace's T5 membership `κ ∈ BSD_decompGroup 𝔓₀.1` for
`κ := ρ⁻¹ * σ`, where `ρ` is a §D.4-shaped lift of
`τ₀ = BSD_restrictHom N₀ σ` at a closure prime `𝔓t` over
(R1)-produced data and `𝔓₀` is T1's pre-chosen place.
This brick proves the two reduction forms any attack on
the socket passes through:

* **B-1a** — `κ` lies in the decomposition group of
  `𝔓₀` iff `ρ` and `σ` move `𝔓₀` to the same prime.
* **B-1b** — a good lift (one with `κ ∈
  BSD_decompGroup 𝔓₀`) exists iff the transporter
  condition holds: some `d ∈ BSD_decompGroup 𝔓₀` in
  `ker (BSD_restrictHom N₀)` has `d⁻¹ • 𝔓t = σ⁻¹ • 𝔓t`.
  This is the double-coset form of the socket
  (programme record §B.1).
* **B-1c** — the trace's free memberships: any such
  `κ` lies in `N₀.fixingSubgroup`, hence in
  `F₀.fixingSubgroup` for `F₀ ≤ N₀` — the half of β1's
  hypothesis at `𝔓₀` that costs nothing.

The socket itself is NOT proved here; B-1 is the
reduction of it to its transporter core (brick B-3 of
Route A, open).
-/

namespace Towers.BSD

/-- **B-1a.** For `κ := ρ⁻¹ * σ`: `κ` lies in the
    decomposition group of `𝔓₀` iff `ρ` and `σ` move
    `𝔓₀` to the same prime of `BSD_IntClosureK`. -/
theorem BSD_kappa_mem_decompGroup_iff (σ ρ : BSD_GK)
    (𝔓₀ : Ideal BSD_IntClosureK) :
    ρ⁻¹ * σ ∈ BSD_decompGroup 𝔓₀ ↔ ρ • 𝔓₀ = σ • 𝔓₀ := by
  rw [BSD_decompGroup_eq_stabilizer, MulAction.mem_stabilizer_iff,
    mul_smul]
  constructor
  · intro h
    have h2 : ρ • (ρ⁻¹ • (σ • 𝔓₀)) = ρ • 𝔓₀ := congrArg (ρ • ·) h
    rw [smul_inv_smul] at h2
    exact h2.symm
  · intro h
    rw [← h, inv_smul_smul]

/-- **B-1b (the transporter reduction).** Fix a finite
    Galois level `N₀` and `σ` with
    `BSD_restrictHom N₀ σ = τ₀`. A §D.4-shaped lift of
    `τ₀` at `𝔓t` whose remainder `κ = ρ⁻¹ * σ` lies in
    `BSD_decompGroup 𝔓₀` exists iff there is a
    transporter element: some `d ∈ BSD_decompGroup 𝔓₀`
    restricting trivially to `N₀` with
    `d⁻¹ • 𝔓t = σ⁻¹ • 𝔓t`. In the forward direction the
    transporter is `κ` itself; in the reverse direction
    the good lift is `ρ := σ * d⁻¹`, whose remainder is
    exactly `d`. -/
theorem BSD_exists_good_lift_iff_transporter
    (N₀ : IntermediateField BSD_K43 BSD_Kbar43)
    [FiniteDimensional BSD_K43 N₀] [IsGalois BSD_K43 N₀]
    (σ : BSD_GK) (τ₀ : Gal(↥N₀/BSD_K43))
    (hσ : BSD_restrictHom N₀ σ = τ₀)
    (𝔓t 𝔓₀ : Ideal BSD_IntClosureK) :
    (∃ ρ : BSD_GK, BSD_restrictHom N₀ ρ = τ₀ ∧
        ρ ∈ BSD_decompGroup 𝔓t ∧ ρ⁻¹ * σ ∈ BSD_decompGroup 𝔓₀) ↔
      ∃ d ∈ BSD_decompGroup 𝔓₀, BSD_restrictHom N₀ d = 1 ∧
        d⁻¹ • 𝔓t = σ⁻¹ • 𝔓t := by
  constructor
  · rintro ⟨ρ, hρN, hρD, hκ⟩
    have hρsmul : ρ • 𝔓t = 𝔓t := by
      rwa [BSD_decompGroup_eq_stabilizer,
        MulAction.mem_stabilizer_iff] at hρD
    refine ⟨ρ⁻¹ * σ, hκ, ?_, ?_⟩
    · rw [map_mul, map_inv, hρN, hσ, inv_mul_cancel]
    · calc (ρ⁻¹ * σ)⁻¹ • 𝔓t = σ⁻¹ • (ρ • 𝔓t) := by
            rw [mul_inv_rev, inv_inv, mul_smul]
        _ = σ⁻¹ • 𝔓t := by rw [hρsmul]
  · rintro ⟨d, hdD, hdN, hd⟩
    have hρD : (σ * d⁻¹) • 𝔓t = 𝔓t := by
      rw [mul_smul, hd, smul_inv_smul]
    refine ⟨σ * d⁻¹, ?_, ?_, ?_⟩
    · rw [map_mul, map_inv, hdN, hσ, inv_one, mul_one]
    · rwa [BSD_decompGroup_eq_stabilizer,
        MulAction.mem_stabilizer_iff]
    · have hκ : (σ * d⁻¹)⁻¹ * σ = d := by group
      rwa [hκ]

/-- **B-1c.** The trace's free memberships: if `ρ` and
    `σ` have the same restriction to a finite Galois
    level `N₀`, then `κ := ρ⁻¹ * σ` lies in
    `N₀.fixingSubgroup`, and hence in `F₀.fixingSubgroup`
    for every `F₀ ≤ N₀`. (The `N₀` step is
    `BSD_restrictHom_ker`; the `F₀` step is antitonicity
    of `fixingSubgroup`.) -/
theorem BSD_kappa_mem_fixingSubgroup
    (N₀ F₀ : IntermediateField BSD_K43 BSD_Kbar43)
    [FiniteDimensional BSD_K43 N₀] [IsGalois BSD_K43 N₀]
    (hF₀ : F₀ ≤ N₀) (σ ρ : BSD_GK)
    (hρσ : BSD_restrictHom N₀ ρ = BSD_restrictHom N₀ σ) :
    ρ⁻¹ * σ ∈ F₀.fixingSubgroup := by
  have hκN : ρ⁻¹ * σ ∈ N₀.fixingSubgroup := by
    rw [← BSD_restrictHom_ker, MonoidHom.mem_ker, map_mul, map_inv,
      hρσ, inv_mul_cancel]
  rw [IntermediateField.mem_fixingSubgroup_iff] at hκN ⊢
  intro x hx
  exact hκN x (hF₀ hx)

end Towers.BSD
