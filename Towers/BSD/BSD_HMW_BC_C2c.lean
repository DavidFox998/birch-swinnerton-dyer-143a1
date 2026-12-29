import Mathlib
import Towers.BSD.BSD_HMW_BC_C2b
import Towers.BSD.BSD_HMW_BC_C2Gen

/-!
# BSD_HMW_BC_C2c — (c) programme Stage C2, sub-brick C2c: the ramification filtration

PIN: build-head tree, Lean / Mathlib **v4.12.0**. Imports: Mathlib,
`Towers.BSD.BSD_HMW_BC_C2b` (landed) — (D3) and the bridge (L1)
this brick stands on; `Towers.BSD.BSD_HMW_BC_C2Gen` (landed) —
the generation brick whose (G3) §8 consumes; the factorisation
utilities of `Towers.BSD.BSD_HMW_BC_B4` (§6) come in transitively
through C2a.
One sub-brick of stage C2 of the BC programme (Route 1 of David's
2026-12-11 ruling) inside the hMW programme on build-head.

## Frozen target (C2-SCOPING-2026-12-14, §2 (D4), (L2)–(L6); §3, C2c), as ruled 2026-12-14

* (D4) `BSD_C2_ramificationGroup 𝔓 (i : ℕ) : Subgroup (L ≃ₐ[K] L)`
  with carrier
  `{σ | ∀ x : 𝓞 L, BSD_C2_restrictRingEquiv σ x - x ∈ 𝔓 ^ (i + 1)}`
  (§1).
* (L4) Filtration laws: antitonicity in `i`, and every `G_i ≤`
  the decomposition group (§2).
* (L2) Step 0 = inertia, prime form: `G_0`, as a subgroup of the
  decomposition group, is
  `{σ | ∀ x : 𝓞 L, BSD_C2_restrictRingEquiv σ x - x ∈ 𝔓}` (§3).
* Normality of each `G_i` in the decomposition group (§4;
  recorded as a lemma, per the scoping).
* (L3) Step 0 = inertia, pin form: `G_0`, read in the ambient
  group along (L1), is the pin's
  `ValuationSubring.inertiaSubgroup K (BSD_C2_valuationSubringAt 𝔓)`
  (§5).
* (L5) Eventual triviality: some `G_N` is `⊥` (§6).
* (L6) as frozen in the scoping is NOT a theorem
  (STOPPED-C2C-RECORD-2026-12-14: the free-σ uniformizer test
  fails already at `i = 0` — a uniformizer vanishes in the
  residue field, so the test at `π` alone cannot see σ's residue
  action, which is exactly what separates inertia from the
  decomposition group). On David's ruling (2026-12-14) (L6) is
  replaced by (L6′): for `π` a uniformizer at `𝔓`
  (`factorization (Ideal.span {π}) 𝔓 = 1`) and `σ ∈ G_0`,
  `σ ∈ BSD_C2_ramificationGroup 𝔓 i ↔
  BSD_C2_restrictRingEquiv σ π - π ∈ 𝔓 ^ (i + 1)`.
  The (⇒) direction of (L6′) is §7. The (⇐) direction is §8:
  its classical proof is the generation step — every element of
  `𝓞 L` is, modulo `𝔓 ^ (i + 1)`, a polynomial in `π` over the
  inertia fixed ring, which rests on the residue field of the
  inertia fixed field being the whole of `𝓞 L ⧸ 𝔓`. That input
  was not at the pin when this brick first ran: the first C2c
  fire stopped on the false free-σ (L6)
  (STOPPED-C2C-RECORD-2026-12-14), David ruled (L6) to Serre's
  form, and the re-fire stopped again at exactly this generation
  step (STOPPED-C2C-REFIRE-RECORD-2026-12-14). The generation
  step was then scoped and landed as its own brick, C2gen
  (`Towers.BSD.BSD_HMW_BC_C2Gen`, commit fa8bdc2f…); §8 assembles
  (L6′)⇐ from its (G3) at `H := G₀` and closes (L6′) in full.
  No free-σ form of the uniformizer test is stated or claimed
  anywhere in this module.

C2c is one sub-brick of C2, of four (C2a; C2b the bridge; C2c the
filtration; C2d cardinals + quotient injections). It makes no
C2-level and no (c)-level claim.

## Caveats carried forward (printed, not absorbed)

* The instance-binder caveat from L1/T4/B4 stands: L3 still owes
  the A3-basis localised algebra package. This module does not
  consume it.
* Budget: no `set_option` lines are used in this module.
PORT NOTE (Route 1 S7, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim.
Repairs: (1) `HeightOneSpectrum.valuation` now takes the field as
an explicit first argument at this pin: `(v).valuation` ->
`(v).valuation L` at all eighteen sites (as in landed C2a/C2b);
at the one function-valued site the application is parenthesised,
`congrArg ((v).valuation L) hkey`; (2) the `LocalRing` namespace
was renamed at this pin: `LocalRing.` -> `IsLocalRing.` at all
thirteen sites (`maximalIdeal`, `mem_maximalIdeal`,
`ResidueField`, `residue`, `ResidueField.residue_smul`,
`residue_eq_zero_iff`); (3) `mul_le_mul_left'` ->
`mul_le_mul_right` (the pin's left/right monotonicity names are
swapped relative to the old primed forms; cf. landed C2a note).
No statement changed. Original header above carried verbatim.
-/

namespace Towers.BSD

open scoped NumberField nonZeroDivisors Pointwise

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L]

/-! ### §0. Congruence calculus for the restricted action -/

/-- **C2c §0 — the identity moves nothing.** -/
theorem BSD_C2_congr_one_mem (J : Ideal (𝓞 L)) (x : 𝓞 L) :
    BSD_C2_restrictRingEquiv (1 : L ≃ₐ[K] L) x - x ∈ J := by
  rw [map_one]
  have h : (1 : 𝓞 L ≃+* 𝓞 L) x = x := rfl
  rw [h, sub_self]
  exact Ideal.zero_mem J

/-- **C2c §0 — restriction undoes itself:** `σ (σ⁻¹ x) = x` at
the level of `𝓞 L`. -/
theorem BSD_C2_restrict_apply_inv_apply (σ : L ≃ₐ[K] L) (x : 𝓞 L) :
    BSD_C2_restrictRingEquiv σ (BSD_C2_restrictRingEquiv σ⁻¹ x) = x := by
  have hrw : BSD_C2_restrictRingEquiv σ (BSD_C2_restrictRingEquiv σ⁻¹ x)
      = (BSD_C2_restrictRingEquiv σ * BSD_C2_restrictRingEquiv σ⁻¹) x := rfl
  rw [hrw, ← map_mul, mul_inv_cancel, map_one]
  rfl

/-- **C2c §0 — congruences compose:** if `σ` and `τ` each move
every element of `𝓞 L` by an element of `J`, so does `σ * τ`.
The proof is the three-term split
`σ (τ x) - x = (σ (τ x - x) - (τ x - x)) + (τ x - x) + (σ x - x)`,
which needs no preservation of `J` by `σ`. -/
theorem BSD_C2_congr_mul_mem (J : Ideal (𝓞 L)) {σ τ : L ≃ₐ[K] L}
    (hσ : ∀ x : 𝓞 L, BSD_C2_restrictRingEquiv σ x - x ∈ J)
    (hτ : ∀ x : 𝓞 L, BSD_C2_restrictRingEquiv τ x - x ∈ J) (x : 𝓞 L) :
    BSD_C2_restrictRingEquiv (σ * τ) x - x ∈ J := by
  have key : BSD_C2_restrictRingEquiv (σ * τ) x - x
      = (BSD_C2_restrictRingEquiv σ (BSD_C2_restrictRingEquiv τ x - x)
          - (BSD_C2_restrictRingEquiv τ x - x))
        + (BSD_C2_restrictRingEquiv τ x - x)
        + (BSD_C2_restrictRingEquiv σ x - x) := by
    have h1 : BSD_C2_restrictRingEquiv (σ * τ) x
        = BSD_C2_restrictRingEquiv σ (BSD_C2_restrictRingEquiv τ x) := by
      rw [map_mul]
      rfl
    rw [h1, map_sub]
    abel
  rw [key]
  exact add_mem (add_mem (hσ _) (hτ x)) (hσ x)

/-- **C2c §0 — congruences invert:** if `σ` moves every element
of `𝓞 L` by an element of `J`, so does `σ⁻¹`. -/
theorem BSD_C2_congr_inv_mem (J : Ideal (𝓞 L)) {σ : L ≃ₐ[K] L}
    (hσ : ∀ x : 𝓞 L, BSD_C2_restrictRingEquiv σ x - x ∈ J) (x : 𝓞 L) :
    BSD_C2_restrictRingEquiv σ⁻¹ x - x ∈ J := by
  have key : BSD_C2_restrictRingEquiv σ⁻¹ x - x
      = -(BSD_C2_restrictRingEquiv σ (BSD_C2_restrictRingEquiv σ⁻¹ x)
          - BSD_C2_restrictRingEquiv σ⁻¹ x) := by
    rw [BSD_C2_restrict_apply_inv_apply]
    abel
  rw [key]
  exact neg_mem (hσ _)

/-- **C2c §0 — a congruence at `𝔓` itself fixes `𝔓`:** if
`σ x - x ∈ 𝔓` for every `x : 𝓞 L`, then the transported prime
`Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓` is `𝔓`. -/
theorem BSD_C2_map_restrict_eq_of_congr (σ : L ≃ₐ[K] L) (𝔓 : Ideal (𝓞 L))
    (hσ : ∀ x : 𝓞 L, BSD_C2_restrictRingEquiv σ x - x ∈ 𝔓) :
    Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓 = 𝔓 := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    show BSD_C2_restrictRingEquiv σ x ∈ 𝔓
    have h1 : (BSD_C2_restrictRingEquiv σ x - x) + x
        = BSD_C2_restrictRingEquiv σ x := sub_add_cancel _ _
    rw [← h1]
    exact add_mem (hσ x) hx
  · intro y hy
    rw [BSD_C2_mem_map_restrict_iff]
    set z := (BSD_C2_restrictRingEquiv σ).symm y
    have h2 : BSD_C2_restrictRingEquiv σ z = y := RingEquiv.apply_symm_apply _ _
    have h3 : z = y - (BSD_C2_restrictRingEquiv σ z - z) := by
      rw [h2]
      abel
    rw [h3]
    exact sub_mem hy (hσ z)

/-- **C2c §0 — preservation of prime powers:** an automorphism
fixing `𝔓` preserves every `𝔓 ^ n` pointwise. -/
theorem BSD_C2_restrict_mem_pow_of_map_eq {σ : L ≃ₐ[K] L} {𝔓 : Ideal (𝓞 L)}
    (hσ : Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓 = 𝔓) (n : ℕ) {z : 𝓞 L}
    (hz : z ∈ 𝔓 ^ n) : BSD_C2_restrictRingEquiv σ z ∈ 𝔓 ^ n := by
  have h : BSD_C2_restrictRingEquiv σ z
      ∈ Ideal.map (BSD_C2_restrictRingEquiv σ) (𝔓 ^ n) :=
    Ideal.mem_map_of_mem _ hz
  rw [Ideal.map_pow, hσ] at h
  exact h

/-! ### §1. (D4) — the ramification groups -/

/-- **C2c §1 (D4) — the `i`-th ramification group of `𝔓` in
lower numbering:** the `K`-automorphisms of `L` acting trivially
on `𝓞 L ⧸ 𝔓 ^ (i + 1)`. -/
def BSD_C2_ramificationGroup (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (i : ℕ) :
    Subgroup (L ≃ₐ[K] L) where
  carrier := {σ | ∀ x : 𝓞 L, BSD_C2_restrictRingEquiv σ x - x ∈ 𝔓 ^ (i + 1)}
  mul_mem' := by
    intro σ τ hσ hτ
    exact BSD_C2_congr_mul_mem _ hσ hτ
  one_mem' := BSD_C2_congr_one_mem _
  inv_mem' := by
    intro σ hσ
    exact BSD_C2_congr_inv_mem _ hσ

/-- **C2c §1 — membership in a ramification group.** -/
theorem BSD_C2_mem_ramificationGroup (σ : L ≃ₐ[K] L) (𝔓 : Ideal (𝓞 L))
    [𝔓.IsPrime] (i : ℕ) :
    σ ∈ BSD_C2_ramificationGroup 𝔓 i ↔
      ∀ x : 𝓞 L, BSD_C2_restrictRingEquiv σ x - x ∈ 𝔓 ^ (i + 1) :=
  Iff.rfl

/-! ### §2. (L4) — the filtration laws -/

/-- **C2c §2 (L4) — every ramification group lies in the
decomposition group:** the congruence at `𝔓 ^ (i + 1)` forces
`σ 𝔓 = 𝔓`. -/
theorem BSD_C2_ramificationGroup_le_decompositionGroup (𝔓 : Ideal (𝓞 L))
    [𝔓.IsPrime] (i : ℕ) :
    BSD_C2_ramificationGroup (K := K) 𝔓 i ≤ BSD_C2_decompositionGroup 𝔓 := by
  intro σ hσ
  rw [BSD_C2_mem_decompositionGroup]
  apply BSD_C2_map_restrict_eq_of_congr σ 𝔓
  intro x
  exact Ideal.pow_le_self (show i + 1 ≠ 0 by omega)
    ((BSD_C2_mem_ramificationGroup σ 𝔓 i).mp hσ x)

/-- **C2c §2 (L4) — the filtration is antitone:** `G_j ≤ G_i`
for `i ≤ j`. -/
theorem BSD_C2_ramificationGroup_antitone (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] :
    Antitone (BSD_C2_ramificationGroup (K := K) 𝔓) := by
  intro i j hij σ hσ
  rw [BSD_C2_mem_ramificationGroup] at hσ ⊢
  intro x
  exact Ideal.pow_le_pow_right (show i + 1 ≤ j + 1 by omega) (hσ x)

/-! ### §3. (L2) — step 0 = inertia, prime form -/

/-- **C2c §3 (L2) — inertia in prime form:** the subgroup of the
decomposition group cut out by the congruence at `𝔓` itself. -/
def BSD_C2_inertiaPrimeForm (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] :
    Subgroup ↥(BSD_C2_decompositionGroup (K := K) 𝔓) where
  carrier := {σ | ∀ x : 𝓞 L, BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) x - x ∈ 𝔓}
  mul_mem' := by
    intro σ τ hσ hτ
    show ∀ x : 𝓞 L, BSD_C2_restrictRingEquiv
      ((σ : L ≃ₐ[K] L) * (τ : L ≃ₐ[K] L)) x - x ∈ 𝔓
    exact BSD_C2_congr_mul_mem 𝔓 hσ hτ
  one_mem' := by
    show ∀ x : 𝓞 L, BSD_C2_restrictRingEquiv
      ((1 : ↥(BSD_C2_decompositionGroup (K := K) 𝔓)) : L ≃ₐ[K] L) x - x ∈ 𝔓
    rw [Subgroup.coe_one]
    exact BSD_C2_congr_one_mem 𝔓
  inv_mem' := by
    intro σ hσ
    show ∀ x : 𝓞 L, BSD_C2_restrictRingEquiv
      ((σ⁻¹ : ↥(BSD_C2_decompositionGroup (K := K) 𝔓)) : L ≃ₐ[K] L) x - x ∈ 𝔓
    rw [Subgroup.coe_inv]
    exact BSD_C2_congr_inv_mem 𝔓 hσ

/-- **C2c §3 (L2) — step 0 = inertia, prime form:** `G_0`, as a
subgroup of the decomposition group, is exactly the subgroup of
the congruence at `𝔓`. -/
theorem BSD_C2_ramificationGroup_zero_subgroupOf (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] :
    (BSD_C2_ramificationGroup (K := K) 𝔓 0).subgroupOf (BSD_C2_decompositionGroup 𝔓)
      = BSD_C2_inertiaPrimeForm 𝔓 := by
  ext σ
  simp only [Subgroup.mem_subgroupOf, BSD_C2_mem_ramificationGroup, zero_add, pow_one]
  exact Iff.rfl

/-! ### §4. Normality in the decomposition group -/

/-- **C2c §4 — each ramification group is normal in the
decomposition group** (recorded as a lemma, per the scoping:
C3 consumes cardinals, not quotients of the whole filtration,
but the normality is part of the basic theory of (D4)'s form).
Conjugation by `σ` fixing `𝔓` transports the congruence at
`𝔓 ^ (i + 1)` to itself. -/
theorem BSD_C2_ramificationGroup_subgroupOf_normal (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (i : ℕ) :
    ((BSD_C2_ramificationGroup (K := K) 𝔓 i).subgroupOf
      (BSD_C2_decompositionGroup 𝔓)).Normal := by
  constructor
  intro τ hτ σ
  simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv,
    BSD_C2_mem_ramificationGroup] at hτ ⊢
  intro x
  have hσD : Ideal.map (BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L)) 𝔓 = 𝔓 :=
    (BSD_C2_mem_decompositionGroup _ 𝔓).mp σ.2
  set y := BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L)⁻¹ x
  have hσy : BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) y = x :=
    BSD_C2_restrict_apply_inv_apply _ _
  have key : BSD_C2_restrictRingEquiv
        ((σ : L ≃ₐ[K] L) * (τ : L ≃ₐ[K] L) * (σ : L ≃ₐ[K] L)⁻¹) x - x
      = BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L)
          (BSD_C2_restrictRingEquiv (τ : L ≃ₐ[K] L) y - y) := by
    have e1 : BSD_C2_restrictRingEquiv
          ((σ : L ≃ₐ[K] L) * (τ : L ≃ₐ[K] L) * (σ : L ≃ₐ[K] L)⁻¹) x
        = BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L)
            (BSD_C2_restrictRingEquiv (τ : L ≃ₐ[K] L) y) := by
      rw [map_mul, map_mul]
      rfl
    rw [e1, ← hσy, ← map_sub]
  rw [key]
  exact BSD_C2_restrict_mem_pow_of_map_eq hσD _ (hτ y)

/-! ### §5. (L3) — step 0 = inertia, pin form -/

/-- **C2c §5 — the maximal ideal of `A_𝔓`:** an element of the
valuation subring lies in its maximal ideal iff its `𝔓`-adic
valuation is `< 1`. -/
theorem BSD_C2_mem_maximalIdeal_valuationSubringAt (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (h𝔓 : 𝔓 ≠ ⊥) (x : ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓)) :
    x ∈ IsLocalRing.maximalIdeal ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓) ↔
      (BSD_C2_heightOneSpectrum 𝔓 h𝔓).valuation L (x : L) < 1 := by
  have hxA : (BSD_C2_heightOneSpectrum 𝔓 h𝔓).valuation L (x : L) ≤ 1 := by
    have h2 : (x : L) ∈ BSD_C2_valuationSubringAt 𝔓 h𝔓 := x.2
    rwa [BSD_C2_mem_valuationSubringAt_iff] at h2
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · -- If `v x = 1`, the inverse of `x` lies in `A_𝔓`, so `x` is
    -- a unit there.
    intro hnu
    by_contra hlt
    push_neg at hlt
    apply hnu
    have hv1 : (BSD_C2_heightOneSpectrum 𝔓 h𝔓).valuation L (x : L) = 1 :=
      le_antisymm hxA hlt
    have hx0 : (x : L) ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hv1
      exact zero_ne_one hv1
    have hinv : (x : L)⁻¹ ∈ BSD_C2_valuationSubringAt 𝔓 h𝔓 := by
      rw [BSD_C2_mem_valuationSubringAt_iff, Valuation.map_inv, hv1, inv_one]
    apply isUnit_iff_exists.mpr
    refine ⟨⟨(x : L)⁻¹, hinv⟩, ?_, ?_⟩
    · apply Subtype.ext
      show (x : L) * (x : L)⁻¹ = 1
      exact mul_inv_cancel₀ hx0
    · apply Subtype.ext
      show (x : L)⁻¹ * (x : L) = 1
      exact inv_mul_cancel₀ hx0
  · -- A unit of `A_𝔓` has valuation exactly `1`: its valuation
    -- and its inverse's are both `≤ 1` with product `1`.
    intro hlt hunit
    obtain ⟨y, hy⟩ := isUnit_iff_exists.mp hunit
    have hy1 : (BSD_C2_heightOneSpectrum 𝔓 h𝔓).valuation L (y : L) ≤ 1 := by
      have h2 : (y : L) ∈ BSD_C2_valuationSubringAt 𝔓 h𝔓 := y.2
      rwa [BSD_C2_mem_valuationSubringAt_iff] at h2
    have h3 : (x : L) * (y : L) = 1 := by
      have h6 : ((x * y : ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓)) : L)
          = ((1 : ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓)) : L) :=
        congrArg (fun z : ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓) => (z : L)) hy.1
      rwa [show ((x * y : ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓)) : L)
          = (x : L) * (y : L) from rfl,
        show ((1 : ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓)) : L) = (1 : L) from rfl] at h6
    have hprod : (BSD_C2_heightOneSpectrum 𝔓 h𝔓).valuation L (x : L)
        * (BSD_C2_heightOneSpectrum 𝔓 h𝔓).valuation L (y : L) = 1 := by
      rw [← map_mul, h3, map_one]
    have hge : (1 : WithZero (Multiplicative ℤ))
        ≤ (BSD_C2_heightOneSpectrum 𝔓 h𝔓).valuation L (x : L) := by
      calc (1 : WithZero (Multiplicative ℤ))
          = (BSD_C2_heightOneSpectrum 𝔓 h𝔓).valuation L (x : L)
            * (BSD_C2_heightOneSpectrum 𝔓 h𝔓).valuation L (y : L) := hprod.symm
        _ ≤ (BSD_C2_heightOneSpectrum 𝔓 h𝔓).valuation L (x : L) * 1 :=
            mul_le_mul_right hy1 _
        _ = (BSD_C2_heightOneSpectrum 𝔓 h𝔓).valuation L (x : L) := mul_one _
    exact not_lt_of_ge hge hlt

/-- **C2c §5 (L3) — step 0 = inertia, pin form:** read along
(L1), the pin's `ValuationSubring.inertiaSubgroup` at `A_𝔓` is
exactly `G_0`: an element of the decomposition group lies in
the pin's inertia subgroup iff it satisfies the `𝔓`-congruence
on `𝓞 L`. The proof consumes the residue field of `A_𝔓` in the
form: an element of `A_𝔓` maps to zero in the residue field iff
its valuation is `< 1` (§5 above), and every element of `A_𝔓`
is a fraction `a / s` with `s ∉ 𝔓` (C2a §3). -/
theorem BSD_C2_ramificationGroup_zero_eq_inertiaSubgroup (𝔓 : Ideal (𝓞 L))
    [𝔓.IsPrime] (h𝔓 : 𝔓 ≠ ⊥)
    (σ : ↥(ValuationSubring.decompositionSubgroup K
      (BSD_C2_valuationSubringAt 𝔓 h𝔓))) :
    σ ∈ ValuationSubring.inertiaSubgroup K (BSD_C2_valuationSubringAt 𝔓 h𝔓) ↔
      (σ : L ≃ₐ[K] L) ∈ BSD_C2_ramificationGroup (K := K) 𝔓 0 := by
  classical
  have step1 : σ ∈ ValuationSubring.inertiaSubgroup K
        (BSD_C2_valuationSubringAt 𝔓 h𝔓) ↔
      ∀ x : ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓),
        (BSD_C2_heightOneSpectrum 𝔓 h𝔓).valuation L
          ((σ : L ≃ₐ[K] L) (x : L) - (x : L)) < 1 := by
    have hker : σ ∈ ValuationSubring.inertiaSubgroup K
          (BSD_C2_valuationSubringAt 𝔓 h𝔓) ↔
        ∀ z : IsLocalRing.ResidueField ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓),
          σ • z = z := by
      unfold ValuationSubring.inertiaSubgroup
      rw [MonoidHom.mem_ker]
      constructor
      · intro h z
        have hz : MulSemiringAction.toRingAut _ _ σ z = z := by
          rw [h]
          rfl
        rwa [MulSemiringAction.toRingAut_apply] at hz
      · intro h
        ext z
        rw [MulSemiringAction.toRingAut_apply]
        exact h z
    rw [hker]
    constructor
    · intro h x
      have h2 := h (IsLocalRing.residue ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓) x)
      rw [← IsLocalRing.ResidueField.residue_smul] at h2
      have h3 : σ • x - x ∈ IsLocalRing.maximalIdeal
          ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓) := by
        have h4 : IsLocalRing.residue ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓)
            (σ • x - x) = 0 := by
          rw [map_sub, h2, sub_self]
        exact (IsLocalRing.residue_eq_zero_iff _).mp h4
      have h5 := (BSD_C2_mem_maximalIdeal_valuationSubringAt 𝔓 h𝔓 (σ • x - x)).mp h3
      have h6 : ((σ • x - x : ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓)) : L)
          = (σ : L ≃ₐ[K] L) (x : L) - (x : L) := by
        show ((σ • x : ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓)) : L)
            - ((x : ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓)) : L)
          = (σ : L ≃ₐ[K] L) (x : L) - (x : L)
        rw [show ((σ • x : ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓)) : L)
            = (σ : L ≃ₐ[K] L) (x : L) from rfl]
      rwa [h6] at h5
    · intro h z
      have hsurj : Function.Surjective
          (IsLocalRing.residue ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓)) :=
        Ideal.Quotient.mk_surjective
      obtain ⟨x, hx⟩ := hsurj z
      rw [← hx, ← IsLocalRing.ResidueField.residue_smul]
      have h2 : σ • x - x ∈ IsLocalRing.maximalIdeal
          ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓) := by
        rw [BSD_C2_mem_maximalIdeal_valuationSubringAt]
        have h6 : ((σ • x - x : ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓)) : L)
            = (σ : L ≃ₐ[K] L) (x : L) - (x : L) := by
          show ((σ • x : ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓)) : L)
              - ((x : ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓)) : L)
            = (σ : L ≃ₐ[K] L) (x : L) - (x : L)
          rw [show ((σ • x : ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓)) : L)
              = (σ : L ≃ₐ[K] L) (x : L) from rfl]
        rw [h6]
        exact h x
      have h4 : IsLocalRing.residue ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓)
          (σ • x - x) = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr h2
      rw [map_sub] at h4
      exact sub_eq_zero.mp h4
  rw [step1, BSD_C2_mem_ramificationGroup]
  constructor
  · intro h y
    have hx : algebraMap (𝓞 L) L y ∈ BSD_C2_valuationSubringAt 𝔓 h𝔓 := by
      rw [BSD_C2_mem_valuationSubringAt_iff]
      exact (BSD_C2_heightOneSpectrum 𝔓 h𝔓).valuation_le_one y
    have h2 : (BSD_C2_heightOneSpectrum 𝔓 h𝔓).valuation L
        ((σ : L ≃ₐ[K] L) (algebraMap (𝓞 L) L y) - algebraMap (𝓞 L) L y) < 1 :=
      h ⟨algebraMap (𝓞 L) L y, hx⟩
    have e1 : (σ : L ≃ₐ[K] L) (algebraMap (𝓞 L) L y)
        = algebraMap (𝓞 L) L (BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) y) := by
      show (σ : L ≃ₐ[K] L) (y : L)
        = ((BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) y : 𝓞 L) : L)
      rw [BSD_C2_restrictRingEquiv_coe]
    rw [e1, ← map_sub] at h2
    have h3 : BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) y - y ∈ 𝔓 :=
      (BSD_C2_valuation_algebraMap_lt_one_iff 𝔓 h𝔓 _).mpr h2
    simpa using h3
  · intro h x
    have h' : ∀ y : 𝓞 L, BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) y - y ∈ 𝔓 := by
      intro y
      have h2 := h y
      simpa using h2
    obtain ⟨u, hu⟩ : ∃ u : Localization.AtPrime 𝔓,
        BSD_C2_localizationToField 𝔓 u = (x : L) := by
      have hx : (x : L) ∈ RingHom.range (BSD_C2_localizationToField 𝔓) := by
        rw [← BSD_C2_valuationSubringAt_toSubring 𝔓 h𝔓]
        exact x.2
      exact hx
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj 𝔓.primeCompl u
    have hsL : (x : L) * algebraMap (𝓞 L) L (s : 𝓞 L) = algebraMap (𝓞 L) L a := by
      have h := congrArg (BSD_C2_localizationToField 𝔓) hs
      rw [map_mul, BSD_C2_localizationToField_algebraMap,
        BSD_C2_localizationToField_algebraMap] at h
      rwa [hu] at h
    have e_a : (σ : L ≃ₐ[K] L) (algebraMap (𝓞 L) L a)
        = algebraMap (𝓞 L) L (BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) a) := by
      show (σ : L ≃ₐ[K] L) (a : L)
        = ((BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) a : 𝓞 L) : L)
      rw [BSD_C2_restrictRingEquiv_coe]
    have e_s : (σ : L ≃ₐ[K] L) (algebraMap (𝓞 L) L (s : 𝓞 L))
        = algebraMap (𝓞 L) L
          (BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) (s : 𝓞 L)) := by
      show (σ : L ≃ₐ[K] L) ((s : 𝓞 L) : L)
        = ((BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) (s : 𝓞 L) : 𝓞 L) : L)
      rw [BSD_C2_restrictRingEquiv_coe]
    have hs'P : BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) (s : 𝓞 L) ∉ 𝔓 := by
      intro hs'mem
      have hσD : Ideal.map (BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L)) 𝔓 = 𝔓 := by
        apply (BSD_C2_mem_decompositionGroup _ 𝔓).mp
        rw [BSD_C2_decompositionGroup_eq_stabilizer 𝔓 h𝔓]
        exact σ.2
      have h1 : BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) (s : 𝓞 L)
          ∈ Ideal.map (BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L)) 𝔓 := by
        rwa [hσD]
      rw [BSD_C2_mem_map_restrict_iff] at h1
      have h2 : (BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L)).symm
          (BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) (s : 𝓞 L)) = (s : 𝓞 L) :=
        RingEquiv.symm_apply_apply _ _
      rw [h2] at h1
      exact s.2 h1
    have hσx : (σ : L ≃ₐ[K] L) (x : L)
        * algebraMap (𝓞 L) L (BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) (s : 𝓞 L))
        = algebraMap (𝓞 L) L (BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) a) := by
      have h := congrArg (σ : L ≃ₐ[K] L) hsL
      rwa [map_mul, e_s, e_a] at h
    have hN : (BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) a - a) * (s : 𝓞 L)
        + a * ((s : 𝓞 L)
          - BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) (s : 𝓞 L)) ∈ 𝔓 := by
      apply add_mem
      · exact 𝔓.mul_mem_right _ (h' a)
      · have h2 : (s : 𝓞 L)
            - BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) (s : 𝓞 L) ∈ 𝔓 := by
          have h3 := neg_mem (h' (s : 𝓞 L))
          rwa [neg_sub] at h3
        exact 𝔓.mul_mem_left _ h2
    have hkey : ((σ : L ≃ₐ[K] L) (x : L) - (x : L))
        * (algebraMap (𝓞 L) L (BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) (s : 𝓞 L))
          * algebraMap (𝓞 L) L (s : 𝓞 L))
        = algebraMap (𝓞 L) L
          ((BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) a - a) * (s : 𝓞 L)
            + a * ((s : 𝓞 L)
              - BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) (s : 𝓞 L))) := by
      have hxs : (x : L) * (algebraMap (𝓞 L) L
            (BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) (s : 𝓞 L))
          * algebraMap (𝓞 L) L (s : 𝓞 L))
          = algebraMap (𝓞 L) L a
            * algebraMap (𝓞 L) L
              (BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) (s : 𝓞 L)) := by
        rw [mul_comm (algebraMap (𝓞 L) L
            (BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) (s : 𝓞 L)))
          (algebraMap (𝓞 L) L (s : 𝓞 L)), ← mul_assoc, hsL]
      calc ((σ : L ≃ₐ[K] L) (x : L) - (x : L))
            * (algebraMap (𝓞 L) L (BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) (s : 𝓞 L))
              * algebraMap (𝓞 L) L (s : 𝓞 L))
          = ((σ : L ≃ₐ[K] L) (x : L)
              * algebraMap (𝓞 L) L (BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) (s : 𝓞 L))
            - (x : L) * algebraMap (𝓞 L) L
                (BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) (s : 𝓞 L)))
            * algebraMap (𝓞 L) L (s : 𝓞 L) := by ring
        _ = (algebraMap (𝓞 L) L (BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) a)
            - (x : L) * algebraMap (𝓞 L) L
                (BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) (s : 𝓞 L)))
            * algebraMap (𝓞 L) L (s : 𝓞 L) := by rw [hσx]
        _ = algebraMap (𝓞 L) L (BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) a)
              * algebraMap (𝓞 L) L (s : 𝓞 L)
            - (x : L) * (algebraMap (𝓞 L) L
                (BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) (s : 𝓞 L))
              * algebraMap (𝓞 L) L (s : 𝓞 L)) := by ring
        _ = algebraMap (𝓞 L) L (BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) a)
              * algebraMap (𝓞 L) L (s : 𝓞 L)
            - algebraMap (𝓞 L) L a
              * algebraMap (𝓞 L) L
                (BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) (s : 𝓞 L)) := by rw [hxs]
        _ = algebraMap (𝓞 L) L
            ((BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) a - a) * (s : 𝓞 L)
              + a * ((s : 𝓞 L)
                - BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) (s : 𝓞 L))) := by
            simp only [map_add, map_mul, map_sub]
            ring
    have hvalN : (BSD_C2_heightOneSpectrum 𝔓 h𝔓).valuation L
        (algebraMap (𝓞 L) L
          ((BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) a - a) * (s : 𝓞 L)
            + a * ((s : 𝓞 L)
              - BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) (s : 𝓞 L)))) < 1 :=
      (BSD_C2_valuation_algebraMap_lt_one_iff 𝔓 h𝔓 _).mp hN
    have hvals : (BSD_C2_heightOneSpectrum 𝔓 h𝔓).valuation L
        (algebraMap (𝓞 L) L (BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) (s : 𝓞 L))
          * algebraMap (𝓞 L) L (s : 𝓞 L)) = 1 := by
      rw [map_mul, BSD_C2_valuation_algebraMap_eq_one 𝔓 h𝔓 hs'P,
        BSD_C2_valuation_algebraMap_eq_one 𝔓 h𝔓 s.2, mul_one]
    have hfin : (BSD_C2_heightOneSpectrum 𝔓 h𝔓).valuation L
        ((σ : L ≃ₐ[K] L) (x : L) - (x : L))
        = (BSD_C2_heightOneSpectrum 𝔓 h𝔓).valuation L
          (algebraMap (𝓞 L) L
            ((BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) a - a) * (s : 𝓞 L)
              + a * ((s : 𝓞 L)
                - BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) (s : 𝓞 L)))) := by
      have h := congrArg ((BSD_C2_heightOneSpectrum 𝔓 h𝔓).valuation L) hkey
      rwa [map_mul, hvals, mul_one] at h
    rw [hfin]
    exact hvalN

/-! ### §6. (L5) — the filtration is separated -/

/-- **C2c §6 (L5) — separatedness:** the ramification
filtration is separated: `G_N = ⊥` for some `N`. Each `σ ≠ 1`
moves some `y ∈ 𝓞 L` (a moved point of `L` has a numerator or
denominator moved), the exponent of `𝔓` in `σ y − y` bounds the
steps at which `σ` survives, and the Galois group is finite,
so the bounds have a uniform sum. -/
theorem BSD_C2_exists_ramificationGroup_eq_bot (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (h𝔓 : 𝔓 ≠ ⊥) :
    ∃ N : ℕ, BSD_C2_ramificationGroup (K := K) 𝔓 N = ⊥ := by
  classical
  letI := Fintype.ofFinite (L ≃ₐ[K] L)
  have key : ∀ σ : L ≃ₐ[K] L, ∃ y : 𝓞 L,
      σ ≠ 1 → BSD_C2_restrictRingEquiv σ y ≠ y := by
    intro σ
    by_cases hσ : σ = 1
    · exact ⟨0, fun hne => (hne hσ).elim⟩
    obtain ⟨x, hx⟩ : ∃ x : L, σ x ≠ x := by
      by_contra hcon
      push_neg at hcon
      exact hσ (AlgEquiv.ext hcon)
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 L)) x
    by_cases ha : BSD_C2_restrictRingEquiv σ a = a
    · refine ⟨(s : 𝓞 L), fun _ hsfix => ?_⟩
      apply hx
      have e_s : σ (algebraMap (𝓞 L) L (s : 𝓞 L))
          = algebraMap (𝓞 L) L (s : 𝓞 L) := by
        show σ ((s : 𝓞 L) : L) = ((s : 𝓞 L) : L)
        rw [← BSD_C2_restrictRingEquiv_coe, hsfix]
      have e_a : σ (algebraMap (𝓞 L) L a) = algebraMap (𝓞 L) L a := by
        show σ (a : L) = (a : L)
        rw [← BSD_C2_restrictRingEquiv_coe, ha]
      have h1 : σ x * algebraMap (𝓞 L) L (s : 𝓞 L)
          = x * algebraMap (𝓞 L) L (s : 𝓞 L) := by
        have h2 := congrArg σ hs
        rw [map_mul, e_s, e_a] at h2
        rw [h2]
        exact hs.symm
      have hs0 : algebraMap (𝓞 L) L (s : 𝓞 L) ≠ 0 :=
        fun h0 => (mem_nonZeroDivisors_iff_ne_zero).mp s.2
          (IsLocalization.injective L le_rfl (by rw [h0, map_zero]))
      exact mul_right_cancel₀ hs0 h1
    · exact ⟨a, fun _ => ha⟩
  choose y hy using key
  set N : ℕ := ∑ σ ∈ Finset.univ, (if σ = 1 then 0
    else factorization (Ideal.span
      {BSD_C2_restrictRingEquiv σ (y σ) - y σ}) 𝔓) with hNdef
  refine ⟨N, ?_⟩
  rw [Subgroup.eq_bot_iff_forall]
  intro σ hσN
  by_contra hne
  have hz : BSD_C2_restrictRingEquiv σ (y σ) - y σ ≠ 0 :=
    sub_ne_zero.mpr (hy σ hne)
  have hmem : BSD_C2_restrictRingEquiv σ (y σ) - y σ ∈ 𝔓 ^ (N + 1) := hσN (y σ)
  have hdvd : 𝔓 ^ (N + 1) ∣ Ideal.span {BSD_C2_restrictRingEquiv σ (y σ) - y σ} :=
    Ideal.dvd_span_singleton.mpr hmem
  have hle1 : factorization (𝔓 ^ (N + 1)) 𝔓
      ≤ factorization (Ideal.span
        {BSD_C2_restrictRingEquiv σ (y σ) - y σ}) 𝔓 :=
    BSD_B4_factorization_le_of_dvd (BSD_B4_pow_ne_bot h𝔓 (N + 1))
      ((Ideal.span_singleton_eq_bot.not).mpr hz) hdvd 𝔓
  have hfac1 : factorization (𝔓 ^ (N + 1)) 𝔓 = N + 1 := by
    rw [BSD_B4_factorization_pow_apply, BSD_B4_factorization_self inferInstance h𝔓,
      mul_one]
  have hle2 : factorization (Ideal.span
        {BSD_C2_restrictRingEquiv σ (y σ) - y σ}) 𝔓 ≤ N := by
    have h : (if σ = 1 then 0 else factorization (Ideal.span
          {BSD_C2_restrictRingEquiv σ (y σ) - y σ}) 𝔓)
        ≤ ∑ τ ∈ Finset.univ, (if τ = 1 then 0 else factorization
            (Ideal.span {BSD_C2_restrictRingEquiv τ (y τ) - y τ}) 𝔓) :=
      Finset.single_le_sum (f := fun τ : L ≃ₐ[K] L => if τ = 1 then 0
        else factorization (Ideal.span
          {BSD_C2_restrictRingEquiv τ (y τ) - y τ}) 𝔓)
        (fun i _ => Nat.zero_le _) (Finset.mem_univ σ)
    rw [if_neg hne, ← hNdef] at h
    exact h
  rw [hfac1] at hle1
  omega

/-! ### §7. (L6′) — Serre's form, the forward direction -/

/-- **C2c §7 (L6′), forward direction:** if `σ ∈ G_i`, then
for every `π ∈ 𝓞 L` — in particular for a uniformizer at `𝔓` —
`σ π − π ∈ 𝔓 ^ (i + 1)`. This is (D4) read at `x = π`; it
needs neither the uniformizer hypothesis nor `σ ∈ G_0`. The
converse direction of (L6′) is the generation step; it is §8,
assembled from the landed generation brick C2gen — see the
header. -/
theorem BSD_C2_uniformizer_sub_mem_of_mem_ramificationGroup (𝔓 : Ideal (𝓞 L))
    [𝔓.IsPrime] {i : ℕ} {σ : L ≃ₐ[K] L}
    (hσ : σ ∈ BSD_C2_ramificationGroup (K := K) 𝔓 i) (π : 𝓞 L) :
    BSD_C2_restrictRingEquiv σ π - π ∈ 𝔓 ^ (i + 1) :=
  hσ π

/-! ### §8. (L6′) — the converse direction, assembled from C2gen -/

open scoped Classical in
/-- **C2c §8 (L6′), converse direction:** if `σ ∈ G_0` moves a
uniformizer `π` at `𝔓` only inside `𝔓 ^ (i + 1)`, then
`σ ∈ G_i`. This is the landed generation brick's assembly lemma
(G3), `BSD_C2Gen_mem_of_uniformizer`, at `H := G_0`: its two
side hypotheses on `H` are discharged by (D4)'s carrier at
`i = 0` (`𝔓 ^ (0 + 1) = 𝔓`) and by (L4),
`BSD_C2_ramificationGroup_le_decompositionGroup`. -/
theorem BSD_C2_mem_ramificationGroup_of_uniformizer_sub_mem
    (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (h𝔓 : 𝔓 ≠ ⊥) {i : ℕ}
    {σ : L ≃ₐ[K] L} {π : 𝓞 L}
    (hπ : factorization (Ideal.span {π}) 𝔓 = 1)
    (hσ0 : σ ∈ BSD_C2_ramificationGroup 𝔓 0)
    (h : BSD_C2_restrictRingEquiv σ π - π ∈ 𝔓 ^ (i + 1)) :
    σ ∈ BSD_C2_ramificationGroup 𝔓 i := by
  have hH𝔓 : ∀ σ ∈ BSD_C2_ramificationGroup (K := K) 𝔓 0, ∀ x : 𝓞 L,
      BSD_C2_restrictRingEquiv σ x - x ∈ 𝔓 := by
    intro σ hσ x
    have h := (BSD_C2_mem_ramificationGroup σ 𝔓 0).mp hσ x
    simpa only [zero_add, pow_one] using h
  have hHD : BSD_C2_ramificationGroup (K := K) 𝔓 0
      ≤ BSD_C2_decompositionGroup 𝔓 :=
    BSD_C2_ramificationGroup_le_decompositionGroup 𝔓 0
  exact (BSD_C2_mem_ramificationGroup σ 𝔓 i).mpr
    (BSD_C2Gen_mem_of_uniformizer (BSD_C2_ramificationGroup 𝔓 0) 𝔓 h𝔓
      hH𝔓 hHD hσ0 hπ h)

open scoped Classical in
/-- **C2c §8 (L6′) — Serre's form of the uniformizer test, in
full:** for `π` a uniformizer at `𝔓` (`factorization
(Ideal.span {π}) 𝔓 = 1`) and `σ ∈ G_0`,
`σ ∈ G_i ↔ σ π - π ∈ 𝔓 ^ (i + 1)`. The forward direction is
§7; the converse is the assembly above. This is (L6) as David
ruled it (2026-12-14), replacing the scoping's free-σ form,
which is false (STOPPED-C2C-RECORD-2026-12-14) and is stated
nowhere in this module. -/
theorem BSD_C2_mem_ramificationGroup_iff_uniformizer_sub_mem
    (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (h𝔓 : 𝔓 ≠ ⊥) {i : ℕ}
    {σ : L ≃ₐ[K] L} {π : 𝓞 L}
    (hπ : factorization (Ideal.span {π}) 𝔓 = 1)
    (hσ0 : σ ∈ BSD_C2_ramificationGroup 𝔓 0) :
    σ ∈ BSD_C2_ramificationGroup 𝔓 i ↔
      BSD_C2_restrictRingEquiv σ π - π ∈ 𝔓 ^ (i + 1) :=
  ⟨fun h => BSD_C2_uniformizer_sub_mem_of_mem_ramificationGroup 𝔓 h π,
   fun h => BSD_C2_mem_ramificationGroup_of_uniformizer_sub_mem
     𝔓 h𝔓 hπ hσ0 h⟩
