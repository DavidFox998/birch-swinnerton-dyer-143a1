import Mathlib
import Towers.BSD.BSD_HMW_BC_C2a

/-!
# BSD_HMW_BC_C2b — (c) programme Stage C2, sub-brick C2b: the bridge (decomposition group)

PIN: build-head tree, Lean / Mathlib **v4.12.0**. Imports: Mathlib,
`Towers.BSD.BSD_HMW_BC_C2a` (landed) — the restriction package
(D1) and the prime-as-valuation package (D2) this brick stands on.
One sub-brick of stage C2 of the BC programme (Route 1 of David's
2026-12-11 ruling) inside the hMW programme on build-head.

## Frozen target (C2-SCOPING-2026-12-14, §2 (D3), (L1); §3, C2b)

* (D3) `BSD_C2_decompositionGroup 𝔓 : Subgroup (L ≃ₐ[K] L)` with
  carrier `{σ | Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓 = 𝔓}`.
* (L1) The bridge theorem of the stage:
  `BSD_C2_decompositionGroup 𝔓` equals the stabilizer form
  `MulAction.stabilizer (L ≃ₐ[K] L) (BSD_C2_valuationSubringAt 𝔓)`
  — σ fixes `A_𝔓` iff σ fixes `𝔓` — and hence equals
  `ValuationSubring.decompositionSubgroup K
  (BSD_C2_valuationSubringAt 𝔓)` by the pin's own definition.

C2b is one sub-brick of C2, of four (C2a; C2b the bridge; C2c the
filtration; C2d cardinals + quotient injections). It makes no
C2-level and no (c)-level claim. The ramification groups (D4) are
C2c's content and are not touched here.

## Caveats carried forward (printed, not absorbed)

* The instance-binder caveat from L1/T4/B4 stands: L3 still owes
  the A3-basis localised algebra package. This module does not
  consume it.
* Budget: no `set_option` lines are used in this module.
PORT NOTE (Route 1 S7, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim.
Repairs: (1) `HeightOneSpectrum.valuation` now takes the field as
an explicit first argument at this pin: `(v).valuation` ->
`(v).valuation L` at all eight sites (as in landed C2a); (2)
`Ideal.map_of_equiv` at this pin takes the equivalence only, the
ideal implicit: `Ideal.map_of_equiv 𝔓 _` -> `Ideal.map_of_equiv _`
at both sites; (3) `one_lt_inv₀` now takes a positivity hypothesis
`0 < a` (and states `1 < a⁻¹ ↔ a < 1`): `one_lt_inv₀ hne1` ->
`one_lt_inv₀ (pos_iff_ne_zero.mpr hne1)` at both sites.
No statement changed. Original header above carried verbatim.
-/

namespace Towers.BSD

open scoped NumberField nonZeroDivisors Pointwise

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L]

/-! ### §0. Transport of the prime under restriction -/

/-- **C2b §0 — the transported prime is not bottom.** -/
theorem BSD_C2_map_restrict_ne_bot (σ : L ≃ₐ[K] L) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (h𝔓 : 𝔓 ≠ ⊥) : Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓 ≠ ⊥ := by
  intro h
  apply h𝔓
  have h2 : Ideal.map (BSD_C2_restrictRingEquiv σ).symm
      (Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓) = 𝔓 :=
    Ideal.map_of_equiv _
  rw [h, Ideal.map_bot] at h2
  exact h2.symm

/-- **C2b §0 — membership in the transported prime.** -/
theorem BSD_C2_mem_map_restrict_iff (σ : L ≃ₐ[K] L) (𝔓 : Ideal (𝓞 L)) (y : 𝓞 L) :
    y ∈ Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓 ↔
      (BSD_C2_restrictRingEquiv σ).symm y ∈ 𝔓 := by
  show y ∈ Ideal.map (BSD_C2_restrictRingEquiv σ : 𝓞 L →+* 𝓞 L) 𝔓 ↔ _
  rw [Ideal.map_comap_of_equiv]
  exact Ideal.mem_comap

/-! ### §1. (D3) — the decomposition group -/

/-- **C2b §1 (D3) — the decomposition group of `𝔓`:** the
`K`-automorphisms of `L` whose restriction to `𝓞 L` fixes `𝔓`. -/
def BSD_C2_decompositionGroup (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] :
    Subgroup (L ≃ₐ[K] L) where
  carrier := {σ | Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓 = 𝔓}
  mul_mem' := by
    intro σ τ hσ hτ
    have hσ : Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓 = 𝔓 := hσ
    have hτ : Ideal.map (BSD_C2_restrictRingEquiv τ) 𝔓 = 𝔓 := hτ
    show Ideal.map (BSD_C2_restrictRingEquiv (σ * τ)) 𝔓 = 𝔓
    have key : Ideal.map (BSD_C2_restrictRingEquiv (σ * τ)) 𝔓
        = Ideal.map (BSD_C2_restrictRingEquiv σ)
            (Ideal.map (BSD_C2_restrictRingEquiv τ) 𝔓) := by
      rw [map_mul]
      show Ideal.map ((BSD_C2_restrictRingEquiv σ : 𝓞 L →+* 𝓞 L).comp
        (BSD_C2_restrictRingEquiv τ : 𝓞 L →+* 𝓞 L)) 𝔓 = _
      rw [← Ideal.map_map]
      rfl
    rw [key, hτ, hσ]
  one_mem' := by
    show Ideal.map (BSD_C2_restrictRingEquiv 1) 𝔓 = 𝔓
    rw [map_one]
    exact Ideal.map_id 𝔓
  inv_mem' := by
    intro σ hσ
    have hσ : Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓 = 𝔓 := hσ
    show Ideal.map (BSD_C2_restrictRingEquiv σ⁻¹) 𝔓 = 𝔓
    rw [map_inv]
    have h2 : Ideal.map (BSD_C2_restrictRingEquiv σ).symm
        (Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓) = 𝔓 :=
      Ideal.map_of_equiv _
    rw [hσ] at h2
    exact h2

/-- **C2b §1 — membership in the decomposition group.** -/
theorem BSD_C2_mem_decompositionGroup (σ : L ≃ₐ[K] L) (𝔓 : Ideal (𝓞 L))
    [𝔓.IsPrime] :
    σ ∈ BSD_C2_decompositionGroup 𝔓 ↔
      Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓 = 𝔓 :=
  Iff.rfl

/-! ### §2. Recovering the prime from its valuation subring -/

/-- **C2b §2 — the prime as the elements of `𝓞 L` whose
`𝔓`-adic valuation is `< 1`.** -/
theorem BSD_C2_valuation_algebraMap_lt_one_iff (𝔔 : Ideal (𝓞 L)) [𝔔.IsPrime]
    (h𝔔 : 𝔔 ≠ ⊥) (y : 𝓞 L) :
    y ∈ 𝔔 ↔ (BSD_C2_heightOneSpectrum 𝔔 h𝔔).valuation L
      (algebraMap (𝓞 L) L y) < 1 := by
  rw [IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_dvd,
    Ideal.dvd_span_singleton, BSD_C2_heightOneSpectrum_asIdeal]

/-- **C2b §2 — the `𝔓`-adic valuation of an element of `𝓞 L`
is nonzero iff the element is.** -/
theorem BSD_C2_valuation_algebraMap_ne_zero_iff (𝔔 : Ideal (𝓞 L)) [𝔔.IsPrime]
    (h𝔔 : 𝔔 ≠ ⊥) (y : 𝓞 L) :
    (BSD_C2_heightOneSpectrum 𝔔 h𝔔).valuation L (algebraMap (𝓞 L) L y) ≠ 0 ↔
      y ≠ 0 := by
  have hinj : Function.Injective (algebraMap (𝓞 L) L) := IsFractionRing.injective _ _
  rw [Valuation.ne_zero_iff]
  constructor
  · intro h h0
    apply h
    rw [h0, map_zero]
  · intro h h0
    apply h
    apply hinj
    rw [h0, map_zero]

/-- **C2b §2 — the prime recovered from `A_𝔔`:** `y ∈ 𝔔` iff
`y` vanishes in `L`, or `y ∈ A_𝔔` with `y⁻¹ ∉ A_𝔔`. -/
theorem BSD_C2_mem_prime_iff (𝔔 : Ideal (𝓞 L)) [𝔔.IsPrime] (h𝔔 : 𝔔 ≠ ⊥)
    (y : 𝓞 L) :
    y ∈ 𝔔 ↔ algebraMap (𝓞 L) L y = 0 ∨
      (algebraMap (𝓞 L) L y ∈ BSD_C2_valuationSubringAt 𝔔 h𝔔 ∧
        (algebraMap (𝓞 L) L y)⁻¹ ∉ BSD_C2_valuationSubringAt 𝔔 h𝔔) := by
  have hmem : ∀ z : L, z ∈ BSD_C2_valuationSubringAt 𝔔 h𝔔 ↔
      (BSD_C2_heightOneSpectrum 𝔔 h𝔔).valuation L z ≤ 1 :=
    fun z => BSD_C2_mem_valuationSubringAt_iff 𝔔 h𝔔 z
  have hlt := BSD_C2_valuation_algebraMap_lt_one_iff 𝔔 h𝔔 y
  have hle : (BSD_C2_heightOneSpectrum 𝔔 h𝔔).valuation L
      (algebraMap (𝓞 L) L y) ≤ 1 :=
    (BSD_C2_heightOneSpectrum 𝔔 h𝔔).valuation_le_one y
  have hne := BSD_C2_valuation_algebraMap_ne_zero_iff 𝔔 h𝔔 y
  have hinj : Function.Injective (algebraMap (𝓞 L) L) := IsFractionRing.injective _ _
  constructor
  · intro hy
    by_cases hy0 : y = 0
    · left
      rw [hy0, map_zero]
    · right
      have hlt1 : (BSD_C2_heightOneSpectrum 𝔔 h𝔔).valuation L
          (algebraMap (𝓞 L) L y) < 1 := hlt.mp hy
      have hne1 : (BSD_C2_heightOneSpectrum 𝔔 h𝔔).valuation L
          (algebraMap (𝓞 L) L y) ≠ 0 := hne.mpr hy0
      refine ⟨(hmem _).mpr hle, ?_⟩
      rw [hmem, Valuation.map_inv]
      exact not_le_of_gt ((one_lt_inv₀ (pos_iff_ne_zero.mpr hne1)).mpr hlt1)
  · intro h
    rcases h with h0 | ⟨_, hm2⟩
    · have hy0 : y = 0 := hinj (by rw [h0, map_zero])
      rw [hy0]
      exact Ideal.zero_mem 𝔔
    · have hz : algebraMap (𝓞 L) L y ≠ 0 := by
        intro hz0
        apply hm2
        rw [hz0, inv_zero]
        exact (BSD_C2_valuationSubringAt 𝔔 h𝔔).zero_mem
      have hne1 : (BSD_C2_heightOneSpectrum 𝔔 h𝔔).valuation L
          (algebraMap (𝓞 L) L y) ≠ 0 :=
        hne.mpr (fun hy0 => hz (by rw [hy0, map_zero]))
      have hgt : (1 : WithZero (Multiplicative ℤ)) <
          ((BSD_C2_heightOneSpectrum 𝔔 h𝔔).valuation L
            (algebraMap (𝓞 L) L y))⁻¹ := by
        have h2 := hm2
        rw [hmem, Valuation.map_inv] at h2
        exact not_le.mp h2
      exact hlt.mpr ((one_lt_inv₀ (pos_iff_ne_zero.mpr hne1)).mp hgt)

/-- **C2b §2 — a prime is determined by its valuation subring.** -/
theorem BSD_C2_prime_eq_of_valuationSubringAt_eq (𝔔₁ 𝔔₂ : Ideal (𝓞 L))
    [𝔔₁.IsPrime] [𝔔₂.IsPrime] (h₁ : 𝔔₁ ≠ ⊥) (h₂ : 𝔔₂ ≠ ⊥)
    (h : BSD_C2_valuationSubringAt 𝔔₁ h₁ = BSD_C2_valuationSubringAt 𝔔₂ h₂) :
    𝔔₁ = 𝔔₂ := by
  ext y
  rw [BSD_C2_mem_prime_iff 𝔔₁ h₁ y, BSD_C2_mem_prime_iff 𝔔₂ h₂ y, h]

/-! ### §3. The action transports `A_𝔓` to the transported prime -/

/-- **C2b §3 — `σ • A_𝔓 = A_{σ 𝔓}`:** the pointwise action of a
`K`-automorphism on the 𝔓-adic valuation subring is the valuation
subring of the transported prime. -/
theorem BSD_C2_smul_valuationSubringAt (σ : L ≃ₐ[K] L) (𝔓 : Ideal (𝓞 L))
    [𝔓.IsPrime] (h𝔓 : 𝔓 ≠ ⊥)
    [(Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓).IsPrime] :
    σ • BSD_C2_valuationSubringAt 𝔓 h𝔓 =
      BSD_C2_valuationSubringAt (Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓)
        (BSD_C2_map_restrict_ne_bot σ 𝔓 h𝔓) := by
  apply ValuationSubring.toSubring_injective
  rw [ValuationSubring.pointwise_smul_toSubring,
    BSD_C2_valuationSubringAt_toSubring, BSD_C2_valuationSubringAt_toSubring]
  ext z
  constructor
  · intro hz
    rw [← SetLike.mem_coe, Subring.coe_pointwise_smul, Set.mem_smul_set] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rw [RingHom.coe_range] at hy
    obtain ⟨u, rfl⟩ := hy
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj 𝔓.primeCompl u
    have hloc : BSD_C2_localizationToField 𝔓 u
        = algebraMap (𝓞 L) L a / algebraMap (𝓞 L) L (s : 𝓞 L) := by
      have h := congrArg (BSD_C2_localizationToField 𝔓) hs
      rw [map_mul, BSD_C2_localizationToField_algebraMap,
        BSD_C2_localizationToField_algebraMap] at h
      rw [eq_div_iff_mul_eq (BSD_C2_algebraMap_ne_zero_of_mem_primeCompl 𝔓 s)]
      exact h
    refine ⟨IsLocalization.mk'
      (Localization.AtPrime (Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓))
      (BSD_C2_restrictRingEquiv σ a)
      (⟨BSD_C2_restrictRingEquiv σ (s : 𝓞 L), ?_⟩ :
        (Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓).primeCompl), ?_⟩
    · show (BSD_C2_restrictRingEquiv σ) (s : 𝓞 L) ∉
        Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓
      rw [BSD_C2_mem_map_restrict_iff, RingEquiv.symm_apply_apply]
      exact s.2
    · rw [BSD_C2_localizationToField_mk', hloc, AlgEquiv.smul_def, map_div₀]
      congr 1 <;> exact BSD_C2_restrictRingEquiv_coe σ _
  · intro hz
    obtain ⟨u, rfl⟩ := RingHom.mem_range.mp hz
    obtain ⟨⟨a', s'⟩, hs'⟩ := IsLocalization.surj
      (Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓).primeCompl u
    have hloc : BSD_C2_localizationToField
          (Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓) u
        = algebraMap (𝓞 L) L a' / algebraMap (𝓞 L) L (s' : 𝓞 L) := by
      have h := congrArg
        (BSD_C2_localizationToField (Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓)) hs'
      rw [map_mul, BSD_C2_localizationToField_algebraMap,
        BSD_C2_localizationToField_algebraMap] at h
      rw [eq_div_iff_mul_eq
        (BSD_C2_algebraMap_ne_zero_of_mem_primeCompl _ s')]
      exact h
    have hs : (BSD_C2_restrictRingEquiv σ).symm (s' : 𝓞 L) ∉ 𝔓 := by
      have h2 : (s' : 𝓞 L) ∉ Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓 := s'.2
      rwa [BSD_C2_mem_map_restrict_iff] at h2
    rw [← SetLike.mem_coe, Subring.coe_pointwise_smul, Set.mem_smul_set]
    refine ⟨BSD_C2_localizationToField 𝔓 (IsLocalization.mk'
      (Localization.AtPrime 𝔓) ((BSD_C2_restrictRingEquiv σ).symm a')
      (⟨(BSD_C2_restrictRingEquiv σ).symm (s' : 𝓞 L), hs⟩ : 𝔓.primeCompl)),
      ⟨_, rfl⟩, ?_⟩
    rw [AlgEquiv.smul_def, BSD_C2_localizationToField_mk', hloc, map_div₀]
    congr 1
    · show σ (algebraMap (𝓞 L) L ((BSD_C2_restrictRingEquiv σ).symm a'))
        = algebraMap (𝓞 L) L a'
      rw [← BSD_C2_restrictRingEquiv_coe σ ((BSD_C2_restrictRingEquiv σ).symm a'),
        RingEquiv.apply_symm_apply]
    · show σ (algebraMap (𝓞 L) L ((BSD_C2_restrictRingEquiv σ).symm (s' : 𝓞 L)))
        = algebraMap (𝓞 L) L (s' : 𝓞 L)
      rw [← BSD_C2_restrictRingEquiv_coe σ
        ((BSD_C2_restrictRingEquiv σ).symm (s' : 𝓞 L)), RingEquiv.apply_symm_apply]

/-! ### §4. (L1) — the bridge -/

/-- **C2b §4 — `A_𝔔` depends only on the prime `𝔔`.** -/
theorem BSD_C2_valuationSubringAt_congr (𝔔₁ 𝔔₂ : Ideal (𝓞 L))
    [𝔔₁.IsPrime] [𝔔₂.IsPrime] (h₁ : 𝔔₁ ≠ ⊥) (h₂ : 𝔔₂ ≠ ⊥) (h : 𝔔₁ = 𝔔₂) :
    BSD_C2_valuationSubringAt 𝔔₁ h₁ = BSD_C2_valuationSubringAt 𝔔₂ h₂ := by
  subst h
  rfl

/-- **C2b §4 (L1) — the bridge, stabilizer form:** the
decomposition group of `𝔓` is the stabilizer of `A_𝔓` under the
pointwise action — σ fixes `A_𝔓` iff σ fixes `𝔓`. -/
theorem BSD_C2_decompositionGroup_eq_stabilizer (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (h𝔓 : 𝔓 ≠ ⊥) :
    BSD_C2_decompositionGroup 𝔓 =
      MulAction.stabilizer (L ≃ₐ[K] L) (BSD_C2_valuationSubringAt 𝔓 h𝔓) := by
  ext σ
  haveI : (Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓).IsPrime :=
    Ideal.map_isPrime_of_equiv _
  rw [BSD_C2_mem_decompositionGroup, MulAction.mem_stabilizer_iff,
    BSD_C2_smul_valuationSubringAt]
  constructor
  · intro h
    exact BSD_C2_valuationSubringAt_congr _ _ _ _ h
  · intro h
    exact BSD_C2_prime_eq_of_valuationSubringAt_eq _ _ _ _ h

/-- **C2b §4 (L1) — the bridge, pin form:** the decomposition
group of `𝔓` is the pin's `ValuationSubring.decompositionSubgroup`
at `A_𝔓`, by the pin's own definition. -/
theorem BSD_C2_decompositionGroup_eq_decompositionSubgroup (𝔓 : Ideal (𝓞 L))
    [𝔓.IsPrime] (h𝔓 : 𝔓 ≠ ⊥) :
    BSD_C2_decompositionGroup 𝔓 =
      ValuationSubring.decompositionSubgroup K (BSD_C2_valuationSubringAt 𝔓 h𝔓) :=
  BSD_C2_decompositionGroup_eq_stabilizer 𝔓 h𝔓

end Towers.BSD
