import Mathlib
import Towers.BSD.BSD_HMW_BC_B4
import Towers.BSD.BSD_HMW_BC_T3

/-!
# BSD_HMW_BC_C2a — (c) programme Stage C2, sub-brick C2a: restriction package + prime-as-valuation

PIN: build-head tree, Lean / Mathlib **v4.12.0**. Imports: Mathlib,
`Towers.BSD.BSD_HMW_BC_B4` (landed) — for its factorisation
utilities on ideals of `𝓞 L` (`BSD_B4_factorization_le_of_dvd`,
`BSD_B4_factorization_pow_apply`, `BSD_B4_factorization_self`,
`BSD_B4_pow_ne_bot`), consumed exactly as C4Tame consumed them;
`Towers.BSD.BSD_HMW_BC_T3` (landed) — for the factorisation
reconstruction `BSD_T3_factorization_prod` on ideals of `𝓞 L`.
One sub-brick of stage C2 of the BC programme (Route 1 of David's
2026-12-11 ruling) inside the hMW programme on build-head.

## Frozen target (C2-SCOPING-2026-12-14, §2 (D1), (D2); §3, C2a)

* (D1) `BSD_C2_restrictRingEquiv : (L ≃ₐ[K] L) →* (𝓞 L ≃+* 𝓞 L)` —
  the restriction of a `K`-automorphism of `L` to the ring of
  integers, as a group homomorphism, with
  `BSD_C2_restrictRingEquiv_coe`: its values coerce to `σ` on `L`.
* (D2) `BSD_C2_valuationSubringAt 𝔓 : ValuationSubring L` — the
  𝔓-adic valuation subring `A_𝔓`, defined from the pin's
  `IsDedekindDomain.HeightOneSpectrum.valuation` at `𝔓`.
* The membership characterisation
  `BSD_C2_mem_valuationSubringAt_iff : x ∈ A_𝔓 ↔ v_𝔓 x ≤ 1`, and
  the identification of `A_𝔓` with the localisation `(𝓞 L)_𝔓` as a
  subring of `L`: `BSD_C2_valuationSubringAt_toSubring`, the range
  of the canonical map `BSD_C2_localizationToField`.

C2a is one sub-brick of C2, of four (C2a; C2b the bridge; C2c the
filtration; C2d cardinals + quotient injections). It makes no
C2-level and no (c)-level claim. The decomposition group (D3) is
C2b's content and the ramification groups (D4) are C2c's; neither
is touched here.

## Caveats carried forward (printed, not absorbed)

* The instance-binder caveat from L1/T4/B4 stands: L3 still owes
  the A3-basis localised algebra package. This module does not
  consume it.
* Budget: no `set_option` lines are used in this module.
PORT NOTE (Route 1 S6, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim.
Repairs: (1) `Finsupp.not_mem_support_iff` ->
`Finsupp.notMem_support_iff`; (2)
`Finsupp.erase_of_not_mem_support` ->
`Finsupp.erase_of_notMem_support`; (3)
`HeightOneSpectrum.valuation` now takes the field as an
explicit first argument at this pin: `(v).valuation` ->
`(v).valuation L` at all ten sites (the pin's own
`v.valuation K` form, cf. Mathlib's SInteger usage) — same
valuation, same statements; (4) in
`BSD_C2_intValuationDef_eq_one`, the rewrite through
`intValuation_lt_one_iff_dvd` first rewrites
`intValuationDef` to `intValuation` via
`← intValuation_apply` (at this pin the lemma is stated
for `intValuation`, with `intValuation_apply` the bridge);
(5) `mul_le_mul_right' hx _` -> `mul_le_mul_left hx _`
(the pin renamed the right-factor monotonicity lemma;
cf. the add_le swap in landed B4).
No statement changed. Original header above carried verbatim.
-/

namespace Towers.BSD

open scoped NumberField nonZeroDivisors

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L]

/-! ### §0. The prime as a height-one spectrum point -/

/-- **C2a §0 — the prime `𝔓` as a height-one spectrum point** of
`𝓞 L`: the package the pin's adic valuation consumes. -/
noncomputable def BSD_C2_heightOneSpectrum (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (h𝔓 : 𝔓 ≠ ⊥) : IsDedekindDomain.HeightOneSpectrum (𝓞 L) :=
  ⟨𝔓, inferInstance, h𝔓⟩

/-- **C2a §0 — the spectrum point's ideal is `𝔓`.** -/
theorem BSD_C2_heightOneSpectrum_asIdeal (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (h𝔓 : 𝔓 ≠ ⊥) : (BSD_C2_heightOneSpectrum 𝔓 h𝔓).asIdeal = 𝔓 :=
  rfl

/-! ### §1. (D1) — restriction of automorphisms to `𝓞 L` -/

/-- **C2a §1 — a `K`-automorphism of `L` as a `ℤ`-automorphism.**
Packaging `σ` as a `ℤ`-algebra equivalence is what lets the pin's
`isIntegral_algEquiv` apply to it. -/
noncomputable def BSD_C2_algEquivInt (σ : L ≃ₐ[K] L) : L ≃ₐ[ℤ] L :=
  AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun n => by
    rw [algebraMap_int_eq]
    exact map_intCast σ.toRingEquiv n

/-- **C2a §1 — `ℤ`-integrality is preserved by any
`K`-automorphism of `L`.** -/
theorem BSD_C2_isIntegral_restrict (σ : L ≃ₐ[K] L) {x : L}
    (hx : IsIntegral ℤ x) : IsIntegral ℤ (σ x) :=
  (isIntegral_algEquiv (BSD_C2_algEquivInt σ)).mpr hx

/-- **C2a §1 — the integral closure is stable under
`K`-automorphisms of `L`.** -/
theorem BSD_C2_mem_integralClosure_restrict (σ : L ≃ₐ[K] L) {x : L}
    (hx : x ∈ integralClosure ℤ L) : σ x ∈ integralClosure ℤ L :=
  BSD_C2_isIntegral_restrict σ hx

/-- **C2a §1 (D1) — the restricted equivalence.** -/
def BSD_C2_restrictRingEquivFun (σ : L ≃ₐ[K] L) : 𝓞 L ≃+* 𝓞 L where
  toFun x := ⟨σ (x : L), BSD_C2_mem_integralClosure_restrict σ x.2⟩
  invFun x := ⟨σ.symm (x : L), BSD_C2_mem_integralClosure_restrict σ.symm x.2⟩
  left_inv x := by
    apply Subtype.ext
    show σ.symm (σ (x : L)) = (x : L)
    simp
  right_inv x := by
    apply Subtype.ext
    show σ (σ.symm (x : L)) = (x : L)
    simp
  map_mul' x y := by
    apply Subtype.ext
    show σ ((x : L) * (y : L)) = σ (x : L) * σ (y : L)
    exact map_mul σ _ _
  map_add' x y := by
    apply Subtype.ext
    show σ ((x : L) + (y : L)) = σ (x : L) + σ (y : L)
    exact map_add σ _ _

/-- **C2a §1 (D1) — restriction as a group homomorphism**
`(L ≃ₐ[K] L) →* (𝓞 L ≃+* 𝓞 L)`. -/
def BSD_C2_restrictRingEquiv : (L ≃ₐ[K] L) →* (𝓞 L ≃+* 𝓞 L) where
  toFun := BSD_C2_restrictRingEquivFun
  map_one' := by
    ext x
    show (1 : L ≃ₐ[K] L) (x : L) = (x : L)
    exact AlgEquiv.one_apply _
  map_mul' σ τ := by
    ext x
    show (σ * τ) (x : L) = σ (τ (x : L))
    exact AlgEquiv.mul_apply σ τ _

/-- **C2a §1 (D1) — the restricted equivalence coerces to `σ`
on `L`.** -/
@[simp]
theorem BSD_C2_restrictRingEquiv_coe (σ : L ≃ₐ[K] L) (x : 𝓞 L) :
    ((BSD_C2_restrictRingEquiv σ x : 𝓞 L) : L) = σ (x : L) :=
  rfl

/-! ### §2. (D2) — the 𝔓-adic valuation subring -/

/-- **C2a §2 (D2) — the 𝔓-adic valuation subring `A_𝔓`.** The
valuation subring of the pin's `HeightOneSpectrum.valuation` at
`𝔓`: the local ring `(𝓞 L)_𝔓` sitting in `L`. -/
noncomputable def BSD_C2_valuationSubringAt (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (h𝔓 : 𝔓 ≠ ⊥) : ValuationSubring L :=
  ((BSD_C2_heightOneSpectrum 𝔓 h𝔓).valuation L).valuationSubring

/-- **C2a §2 — membership in `A_𝔓`:** `x ∈ A_𝔓 ↔ v_𝔓 x ≤ 1`. -/
theorem BSD_C2_mem_valuationSubringAt_iff (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (h𝔓 : 𝔓 ≠ ⊥) (x : L) :
    x ∈ BSD_C2_valuationSubringAt 𝔓 h𝔓 ↔
      (BSD_C2_heightOneSpectrum 𝔓 h𝔓).valuation L x ≤ 1 :=
  Valuation.mem_valuationSubring_iff _ x

/-- **C2a §2 — the int valuation of an element of `𝓞 L` outside
`𝔓` is exactly `1`.** -/
theorem BSD_C2_intValuationDef_eq_one (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (h𝔓 : 𝔓 ≠ ⊥) {s : 𝓞 L} (hs : s ∉ 𝔓) :
    (BSD_C2_heightOneSpectrum 𝔓 h𝔓).intValuationDef s = 1 := by
  have h1 : (BSD_C2_heightOneSpectrum 𝔓 h𝔓).intValuationDef s ≤ 1 :=
    IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _
  have h2 : ¬ (BSD_C2_heightOneSpectrum 𝔓 h𝔓).intValuationDef s < 1 := by
    rw [← IsDedekindDomain.HeightOneSpectrum.intValuation_apply,
      IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_dvd,
      Ideal.dvd_span_singleton]
    exact hs
  exact le_antisymm h1 (not_lt.mp h2)

/-- **C2a §2 — the 𝔓-adic valuation of an element of `𝓞 L`
outside `𝔓` is exactly `1`.** -/
theorem BSD_C2_valuation_algebraMap_eq_one (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (h𝔓 : 𝔓 ≠ ⊥) {s : 𝓞 L} (hs : s ∉ 𝔓) :
    (BSD_C2_heightOneSpectrum 𝔓 h𝔓).valuation L (algebraMap (𝓞 L) L s) = 1 := by
  rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.intValuation_apply]
  exact BSD_C2_intValuationDef_eq_one 𝔓 h𝔓 hs

/-! ### §3. The localisation identification -/

/-- **C2a §3 — an element of `𝓞 L` coming from the complement of
`𝔓` has nonzero image in `L`.** -/
theorem BSD_C2_algebraMap_ne_zero_of_mem_primeCompl (𝔓 : Ideal (𝓞 L))
    [𝔓.IsPrime] (s : 𝔓.primeCompl) :
    algebraMap (𝓞 L) L (s : 𝓞 L) ≠ 0 := by
  have hs : (s : 𝓞 L) ∉ 𝔓 := s.2
  have hs0 : (s : 𝓞 L) ≠ 0 := fun h => hs (by rw [h]; exact Ideal.zero_mem 𝔓)
  intro h
  exact hs0 ((IsFractionRing.injective (𝓞 L) L) (by rw [h, map_zero]))

/-- **C2a §3 — elements of the complement of `𝔓` map to units
of `L`** (the input to the localisation's universal property). -/
theorem BSD_C2_localizationToField_isUnit (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (y : 𝔓.primeCompl) : IsUnit (algebraMap (𝓞 L) L (y : 𝓞 L)) :=
  isUnit_iff_ne_zero.mpr (BSD_C2_algebraMap_ne_zero_of_mem_primeCompl 𝔓 y)

/-- **C2a §3 — the canonical map `(𝓞 L)_𝔓 → L`.** Elements
outside `𝔓` map to nonzero elements of the field `L`, so the
localisation at `𝔓` maps to `L` by the universal property. -/
noncomputable def BSD_C2_localizationToField (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] :
    Localization.AtPrime 𝔓 →+* L :=
  IsLocalization.lift (g := algebraMap (𝓞 L) L)
    (BSD_C2_localizationToField_isUnit 𝔓)

/-- **C2a §3 — the localisation map extends `𝓞 L → L`.** -/
theorem BSD_C2_localizationToField_algebraMap (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (r : 𝓞 L) :
    BSD_C2_localizationToField 𝔓 (algebraMap (𝓞 L) (Localization.AtPrime 𝔓) r)
      = algebraMap (𝓞 L) L r :=
  IsLocalization.lift_eq _ _

/-- **C2a §3 — the localisation map on a fraction.** -/
theorem BSD_C2_localizationToField_mk' (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (a : 𝓞 L) (s : 𝔓.primeCompl) :
    BSD_C2_localizationToField 𝔓 (IsLocalization.mk' (Localization.AtPrime 𝔓) a s)
      = algebraMap (𝓞 L) L a / algebraMap (𝓞 L) L (s : 𝓞 L) := by
  show IsLocalization.lift (g := algebraMap (𝓞 L) L)
      (BSD_C2_localizationToField_isUnit 𝔓)
      (IsLocalization.mk' (Localization.AtPrime 𝔓) a s) =
    algebraMap (𝓞 L) L a / algebraMap (𝓞 L) L (s : 𝓞 L)
  apply (IsLocalization.lift_mk'_spec _ _ _ _).mpr
  rw [mul_comm]
  exact (div_mul_cancel₀ _ (BSD_C2_algebraMap_ne_zero_of_mem_primeCompl 𝔓 s)).symm

/-- **C2a §3 — `A_𝔓` is the localisation `(𝓞 L)_𝔓` as a subring
of `L`:** its underlying subring is the range of the canonical
map `(𝓞 L)_𝔓 → L`. -/
theorem BSD_C2_valuationSubringAt_toSubring (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (h𝔓 : 𝔓 ≠ ⊥) :
    (BSD_C2_valuationSubringAt 𝔓 h𝔓).toSubring =
      RingHom.range (BSD_C2_localizationToField 𝔓) := by
  classical
  ext x
  show x ∈ BSD_C2_valuationSubringAt 𝔓 h𝔓 ↔
    x ∈ RingHom.range (BSD_C2_localizationToField 𝔓)
  rw [BSD_C2_mem_valuationSubringAt_iff]
  constructor
  · -- (→) An element of valuation `≤ 1` is a fraction `c / s`
    -- with `s ∉ 𝔓`.
    intro hx
    by_cases hx0 : x = 0
    · exact ⟨0, by simp [hx0]⟩
    obtain ⟨⟨a, b⟩, hb⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 L)) x
    -- `hb : x * algebraMap (𝓞 L) L ↑b = algebraMap (𝓞 L) L a`
    have hb0 : (b : 𝓞 L) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
    have hmapb : algebraMap (𝓞 L) L (b : 𝓞 L) ≠ 0 := by
      intro h
      exact hb0 ((IsFractionRing.injective (𝓞 L) L) (by rw [h, map_zero]))
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [map_zero] at hb
      rcases mul_eq_zero.mp hb with h | h
      · exact hx0 h
      · exact hmapb h
    -- The valuation comparison: `v a ≤ v b` in int-valuation form.
    have hval : (BSD_C2_heightOneSpectrum 𝔓 h𝔓).intValuationDef a ≤ (BSD_C2_heightOneSpectrum 𝔓 h𝔓).intValuationDef (b : 𝓞 L) := by
      have h1 : (BSD_C2_heightOneSpectrum 𝔓 h𝔓).valuation L (algebraMap (𝓞 L) L a)
          ≤ (BSD_C2_heightOneSpectrum 𝔓 h𝔓).valuation L (algebraMap (𝓞 L) L (b : 𝓞 L)) := by
        rw [← hb, map_mul]
        calc (BSD_C2_heightOneSpectrum 𝔓 h𝔓).valuation L x * (BSD_C2_heightOneSpectrum 𝔓 h𝔓).valuation L (algebraMap (𝓞 L) L (b : 𝓞 L))
            ≤ 1 * (BSD_C2_heightOneSpectrum 𝔓 h𝔓).valuation L (algebraMap (𝓞 L) L (b : 𝓞 L)) :=
              mul_le_mul_left hx _
          _ = (BSD_C2_heightOneSpectrum 𝔓 h𝔓).valuation L (algebraMap (𝓞 L) L (b : 𝓞 L)) := one_mul _
      rwa [(BSD_C2_heightOneSpectrum 𝔓 h𝔓).valuation_of_algebraMap, (BSD_C2_heightOneSpectrum 𝔓 h𝔓).valuation_of_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.intValuation_apply,
        IsDedekindDomain.HeightOneSpectrum.intValuation_apply] at h1
    -- Split off the `𝔓`-part of `span {b}`.
    set f := factorization (Ideal.span {(b : 𝓞 L)}) with hf
    set k := f 𝔓 with hk
    set J := (f.erase 𝔓).prod (fun 𝔔 n => 𝔔 ^ n) with hJ
    have hspan_ne : Ideal.span {(b : 𝓞 L)} ≠ ⊥ :=
      (Ideal.span_singleton_eq_bot.not).mpr hb0
    have hprod : f.prod (fun 𝔔 n => 𝔔 ^ n) = Ideal.span {(b : 𝓞 L)} := by
      rw [hf]
      exact BSD_T3_factorization_prod _ hspan_ne
    have hsplit : Ideal.span {(b : 𝓞 L)} = 𝔓 ^ k * J := by
      rw [hJ, hk, ← hprod]
      by_cases hk0 : f 𝔓 = 0
      · have hns : 𝔓 ∉ f.support := Finsupp.notMem_support_iff.mpr hk0
        rw [Finsupp.erase_of_notMem_support hns, hk0, pow_zero, one_mul]
      · have hmem : 𝔓 ∈ f.support := Finsupp.mem_support_iff.mpr hk0
        exact (Finsupp.mul_prod_erase f 𝔓 (fun 𝔔 n => 𝔔 ^ n) hmem).symm
    have hdvd_b : 𝔓 ^ k ∣ Ideal.span {(b : 𝓞 L)} := ⟨J, hsplit⟩
    have hvalb : (BSD_C2_heightOneSpectrum 𝔓 h𝔓).intValuationDef (b : 𝓞 L)
        ≤ Multiplicative.ofAdd (-((f 𝔓 : ℕ) : ℤ)) :=
      ((BSD_C2_heightOneSpectrum 𝔓 h𝔓).intValuation_le_pow_iff_dvd (b : 𝓞 L) (f 𝔓)).mpr
        hdvd_b
    have hdvd_a : 𝔓 ^ k ∣ Ideal.span {a} :=
      ((BSD_C2_heightOneSpectrum 𝔓 h𝔓).intValuation_le_pow_iff_dvd a k).mp
        (le_trans hval hvalb)
    have ha_mem : a ∈ 𝔓 ^ k := Ideal.dvd_span_singleton.mp hdvd_a
    -- Some `s ∈ J` lies outside `𝔓`: otherwise `span {b}` would be
    -- divisible by `𝔓 ^ (k + 1)`, contradicting `factorization = k`.
    obtain ⟨s, hsJ, hs𝔓⟩ : ∃ s ∈ J, s ∉ 𝔓 := by
      by_contra hcon
      push_neg at hcon
      have hJle : J ≤ 𝔓 := hcon
      have hdvd1 : 𝔓 ^ (k + 1) ∣ Ideal.span {(b : 𝓞 L)} := by
        rw [pow_succ, hsplit]
        exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.mpr hJle)
      have hle := BSD_B4_factorization_le_of_dvd (BSD_B4_pow_ne_bot h𝔓 _)
        hspan_ne hdvd1 𝔓
      rw [← hf, ← hk, BSD_B4_factorization_pow_apply,
        BSD_B4_factorization_self inferInstance h𝔓, mul_one] at hle
      omega
    -- Then `b ∣ s * a`, and `x = c / s` for the quotient `c`.
    have hmem : s * a ∈ Ideal.span {(b : 𝓞 L)} := by
      have h := Ideal.mul_mem_mul hsJ ha_mem
      rw [mul_comm J] at h
      rwa [← hsplit] at h
    obtain ⟨c, hc⟩ : (b : 𝓞 L) ∣ s * a := Ideal.mem_span_singleton.mp hmem
    have hmaps : algebraMap (𝓞 L) L s ≠ 0 := by
      intro h
      exact hs𝔓 (by
        have hs0 : s = 0 := (IsFractionRing.injective (𝓞 L) L) (by rw [h, map_zero])
        rw [hs0]; exact Ideal.zero_mem 𝔓)
    have h1 : algebraMap (𝓞 L) L s * algebraMap (𝓞 L) L a
        = algebraMap (𝓞 L) L (b : 𝓞 L) * algebraMap (𝓞 L) L c := by
      rw [← map_mul, ← map_mul, hc]
    have h2 : x * algebraMap (𝓞 L) L s = algebraMap (𝓞 L) L c := by
      apply mul_left_cancel₀ hmapb
      calc algebraMap (𝓞 L) L (b : 𝓞 L) * (x * algebraMap (𝓞 L) L s)
          = (x * algebraMap (𝓞 L) L (b : 𝓞 L)) * algebraMap (𝓞 L) L s := by ring
        _ = algebraMap (𝓞 L) L a * algebraMap (𝓞 L) L s := by rw [hb]
        _ = algebraMap (𝓞 L) L (b : 𝓞 L) * algebraMap (𝓞 L) L c := by
            rw [mul_comm (algebraMap (𝓞 L) L a) (algebraMap (𝓞 L) L s)]
            exact h1
    have hx_eq : x = algebraMap (𝓞 L) L c / algebraMap (𝓞 L) L s := by
      rw [eq_div_iff_mul_eq hmaps]
      exact h2
    refine ⟨IsLocalization.mk' (Localization.AtPrime 𝔓) c
      (⟨s, hs𝔓⟩ : 𝔓.primeCompl), ?_⟩
    rw [hx_eq]
    exact BSD_C2_localizationToField_mk' 𝔓 c ⟨s, hs𝔓⟩
  · -- (←) A fraction `a / s` with `s ∉ 𝔓` has valuation `≤ 1`.
    rintro ⟨z, hz⟩
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj 𝔓.primeCompl z
    -- `hs : z * algebraMap (𝓞 L) (Localization.AtPrime 𝔓) ↑s
    --        = algebraMap (𝓞 L) (Localization.AtPrime 𝔓) a`
    have hsL : x * algebraMap (𝓞 L) L (s : 𝓞 L) = algebraMap (𝓞 L) L a := by
      have h := congrArg (BSD_C2_localizationToField 𝔓) hs
      rw [map_mul, BSD_C2_localizationToField_algebraMap,
        BSD_C2_localizationToField_algebraMap] at h
      rwa [hz] at h
    have h1 : (BSD_C2_heightOneSpectrum 𝔓 h𝔓).valuation L (x * algebraMap (𝓞 L) L (s : 𝓞 L))
        = (BSD_C2_heightOneSpectrum 𝔓 h𝔓).valuation L (algebraMap (𝓞 L) L a) := by rw [hsL]
    rw [map_mul, BSD_C2_valuation_algebraMap_eq_one 𝔓 h𝔓 s.2, mul_one] at h1
    rw [h1]
    exact (BSD_C2_heightOneSpectrum 𝔓 h𝔓).valuation_le_one a
