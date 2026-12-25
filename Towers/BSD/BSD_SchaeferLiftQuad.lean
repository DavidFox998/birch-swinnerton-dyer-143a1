import Towers.BSD.BSD_SchaeferLift
import Towers.BSD.BSD_SchaeferSplitCriterion
import Towers.BSD.BSD_SchaeferGammaTransfer
import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.FieldTheory.KummerExtension

/-!
# The quadratic stage of (LIFT): `BSD_resSq_of_splitsAt_Q`

The (⇒) direction of the amended S-G2 (the (⇐) direction
`BSD_splitsAt_of_resSq_Q` is landed in
`BSD_SchaeferSplitCriterion.lean`): if every element of
the relative decomposition group at `L` fixes the chosen
square root `√(ι₀ ã)` in `ℚ̄`, then the residue-square
condition holds at the contracted prime — even valuation
parity and a square unit part in `κ(𝔮)`.

Proof shape (LIFT-RECORD-2026-12-24 §8/§10). By
contraposition on `¬ resSq`. Write `ã₀ = (classRep a : L)`
and `s = √(ι₀ ã₀)`.

* If `s ∈ BSD_Lfield_Q`, then `ã₀` is a square in `L` and
  the residue-square condition is proved directly.
* Otherwise `ã₀` is a nonsquare in `L`. The quadratic
  extension `E′ = L(√ã₀)` is built as an `AdjoinRoot`;
  its conjugation `τ′` is transported along the embedding
  `E′ ↪ ℚ̄` (root `↦ s`) to an automorphism `τE` of
  `E = L(s) ⊆ ℚ̄` fixing `L` and sending `s ↦ -s`. The
  prime `𝔓′` of `𝓞 E′` contracted from `𝔮` is the
  *unique* prime above the contracted `𝔭`: the `efg` sum
  over the fibre equals `[E′ : L] = 2`, while at `𝔓′`
  the ramification index is `≥ 2` (odd parity case: the
  integral element `ŵ` with `ŵ² = (z·π·b)` forces the
  `𝔓′`-multiplicity of the uniformizer to be even and
  positive) or the inertia degree is `≥ 2` (even parity,
  nonsquare unit part case: the residue of the integral
  element `ŵ` with `ŵ² = (z·b)` is a square root of the
  unit part in `κ(𝔓′) ∖ κ(𝔮)`). Hence the restriction
  of `τ′` to `𝓞 E′` fixes `𝔓′`, the avatar action of
  `τE` preserves `𝔮`, and the landed general layer
  `BSD_lift_decomp_Q` produces `σ` in the relative
  decomposition group with `σ(s) = -s ≠ s`,
  contradicting the splitting hypothesis.

No finiteness, `Sel² = 0` or `Ш[2] = 0` is claimed here;
the statement is the exact consumer form of the
quadratic stage.
-/

namespace Towers.BSD

open Polynomial

/-- A quadratic polynomial `X² - C a` over a field is
    irreducible when `a` is not a square: the prime-power
    Kummer criterion at `p = 2`. -/
theorem irreducible_X_sq_sub_C_of_not_isSquare {F : Type*}
    [Field F] {a : F} (ha : ¬ IsSquare a) :
    Irreducible (X ^ 2 - C a) :=
  (irreducible_X_pow_sub_C_iff_of_prime (by norm_num)).mpr
    (fun b hb => ha ⟨b, by rw [← pow_two]; exact hb.symm⟩)

/-- Factorization at a prime ideal of a Dedekind domain,
    as a multiplicity (the `B′`-analogue of the house's
    `BSD_factorization_eq_multiplicity_of_prime_Q`). -/
theorem factorization_eq_multiplicity_of_prime {S : Type*}
    [CommRing S] [IsDedekindDomain S] {𝔓 : Ideal S}
    (h𝔓 : Prime 𝔓) {I : Ideal S} (hI : I ≠ ⊥) :
    factorization I 𝔓 = multiplicity 𝔓 I :=
  IsDedekindDomain.HeightOneSpectrum.factorization_eq_multiplicity
    hI (IsDedekindDomain.HeightOneSpectrum.ofPrime h𝔓)

/-- `n ≤` the factorization at a prime ideal iff the
    `n`-th power of the prime divides the ideal (the
    `B′`-analogue of `BSD_le_factorization_of_prime_iff_Q`). -/
theorem le_factorization_of_prime_iff {S : Type*}
    [CommRing S] [IsDedekindDomain S] {𝔓 : Ideal S}
    (h𝔓 : Prime 𝔓) {I : Ideal S} (hI : I ≠ ⊥) (n : ℕ) :
    n ≤ factorization I 𝔓 ↔ 𝔓 ^ n ∣ I := by
  have h𝔓top : 𝔓 ≠ ⊤ := fun h => h𝔓.2.1 (Ideal.isUnit_iff.mpr h)
  rw [factorization_eq_multiplicity_of_prime h𝔓 hI]
  exact ((Ideal.finiteMultiplicity
    h𝔓top hI).pow_dvd_iff_le_multiplicity).symm

/-- The factorization of a principal ideal at a prime not
    dividing its generator is zero. -/
theorem factorization_span_singleton_eq_zero_of_not_mem
    {S : Type*} [CommRing S] [IsDedekindDomain S]
    {𝔓 : Ideal S} (h𝔓 : Prime 𝔓) (h𝔓bot : 𝔓 ≠ ⊥)
    {x : S} (hx : x ∉ 𝔓) :
    factorization (Ideal.span {x}) 𝔓 = 0 := by
  have hspan : Ideal.span {x} ≠ ⊥ :=
    fun h => by
      rw [Ideal.span_singleton_eq_bot] at h
      exact hx (h ▸ Ideal.zero_mem 𝔓)
  have hnd : ¬ (𝔓 ∣ Ideal.span {x}) :=
    fun hd => hx ((Ideal.span_singleton_le_iff_mem _).mp
      (Ideal.dvd_iff_le.mp hd))
  by_contra hm
  exact hnd (by
    rw [← pow_one 𝔓]
    exact (le_factorization_of_prime_iff h𝔓 hspan 1).mp
      (Nat.one_le_iff_ne_zero.mpr hm))

/-- The unit part of a square class depends only on the
    adjusted representative: any presentation
    `ã·π⁻ⁿ = z / b` with `z, b ∈ 𝓞_L` both outside the
    contracted prime computes the same residue. -/
theorem BSD_unitPart_eq_of_rep_Q (𝔮 : BSD_PlaceQ)
    (a : BSD_SchaeferSqClasses_Q) {z b : BSD_SchaeferOL_Q}
    (hz : z ≠ 0) (hb : b ≠ 0)
    (hz𝔭 : z ∉ BSD_contractToL_Q 𝔮)
    (hb𝔭 : b ∉ BSD_contractToL_Q 𝔮)
    (hrep : (BSD_unitAdjust_Q 𝔮 a : BSD_SchaeferL_Q)
      = (z : BSD_SchaeferL_Q) / (b : BSD_SchaeferL_Q)) :
    BSD_unitPart_Q 𝔮 a
      = Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) z
        / Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) b := by
  obtain ⟨hZ, hB, hZ𝔭, hB𝔭, hrep0⟩ := BSD_unitPart_spec_Q 𝔮 a
  have hzz : (z : BSD_SchaeferL_Q) / (b : BSD_SchaeferL_Q)
      = (BSD_unitPartZ_Q 𝔮 a : BSD_SchaeferL_Q)
        / (BSD_unitPartB_Q 𝔮 a : BSD_SchaeferL_Q) :=
    hrep.symm.trans hrep0
  have hcross : (z : BSD_SchaeferL_Q)
      * (BSD_unitPartB_Q 𝔮 a : BSD_SchaeferL_Q)
      = (BSD_unitPartZ_Q 𝔮 a : BSD_SchaeferL_Q)
        * (b : BSD_SchaeferL_Q) := by
    field_simp [BSD_OL_coe_ne_zero_Q hb,
      BSD_OL_coe_ne_zero_Q hB] at hzz
    linear_combination hzz
  have hOL : z * BSD_unitPartB_Q 𝔮 a
      = BSD_unitPartZ_Q 𝔮 a * b := by
    apply NumberField.RingOfIntegers.coe_injective
    push_cast
    exact hcross
  have hmk : Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) z
        * Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
          (BSD_unitPartB_Q 𝔮 a)
      = Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
          (BSD_unitPartZ_Q 𝔮 a)
        * Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) b := by
    have h := congrArg
      (Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)) hOL
    rwa [map_mul, map_mul] at h
  have hmkB : Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
      (BSD_unitPartB_Q 𝔮 a) ≠ 0 := by
    rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]; exact hB𝔭
  have hmkb : Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) b
      ≠ 0 := by
    rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]; exact hb𝔭
  rw [BSD_unitPart_eq_Q, div_eq_div_iff hmkB hmkb]
  exact hmk.symm

/-- The chosen square root of `ι₀ ã₀` is nonzero, since
    `ã₀ ≠ 0` (it is the value of a unit). -/
theorem BSD_sqrt_emb0_classRep_ne_zero_Q
    (a : BSD_SchaeferSqClasses_Q) :
    BSD_sqrt_Q (BSD_schaeferEmb0_Q
      (BSD_classRep_Q a : BSD_SchaeferL_Q)) ≠ 0 := by
  intro hs
  have h1 : (BSD_sqrt_Q (BSD_schaeferEmb0_Q
      (BSD_classRep_Q a : BSD_SchaeferL_Q))) ^ 2 = 0 := by
    rw [hs]; ring
  rw [BSD_sqrt_sq_Q] at h1
  have h2 : (BSD_classRep_Q a : BSD_SchaeferL_Q) ≠ 0 :=
    Units.ne_zero _
  exact h2 (BSD_schaeferEmb0_Q.injective (by simpa using h1))

/-- If the chosen square root of `ι₀ ã₀` lies in the
    embedded field `L`, then `ã₀` is a square in `L`. -/
theorem BSD_isSquare_classRep_of_sqrt_mem_Lfield_Q
    (a : BSD_SchaeferSqClasses_Q)
    (hs : BSD_sqrt_Q (BSD_schaeferEmb0_Q
      (BSD_classRep_Q a : BSD_SchaeferL_Q)) ∈ BSD_Lfield_Q) :
    IsSquare (BSD_classRep_Q a : BSD_SchaeferL_Q) := by
  obtain ⟨t₀, ht₀⟩ := AlgHom.mem_fieldRange.mp hs
  refine ⟨t₀, ?_⟩
  have hsq : (BSD_schaeferEmb0_Q t₀) ^ 2
      = BSD_schaeferEmb0_Q
        (BSD_classRep_Q a : BSD_SchaeferL_Q) := by
    rw [ht₀]; exact BSD_sqrt_sq_Q _
  have h2 : BSD_schaeferEmb0_Q (t₀ ^ 2)
      = BSD_schaeferEmb0_Q
        (BSD_classRep_Q a : BSD_SchaeferL_Q) := by
    rwa [← map_pow] at hsq
  have h3 : t₀ ^ 2 = (BSD_classRep_Q a : BSD_SchaeferL_Q) :=
    BSD_schaeferEmb0_Q.injective h2
  rw [← h3]; exact pow_two t₀

/-- **Case A of the quadratic stage**: if the chosen
    square root of `ι₀ ã₀` already lies in the embedded
    field `L`, the residue-square condition holds at the
    contracted prime. The parity is even (the class
    representative is a square), and the adjusted
    representative is the square of a valuation-`0` unit,
    whose `𝔭`-unit presentation computes the unit part as
    a square in `κ(𝔮)`. -/
theorem BSD_resSq_of_sqrt_mem_Lfield_Q (𝔮 : BSD_PlaceQ)
    (a : BSD_SchaeferSqClasses_Q)
    (hs : BSD_sqrt_Q (BSD_schaeferEmb0_Q
      (BSD_classRep_Q a : BSD_SchaeferL_Q)) ∈ BSD_Lfield_Q) :
    BSD_resSq_Q 𝔮 a := by
  classical
  obtain ⟨t₀, ht₀⟩ := AlgHom.mem_fieldRange.mp hs
  have hsne : BSD_sqrt_Q (BSD_schaeferEmb0_Q
      (BSD_classRep_Q a : BSD_SchaeferL_Q)) ≠ 0 :=
    BSD_sqrt_emb0_classRep_ne_zero_Q a
  have ht₀0 : t₀ ≠ 0 := by
    intro h
    rw [h, map_zero] at ht₀
    exact hsne ht₀.symm
  set w : BSD_SchaeferL_Qˣ := Units.mk0 t₀ ht₀0 with hwdef
  have hclassrep : BSD_classRep_Q a = w * w := by
    apply Units.ext
    have hsq : (BSD_schaeferEmb0_Q t₀) ^ 2
        = BSD_schaeferEmb0_Q
          (BSD_classRep_Q a : BSD_SchaeferL_Q) := by
      rw [ht₀]; exact BSD_sqrt_sq_Q _
    have h2 : BSD_schaeferEmb0_Q (t₀ ^ 2)
        = BSD_schaeferEmb0_Q
          (BSD_classRep_Q a : BSD_SchaeferL_Q) := by
      rwa [← map_pow] at hsq
    have h3 : t₀ ^ 2 = (BSD_classRep_Q a : BSD_SchaeferL_Q) :=
      BSD_schaeferEmb0_Q.injective h2
    show (BSD_classRep_Q a : BSD_SchaeferL_Q)
      = ((w * w : BSD_SchaeferL_Qˣ) : BSD_SchaeferL_Q)
    rw [Units.val_mul, hwdef]
    simp [Units.val_mk0, ← h3, pow_two]
  -- parity is even
  set k : ℤ := BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮) w
    with hkdef
  have hpar : BSD_valuationParity_Q (BSD_contractToL_Q 𝔮) a
      = 2 * k := by
    show BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮)
      (BSD_classRep_Q a) = 2 * k
    rw [hclassrep, BSD_valuationFrac_mul_Q]; ring
  -- the adjusted representative is a square of a
  -- valuation-`0` unit
  set v₁ : BSD_SchaeferL_Qˣ :=
    w * (BSD_uniformizerUnit_Q 𝔮) ^ (-k) with hv₁def
  have hv₁val : BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮)
      v₁ = 0 := by
    rw [hv₁def, BSD_valuationFrac_mul_Q,
      BSD_valuationFrac_zpow_Q,
      BSD_valuationFrac_uniformizer_Q, hkdef]
    ring
  have hunit : BSD_unitAdjust_Q 𝔮 a = v₁ * v₁ := by
    rw [BSD_unitAdjust_Q, hpar, hv₁def, hclassrep,
      mul_mul_mul_comm, ← zpow_add]
    congr 1
    ring
  obtain ⟨z, b, hz, hb, hz𝔭, hb𝔭, hrep⟩ :=
    BSD_exists_unitRep_Q 𝔮 v₁ hv₁val
  have hrep' : (BSD_unitAdjust_Q 𝔮 a : BSD_SchaeferL_Q)
      = ((z * z : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q)
        / ((b * b : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q) := by
    have h1 : (BSD_unitAdjust_Q 𝔮 a : BSD_SchaeferL_Q)
        = (v₁ : BSD_SchaeferL_Q)
          * (v₁ : BSD_SchaeferL_Q) := by
      rw [hunit]; rfl
    rw [h1, hrep]
    push_cast
    rw [div_mul_div_comm]
  have hzz : z * z ≠ 0 := mul_ne_zero hz hz
  have hbb : b * b ≠ 0 := mul_ne_zero hb hb
  have hzz𝔭 : z * z ∉ BSD_contractToL_Q 𝔮 := by
    intro h
    rcases (BSD_contractToL_isPrime_Q 𝔮).mem_or_mem h with
      h1 | h1
    · exact hz𝔭 h1
    · exact hz𝔭 h1
  have hbb𝔭 : b * b ∉ BSD_contractToL_Q 𝔮 := by
    intro h
    rcases (BSD_contractToL_isPrime_Q 𝔮).mem_or_mem h with
      h1 | h1
    · exact hb𝔭 h1
    · exact hb𝔭 h1
  have hunitpart : BSD_unitPart_Q 𝔮 a
      = Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) (z * z)
        / Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) (b * b) :=
    BSD_unitPart_eq_of_rep_Q 𝔮 a hzz hbb hzz𝔭 hbb𝔭 hrep'
  show Even (BSD_valuationParity_Q (BSD_contractToL_Q 𝔮) a)
    ∧ IsSquare (BSD_unitPart_Q 𝔮 a)
  refine ⟨⟨k, by rw [hpar]; ring⟩, ?_⟩
  refine ⟨Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) z
    / Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) b, ?_⟩
  rw [hunitpart, map_mul, map_mul, div_mul_div_comm]

/-- The conjugation of the quadratic extension
    `E′ = L(√a₀)`, realized on the `AdjoinRoot` model:
    the Kummer automorphism attached to the root of
    unity `-1`. -/
noncomputable def BSD_quadConj_Q (a₀ : BSD_SchaeferL_Q) :
    AdjoinRoot (X ^ 2 - C a₀)
      ≃ₐ[BSD_SchaeferL_Q] AdjoinRoot (X ^ 2 - C a₀) :=
  autAdjoinRootXPowSubC 2 a₀
    ⟨-1, by rw [mem_rootsOfUnity']; simp⟩

/-- The conjugation negates the adjoined root. -/
theorem BSD_quadConj_Q_root (a₀ : BSD_SchaeferL_Q) :
    BSD_quadConj_Q a₀ (AdjoinRoot.root (X ^ 2 - C a₀))
      = -AdjoinRoot.root (X ^ 2 - C a₀) := by
  rw [BSD_quadConj_Q, autAdjoinRootXPowSubC_root]
  simp [Algebra.smul_def]

/-- The conjugation is an involution. -/
theorem BSD_quadConj_Q_involutive (a₀ : BSD_SchaeferL_Q) :
    ∀ y : AdjoinRoot (X ^ 2 - C a₀),
      BSD_quadConj_Q a₀ (BSD_quadConj_Q a₀ y) = y := by
  intro y
  have h : (BSD_quadConj_Q a₀).toAlgHom.comp
        (BSD_quadConj_Q a₀).toAlgHom
      = AlgHom.id BSD_SchaeferL_Q
        (AdjoinRoot (X ^ 2 - C a₀)) := by
    apply AdjoinRoot.algHom_ext
    simp [AlgHom.comp_apply, BSD_quadConj_Q_root]
  have := AlgHom.ext_iff.mp h y
  simpa [AlgHom.comp_apply] using this

/-- The embedding of the quadratic extension `E′` into
    `ℚ̄` over `ℚ`, extending `ι₀` and sending the adjoined
    root to the chosen square root `√(ι₀ a₀)`. -/
noncomputable def BSD_quadEmb_Q (a₀ : BSD_SchaeferL_Q) :
    AdjoinRoot (X ^ 2 - C a₀) →ₐ[ℚ] BSD_KbarQ :=
  AdjoinRoot.liftAlgHom (X ^ 2 - C a₀) BSD_schaeferEmb0_Q
    (BSD_sqrt_Q (BSD_schaeferEmb0_Q a₀)) (by
      rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
      exact sub_eq_zero.mpr (BSD_sqrt_sq_Q _))

/-- The embedding sends the adjoined root to the chosen
    square root. -/
theorem BSD_quadEmb_Q_root (a₀ : BSD_SchaeferL_Q) :
    BSD_quadEmb_Q a₀ (AdjoinRoot.root (X ^ 2 - C a₀))
      = BSD_sqrt_Q (BSD_schaeferEmb0_Q a₀) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- The embedding extends `ι₀` on `L`. -/
theorem BSD_quadEmb_Q_of (a₀ : BSD_SchaeferL_Q)
    (z : BSD_SchaeferL_Q) :
    BSD_quadEmb_Q a₀ (algebraMap BSD_SchaeferL_Q
      (AdjoinRoot (X ^ 2 - C a₀)) z)
      = BSD_schaeferEmb0_Q z := by
  rw [AdjoinRoot.algebraMap_eq]
  exact AdjoinRoot.liftAlgHom_of _ _ _ _ _

/-- The ring of integers of the quadratic extension,
    as a type. -/
abbrev BSD_quadInt_Q (a₀ : BSD_SchaeferL_Q)
    [Fact (Irreducible (X ^ 2 - C a₀))] : Type :=
  NumberField.RingOfIntegers (AdjoinRoot (X ^ 2 - C a₀))

/-- The conjugation of `E′` restricts to the ring of
    integers `𝓞 E′` (it preserves `ℤ`-integrality). -/
noncomputable def BSD_quadConjInt_Q (a₀ : BSD_SchaeferL_Q)
    [Fact (Irreducible (X ^ 2 - C a₀))] :
    BSD_quadInt_Q a₀ ≃+* BSD_quadInt_Q a₀ where
  toFun := fun y => ⟨BSD_quadConj_Q a₀ y.1,
    (isIntegral_algHom_iff
      ((BSD_quadConj_Q a₀).toAlgHom.restrictScalars ℤ)
      (AlgEquiv.injective _)).mpr y.2⟩
  invFun := fun y => ⟨(BSD_quadConj_Q a₀).symm y.1,
    (isIntegral_algHom_iff
      ((BSD_quadConj_Q a₀).symm.toAlgHom.restrictScalars ℤ)
      (AlgEquiv.injective _)).mpr y.2⟩
  left_inv := fun y => Subtype.ext
    ((BSD_quadConj_Q a₀).symm_apply_apply y.1)
  right_inv := fun y => Subtype.ext
    ((BSD_quadConj_Q a₀).apply_symm_apply y.1)
  map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
  map_add' := fun x y => Subtype.ext (map_add _ _ _)

/-- The restricted conjugation negates inside `E′`:
    its value at `y` is the conjugation of `y.1`. -/
theorem BSD_quadConjInt_Q_val (a₀ : BSD_SchaeferL_Q)
    [Fact (Irreducible (X ^ 2 - C a₀))]
    (y : BSD_quadInt_Q a₀) :
    (BSD_quadConjInt_Q a₀ y).1
      = BSD_quadConj_Q a₀ y.1 := rfl

/-- The restricted conjugation fixes the image of
    `𝓞_L` in `𝓞 E′` pointwise. -/
theorem BSD_quadConjInt_Q_algebraMap (a₀ : BSD_SchaeferL_Q)
    [Fact (Irreducible (X ^ 2 - C a₀))]
    (x : BSD_SchaeferOL_Q) :
    BSD_quadConjInt_Q a₀ (algebraMap BSD_SchaeferOL_Q
      (BSD_quadInt_Q a₀) x)
      = algebraMap BSD_SchaeferOL_Q (BSD_quadInt_Q a₀) x := by
  apply Subtype.ext
  rw [BSD_quadConjInt_Q_val]
  have h1 : (algebraMap BSD_SchaeferOL_Q (BSD_quadInt_Q a₀)
      x).1 = algebraMap BSD_SchaeferL_Q
      (AdjoinRoot (X ^ 2 - C a₀)) x.1 := rfl
  rw [h1, AlgEquiv.commutes]

set_option maxHeartbeats 3200000 in
/-- **Case B of the quadratic stage** (LIFT-RECORD-2026-12-24
    §8/§10): if the class representative is not a square
    in `L` and the residue-square condition fails at `𝔮`,
    then the relative decomposition group at `𝔮` contains
    an element negating `√(ι₀ ã₀)`.

    Shape: the prime `𝔓'` of `𝓞 E′` contracted from `𝔮`
    is the unique prime of `𝓞 E′` above the contracted
    prime `𝔭` — the `e · f` budget over `𝔭` is
    `finrank = 2`, every term is `≥ 1`, and `𝔓'` alone
    consumes `≥ 2` (odd valuation parity forces
    `e(𝔓') ≥ 2` by the multiplicity formula for the
    uniformizer; a nonsquare unit part forces
    `f(𝔓') ≥ 2` since `√(unit part)` lies in `κ(𝔓')`
    but not in `κ(𝔭)`). Hence `𝔓'` is stable under the
    conjugation of `E′`, the conjugation's avatar action
    preserves `𝔮`, and the proved lift
    `BSD_lift_decomp_Q` applies. -/
theorem BSD_exists_decomp_neg_of_not_resSq_Q
    (𝔮 : BSD_PlaceQ) (a : BSD_SchaeferSqClasses_Q)
    (hnsq : ¬ IsSquare (BSD_classRep_Q a : BSD_SchaeferL_Q))
    (hres : ¬ BSD_resSq_Q 𝔮 a) :
    ∃ σ ∈ BSD_decompGroupRel_Q 𝔮 BSD_Lfield_Q,
      σ (BSD_sqrt_Q (BSD_schaeferEmb0_Q
          (BSD_classRep_Q a : BSD_SchaeferL_Q)))
        = -BSD_sqrt_Q (BSD_schaeferEmb0_Q
          (BSD_classRep_Q a : BSD_SchaeferL_Q)) := by
  classical
  set a₀ := (BSD_classRep_Q a : BSD_SchaeferL_Q) with ha₀def
  -- the quadratic extension package
  have hirr : Irreducible (X ^ 2 - C a₀) :=
    irreducible_X_sq_sub_C_of_not_isSquare hnsq
  haveI : Fact (Irreducible (X ^ 2 - C a₀)) := ⟨hirr⟩
  have hfne : (X ^ 2 - C a₀ : BSD_SchaeferL_Q[X]) ≠ 0 :=
    hirr.ne_zero
  haveI : FiniteDimensional BSD_SchaeferL_Q
      (AdjoinRoot (X ^ 2 - C a₀)) :=
    (AdjoinRoot.powerBasis hfne).finite
  haveI : CharZero (AdjoinRoot (X ^ 2 - C a₀)) := by
    refine charZero_of_inj_zero fun n hn => ?_
    have hinj : Function.Injective
        (algebraMap BSD_SchaeferL_Q
          (AdjoinRoot (X ^ 2 - C a₀))) :=
      RingHom.injective _
    exact Nat.cast_eq_zero.mp (hinj (by simpa using hn))
  haveI : FiniteDimensional ℚ (AdjoinRoot (X ^ 2 - C a₀)) :=
    FiniteDimensional.trans ℚ BSD_SchaeferL_Q _
  haveI : NumberField (AdjoinRoot (X ^ 2 - C a₀)) := ⟨⟩
  haveI : Module.Finite BSD_SchaeferOL_Q
      (BSD_quadInt_Q a₀) :=
    IsIntegralClosure.finite BSD_SchaeferOL_Q
      BSD_SchaeferL_Q (AdjoinRoot (X ^ 2 - C a₀))
      (BSD_quadInt_Q a₀)
  have hfinB : Module.finrank BSD_SchaeferOL_Q
      (BSD_quadInt_Q a₀) = 2 := by
    have hfin2 : Module.finrank BSD_SchaeferL_Q
        (AdjoinRoot (X ^ 2 - C a₀)) = 2 := by
      rw [(AdjoinRoot.powerBasis hfne).finrank]
      show (X ^ 2 - C a₀ : BSD_SchaeferL_Q[X]).natDegree = 2
      compute_degree!
    rw [← IsFractionRing.finrank_eq BSD_SchaeferOL_Q
      BSD_SchaeferL_Q (BSD_quadInt_Q a₀)
      (AdjoinRoot (X ^ 2 - C a₀)), hfin2]
  -- torsion-freeness over `𝓞_L`
  have htors : Submodule.torsion BSD_SchaeferOL_Q
      (BSD_quadInt_Q a₀) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [Submodule.mem_torsion_iff] at hx
    obtain ⟨c, hc⟩ := hx
    have hc' : (c : BSD_SchaeferOL_Q) • x = 0 := hc
    have hc0 : (c : BSD_SchaeferOL_Q) ≠ 0 :=
      mem_nonZeroDivisors_iff_ne_zero.mp c.2
    have hcval : (c : BSD_SchaeferOL_Q).1 ≠ 0 := by
      intro h
      apply hc0
      apply Subtype.ext
      show (c : BSD_SchaeferOL_Q).1
        = (0 : BSD_SchaeferOL_Q).1
      rw [h]; rfl
    have hval : algebraMap BSD_SchaeferL_Q
        (AdjoinRoot (X ^ 2 - C a₀))
        (c : BSD_SchaeferOL_Q).1 * x.1 = 0 := by
      have h2 : (((c : BSD_SchaeferOL_Q) • x :
          BSD_quadInt_Q a₀).1) = 0 := by
        rw [hc']; rfl
      have h3 : (algebraMap BSD_SchaeferOL_Q
          (BSD_quadInt_Q a₀)
          (c : BSD_SchaeferOL_Q)).1 * x.1 = 0 := h2
      exact h3
    have hmap0 : algebraMap BSD_SchaeferL_Q
        (AdjoinRoot (X ^ 2 - C a₀))
        (c : BSD_SchaeferOL_Q).1 ≠ 0 :=
      fun h => hcval ((RingHom.injective
        (algebraMap BSD_SchaeferL_Q
          (AdjoinRoot (X ^ 2 - C a₀))))
        (by rw [h, map_zero]))
    have hx1 : x.1 = 0 := by
      rcases mul_eq_zero.mp hval with h | h
      · exact absurd h hmap0
      · exact h
    exact Subtype.ext hx1
  haveI : Module.Flat BSD_SchaeferOL_Q
      (BSD_quadInt_Q a₀) :=
    IsDedekindDomain.flat_iff_torsion_eq_bot.mpr htors
  haveI : Module.IsTorsionFree BSD_SchaeferOL_Q
      (BSD_quadInt_Q a₀) :=
    Submodule.isTorsionFree_iff_torsion_eq_bot.mpr htors
  haveI : FaithfulSMul BSD_SchaeferOL_Q
      (BSD_quadInt_Q a₀) := by
    refine ⟨fun {a b} h => ?_⟩
    have h1 := h 1
    rw [Algebra.smul_def, Algebra.smul_def, mul_one,
      mul_one] at h1
    have h2 : (algebraMap BSD_SchaeferOL_Q
        (BSD_quadInt_Q a₀) a).1
        = (algebraMap BSD_SchaeferOL_Q
          (BSD_quadInt_Q a₀) b).1 := by rw [h1]
    have h3 : a.1 = b.1 :=
      (RingHom.injective (algebraMap BSD_SchaeferL_Q
        (AdjoinRoot (X ^ 2 - C a₀)))) h2
    exact Subtype.ext h3
  haveI : (BSD_contractToL_Q 𝔮).IsMaximal :=
    BSD_contractToL_isMaximal_Q 𝔮
  haveI : Fintype ((BSD_contractToL_Q 𝔮).primesOver
      (BSD_quadInt_Q a₀)) :=
    (IsDedekindDomain.primesOver_finite
      (BSD_contractToL_Q 𝔮) (BSD_quadInt_Q a₀)).fintype
  -- the contracted prime of `𝓞_L`
  have h𝔭bot : BSD_contractToL_Q 𝔮 ≠ ⊥ := by
    intro h
    have hmem : BSD_uniformizer_Q 𝔮
        ∈ BSD_contractToL_Q 𝔮 := BSD_uniformizer_mem_Q 𝔮
    rw [h] at hmem
    exact BSD_uniformizer_ne_zero_Q 𝔮
      (Ideal.mem_bot.mp hmem)
  have h𝔭Prime : Prime (BSD_contractToL_Q 𝔮) :=
    Ideal.prime_of_isPrime h𝔭bot
      (BSD_contractToL_isPrime_Q 𝔮)
  have h𝔭irr : Irreducible (BSD_contractToL_Q 𝔮) :=
    h𝔭Prime.irreducible
  -- the map of integral closures and the prime above
  have hOLint : ∀ y : BSD_quadInt_Q a₀,
      IsIntegral ℤ (BSD_quadEmb_Q a₀ y.1) := by
    intro y
    exact (isIntegral_algHom_iff
      ((BSD_quadEmb_Q a₀).restrictScalars ℤ)
      (fun u v h => (BSD_quadEmb_Q a₀).injective h)).mpr y.2
  set ΦB : BSD_quadInt_Q a₀ →+* BSD_IntClosureQ :=
    { toFun := fun y => ⟨BSD_quadEmb_Q a₀ y.1, hOLint y⟩,
      map_zero' := Subtype.ext (map_zero _),
      map_one' := Subtype.ext (map_one _),
      map_mul' := fun x y => Subtype.ext (map_mul _ _ _),
      map_add' := fun x y => Subtype.ext (map_add _ _ _) }
    with hΦBdef
  have hΦBval : ∀ y : BSD_quadInt_Q a₀,
      (ΦB y).1 = BSD_quadEmb_Q a₀ y.1 := fun y => rfl
  have hΦBalg : ΦB.comp (algebraMap BSD_SchaeferOL_Q
      (BSD_quadInt_Q a₀)) = BSD_OLtoIntClosure_Q := by
    apply RingHom.ext
    intro x
    apply Subtype.ext
    show BSD_quadEmb_Q a₀ (algebraMap BSD_SchaeferOL_Q
        (BSD_quadInt_Q a₀) x).1
      = BSD_schaeferEmb0_Q x.1
    rw [show (algebraMap BSD_SchaeferOL_Q
        (BSD_quadInt_Q a₀) x).1
        = algebraMap BSD_SchaeferL_Q
          (AdjoinRoot (X ^ 2 - C a₀)) x.1 from rfl,
      BSD_quadEmb_Q_of]
  set 𝔓' : Ideal (BSD_quadInt_Q a₀) :=
    Ideal.comap ΦB 𝔮.1 with h𝔓'def
  have h𝔓'prime : 𝔓'.IsPrime := by
    haveI : 𝔮.1.IsPrime := 𝔮.2.1
    rw [h𝔓'def]
    exact Ideal.IsPrime.comap ΦB
  have h𝔓'under : Ideal.comap (algebraMap
      BSD_SchaeferOL_Q (BSD_quadInt_Q a₀)) 𝔓'
      = BSD_contractToL_Q 𝔮 := by
    have h : Ideal.comap (algebraMap BSD_SchaeferOL_Q
        (BSD_quadInt_Q a₀)) 𝔓'
        = Ideal.comap BSD_OLtoIntClosure_Q 𝔮.1 := by
      rw [h𝔓'def, Ideal.comap_comap, hΦBalg]
    exact h
  have h𝔓'lies : 𝔓'.LiesOver (BSD_contractToL_Q 𝔮) :=
    ⟨h𝔓'under.symm⟩
  haveI : 𝔓'.IsPrime := h𝔓'prime
  haveI : 𝔓'.LiesOver (BSD_contractToL_Q 𝔮) := h𝔓'lies
  have hAπmem : algebraMap BSD_SchaeferOL_Q
      (BSD_quadInt_Q a₀) (BSD_uniformizer_Q 𝔮) ∈ 𝔓' := by
    have h1 : ΦB (algebraMap BSD_SchaeferOL_Q
        (BSD_quadInt_Q a₀) (BSD_uniformizer_Q 𝔮))
        = BSD_OLtoIntClosure_Q (BSD_uniformizer_Q 𝔮) := by
      have h2 := RingHom.ext_iff.mp hΦBalg
        (BSD_uniformizer_Q 𝔮)
      simpa [RingHom.comp_apply] using h2
    rw [h𝔓'def, Ideal.mem_comap, h1]
    exact Ideal.mem_comap.mp (BSD_uniformizer_mem_Q 𝔮)
  have hAπne : algebraMap BSD_SchaeferOL_Q
      (BSD_quadInt_Q a₀) (BSD_uniformizer_Q 𝔮) ≠ 0 := by
    intro h
    have h1 : algebraMap BSD_SchaeferL_Q
        (AdjoinRoot (X ^ 2 - C a₀))
        (BSD_uniformizer_Q 𝔮).1 = 0 := by
      have h2 : (algebraMap BSD_SchaeferOL_Q
          (BSD_quadInt_Q a₀)
          (BSD_uniformizer_Q 𝔮)).1 = 0 := by
        rw [h]; rfl
      exact h2
    have h3 : (BSD_uniformizer_Q 𝔮).1 = 0 :=
      (RingHom.injective (algebraMap BSD_SchaeferL_Q
        (AdjoinRoot (X ^ 2 - C a₀))))
        (by rw [h1, map_zero])
    exact BSD_uniformizer_ne_zero_Q 𝔮 (Subtype.ext h3)
  have h𝔓'bot : 𝔓' ≠ ⊥ :=
    fun h => hAπne (Ideal.mem_bot.mp (h ▸ hAπmem))
  have h𝔓'Prime : Prime 𝔓' :=
    Ideal.prime_of_isPrime h𝔓'bot h𝔓'prime
  have h𝔓'irr : Irreducible 𝔓' := h𝔓'Prime.irreducible
  have h𝔓'top : 𝔓' ≠ ⊤ :=
    fun h => h𝔓'Prime.2.1 (Ideal.isUnit_iff.mpr h)
  -- the conjugation preserves algebraMap-membership
  set τB : BSD_quadInt_Q a₀ ≃+* BSD_quadInt_Q a₀ :=
    BSD_quadConjInt_Q a₀ with hτBdef
  have hτBalg : ∀ x : BSD_SchaeferOL_Q,
      (τB : BSD_quadInt_Q a₀ →+* BSD_quadInt_Q a₀)
        (algebraMap BSD_SchaeferOL_Q
          (BSD_quadInt_Q a₀) x)
        = algebraMap BSD_SchaeferOL_Q
          (BSD_quadInt_Q a₀) x :=
    fun x => BSD_quadConjInt_Q_algebraMap a₀ x
  have hinjτB : Function.Injective
      (τB : BSD_quadInt_Q a₀ →+* BSD_quadInt_Q a₀) :=
    EquivLike.injective τB
  have hτBmem : ∀ (𝔓 : Ideal (BSD_quadInt_Q a₀))
      (x : BSD_SchaeferOL_Q),
      algebraMap BSD_SchaeferOL_Q (BSD_quadInt_Q a₀) x
        ∈ Ideal.map (τB : BSD_quadInt_Q a₀ →+*
          BSD_quadInt_Q a₀) 𝔓
      ↔ algebraMap BSD_SchaeferOL_Q (BSD_quadInt_Q a₀) x
        ∈ 𝔓 := by
    intro 𝔓 x
    rw [Ideal.mem_map_iff_of_surjective
      (τB : BSD_quadInt_Q a₀ →+* BSD_quadInt_Q a₀)
      (EquivLike.surjective τB)]
    constructor
    · rintro ⟨y, hy, hyx⟩
      have hy2 : y = algebraMap BSD_SchaeferOL_Q
          (BSD_quadInt_Q a₀) x :=
        hinjτB (by rw [hyx, hτBalg])
      rwa [hy2] at hy
    · intro hx
      exact ⟨algebraMap BSD_SchaeferOL_Q
        (BSD_quadInt_Q a₀) x, hx, hτBalg x⟩
  have hτBlies : ∀ 𝔓 : Ideal (BSD_quadInt_Q a₀),
      𝔓.LiesOver (BSD_contractToL_Q 𝔮) →
      (Ideal.map (τB : BSD_quadInt_Q a₀ →+*
        BSD_quadInt_Q a₀) 𝔓).LiesOver
        (BSD_contractToL_Q 𝔮) := by
    intro 𝔓 h𝔓
    have hunder : (Ideal.map (τB : BSD_quadInt_Q a₀ →+*
        BSD_quadInt_Q a₀) 𝔓).under BSD_SchaeferOL_Q
        = 𝔓.under BSD_SchaeferOL_Q := by
      apply Ideal.ext
      intro x
      exact hτBmem 𝔓 x
    exact ⟨h𝔓.over.trans hunder.symm⟩
  have hτBprime : ∀ 𝔓 : Ideal (BSD_quadInt_Q a₀),
      𝔓.IsPrime →
      (Ideal.map (τB : BSD_quadInt_Q a₀ →+*
        BSD_quadInt_Q a₀) 𝔓).IsPrime := by
    intro 𝔓 h𝔓
    rw [Ideal.map_comap_of_equiv]
    exact h𝔓.comap _
  -- the fibre over the contracted prime
  set 𝔓'h : (BSD_contractToL_Q 𝔮).primesOver
      (BSD_quadInt_Q a₀) :=
    ⟨𝔓', h𝔓'prime, h𝔓'lies⟩ with h𝔓'hdef
  set τB𝔓'h : (BSD_contractToL_Q 𝔮).primesOver
      (BSD_quadInt_Q a₀) :=
    ⟨Ideal.map (τB : BSD_quadInt_Q a₀ →+*
      BSD_quadInt_Q a₀) 𝔓',
      hτBprime 𝔓' h𝔓'prime, hτBlies 𝔓' h𝔓'lies⟩
    with hτB𝔓'hdef
  have hmapne : Ideal.map (algebraMap
      BSD_SchaeferOL_Q (BSD_quadInt_Q a₀))
      (BSD_contractToL_Q 𝔮) ≠ ⊥ := by
    intro h
    have hmem : algebraMap BSD_SchaeferOL_Q
        (BSD_quadInt_Q a₀) (BSD_uniformizer_Q 𝔮)
        ∈ Ideal.map (algebraMap BSD_SchaeferOL_Q
          (BSD_quadInt_Q a₀)) (BSD_contractToL_Q 𝔮) :=
      Ideal.mem_map_of_mem _ (BSD_uniformizer_mem_Q 𝔮)
    rw [h] at hmem
    exact hAπne (Ideal.mem_bot.mp hmem)
  have hsum : ∑ q : (BSD_contractToL_Q 𝔮).primesOver
        (BSD_quadInt_Q a₀),
        q.1.ramificationIdx BSD_SchaeferOL_Q
          * q.1.inertiaDeg BSD_SchaeferOL_Q = 2 := by
    rw [Ideal.sum_ramification_inertia_eq_finrank]
    exact hfinB
  have hterm1 : ∀ q : (BSD_contractToL_Q 𝔮).primesOver
        (BSD_quadInt_Q a₀),
        1 ≤ q.1.ramificationIdx BSD_SchaeferOL_Q
          * q.1.inertiaDeg BSD_SchaeferOL_Q := by
    intro q
    have he : 0 < q.1.ramificationIdx
        BSD_SchaeferOL_Q :=
      Ideal.ramificationIdx_pos_of_isDedekindDomain q.1
        hmapne
    have hf : 0 < q.1.inertiaDeg BSD_SchaeferOL_Q :=
      Ideal.inertiaDeg_pos q.1 _
    exact Nat.mul_le_mul he hf
  -- the unit presentation of the class representative
  obtain ⟨hz0, hb0, hz𝔭, hb𝔭, hrep0⟩ :=
    BSD_unitPart_spec_Q 𝔮 a
  have hcr : BSD_classRep_Q a
      = BSD_unitAdjust_Q 𝔮 a
        * (BSD_uniformizerUnit_Q 𝔮)
          ^ (BSD_valuationParity_Q
            (BSD_contractToL_Q 𝔮) a) := by
    rw [BSD_unitAdjust_Q, mul_assoc, ← zpow_add,
      neg_add_cancel, zpow_zero, mul_one]
  have hpres : a₀
      = (BSD_unitPartZ_Q 𝔮 a : BSD_SchaeferL_Q)
        / (BSD_unitPartB_Q 𝔮 a : BSD_SchaeferL_Q)
        * ((BSD_uniformizer_Q 𝔮 : BSD_SchaeferOL_Q) :
          BSD_SchaeferL_Q)
          ^ (BSD_valuationParity_Q
            (BSD_contractToL_Q 𝔮) a) := by
    have h2 : ((BSD_unitAdjust_Q 𝔮 a
        * (BSD_uniformizerUnit_Q 𝔮)
          ^ (BSD_valuationParity_Q
            (BSD_contractToL_Q 𝔮) a) :
        BSD_SchaeferL_Qˣ) : BSD_SchaeferL_Q)
        = (BSD_unitPartZ_Q 𝔮 a : BSD_SchaeferL_Q)
          / (BSD_unitPartB_Q 𝔮 a : BSD_SchaeferL_Q)
          * ((BSD_uniformizer_Q 𝔮 : BSD_SchaeferOL_Q) :
            BSD_SchaeferL_Q)
            ^ (BSD_valuationParity_Q
              (BSD_contractToL_Q 𝔮) a) := by
      rw [Units.val_mul, Units.val_zpow_eq_zpow_val,
        hrep0]
      simp only [BSD_uniformizerUnit_Q, Units.val_mk0]
    have h3 : a₀ = ((BSD_unitAdjust_Q 𝔮 a
        * (BSD_uniformizerUnit_Q 𝔮)
          ^ (BSD_valuationParity_Q
            (BSD_contractToL_Q 𝔮) a) :
        BSD_SchaeferL_Qˣ) : BSD_SchaeferL_Q) :=
      congrArg (fun u : BSD_SchaeferL_Qˣ =>
        (u : BSD_SchaeferL_Q)) hcr
    exact h3.trans h2
  have hconv : ∀ c : BSD_SchaeferOL_Q,
      algebraMap BSD_SchaeferOL_Q
        (AdjoinRoot (X ^ 2 - C a₀)) c
        = algebraMap BSD_SchaeferL_Q
          (AdjoinRoot (X ^ 2 - C a₀))
          (c : BSD_SchaeferL_Q) := by
    intro c
    rw [IsScalarTower.algebraMap_apply
      BSD_SchaeferOL_Q BSD_SchaeferL_Q
      (AdjoinRoot (X ^ 2 - C a₀)),
      NumberField.RingOfIntegers.coe_eq_algebraMap]
  have hPB : (BSD_unitPartB_Q 𝔮 a : BSD_SchaeferL_Q)
      ≠ 0 := BSD_OL_coe_ne_zero_Q hb0
  have hPπ : ((BSD_uniformizer_Q 𝔮 : BSD_SchaeferOL_Q) :
      BSD_SchaeferL_Q) ≠ 0 :=
    BSD_OL_coe_ne_zero_Q (BSD_uniformizer_ne_zero_Q 𝔮)
  have hroot : (AdjoinRoot.root (X ^ 2 - C a₀)) ^ 2
      = algebraMap BSD_SchaeferL_Q
        (AdjoinRoot (X ^ 2 - C a₀)) a₀ := by
    have h := root_X_pow_sub_C_pow 2 a₀
    rwa [← AdjoinRoot.algebraMap_eq] at h
  -- the presentation multiplied through by `B`
  have ha₀B : a₀ * (BSD_unitPartB_Q 𝔮 a :
      BSD_SchaeferL_Q)
      = (BSD_unitPartZ_Q 𝔮 a : BSD_SchaeferL_Q)
        * ((BSD_uniformizer_Q 𝔮 : BSD_SchaeferOL_Q) :
          BSD_SchaeferL_Q)
          ^ (BSD_valuationParity_Q
            (BSD_contractToL_Q 𝔮) a) := by
    have hrw : ((BSD_unitPartZ_Q 𝔮 a :
        BSD_SchaeferL_Q)
        / (BSD_unitPartB_Q 𝔮 a : BSD_SchaeferL_Q)
        * ((BSD_uniformizer_Q 𝔮 : BSD_SchaeferOL_Q) :
          BSD_SchaeferL_Q)
          ^ (BSD_valuationParity_Q
            (BSD_contractToL_Q 𝔮) a))
        * (BSD_unitPartB_Q 𝔮 a : BSD_SchaeferL_Q)
        = ((BSD_unitPartZ_Q 𝔮 a : BSD_SchaeferL_Q)
          / (BSD_unitPartB_Q 𝔮 a : BSD_SchaeferL_Q)
          * (BSD_unitPartB_Q 𝔮 a : BSD_SchaeferL_Q))
          * ((BSD_uniformizer_Q 𝔮 : BSD_SchaeferOL_Q) :
            BSD_SchaeferL_Q)
            ^ (BSD_valuationParity_Q
              (BSD_contractToL_Q 𝔮) a) := by ring
    rw [hpres, hrw, div_mul_cancel₀ _ hPB]
  -- the integral element over `𝔭`, in both parities
  have hŵgen : ∀ (k : ℤ) (c₀ : BSD_SchaeferOL_Q),
      a₀ * ((BSD_unitPartB_Q 𝔮 a : BSD_SchaeferL_Q)
          * ((BSD_uniformizer_Q 𝔮 : BSD_SchaeferOL_Q) :
            BSD_SchaeferL_Q) ^ (-k)) ^ 2
        = (c₀ : BSD_SchaeferL_Q) →
      ∃ ŵ : BSD_quadInt_Q a₀, ŵ ^ 2
          = algebraMap BSD_SchaeferOL_Q
            (BSD_quadInt_Q a₀) c₀ ∧ ŵ ≠ 0 := by
    intro k c₀ hL
    set w : AdjoinRoot (X ^ 2 - C a₀) :=
      AdjoinRoot.root (X ^ 2 - C a₀)
        * algebraMap BSD_SchaeferL_Q _
          ((BSD_unitPartB_Q 𝔮 a : BSD_SchaeferL_Q)
            * ((BSD_uniformizer_Q 𝔮 : BSD_SchaeferOL_Q) :
              BSD_SchaeferL_Q) ^ (-k)) with hwdef
    have hw2 : w ^ 2 = algebraMap BSD_SchaeferOL_Q
        (AdjoinRoot (X ^ 2 - C a₀)) c₀ := by
      rw [hwdef, mul_pow, hroot, ← map_pow, ← map_mul,
        hL, hconv c₀]
    have hwint : IsIntegral BSD_SchaeferOL_Q w := by
      refine ⟨X ^ 2 - C c₀,
        monic_X_pow_sub_C _ (by norm_num), ?_⟩
      rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
      exact sub_eq_zero.mpr hw2
    have hwℤ : IsIntegral ℤ w := isIntegral_trans w hwint
    set ŵ : BSD_quadInt_Q a₀ := ⟨w, hwℤ⟩ with hŵdef
    have hŵ2 : ŵ ^ 2 = algebraMap BSD_SchaeferOL_Q
        (BSD_quadInt_Q a₀) c₀ := by
      apply Subtype.ext
      show w ^ 2 = (algebraMap BSD_SchaeferOL_Q
        (BSD_quadInt_Q a₀) c₀).1
      rw [show (algebraMap BSD_SchaeferOL_Q
          (BSD_quadInt_Q a₀) c₀).1
          = algebraMap BSD_SchaeferL_Q
            (AdjoinRoot (X ^ 2 - C a₀))
            (c₀ : BSD_SchaeferL_Q) from rfl,
        ← hconv c₀]
      exact hw2
    have hc₀ne : algebraMap BSD_SchaeferOL_Q
        (BSD_quadInt_Q a₀) c₀ ≠ 0 := by
      intro h
      have h1 : algebraMap BSD_SchaeferL_Q
          (AdjoinRoot (X ^ 2 - C a₀))
          (c₀ : BSD_SchaeferL_Q) = 0 := by
        have h2 : (algebraMap BSD_SchaeferOL_Q
            (BSD_quadInt_Q a₀) c₀).1 = 0 := by
          rw [h]; rfl
        exact h2
      have h2 : (c₀ : BSD_SchaeferL_Q) = 0 :=
        (RingHom.injective (algebraMap
          BSD_SchaeferL_Q
          (AdjoinRoot (X ^ 2 - C a₀))))
          (by rw [h1, map_zero])
      have h3 : a₀ * ((BSD_unitPartB_Q 𝔮 a :
          BSD_SchaeferL_Q)
            * ((BSD_uniformizer_Q 𝔮 :
              BSD_SchaeferOL_Q) : BSD_SchaeferL_Q)
              ^ (-k)) ^ 2 = 0 := by
        rw [hL, h2]
      have ha₀0 : a₀ ≠ 0 := Units.ne_zero _
      have h4 : ((BSD_unitPartB_Q 𝔮 a :
          BSD_SchaeferL_Q)
            * ((BSD_uniformizer_Q 𝔮 :
              BSD_SchaeferOL_Q) : BSD_SchaeferL_Q)
              ^ (-k)) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (mul_ne_zero hPB
          (zpow_ne_zero _ hPπ))
      exact h4 (by
        have := (mul_eq_zero.mp h3)
        rcases this with h | h
        · exact absurd h ha₀0
        · exact h)
    have hŵ2ne : ŵ ^ 2 ≠ 0 := by
      rw [hŵ2]; exact hc₀ne
    have hŵne : ŵ ≠ 0 :=
      (pow_ne_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp
        hŵ2ne
    exact ⟨ŵ, hŵ2, hŵne⟩
  -- zpow bookkeeping for the two square computations
  have he1 : ∀ k : ℤ,
      ((BSD_unitPartB_Q 𝔮 a : BSD_SchaeferL_Q)
          * ((BSD_uniformizer_Q 𝔮 : BSD_SchaeferOL_Q) :
            BSD_SchaeferL_Q) ^ (-k)) ^ 2
        = (BSD_unitPartB_Q 𝔮 a : BSD_SchaeferL_Q) ^ 2
          * ((BSD_uniformizer_Q 𝔮 : BSD_SchaeferOL_Q) :
            BSD_SchaeferL_Q) ^ (-(2 * k)) := by
    intro k
    have hexp : (-k) + (-k) = -(2 * k) := by ring
    rw [mul_pow,
      pow_two (a := ((BSD_uniformizer_Q 𝔮 :
        BSD_SchaeferOL_Q) : BSD_SchaeferL_Q) ^ (-k)),
      ← zpow_add₀ hPπ, hexp]
  have he3 : ∀ k : ℤ,
      ((BSD_uniformizer_Q 𝔮 : BSD_SchaeferOL_Q) :
          BSD_SchaeferL_Q) ^ (2 * k)
        * ((BSD_uniformizer_Q 𝔮 : BSD_SchaeferOL_Q) :
          BSD_SchaeferL_Q) ^ (-(2 * k)) = 1 := by
    intro k
    rw [← zpow_add₀ hPπ, add_neg_cancel, zpow_zero]
  have hLP : ∀ k : ℤ,
      BSD_valuationParity_Q (BSD_contractToL_Q 𝔮) a
        = 2 * k + 1 →
      a₀ * ((BSD_unitPartB_Q 𝔮 a : BSD_SchaeferL_Q)
          * ((BSD_uniformizer_Q 𝔮 : BSD_SchaeferOL_Q) :
            BSD_SchaeferL_Q) ^ (-k)) ^ 2
        = ((BSD_unitPartZ_Q 𝔮 a * BSD_unitPartB_Q 𝔮 a
          * BSD_uniformizer_Q 𝔮 : BSD_SchaeferOL_Q) :
          BSD_SchaeferL_Q) := by
    intro k hk
    have e2 : ((BSD_uniformizer_Q 𝔮 : BSD_SchaeferOL_Q) :
          BSD_SchaeferL_Q)
          ^ (BSD_valuationParity_Q
            (BSD_contractToL_Q 𝔮) a)
        = ((BSD_uniformizer_Q 𝔮 : BSD_SchaeferOL_Q) :
            BSD_SchaeferL_Q) ^ (2 * k)
          * ((BSD_uniformizer_Q 𝔮 : BSD_SchaeferOL_Q) :
            BSD_SchaeferL_Q) := by
      rw [hk, zpow_add₀ hPπ (2 * k) 1, zpow_one]
    have ha₀B' : a₀ * (BSD_unitPartB_Q 𝔮 a :
        BSD_SchaeferL_Q)
        = (BSD_unitPartZ_Q 𝔮 a : BSD_SchaeferL_Q)
          * (((BSD_uniformizer_Q 𝔮 : BSD_SchaeferOL_Q) :
              BSD_SchaeferL_Q) ^ (2 * k)
            * ((BSD_uniformizer_Q 𝔮 : BSD_SchaeferOL_Q) :
              BSD_SchaeferL_Q)) := by
      rw [ha₀B, e2]
    have step1 : a₀ * ((BSD_unitPartB_Q 𝔮 a :
          BSD_SchaeferL_Q) ^ 2
          * ((BSD_uniformizer_Q 𝔮 : BSD_SchaeferOL_Q) :
            BSD_SchaeferL_Q) ^ (-(2 * k)))
        = (a₀ * (BSD_unitPartB_Q 𝔮 a :
            BSD_SchaeferL_Q))
          * ((BSD_unitPartB_Q 𝔮 a : BSD_SchaeferL_Q)
            * ((BSD_uniformizer_Q 𝔮 : BSD_SchaeferOL_Q) :
              BSD_SchaeferL_Q) ^ (-(2 * k))) := by ring
    have step2 : ((BSD_unitPartZ_Q 𝔮 a :
          BSD_SchaeferL_Q)
          * (((BSD_uniformizer_Q 𝔮 : BSD_SchaeferOL_Q) :
              BSD_SchaeferL_Q) ^ (2 * k)
            * ((BSD_uniformizer_Q 𝔮 : BSD_SchaeferOL_Q) :
              BSD_SchaeferL_Q)))
        * ((BSD_unitPartB_Q 𝔮 a : BSD_SchaeferL_Q)
          * ((BSD_uniformizer_Q 𝔮 : BSD_SchaeferOL_Q) :
            BSD_SchaeferL_Q) ^ (-(2 * k)))
        = ((BSD_unitPartZ_Q 𝔮 a : BSD_SchaeferL_Q)
          * (BSD_unitPartB_Q 𝔮 a : BSD_SchaeferL_Q)
          * ((BSD_uniformizer_Q 𝔮 : BSD_SchaeferOL_Q) :
            BSD_SchaeferL_Q))
          * (((BSD_uniformizer_Q 𝔮 : BSD_SchaeferOL_Q) :
              BSD_SchaeferL_Q) ^ (2 * k)
            * ((BSD_uniformizer_Q 𝔮 : BSD_SchaeferOL_Q) :
              BSD_SchaeferL_Q) ^ (-(2 * k))) := by ring
    have hcast : ((BSD_unitPartZ_Q 𝔮 a
          * BSD_unitPartB_Q 𝔮 a * BSD_uniformizer_Q 𝔮 :
          BSD_SchaeferOL_Q) : BSD_SchaeferL_Q)
        = (BSD_unitPartZ_Q 𝔮 a : BSD_SchaeferL_Q)
          * (BSD_unitPartB_Q 𝔮 a : BSD_SchaeferL_Q)
          * ((BSD_uniformizer_Q 𝔮 : BSD_SchaeferOL_Q) :
            BSD_SchaeferL_Q) := by
      first
      | rfl
      | (push_cast; ring)
    rw [he1, step1, ha₀B', step2, he3, mul_one, hcast]
  have hLU : ∀ k : ℤ,
      BSD_valuationParity_Q (BSD_contractToL_Q 𝔮) a
        = k + k →
      a₀ * ((BSD_unitPartB_Q 𝔮 a : BSD_SchaeferL_Q)
          * ((BSD_uniformizer_Q 𝔮 : BSD_SchaeferOL_Q) :
            BSD_SchaeferL_Q) ^ (-k)) ^ 2
        = ((BSD_unitPartZ_Q 𝔮 a * BSD_unitPartB_Q 𝔮 a :
          BSD_SchaeferOL_Q) : BSD_SchaeferL_Q) := by
    intro k hk
    have e2 : ((BSD_uniformizer_Q 𝔮 : BSD_SchaeferOL_Q) :
          BSD_SchaeferL_Q)
          ^ (BSD_valuationParity_Q
            (BSD_contractToL_Q 𝔮) a)
        = ((BSD_uniformizer_Q 𝔮 : BSD_SchaeferOL_Q) :
            BSD_SchaeferL_Q) ^ (2 * k) := by
      rw [hk]
      congr 1
      ring
    have ha₀B' : a₀ * (BSD_unitPartB_Q 𝔮 a :
        BSD_SchaeferL_Q)
        = (BSD_unitPartZ_Q 𝔮 a : BSD_SchaeferL_Q)
          * ((BSD_uniformizer_Q 𝔮 : BSD_SchaeferOL_Q) :
            BSD_SchaeferL_Q) ^ (2 * k) := by
      rw [ha₀B, e2]
    have step1 : a₀ * ((BSD_unitPartB_Q 𝔮 a :
          BSD_SchaeferL_Q) ^ 2
          * ((BSD_uniformizer_Q 𝔮 : BSD_SchaeferOL_Q) :
            BSD_SchaeferL_Q) ^ (-(2 * k)))
        = (a₀ * (BSD_unitPartB_Q 𝔮 a :
            BSD_SchaeferL_Q))
          * ((BSD_unitPartB_Q 𝔮 a : BSD_SchaeferL_Q)
            * ((BSD_uniformizer_Q 𝔮 : BSD_SchaeferOL_Q) :
              BSD_SchaeferL_Q) ^ (-(2 * k))) := by ring
    have step2 : ((BSD_unitPartZ_Q 𝔮 a :
          BSD_SchaeferL_Q)
          * ((BSD_uniformizer_Q 𝔮 : BSD_SchaeferOL_Q) :
            BSD_SchaeferL_Q) ^ (2 * k))
        * ((BSD_unitPartB_Q 𝔮 a : BSD_SchaeferL_Q)
          * ((BSD_uniformizer_Q 𝔮 : BSD_SchaeferOL_Q) :
            BSD_SchaeferL_Q) ^ (-(2 * k)))
        = ((BSD_unitPartZ_Q 𝔮 a : BSD_SchaeferL_Q)
          * (BSD_unitPartB_Q 𝔮 a : BSD_SchaeferL_Q))
          * (((BSD_uniformizer_Q 𝔮 : BSD_SchaeferOL_Q) :
              BSD_SchaeferL_Q) ^ (2 * k)
            * ((BSD_uniformizer_Q 𝔮 : BSD_SchaeferOL_Q) :
              BSD_SchaeferL_Q) ^ (-(2 * k))) := by ring
    have hcast : ((BSD_unitPartZ_Q 𝔮 a
          * BSD_unitPartB_Q 𝔮 a : BSD_SchaeferOL_Q) :
          BSD_SchaeferL_Q)
        = (BSD_unitPartZ_Q 𝔮 a : BSD_SchaeferL_Q)
          * (BSD_unitPartB_Q 𝔮 a : BSD_SchaeferL_Q) := by
      first
      | rfl
      | (push_cast; ring)
    rw [he1, step1, ha₀B', step2, he3, mul_one, hcast]
  have hAne : ∀ c : BSD_SchaeferOL_Q, c ≠ 0 →
      algebraMap BSD_SchaeferOL_Q (BSD_quadInt_Q a₀) c
        ≠ 0 := by
    intro c hc h
    have h1 : algebraMap BSD_SchaeferL_Q
        (AdjoinRoot (X ^ 2 - C a₀))
        (c : BSD_SchaeferL_Q) = 0 := by
      have h2 : (algebraMap BSD_SchaeferOL_Q
          (BSD_quadInt_Q a₀) c).1 = 0 := by
        rw [h]; rfl
      exact h2
    have h3 : (c : BSD_SchaeferL_Q) = 0 :=
      (RingHom.injective (algebraMap BSD_SchaeferL_Q
        (AdjoinRoot (X ^ 2 - C a₀))))
        (by rw [h1, map_zero])
    exact hc (Subtype.ext h3)
  -- Case P: odd valuation parity forces `e(𝔓') ≥ 2`
  have htermP : ¬ Even (BSD_valuationParity_Q
        (BSD_contractToL_Q 𝔮) a) →
      2 ≤ 𝔓'h.1.ramificationIdx BSD_SchaeferOL_Q
        * 𝔓'h.1.inertiaDeg BSD_SchaeferOL_Q := by
    intro hparodd
    obtain ⟨k, hk⟩ : Odd (BSD_valuationParity_Q
        (BSD_contractToL_Q 𝔮) a) := by
      have h1 : (BSD_valuationParity_Q
          (BSD_contractToL_Q 𝔮) a) % 2 = 1 :=
        Int.not_even_iff.mp hparodd
      refine ⟨(BSD_valuationParity_Q
        (BSD_contractToL_Q 𝔮) a) / 2, ?_⟩
      omega
    obtain ⟨ŵ, hŵ2, hŵne⟩ := hŵgen k
      (BSD_unitPartZ_Q 𝔮 a * BSD_unitPartB_Q 𝔮 a
        * BSD_uniformizer_Q 𝔮) (hLP k hk)
    have hŵmem : ŵ ∈ 𝔓' := by
      have hsq : ŵ * ŵ ∈ 𝔓' := by
        have h1 : ŵ * ŵ
            = algebraMap BSD_SchaeferOL_Q
              (BSD_quadInt_Q a₀) (BSD_uniformizer_Q 𝔮)
              * algebraMap BSD_SchaeferOL_Q
                (BSD_quadInt_Q a₀)
                (BSD_unitPartZ_Q 𝔮 a
                  * BSD_unitPartB_Q 𝔮 a) := by
          rw [← map_mul, ← pow_two, hŵ2]
          congr 1
          ring
        rw [h1]
        exact Ideal.mul_mem_right _ 𝔓' hAπmem
      rcases h𝔓'prime.mem_or_mem hsq with h | h
      · exact h
      · exact h
    have hAZmem : algebraMap BSD_SchaeferOL_Q
        (BSD_quadInt_Q a₀) (BSD_unitPartZ_Q 𝔮 a)
        ∉ 𝔓' := by
      intro h
      have h2 : BSD_unitPartZ_Q 𝔮 a
          ∈ Ideal.comap (algebraMap BSD_SchaeferOL_Q
            (BSD_quadInt_Q a₀)) 𝔓' := h
      rw [h𝔓'under] at h2
      exact hz𝔭 h2
    have hABmem : algebraMap BSD_SchaeferOL_Q
        (BSD_quadInt_Q a₀) (BSD_unitPartB_Q 𝔮 a)
        ∉ 𝔓' := by
      intro h
      have h2 : BSD_unitPartB_Q 𝔮 a
          ∈ Ideal.comap (algebraMap BSD_SchaeferOL_Q
            (BSD_quadInt_Q a₀)) 𝔓' := h
      rw [h𝔓'under] at h2
      exact hb𝔭 h2
    have hfactAZ : factorization (Ideal.span
        {algebraMap BSD_SchaeferOL_Q
          (BSD_quadInt_Q a₀)
          (BSD_unitPartZ_Q 𝔮 a)}) 𝔓' = 0 :=
      factorization_span_singleton_eq_zero_of_not_mem
        h𝔓'Prime h𝔓'bot hAZmem
    have hfactAB : factorization (Ideal.span
        {algebraMap BSD_SchaeferOL_Q
          (BSD_quadInt_Q a₀)
          (BSD_unitPartB_Q 𝔮 a)}) 𝔓' = 0 :=
      factorization_span_singleton_eq_zero_of_not_mem
        h𝔓'Prime h𝔓'bot hABmem
    have hfactŵ : 1 ≤ factorization
        (Ideal.span {ŵ}) 𝔓' := by
      have hspan0 : Ideal.span {ŵ} ≠ ⊥ :=
        fun h => hŵne (Ideal.span_singleton_eq_bot.mp h)
      rw [le_factorization_of_prime_iff h𝔓'Prime
        hspan0, pow_one]
      exact Ideal.dvd_iff_le.mpr
        ((Ideal.span_singleton_le_iff_mem 𝔓').mpr hŵmem)
    have hprod : factorization (Ideal.span {algebraMap BSD_SchaeferOL_Q (BSD_quadInt_Q a₀) (BSD_unitPartZ_Q 𝔮 a * BSD_unitPartB_Q 𝔮 a * BSD_uniformizer_Q 𝔮)}) 𝔓'
        = factorization (Ideal.span {algebraMap BSD_SchaeferOL_Q (BSD_quadInt_Q a₀) (BSD_uniformizer_Q 𝔮)}) 𝔓' := by
      have e1 : Ideal.span {algebraMap BSD_SchaeferOL_Q (BSD_quadInt_Q a₀) (BSD_unitPartZ_Q 𝔮 a * BSD_unitPartB_Q 𝔮 a * BSD_uniformizer_Q 𝔮)}
          = (Ideal.span {algebraMap BSD_SchaeferOL_Q (BSD_quadInt_Q a₀) (BSD_unitPartZ_Q 𝔮 a)} * Ideal.span {algebraMap BSD_SchaeferOL_Q (BSD_quadInt_Q a₀) (BSD_unitPartB_Q 𝔮 a)}) * Ideal.span {algebraMap BSD_SchaeferOL_Q (BSD_quadInt_Q a₀) (BSD_uniformizer_Q 𝔮)} := by
        rw [map_mul, map_mul,
          Ideal.span_singleton_mul_span_singleton,
          Ideal.span_singleton_mul_span_singleton]
      have hne1 : (Ideal.span {algebraMap BSD_SchaeferOL_Q (BSD_quadInt_Q a₀) (BSD_unitPartZ_Q 𝔮 a)} * Ideal.span {algebraMap BSD_SchaeferOL_Q (BSD_quadInt_Q a₀) (BSD_unitPartB_Q 𝔮 a)}) ≠ 0 := by
        rw [Ideal.span_singleton_mul_span_singleton]
        intro h
        exact mul_ne_zero (hAne _ hz0) (hAne _ hb0)
          (Ideal.span_singleton_eq_bot.mp h)
      have hne2 : Ideal.span {algebraMap BSD_SchaeferOL_Q (BSD_quadInt_Q a₀) (BSD_uniformizer_Q 𝔮)} ≠ 0 :=
        fun h => hAπne
          (Ideal.span_singleton_eq_bot.mp h)
      have hne3 : Ideal.span {algebraMap BSD_SchaeferOL_Q (BSD_quadInt_Q a₀) (BSD_unitPartZ_Q 𝔮 a)} ≠ 0 :=
        fun h => hAne _ hz0
          (Ideal.span_singleton_eq_bot.mp h)
      have hne4 : Ideal.span {algebraMap BSD_SchaeferOL_Q (BSD_quadInt_Q a₀) (BSD_unitPartB_Q 𝔮 a)} ≠ 0 :=
        fun h => hAne _ hb0
          (Ideal.span_singleton_eq_bot.mp h)
      rw [e1, factorization_mul hne1 hne2,
        factorization_mul hne3 hne4, Finsupp.add_apply,
        Finsupp.add_apply, hfactAZ, hfactAB, zero_add,
        zero_add]
    have hfactŵ2 : factorization
        (Ideal.span {ŵ ^ 2}) 𝔓'
        = 2 * factorization (Ideal.span {ŵ}) 𝔓' := by
      rw [← Ideal.span_singleton_pow, factorization_pow,
        Finsupp.smul_apply, smul_eq_mul]
    have hfactAπ : factorization (Ideal.span
        {algebraMap BSD_SchaeferOL_Q
          (BSD_quadInt_Q a₀)
          (BSD_uniformizer_Q 𝔮)}) 𝔓'
        = 2 * factorization (Ideal.span {ŵ}) 𝔓' := by
      rw [← hfactŵ2, hŵ2]
      exact hprod.symm
    have hem1 : emultiplicity (BSD_contractToL_Q 𝔮)
        (Ideal.span {BSD_uniformizer_Q 𝔮}) = 1 := by
      have hspan0 : Ideal.span {BSD_uniformizer_Q 𝔮}
          ≠ ⊥ :=
        fun h => BSD_uniformizer_ne_zero_Q 𝔮
          (Ideal.span_singleton_eq_bot.mp h)
      have hfm : FiniteMultiplicity
          (BSD_contractToL_Q 𝔮)
          (Ideal.span {BSD_uniformizer_Q 𝔮}) :=
        Ideal.finiteMultiplicity
          (fun h => h𝔭Prime.2.1
            (Ideal.isUnit_iff.mpr h)) hspan0
      rw [hfm.emultiplicity_eq_multiplicity,
        ← factorization_eq_multiplicity_of_prime
          h𝔭Prime hspan0,
        BSD_uniformizer_factorization_Q, Nat.cast_one]
    have hemAπ : emultiplicity 𝔓' (Ideal.span
        {algebraMap BSD_SchaeferOL_Q
          (BSD_quadInt_Q a₀)
          (BSD_uniformizer_Q 𝔮)})
        = ((2 * factorization (Ideal.span {ŵ}) 𝔓' : ℕ) :
          ℕ∞) := by
      have hspan0 : Ideal.span {algebraMap BSD_SchaeferOL_Q (BSD_quadInt_Q a₀) (BSD_uniformizer_Q 𝔮)} ≠ ⊥ :=
        fun h => hAπne
          (Ideal.span_singleton_eq_bot.mp h)
      have hfm : FiniteMultiplicity 𝔓'
          (Ideal.span {algebraMap BSD_SchaeferOL_Q (BSD_quadInt_Q a₀) (BSD_uniformizer_Q 𝔮)}) :=
        Ideal.finiteMultiplicity h𝔓'top hspan0
      rw [hfm.emultiplicity_eq_multiplicity,
        ← factorization_eq_multiplicity_of_prime
          h𝔓'Prime hspan0, hfactAπ]
    have hmapspan : Ideal.map (algebraMap BSD_SchaeferOL_Q (BSD_quadInt_Q a₀)) (Ideal.span {BSD_uniformizer_Q 𝔮})
        = Ideal.span {algebraMap BSD_SchaeferOL_Q (BSD_quadInt_Q a₀) (BSD_uniformizer_Q 𝔮)} := by
      rw [Ideal.map_span, Set.image_singleton]
    have heq : ((𝔓'.ramificationIdx
        BSD_SchaeferOL_Q : ℕ) : ℕ∞)
        = ((2 * factorization (Ideal.span {ŵ}) 𝔓' : ℕ) :
          ℕ∞) := by
      have hspan0 : Ideal.span {BSD_uniformizer_Q 𝔮}
          ≠ ⊥ :=
        fun h => BSD_uniformizer_ne_zero_Q 𝔮
          (Ideal.span_singleton_eq_bot.mp h)
      have h1 := Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul
        (I := Ideal.span {BSD_uniformizer_Q 𝔮})
        hspan0 h𝔭irr h𝔓'irr h𝔓'bot
      rw [hmapspan, hem1, mul_one] at h1
      rw [hemAπ] at h1
      have h2 : (BSD_contractToL_Q 𝔮).ramificationIdx'
          𝔓' = 𝔓'.ramificationIdx BSD_SchaeferOL_Q :=
        Ideal.ramificationIdx'_eq_ramificationIdx
          (BSD_contractToL_Q 𝔮) 𝔓' h𝔭bot
      rw [h2] at h1
      exact h1.symm
    have he2 : 𝔓'.ramificationIdx BSD_SchaeferOL_Q
        = 2 * factorization (Ideal.span {ŵ}) 𝔓' := by
      exact_mod_cast heq
    show 2 ≤ 𝔓'.ramificationIdx BSD_SchaeferOL_Q
      * 𝔓'.inertiaDeg BSD_SchaeferOL_Q
    have hf1 : 0 < 𝔓'.inertiaDeg BSD_SchaeferOL_Q :=
      Ideal.inertiaDeg_pos 𝔓' _
    rw [he2]
    have h6 := Nat.mul_le_mul
      (Nat.mul_le_mul (le_refl 2) hfactŵ) hf1
    simpa using h6
  -- Case U: a nonsquare unit part forces `f(𝔓') ≥ 2`
  have htermU : Even (BSD_valuationParity_Q
        (BSD_contractToL_Q 𝔮) a) →
      ¬ IsSquare (BSD_unitPart_Q 𝔮 a) →
      2 ≤ 𝔓'h.1.ramificationIdx BSD_SchaeferOL_Q
        * 𝔓'h.1.inertiaDeg BSD_SchaeferOL_Q := by
    intro hpar hunitnsq
    obtain ⟨k, hk⟩ := hpar
    obtain ⟨ŵ, hŵ2, hŵne⟩ := hŵgen k
      (BSD_unitPartZ_Q 𝔮 a * BSD_unitPartB_Q 𝔮 a)
      (hLU k hk)
    haveI : 𝔓'.IsMaximal :=
      Ideal.isMaximal_of_isPrime_of_ne_bot 𝔓' h𝔓'bot
    haveI : Field (BSD_quadInt_Q a₀ ⧸ 𝔓') :=
      Ideal.Quotient.field 𝔓'
    haveI : Finite (BSD_SchaeferOL_Q
        ⧸ BSD_contractToL_Q 𝔮) :=
      Ideal.finiteQuotientOfFreeOfNeBot _ h𝔭bot
    haveI : Finite (BSD_quadInt_Q a₀ ⧸ 𝔓') :=
      Ideal.finiteQuotientOfFreeOfNeBot _ h𝔓'bot
    set ψ : (BSD_SchaeferOL_Q ⧸ BSD_contractToL_Q 𝔮)
        →+* (BSD_quadInt_Q a₀ ⧸ 𝔓') :=
      Ideal.Quotient.lift (BSD_contractToL_Q 𝔮)
        ((Ideal.Quotient.mk 𝔓').comp
          (algebraMap BSD_SchaeferOL_Q
            (BSD_quadInt_Q a₀)))
        (by
          intro x hx
          rw [RingHom.comp_apply,
            Ideal.Quotient.eq_zero_iff_mem,
            ← Ideal.mem_comap, h𝔓'under]
          exact hx) with hψdef
    have hψinj : Function.Injective ψ :=
      RingHom.injective ψ
    have hψmk : ∀ x : BSD_SchaeferOL_Q,
        ψ (Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) x)
          = Ideal.Quotient.mk 𝔓'
            (algebraMap BSD_SchaeferOL_Q
              (BSD_quadInt_Q a₀) x) := by
      intro x
      rw [hψdef, Ideal.Quotient.lift_mk]
      rfl
    have hmkB : Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
        (BSD_unitPartB_Q 𝔮 a) ≠ 0 := by
      rw [Ne, Ideal.Quotient.eq_zero_iff_mem]; exact hb𝔭
    have hresŵ : Ideal.Quotient.mk 𝔓' ŵ
        ∉ Set.range ψ := by
      rintro ⟨t, ht⟩
      apply hunitnsq
      have hup : (BSD_unitPart_Q 𝔮 a)
          * (Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
            (BSD_unitPartB_Q 𝔮 a)) ^ 2
          = Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
            (BSD_unitPartZ_Q 𝔮 a
              * BSD_unitPartB_Q 𝔮 a) := by
        show (Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
            (BSD_unitPartZ_Q 𝔮 a)
            / Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
              (BSD_unitPartB_Q 𝔮 a))
          * (Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
            (BSD_unitPartB_Q 𝔮 a)) ^ 2 = _
        rw [map_mul]
        field_simp [hmkB]
      have h2 : (Ideal.Quotient.mk 𝔓' ŵ) ^ 2
          = ψ ((BSD_unitPart_Q 𝔮 a)
            * (Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
              (BSD_unitPartB_Q 𝔮 a)) ^ 2) := by
        rw [hup, hψmk, ← hŵ2, map_pow]
      have hsq1 : ψ (t ^ 2)
          = ψ ((BSD_unitPart_Q 𝔮 a)
            * (Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
              (BSD_unitPartB_Q 𝔮 a)) ^ 2) := by
        rw [map_pow, ht]
        exact h2
      have hteq : t ^ 2 = (BSD_unitPart_Q 𝔮 a)
          * (Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
            (BSD_unitPartB_Q 𝔮 a)) ^ 2 := hψinj hsq1
      refine ⟨t / Ideal.Quotient.mk
        (BSD_contractToL_Q 𝔮)
        (BSD_unitPartB_Q 𝔮 a), ?_⟩
      rw [div_mul_div_comm, ← pow_two, ← pow_two,
        eq_div_iff (pow_ne_zero 2 hmkB)]
      exact hteq.symm
    have hcardψ : Nat.card (BSD_SchaeferOL_Q
        ⧸ BSD_contractToL_Q 𝔮)
        = Nat.card ↥(Set.range ψ) :=
      Nat.card_congr (Equiv.ofInjective ψ hψinj)
    have hcardgt : Nat.card (BSD_SchaeferOL_Q
        ⧸ BSD_contractToL_Q 𝔮)
        < Nat.card (BSD_quadInt_Q a₀ ⧸ 𝔓') := by
      have h1 : Nat.card (BSD_quadInt_Q a₀ ⧸ 𝔓')
          = Nat.card ↥(Set.range ψ)
            + Nat.card ↥(Set.range ψ)ᶜ := by
        classical
        rw [← Nat.card_sum]
        exact Nat.card_congr
          (Equiv.sumCompl (· ∈ Set.range ψ)).symm
      have h2 : 0 < Nat.card ↥(Set.range ψ)ᶜ := by
        haveI : Fintype ↥(Set.range ψ)ᶜ :=
          Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_pos_iff.mpr
          ⟨⟨Ideal.Quotient.mk 𝔓' ŵ, hresŵ⟩⟩
      rw [h1, ← hcardψ]
      exact Nat.lt_add_of_pos_right h2
    have hf2 : 2 ≤ 𝔓'.inertiaDeg BSD_SchaeferOL_Q := by
      have hcq : Submodule.cardQuot
          (BSD_contractToL_Q 𝔮)
          ^ 𝔓'.inertiaDeg BSD_SchaeferOL_Q
          = Submodule.cardQuot 𝔓' :=
        Ideal.cardQuot_pow_inertiaDeg _ _
      have hcq1 : Submodule.cardQuot
          (BSD_contractToL_Q 𝔮)
          = Nat.card (BSD_SchaeferOL_Q
            ⧸ BSD_contractToL_Q 𝔮) := rfl
      have hcq2 : Submodule.cardQuot 𝔓'
          = Nat.card (BSD_quadInt_Q a₀ ⧸ 𝔓') := rfl
      have hfpos : 0 < 𝔓'.inertiaDeg
          BSD_SchaeferOL_Q := Ideal.inertiaDeg_pos 𝔓' _
      by_contra h
      have hf1 : 𝔓'.inertiaDeg BSD_SchaeferOL_Q
          = 1 := by omega
      rw [hf1, pow_one, hcq1, hcq2] at hcq
      exact absurd hcq (ne_of_lt hcardgt)
    show 2 ≤ 𝔓'.ramificationIdx BSD_SchaeferOL_Q
      * 𝔓'.inertiaDeg BSD_SchaeferOL_Q
    have he1' : 0 < 𝔓'.ramificationIdx
        BSD_SchaeferOL_Q :=
      Ideal.ramificationIdx_pos_of_isDedekindDomain 𝔓'
        hmapne
    have h6 := Nat.mul_le_mul he1' hf2
    simpa using h6
  -- `𝔓'` alone consumes the whole `e · f` budget
  have h𝔓'term : 2 ≤ 𝔓'h.1.ramificationIdx
      BSD_SchaeferOL_Q
      * 𝔓'h.1.inertiaDeg BSD_SchaeferOL_Q := by
    by_cases hpar : Even (BSD_valuationParity_Q
        (BSD_contractToL_Q 𝔮) a)
    · apply htermU hpar
      intro hs
      exact hres ⟨hpar, hs⟩
    · exact htermP hpar
  have hsingleton : ∀ q : (BSD_contractToL_Q 𝔮).primesOver
        (BSD_quadInt_Q a₀), q = 𝔓'h := by
    intro q
    by_contra hq
    have hle : 𝔓'h.1.ramificationIdx BSD_SchaeferOL_Q
          * 𝔓'h.1.inertiaDeg BSD_SchaeferOL_Q
        + q.1.ramificationIdx BSD_SchaeferOL_Q
          * q.1.inertiaDeg BSD_SchaeferOL_Q ≤ 2 := by
      have hsub : Finset.sum ({𝔓'h, q} : Finset
          ((BSD_contractToL_Q 𝔮).primesOver
            (BSD_quadInt_Q a₀)))
          (fun r => r.1.ramificationIdx
            BSD_SchaeferOL_Q
            * r.1.inertiaDeg BSD_SchaeferOL_Q)
        ≤ ∑ r : (BSD_contractToL_Q 𝔮).primesOver
            (BSD_quadInt_Q a₀),
            r.1.ramificationIdx BSD_SchaeferOL_Q
              * r.1.inertiaDeg BSD_SchaeferOL_Q :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _)
          (fun r _ _ => Nat.zero_le _)
      rw [hsum] at hsub
      rwa [Finset.sum_pair (Ne.symm hq)] at hsub
    have hq1 := hterm1 q
    omega
  have hstab : τB𝔓'h = 𝔓'h := hsingleton τB𝔓'h
  have hτB𝔓' : Ideal.map (τB : BSD_quadInt_Q a₀ →+*
      BSD_quadInt_Q a₀) 𝔓' = 𝔓' := by
    have h := congrArg Subtype.val hstab
    exact h
  -- the lifted conjugation on `E = embE.fieldRange`
  set E : IntermediateField ℚ BSD_KbarQ :=
    (BSD_quadEmb_Q a₀).fieldRange with hEdef
  set ΦE : AdjoinRoot (X ^ 2 - C a₀) ≃ₐ[ℚ] E :=
    AlgEquiv.ofInjective (BSD_quadEmb_Q a₀)
      (BSD_quadEmb_Q a₀).injective with hΦEdef
  have hΦEval : ∀ y : AdjoinRoot (X ^ 2 - C a₀),
      (ΦE y).1 = BSD_quadEmb_Q a₀ y := fun y => rfl
  have hFE : BSD_Lfield_Q ≤ E := by
    intro x hx
    obtain ⟨w, hw⟩ : ∃ w : BSD_SchaeferL_Q,
        BSD_schaeferEmb0_Q w = x := by
      have h2 : BSD_LfieldEquiv_Q
          (BSD_LfieldEquiv_Q.symm ⟨x, hx⟩) = ⟨x, hx⟩ :=
        AlgEquiv.apply_symm_apply _ _
      have h3 : (BSD_LfieldEquiv_Q
          (BSD_LfieldEquiv_Q.symm ⟨x, hx⟩)).1 = x := by
        rw [h2]
      exact ⟨BSD_LfieldEquiv_Q.symm ⟨x, hx⟩, h3⟩
    rw [← hw]
    show BSD_schaeferEmb0_Q w
      ∈ (BSD_quadEmb_Q a₀).fieldRange
    rw [AlgHom.mem_fieldRange]
    exact ⟨algebraMap BSD_SchaeferL_Q
      (AdjoinRoot (X ^ 2 - C a₀)) w,
      BSD_quadEmb_Q_of a₀ w⟩
  set τHom : ↥E →ₐ[ℚ] ↥E :=
    ΦE.toAlgHom.comp
      (((BSD_quadConj_Q a₀).toAlgHom.restrictScalars
        ℚ).comp ΦE.symm.toAlgHom) with hτHomdef
  have hinv : τHom.comp τHom
      = AlgHom.id ℚ ↥E := by
    apply AlgHom.ext
    intro z
    have e1 : τHom (τHom z) = ΦE (BSD_quadConj_Q a₀
        (BSD_quadConj_Q a₀ (ΦE.symm z))) := by
      show ΦE (BSD_quadConj_Q a₀ (ΦE.symm
        (ΦE (BSD_quadConj_Q a₀ (ΦE.symm z)))))
        = ΦE (BSD_quadConj_Q a₀
          (BSD_quadConj_Q a₀ (ΦE.symm z)))
      rw [AlgEquiv.symm_apply_apply]
    show τHom (τHom z) = (AlgHom.id ℚ ↥E) z
    rw [e1, BSD_quadConj_Q_involutive a₀ _,
      AlgEquiv.apply_symm_apply, AlgHom.id_apply]
  set τE : E ≃ₐ[ℚ] E :=
    AlgEquiv.ofAlgHom τHom τHom hinv hinv with hτEdef
  have hτEval : ∀ y : AdjoinRoot (X ^ 2 - C a₀),
      (τE (ΦE y)).1
        = BSD_quadEmb_Q a₀ (BSD_quadConj_Q a₀ y) := by
    intro y
    have h1 : τE (ΦE y)
        = ΦE (BSD_quadConj_Q a₀ y) := by
      rw [hτEdef, AlgEquiv.ofAlgHom_apply]
      show ΦE (BSD_quadConj_Q a₀ (ΦE.symm (ΦE y)))
        = ΦE (BSD_quadConj_Q a₀ y)
      rw [AlgEquiv.symm_apply_apply]
    rw [h1, hΦEval]
  have hτF : ∀ a : ↥BSD_Lfield_Q,
      τE ⟨a.1, hFE a.2⟩ = ⟨a.1, hFE a.2⟩ := by
    intro a
    have hw : BSD_schaeferEmb0_Q
        (BSD_LfieldEquiv_Q.symm a) = a.1 := by
      have h2 := AlgEquiv.apply_symm_apply
        BSD_LfieldEquiv_Q a
      have h3 : (BSD_LfieldEquiv_Q
          (BSD_LfieldEquiv_Q.symm a)).1 = a.1 := by
        rw [h2]
      exact h3
    have hΦ : ΦE (algebraMap BSD_SchaeferL_Q
        (AdjoinRoot (X ^ 2 - C a₀))
        (BSD_LfieldEquiv_Q.symm a))
        = ⟨a.1, hFE a.2⟩ := by
      apply Subtype.ext
      rw [hΦEval, BSD_quadEmb_Q_of, hw]
    have h4 : τE ⟨a.1, hFE a.2⟩
        = ΦE (BSD_quadConj_Q a₀
          (algebraMap BSD_SchaeferL_Q
            (AdjoinRoot (X ^ 2 - C a₀))
            (BSD_LfieldEquiv_Q.symm a))) := by
      rw [← hΦ]
      apply Subtype.ext
      rw [hτEval, hΦEval]
    rw [h4, AlgEquiv.commutes, hΦ]
  have hτŝ : τE (ΦE (AdjoinRoot.root
      (X ^ 2 - C a₀)))
      = -ΦE (AdjoinRoot.root (X ^ 2 - C a₀)) := by
    apply Subtype.ext
    show (τE (ΦE (AdjoinRoot.root
        (X ^ 2 - C a₀)))).1
      = -((ΦE (AdjoinRoot.root (X ^ 2 - C a₀))).1)
    rw [hτEval, BSD_quadConj_Q_root, map_neg, hΦEval]
  have hτstab : ∀ (x : BSD_IntClosureQ) (hx : x.1 ∈ E),
      BSD_intClosureAvatar_Q E τE x hx ∈ 𝔮.1
        ↔ x ∈ 𝔮.1 := by
    intro x hx
    have hval : BSD_quadEmb_Q a₀
        (ΦE.symm ⟨x.1, hx⟩) = x.1 := by
      have h1 : (ΦE (ΦE.symm ⟨x.1, hx⟩)).1
          = (⟨x.1, hx⟩ : E).1 := by
        rw [AlgEquiv.apply_symm_apply]
      rwa [hΦEval] at h1
    have hint : IsIntegral ℤ (ΦE.symm ⟨x.1, hx⟩) := by
      have hx2 : IsIntegral ℤ (BSD_quadEmb_Q a₀
          (ΦE.symm ⟨x.1, hx⟩)) := hval.symm ▸ x.2
      exact (isIntegral_algHom_iff
        ((BSD_quadEmb_Q a₀).restrictScalars ℤ)
        (fun u v h =>
          (BSD_quadEmb_Q a₀).injective h)).mp hx2
    set ŵx : BSD_quadInt_Q a₀ :=
      ⟨ΦE.symm ⟨x.1, hx⟩, hint⟩ with hŵxdef
    have hŵx : ΦB ŵx = x := by
      apply Subtype.ext
      show BSD_quadEmb_Q a₀ (ΦE.symm ⟨x.1, hx⟩) = x.1
      exact hval
    have hav : BSD_intClosureAvatar_Q E τE x hx
        = ΦB (τB ŵx) := by
      apply Subtype.ext
      rw [BSD_intClosureAvatar_Q_val]
      have h1 : τE ⟨x.1, hx⟩
          = ΦE (BSD_quadConj_Q a₀
            (ΦE.symm ⟨x.1, hx⟩)) := by
        conv_lhs => rw [← AlgEquiv.apply_symm_apply
          ΦE ⟨x.1, hx⟩]
        apply Subtype.ext
        rw [hτEval, hΦEval]
      rw [h1, hΦEval, hΦBval, hτBdef,
        BSD_quadConjInt_Q_val, hŵxdef]
    rw [hav]
    constructor
    · intro h
      have h1 : τB ŵx ∈ 𝔓' := h
      have h2 : ŵx ∈ Ideal.map
          (τB : BSD_quadInt_Q a₀ →+* BSD_quadInt_Q a₀)
          𝔓' := by
        have h3 : (τB : BSD_quadInt_Q a₀ →+*
            BSD_quadInt_Q a₀) (τB ŵx)
            ∈ Ideal.map
              (τB : BSD_quadInt_Q a₀ →+*
                BSD_quadInt_Q a₀) 𝔓' :=
          Ideal.mem_map_of_mem _ h1
        have h4 : (τB : BSD_quadInt_Q a₀ →+*
            BSD_quadInt_Q a₀) (τB ŵx) = ŵx := by
          apply Subtype.ext
          show BSD_quadConj_Q a₀ (τB ŵx).1 = ŵx.1
          rw [BSD_quadConjInt_Q_val,
            BSD_quadConj_Q_involutive]
        rwa [h4] at h3
      rw [hτB𝔓'] at h2
      have h5 : ΦB ŵx ∈ 𝔮.1 := h2
      rwa [hŵx] at h5
    · intro h
      have h1 : ŵx ∈ 𝔓' := by
        have h5 : ΦB ŵx ∈ 𝔮.1 := by
          rw [hŵx]; exact h
        exact h5
      have h2 : τB ŵx ∈ Ideal.map
          (τB : BSD_quadInt_Q a₀ →+*
            BSD_quadInt_Q a₀) 𝔓' :=
        Ideal.mem_map_of_mem _ h1
      rw [hτB𝔓'] at h2
      exact h2
  obtain ⟨σ, hσ, hσE⟩ := BSD_lift_decomp_Q
    BSD_Lfield_Q E hFE 𝔮 τE hτF hτstab
  refine ⟨σ, hσ, ?_⟩
  have hs : BSD_sqrt_Q (BSD_schaeferEmb0_Q a₀)
      = (ΦE (AdjoinRoot.root (X ^ 2 - C a₀))).1 := by
    rw [hΦEval, BSD_quadEmb_Q_root]
  rw [hs, hσE]
  exact congrArg Subtype.val hτŝ

/-- If the class representative is a square in `L`, the
    chosen square root of `ι₀ ã₀` lies in the embedded
    field `L` (it is `±ι₀ t` for a square root `t` of
    `ã₀`). -/
theorem BSD_sqrt_mem_Lfield_of_isSquare_Q
    (a : BSD_SchaeferSqClasses_Q)
    (hsq : IsSquare (BSD_classRep_Q a :
      BSD_SchaeferL_Q)) :
    BSD_sqrt_Q (BSD_schaeferEmb0_Q
      (BSD_classRep_Q a : BSD_SchaeferL_Q))
      ∈ BSD_Lfield_Q := by
  obtain ⟨t, ht⟩ := hsq
  have hsq2 : (BSD_sqrt_Q (BSD_schaeferEmb0_Q
      (BSD_classRep_Q a : BSD_SchaeferL_Q))) ^ 2
      = (BSD_schaeferEmb0_Q t) ^ 2 := by
    rw [BSD_sqrt_sq_Q, ht, map_mul, pow_two]
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsq2) with
    h | h
  · rw [h]
    exact AlgHom.mem_fieldRange.mpr ⟨t, rfl⟩
  · rw [h]
    exact neg_mem (AlgHom.mem_fieldRange.mpr ⟨t, rfl⟩)

/-- **The quadratic stage of (LIFT), `(⇒)` direction**
    (LIFT-RECORD-2026-12-24 §10, exact consumer form):
    if the decomposition group at `𝔮` fixes the chosen
    square root of `ι₀ ã₀`, then the residue-square
    condition holds at the contracted prime `𝔭` — even
    valuation parity and square unit part. Together with
    the landed converse `BSD_splitsAt_of_resSq_Q` this is
    the splitting criterion consumed by S-G4 at `𝔭₁₃ₐ`
    (the `(hβ)` input, `e 1 = 0`). -/
theorem BSD_resSq_of_splitsAt_Q (𝔮 : BSD_PlaceQ)
    (a : BSD_SchaeferSqClasses_Q)
    (h2 : (2 : BSD_SchaeferOL_Q)
      ∉ BSD_contractToL_Q 𝔮)
    (h : BSD_splitsAt_Q 𝔮 a) :
    BSD_resSq_Q 𝔮 a := by
  by_contra hres
  by_cases hmem : BSD_sqrt_Q (BSD_schaeferEmb0_Q
      (BSD_classRep_Q a : BSD_SchaeferL_Q))
      ∈ BSD_Lfield_Q
  · exact hres (BSD_resSq_of_sqrt_mem_Lfield_Q 𝔮 a hmem)
  · have hnsq : ¬ IsSquare (BSD_classRep_Q a :
        BSD_SchaeferL_Q) :=
      fun hsq => hmem
        (BSD_sqrt_mem_Lfield_of_isSquare_Q a hsq)
    obtain ⟨σ, hσ, hσs⟩ :=
      BSD_exists_decomp_neg_of_not_resSq_Q 𝔮 a hnsq hres
    have h' : ∀ σ ∈ BSD_decompGroupRel_Q 𝔮
        BSD_Lfield_Q,
        σ (BSD_sqrt_Q (BSD_schaeferEmb0_Q
          (BSD_classRep_Q a : BSD_SchaeferL_Q)))
          = BSD_sqrt_Q (BSD_schaeferEmb0_Q
            (BSD_classRep_Q a : BSD_SchaeferL_Q)) := h
    have hfix := h' σ hσ
    rw [hσs] at hfix
    -- `-s = s` forces `s = 0`, contradiction
    have hs0 : BSD_sqrt_Q (BSD_schaeferEmb0_Q
        (BSD_classRep_Q a : BSD_SchaeferL_Q)) = 0 := by
      have hsum : (2 : BSD_KbarQ)
          * BSD_sqrt_Q (BSD_schaeferEmb0_Q
            (BSD_classRep_Q a : BSD_SchaeferL_Q)) = 0 := by
        have hcon := congrArg
          (fun y : BSD_KbarQ => y
            + BSD_sqrt_Q (BSD_schaeferEmb0_Q
              (BSD_classRep_Q a : BSD_SchaeferL_Q))) hfix
        rw [neg_add_cancel, ← two_mul] at hcon
        exact hcon.symm
      exact (mul_eq_zero.mp hsum).resolve_left
        two_ne_zero
    exact BSD_sqrt_emb0_classRep_ne_zero_Q a hs0

end Towers.BSD
