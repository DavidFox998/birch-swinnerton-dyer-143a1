import Towers.BSD.BSD_SchaeferSUnitGen
import Towers.BSD.BSD_SchaeferDecompRel
import Towers.BSD.BSD_SchaeferResidueField
import Mathlib.RingTheory.DedekindDomain.Factorization

namespace Towers.BSD

/-! # (γ) layer, S-G2 AMENDED: the quadratic splitting criterion,
    (⇐) direction only

Statement sheet S-G2 (STATEMENT-SHEET-2026-12-23), as amended by
David Fox's order of 2026-12-23 22:01 PST. The sheet's original
form is DEAD (STOPPED-G2-RECORD-2026-12-23): its right-hand side
read squareness in `BSD_residueField_Q 𝔮`, an algebraic closure
of `𝔽_p` in which every element is a square. As amended, the
squareness is read in the FINITE subfield
`κ(𝔮) := 𝓞_L ⧸ (BSD_contractToL_Q 𝔮)`, and this module proves
exactly one direction of the reformulated equivalence:

  `BSD_resSq_Q 𝔮 a → BSD_splitsAt_Q 𝔮 a`

(residue-square at the contracted prime implies every element of
the relative decomposition group at `L` fixes `√(ι₀ ã)`).

The (⇒) direction is (LIFT), banked verbatim in
STOPPED-G2-RECORD-2026-12-23: for `E = L(√ã) ⊆ ℚ̄` and `τ` the
nontrivial element of `Gal(E/L)`, some
`σ ∈ BSD_decompGroupRel_Q 𝔮 BSD_Lfield_Q` has `σ(√ã) = -√ã`.
(LIFT) is a Frobenius-lift / prime-transitivity statement for
the absolute integral closure; it is HELD pending an existence
layer that neither this tree nor Mathlib v4.36.0 has. **No
equivalence is claimed in this module.** (LIFT) is the named
open socket.

Definitions, following the DIFF banked in the STOP record:
`BSD_unitPart_Q 𝔮 a` is the residue in `κ(𝔮)` of a `𝔭`-unit
representative of the class `a`, where `𝔭 = BSD_contractToL_Q 𝔮`:
writing `ã = BSD_classRep_Q a` and `n = BSD_valuationParity_Q 𝔭 a`,
the adjusted representative `ã·π⁻ⁿ` (for `π` a chosen uniformizer
at `𝔭`) has valuation `0` at `𝔭`; a denominator-clearing multiple
puts it in the form `z/b` with `z, b ∈ 𝓞_L` both outside `𝔭`,
and the unit part is `z̄/b̄ ∈ κ(𝔮)`. `BSD_resSq_Q 𝔮 a` is the
conjunction of even parity at `𝔭` and squareness of the unit
part in `κ(𝔮)`; it is stated for primes of residue
characteristic `≠ 2`, carried as the hypothesis
`(2 : 𝓞_L) ∉ BSD_contractToL_Q 𝔮` of the main theorem.

Model-internal. No finiteness / Sel² = 0 / Ш[2] = 0 claim.
No (KLG)/(GEN₂) content. -/

/-- The contraction of a place to `𝓞_L` is nonzero: the
    rational prime `p` below the place, read in `𝓞_L`, lies
    in the contraction and is nonzero. -/
theorem BSD_contractToL_ne_bot_Q (𝔮 : BSD_PlaceQ) :
    BSD_contractToL_Q 𝔮 ≠ ⊥ := by
  obtain ⟨p, hp, hpmem, -⟩ := BSD_residueField_charP_Q 𝔮
  have hmem : (p : BSD_SchaeferOL_Q) ∈ BSD_contractToL_Q 𝔮 := by
    rw [BSD_contractToL_Q, Ideal.mem_comap, map_natCast]
    exact hpmem
  have hne : (p : BSD_SchaeferOL_Q) ≠ 0 := by
    intro h0
    have h3 : ((p : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q) = 0 := by
      rw [h0]; rfl
    rw [← BSD_algebraMap_coe_Q, map_natCast] at h3
    exact hp.ne_zero (Nat.cast_eq_zero.mp h3)
  intro hbot
  rw [hbot] at hmem
  exact hne (Ideal.mem_bot.mp hmem)

/-- The contraction of a place, as a height-one prime of
    the Dedekind domain `𝓞_L`. -/
noncomputable def BSD_heightOneOfPlace_Q (𝔮 : BSD_PlaceQ) :
    IsDedekindDomain.HeightOneSpectrum BSD_SchaeferOL_Q :=
  ⟨BSD_contractToL_Q 𝔮, BSD_contractToL_isPrime_Q 𝔮,
    BSD_contractToL_ne_bot_Q 𝔮⟩

/-- The contracted prime is maximal (`𝓞_L` has
    dimension ≤ 1). -/
theorem BSD_contractToL_isMaximal_Q (𝔮 : BSD_PlaceQ) :
    (BSD_contractToL_Q 𝔮).IsMaximal :=
  IsDedekindDomain.HeightOneSpectrum.isMaximal
    (BSD_heightOneOfPlace_Q 𝔮)

/-- Factorization at the contracted prime, as a
    multiplicity. -/
theorem BSD_factorization_contract_Q (𝔮 : BSD_PlaceQ)
    {I : Ideal BSD_SchaeferOL_Q} (hI : I ≠ ⊥) :
    factorization I (BSD_contractToL_Q 𝔮)
      = multiplicity (BSD_contractToL_Q 𝔮) I :=
  IsDedekindDomain.HeightOneSpectrum.factorization_eq_multiplicity
    hI (BSD_heightOneOfPlace_Q 𝔮)

/-- `n ≤` the factorization at the contracted prime iff
    the `n`-th power of the contracted prime divides the
    ideal. -/
theorem BSD_le_factorization_contract_iff_Q (𝔮 : BSD_PlaceQ)
    {I : Ideal BSD_SchaeferOL_Q} (hI : I ≠ ⊥) (n : ℕ) :
    n ≤ factorization I (BSD_contractToL_Q 𝔮)
      ↔ (BSD_contractToL_Q 𝔮) ^ n ∣ I := by
  rw [BSD_factorization_contract_Q 𝔮 hI]
  exact ((Ideal.finiteMultiplicity
    (BSD_contractToL_isPrime_Q 𝔮).ne_top
    hI).pow_dvd_iff_le_multiplicity).symm

/-- Factorization at an arbitrary prime ideal of `𝓞_L`
    (in the ideal monoid's `Prime` sense), as a
    multiplicity. -/
theorem BSD_factorization_eq_multiplicity_of_prime_Q
    {𝔓 : Ideal BSD_SchaeferOL_Q} (h𝔓 : Prime 𝔓)
    {I : Ideal BSD_SchaeferOL_Q} (hI : I ≠ ⊥) :
    factorization I 𝔓 = multiplicity 𝔓 I :=
  IsDedekindDomain.HeightOneSpectrum.factorization_eq_multiplicity
    hI (IsDedekindDomain.HeightOneSpectrum.ofPrime h𝔓)

/-- `n ≤` the factorization at a prime ideal `𝔓` iff
    `𝔓 ^ n` divides the ideal. -/
theorem BSD_le_factorization_of_prime_iff_Q
    {𝔓 : Ideal BSD_SchaeferOL_Q} (h𝔓 : Prime 𝔓)
    {I : Ideal BSD_SchaeferOL_Q} (hI : I ≠ ⊥) (n : ℕ) :
    n ≤ factorization I 𝔓 ↔ 𝔓 ^ n ∣ I := by
  have h𝔓top : 𝔓 ≠ ⊤ := fun h => h𝔓.2.1 (Ideal.isUnit_iff.mpr h)
  rw [BSD_factorization_eq_multiplicity_of_prime_Q h𝔓 hI]
  exact ((Ideal.finiteMultiplicity
    h𝔓top hI).pow_dvd_iff_le_multiplicity).symm

/-- The contracted prime is not equal to its square:
    its factorization at itself is `1`, while its square's
    is `2`. -/
theorem BSD_contract_sq_ne_Q (𝔮 : BSD_PlaceQ) :
    (BSD_contractToL_Q 𝔮) ^ 2 ≠ BSD_contractToL_Q 𝔮 := by
  have h1 : factorization (BSD_contractToL_Q 𝔮)
      (BSD_contractToL_Q 𝔮) = 1 := by
    have hirr : Irreducible (BSD_contractToL_Q 𝔮) :=
      (BSD_heightOneOfPlace_Q 𝔮).prime.irreducible
    rw [factorization_eq_count,
      UniqueFactorizationMonoid.normalizedFactors_irreducible hirr]
    simp
  have h2 : factorization ((BSD_contractToL_Q 𝔮) ^ 2)
      (BSD_contractToL_Q 𝔮) = 2 := by
    rw [factorization_pow, Finsupp.smul_apply, h1, smul_eq_mul]
  intro h
  rw [h] at h2
  rw [h1] at h2
  exact absurd h2 (by norm_num)

/-- A uniformizer at the contracted prime exists: an
    element of the prime outside its square. -/
theorem BSD_exists_uniformizer_Q (𝔮 : BSD_PlaceQ) :
    ∃ π : BSD_SchaeferOL_Q, π ∈ BSD_contractToL_Q 𝔮
      ∧ π ∉ (BSD_contractToL_Q 𝔮) ^ 2 := by
  have hle : (BSD_contractToL_Q 𝔮) ^ 2 ≤ BSD_contractToL_Q 𝔮 :=
    Ideal.pow_le_self (by norm_num)
  have hnot : ¬ (BSD_contractToL_Q 𝔮) ≤ (BSD_contractToL_Q 𝔮) ^ 2 := by
    intro hle2
    exact BSD_contract_sq_ne_Q 𝔮 (le_antisymm hle hle2)
  rw [SetLike.le_def] at hnot
  push_neg at hnot
  exact hnot

/-- The chosen uniformizer at the contracted prime. -/
noncomputable def BSD_uniformizer_Q (𝔮 : BSD_PlaceQ) :
    BSD_SchaeferOL_Q :=
  Classical.choose (BSD_exists_uniformizer_Q 𝔮)

theorem BSD_uniformizer_mem_Q (𝔮 : BSD_PlaceQ) :
    BSD_uniformizer_Q 𝔮 ∈ BSD_contractToL_Q 𝔮 :=
  (Classical.choose_spec (BSD_exists_uniformizer_Q 𝔮)).1

theorem BSD_uniformizer_not_mem_sq_Q (𝔮 : BSD_PlaceQ) :
    BSD_uniformizer_Q 𝔮 ∉ (BSD_contractToL_Q 𝔮) ^ 2 :=
  (Classical.choose_spec (BSD_exists_uniformizer_Q 𝔮)).2

theorem BSD_uniformizer_ne_zero_Q (𝔮 : BSD_PlaceQ) :
    BSD_uniformizer_Q 𝔮 ≠ 0 := by
  intro h
  apply BSD_uniformizer_not_mem_sq_Q 𝔮
  rw [h]
  exact Ideal.zero_mem _

/-- The uniformizer's principal ideal has factorization
    exactly `1` at the contracted prime. -/
theorem BSD_uniformizer_factorization_Q (𝔮 : BSD_PlaceQ) :
    factorization (Ideal.span {BSD_uniformizer_Q 𝔮})
      (BSD_contractToL_Q 𝔮) = 1 := by
  have hπ := BSD_uniformizer_mem_Q 𝔮
  have hπ2 := BSD_uniformizer_not_mem_sq_Q 𝔮
  have hπ0 := BSD_uniformizer_ne_zero_Q 𝔮
  have hspan : Ideal.span {BSD_uniformizer_Q 𝔮} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hπ0
  have hfin : FiniteMultiplicity (BSD_contractToL_Q 𝔮)
      (Ideal.span {BSD_uniformizer_Q 𝔮}) :=
    Ideal.finiteMultiplicity (BSD_contractToL_isPrime_Q 𝔮).ne_top hspan
  have h1 : (BSD_contractToL_Q 𝔮) ^ 1
      ∣ Ideal.span {BSD_uniformizer_Q 𝔮} := by
    rw [pow_one, Ideal.dvd_iff_le,
      Ideal.span_singleton_le_iff_mem]
    exact hπ
  have h2 : ¬ (BSD_contractToL_Q 𝔮) ^ 2
      ∣ Ideal.span {BSD_uniformizer_Q 𝔮} := by
    rw [Ideal.dvd_iff_le]
    intro hle
    exact hπ2 (hle (Ideal.subset_span (Set.mem_singleton _)))
  rw [BSD_factorization_contract_Q 𝔮 hspan]
  have hm1 : 1 ≤ multiplicity (BSD_contractToL_Q 𝔮)
      (Ideal.span {BSD_uniformizer_Q 𝔮}) :=
    hfin.pow_dvd_iff_le_multiplicity.mp h1
  have hm2 : ¬ 2 ≤ multiplicity (BSD_contractToL_Q 𝔮)
      (Ideal.span {BSD_uniformizer_Q 𝔮}) :=
    fun hle => h2 (hfin.pow_dvd_iff_le_multiplicity.mpr hle)
  omega

/-- The fractional valuation of `1` is `0`. -/
theorem BSD_valuationFrac_one_Q (𝔭 : Ideal BSD_SchaeferOL_Q) :
    BSD_valuationFrac_Q 𝔭 1 = 0 := by
  have h := BSD_valuationFrac_spec_Q 𝔭
    (u := (1 : BSD_SchaeferL_Qˣ)) (z₁ := (1 : BSD_SchaeferOL_Q))
    (z₂ := (1 : BSD_SchaeferOL_Q)) one_ne_zero (by simp)
  simpa using h

/-- The fractional valuation negates under inversion. -/
theorem BSD_valuationFrac_inv_Q (𝔭 : Ideal BSD_SchaeferOL_Q)
    (u : BSD_SchaeferL_Qˣ) :
    BSD_valuationFrac_Q 𝔭 u⁻¹ = - BSD_valuationFrac_Q 𝔭 u := by
  have h := BSD_valuationFrac_mul_Q 𝔭 u u⁻¹
  rw [mul_inv_cancel, BSD_valuationFrac_one_Q] at h
  linarith

/-- The fractional valuation of a power is the multiple
    of the valuation. -/
theorem BSD_valuationFrac_zpow_Q (𝔭 : Ideal BSD_SchaeferOL_Q)
    (u : BSD_SchaeferL_Qˣ) (n : ℤ) :
    BSD_valuationFrac_Q 𝔭 (u ^ n) = n * BSD_valuationFrac_Q 𝔭 u := by
  have hnat : ∀ m : ℕ, BSD_valuationFrac_Q 𝔭 (u ^ m)
      = (m : ℤ) * BSD_valuationFrac_Q 𝔭 u := by
    intro m
    induction m with
    | zero => simp [BSD_valuationFrac_one_Q]
    | succ m ih =>
      rw [pow_succ, BSD_valuationFrac_mul_Q, ih]
      push_cast
      ring
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, hnat]
  · rw [zpow_neg, zpow_natCast, BSD_valuationFrac_inv_Q, hnat]
    push_cast
    ring

/-- The fractional valuation of the unit of `L` carried
    by an element `z ∈ 𝓞_L` is the factorization of
    `span {z}`. -/
theorem BSD_valuationFrac_coeUnit_Q (𝔭 : Ideal BSD_SchaeferOL_Q)
    {z : BSD_SchaeferOL_Q} (hz : z ≠ 0) (w : BSD_SchaeferL_Qˣ)
    (hw : (w : BSD_SchaeferL_Q) = (z : BSD_SchaeferL_Q)) :
    BSD_valuationFrac_Q 𝔭 w
      = (factorization (Ideal.span {z}) 𝔭 : ℤ) := by
  have h := BSD_valuationFrac_spec_Q 𝔭 (u := w) (z₁ := z)
    (z₂ := (1 : BSD_SchaeferOL_Q)) one_ne_zero (by
      rw [hw]; simp)
  have h1 : factorization (Ideal.span {(1 : BSD_SchaeferOL_Q)}) 𝔭
      = 0 := by
    have htop : Ideal.span {(1 : BSD_SchaeferOL_Q)} = ⊤ := by
      rw [Ideal.span_singleton_eq_top]; exact isUnit_one
    rw [htop, ← Ideal.one_eq_top, factorization_one]
    rfl
  rw [h, h1]
  simp

/-- The uniformizer, as a unit of `L`. -/
noncomputable def BSD_uniformizerUnit_Q (𝔮 : BSD_PlaceQ) :
    BSD_SchaeferL_Qˣ :=
  Units.mk0 (BSD_uniformizer_Q 𝔮 : BSD_SchaeferL_Q)
    (BSD_OL_coe_ne_zero_Q (BSD_uniformizer_ne_zero_Q 𝔮))

/-- The uniformizer has fractional valuation `1` at the
    contracted prime. -/
theorem BSD_valuationFrac_uniformizer_Q (𝔮 : BSD_PlaceQ) :
    BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮)
      (BSD_uniformizerUnit_Q 𝔮) = 1 := by
  have h := BSD_valuationFrac_coeUnit_Q (BSD_contractToL_Q 𝔮)
    (BSD_uniformizer_ne_zero_Q 𝔮) (BSD_uniformizerUnit_Q 𝔮) rfl
  rw [BSD_uniformizer_factorization_Q] at h
  exact_mod_cast h

/-- The adjusted representative of a square class: the
    class representative divided by the parity power of
    the uniformizer, so that its valuation at the
    contracted prime is `0`. -/
noncomputable def BSD_unitAdjust_Q (𝔮 : BSD_PlaceQ)
    (a : BSD_SchaeferSqClasses_Q) : BSD_SchaeferL_Qˣ :=
  BSD_classRep_Q a * (BSD_uniformizerUnit_Q 𝔮)
    ^ (-(BSD_valuationParity_Q (BSD_contractToL_Q 𝔮) a))

/-- The adjusted representative has valuation `0` at the
    contracted prime. -/
theorem BSD_valuationFrac_unitAdjust_Q (𝔮 : BSD_PlaceQ)
    (a : BSD_SchaeferSqClasses_Q) :
    BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮)
      (BSD_unitAdjust_Q 𝔮 a) = 0 := by
  have h1 : BSD_valuationParity_Q (BSD_contractToL_Q 𝔮) a
      = BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮)
        (BSD_classRep_Q a) := rfl
  rw [BSD_unitAdjust_Q, BSD_valuationFrac_mul_Q,
    BSD_valuationFrac_zpow_Q, BSD_valuationFrac_uniformizer_Q, ← h1]
  ring

/-- An ideal in the support of a factorization is prime
    and nonzero. -/
theorem BSD_prime_of_mem_factorization_support_Q
    {I 𝔓 : Ideal BSD_SchaeferOL_Q}
    (h𝔓 : 𝔓 ∈ (factorization I).support) : Prime 𝔓 ∧ 𝔓 ≠ ⊥ := by
  have hmem : 𝔓 ∈ UniqueFactorizationMonoid.normalizedFactors I := by
    rw [support_factorization] at h𝔓
    exact Multiset.mem_toFinset.mp h𝔓
  have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor
    𝔓 hmem
  exact ⟨UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr,
    hirr.ne_zero⟩

/-- Two nonzero ideals of `𝓞_L` with the same multiplicity
    at every height-one prime are equal. -/
theorem BSD_ideal_eq_of_multiplicity_eq_Q
    {I J : Ideal BSD_SchaeferOL_Q} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (h : ∀ q : IsDedekindDomain.HeightOneSpectrum BSD_SchaeferOL_Q,
      multiplicity q.asIdeal I = multiplicity q.asIdeal J) : I = J := by
  have hfun : (fun q : IsDedekindDomain.HeightOneSpectrum
        BSD_SchaeferOL_Q => q.asIdeal ^ multiplicity q.asIdeal I)
      = (fun q : IsDedekindDomain.HeightOneSpectrum
        BSD_SchaeferOL_Q => q.asIdeal ^ multiplicity q.asIdeal J) :=
    funext fun q => by rw [h q]
  rw [← Ideal.finprod_heightOneSpectrum_pow_multiplicity hI,
    ← Ideal.finprod_heightOneSpectrum_pow_multiplicity hJ, hfun]

/-- An ideal `I` is contained in `J` if the multiplicity
    of `J` is at most that of `I` at every height-one
    prime. -/
theorem BSD_ideal_le_of_multiplicity_le_Q
    {I J : Ideal BSD_SchaeferOL_Q} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (h : ∀ q : IsDedekindDomain.HeightOneSpectrum BSD_SchaeferOL_Q,
      multiplicity q.asIdeal J ≤ multiplicity q.asIdeal I) : I ≤ J := by
  have hsup : I ⊔ J = J := by
    refine BSD_ideal_eq_of_multiplicity_eq_Q ?_ hJ ?_
    · intro hbot
      exact hI (le_bot_iff.mp (hbot ▸ le_sup_left))
    · intro q
      rw [IsDedekindDomain.HeightOneSpectrum.multiplicity_sup q hI hJ]
      exact min_eq_right (h q)
  exact hsup ▸ le_sup_left

/-- A product of nonzero ideals of `𝓞_L` is nonzero. -/
theorem BSD_finset_prod_ne_bot_Q
    (s : Finset (Ideal BSD_SchaeferOL_Q))
    (f : Ideal BSD_SchaeferOL_Q → Ideal BSD_SchaeferOL_Q)
    (hf : ∀ 𝔓 ∈ s, f 𝔓 ≠ ⊥) : ∏ 𝔓 ∈ s, f 𝔓 ≠ ⊥ := by
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty]
    exact ne_of_eq_of_ne Ideal.one_eq_top top_ne_bot
  | insert a s has ih =>
    rw [Finset.prod_insert has]
    obtain ⟨x, hxf, hx0⟩ : ∃ x : BSD_SchaeferOL_Q, x ∈ f a ∧ x ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hf a (Finset.mem_insert_self a s)
        ((Submodule.eq_bot_iff _).mpr hc)
    obtain ⟨y, hyf, hy0⟩ : ∃ y : BSD_SchaeferOL_Q,
        y ∈ ∏ 𝔓 ∈ s, f 𝔓 ∧ y ≠ 0 := by
      by_contra hc
      push Not at hc
      exact ih (fun 𝔓 h𝔓 => hf 𝔓 (Finset.mem_insert_of_mem h𝔓))
        ((Submodule.eq_bot_iff _).mpr hc)
    exact fun hbot => mul_ne_zero hx0 hy0
      (Ideal.mem_bot.mp (hbot ▸ Ideal.mul_mem_mul hxf hyf))

/-- Denominator-clearing at the contracted prime: a unit
    of `L` of valuation `0` at the contracted prime is a
    quotient `z / b` with `z, b ∈ 𝓞_L` both outside the
    prime. The denominator is produced by clearing the
    presentation's denominator ideal against the prime
    (Chinese remainder / coprimality in the Dedekind
    domain `𝓞_L`). -/
theorem BSD_exists_unitRep_Q (𝔮 : BSD_PlaceQ) (u : BSD_SchaeferL_Qˣ)
    (hu : BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮) u = 0) :
    ∃ z b : BSD_SchaeferOL_Q, z ≠ 0 ∧ b ≠ 0
      ∧ z ∉ BSD_contractToL_Q 𝔮 ∧ b ∉ BSD_contractToL_Q 𝔮
      ∧ (u : BSD_SchaeferL_Q) = (z : BSD_SchaeferL_Q)
        / (b : BSD_SchaeferL_Q) := by
  classical
  set z₁ := (BSD_presentation_Q u).1 with hz₁def
  set z₂ := (BSD_presentation_Q u).2 with hz₂def
  have hz₁ : z₁ ≠ 0 := BSD_presentation_fst_ne_zero_Q u
  have hz₂ : z₂ ≠ 0 := (BSD_presentation_spec_Q u).1
  have hpres := (BSD_presentation_spec_Q u).2
  have hspan₁ : Ideal.span {z₁} ≠ ⊥ :=
    fun h => hz₁ (Ideal.span_singleton_eq_bot.mp h)
  have hspan₂ : Ideal.span {z₂} ≠ ⊥ :=
    fun h => hz₂ (Ideal.span_singleton_eq_bot.mp h)
  have hval := BSD_valuationFrac_spec_Q (BSD_contractToL_Q 𝔮) hz₂ hpres
  have hf12 : factorization (Ideal.span {z₁}) (BSD_contractToL_Q 𝔮)
      = factorization (Ideal.span {z₂}) (BSD_contractToL_Q 𝔮) := by
    rw [hval] at hu
    exact_mod_cast sub_eq_zero.mp hu
  set S : Finset (Ideal BSD_SchaeferOL_Q) :=
    (factorization (Ideal.span {z₁})).support
      ∪ (factorization (Ideal.span {z₂})).support with hS
  set J : Ideal BSD_SchaeferOL_Q := ∏ 𝔓 ∈ S, 𝔓
    ^ (factorization (Ideal.span {z₂}) 𝔓
      - factorization (Ideal.span {z₁}) 𝔓) with hJ
  have hF1 : ∀ 𝔓 ∈ S, Prime 𝔓 ∧ 𝔓 ≠ ⊥ := by
    intro 𝔓 h𝔓
    rw [hS, Finset.mem_union] at h𝔓
    rcases h𝔓 with h | h
    · exact BSD_prime_of_mem_factorization_support_Q h
    · exact BSD_prime_of_mem_factorization_support_Q h
  have hF2a : ∀ 𝔓 ∈ S, 𝔓 ^ (factorization (Ideal.span {z₂}) 𝔓
      - factorization (Ideal.span {z₁}) 𝔓) ≠ ⊥ := by
    intro 𝔓 h𝔓
    obtain ⟨-, h𝔓ne⟩ := hF1 𝔓 h𝔓
    by_cases he : (factorization (Ideal.span {z₂}) 𝔓
        - factorization (Ideal.span {z₁}) 𝔓) = 0
    · rw [he, pow_zero]
      exact ne_of_eq_of_ne Ideal.one_eq_top top_ne_bot
    · obtain ⟨x, hx𝔓, hx0⟩ : ∃ x : BSD_SchaeferOL_Q, x ∈ 𝔓 ∧ x ≠ 0 := by
        by_contra hc
        push Not at hc
        exact h𝔓ne ((Submodule.eq_bot_iff _).mpr hc)
      have hxe := Ideal.pow_mem_pow hx𝔓
        (factorization (Ideal.span {z₂}) 𝔓
          - factorization (Ideal.span {z₁}) 𝔓)
      exact fun hbot => pow_ne_zero _ hx0
        (Ideal.mem_bot.mp (hbot ▸ hxe))
  have hJne : J ≠ ⊥ := by
    rw [hJ]
    exact BSD_finset_prod_ne_bot_Q S _ hF2a
  have hnotdvd : ¬ (BSD_contractToL_Q 𝔮 ∣ J) := by
    intro hdvd
    have hle : J ≤ BSD_contractToL_Q 𝔮 := Ideal.dvd_iff_le.mp hdvd
    rw [hJ] at hle
    obtain ⟨𝔓, h𝔓S, h𝔓le⟩ :=
      (BSD_contractToL_isPrime_Q 𝔮).prod_le.mp hle
    obtain ⟨h𝔓prime, -⟩ := hF1 𝔓 h𝔓S
    by_cases he : (factorization (Ideal.span {z₂}) 𝔓
        - factorization (Ideal.span {z₁}) 𝔓) = 0
    · rw [he, pow_zero, Ideal.one_eq_top] at h𝔓le
      exact (BSD_contractToL_isPrime_Q 𝔮).ne_top (top_unique h𝔓le)
    · have hpowne := hF2a 𝔓 h𝔓S
      have hdvd2 : BSD_contractToL_Q 𝔮 ∣ 𝔓
          ^ (factorization (Ideal.span {z₂}) 𝔓
            - factorization (Ideal.span {z₁}) 𝔓) :=
        Ideal.dvd_iff_le.mpr h𝔓le
      have hge : 1 ≤ factorization (𝔓
          ^ (factorization (Ideal.span {z₂}) 𝔓
            - factorization (Ideal.span {z₁}) 𝔓)) (BSD_contractToL_Q 𝔮) :=
        (BSD_le_factorization_contract_iff_Q 𝔮 hpowne 1).mpr
          (by rwa [pow_one])
      rw [factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hge
      have hf𝔓𝔭 : 1 ≤ factorization 𝔓 (BSD_contractToL_Q 𝔮) := by
        rcases Nat.eq_zero_or_pos
            (factorization 𝔓 (BSD_contractToL_Q 𝔮)) with h0 | hpos
        · rw [h0, mul_zero] at hge
          exact absurd hge (by norm_num)
        · exact hpos
      have hcount : Multiset.count (BSD_contractToL_Q 𝔮)
          (UniqueFactorizationMonoid.normalizedFactors 𝔓)
          = factorization 𝔓 (BSD_contractToL_Q 𝔮) :=
        (factorization_eq_count).symm
      have hmem : BSD_contractToL_Q 𝔮
          ∈ UniqueFactorizationMonoid.normalizedFactors 𝔓 := by
        rw [← Multiset.count_pos, hcount]
        exact hf𝔓𝔭
      have hirr𝔓 : Irreducible 𝔓 :=
        UniqueFactorizationMonoid.irreducible_iff_prime.mpr h𝔓prime
      rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hirr𝔓]
        at hmem
      have h𝔭eq : BSD_contractToL_Q 𝔮 = 𝔓 := by
        have h := Multiset.mem_singleton.mp hmem
        rwa [show normalize 𝔓 = 𝔓 by simp] at h
      rw [← h𝔭eq] at he
      omega
  have hfactJ : factorization J (BSD_contractToL_Q 𝔮) = 0 := by
    have hfin := Ideal.finiteMultiplicity
      (BSD_contractToL_isPrime_Q 𝔮).ne_top hJne
    rw [BSD_factorization_contract_Q 𝔮 hJne]
    by_contra hm
    have h1 : (BSD_contractToL_Q 𝔮) ^ 1 ∣ J :=
      hfin.pow_dvd_iff_le_multiplicity.mpr
        (Nat.one_le_iff_ne_zero.mpr hm)
    rw [pow_one] at h1
    exact hnotdvd h1
  have hcop : IsCoprime J (BSD_contractToL_Q 𝔮) := by
    rw [Ideal.isCoprime_iff_add]
    by_contra hne
    have hne' : J + BSD_contractToL_Q 𝔮 ≠ ⊤ := by
      intro htop
      apply hne
      rw [Ideal.one_eq_top]
      exact htop
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal
      (J + BSD_contractToL_Q 𝔮) hne'
    have h𝔭M : BSD_contractToL_Q 𝔮 = M :=
      (BSD_contractToL_isMaximal_Q 𝔮).eq_of_le hM.ne_top
        (le_trans le_sup_right hle)
    have hJM : J ≤ M := le_trans le_sup_left hle
    rw [← h𝔭M] at hJM
    exact hnotdvd (Ideal.dvd_iff_le.mpr hJM)
  obtain ⟨b, hbJ, c, hc𝔭, hbc⟩ := Ideal.isCoprime_iff_exists.mp hcop
  have hb0 : b ≠ 0 := by
    intro hb
    rw [hb] at hbc
    simp at hbc
    exact (BSD_contractToL_isPrime_Q 𝔮).ne_top
      ((Ideal.eq_top_iff_one _).mpr (hbc ▸ hc𝔭))
  have hbnot : b ∉ BSD_contractToL_Q 𝔮 := by
    intro hb𝔭
    have h1𝔭 : (1 : BSD_SchaeferOL_Q) ∈ BSD_contractToL_Q 𝔮 := by
      rw [← hbc]
      exact Ideal.add_mem _ hb𝔭 hc𝔭
    exact (BSD_contractToL_isPrime_Q 𝔮).ne_top
      ((Ideal.eq_top_iff_one _).mpr h1𝔭)
  have hspanb : Ideal.span {b} ≠ ⊥ :=
    fun h => hb0 (Ideal.span_singleton_eq_bot.mp h)
  have hJle : ∀ 𝔓 ∈ S, J ≤ 𝔓 ^ (factorization (Ideal.span {z₂}) 𝔓
      - factorization (Ideal.span {z₁}) 𝔓) :=
    fun 𝔓 h𝔓 => Ideal.dvd_iff_le.mp (Finset.dvd_prod_of_mem _ h𝔓)
  have hle : Ideal.span {b} * Ideal.span {z₁} ≤ Ideal.span {z₂} := by
    have hmulne : Ideal.span {b} * Ideal.span {z₁} ≠ ⊥ := by
      rw [Ideal.span_singleton_mul_span_singleton]
      exact fun h => (mul_ne_zero hb0 hz₁)
        (Ideal.span_singleton_eq_bot.mp h)
    apply BSD_ideal_le_of_multiplicity_le_Q hmulne hspan₂
    intro q
    have hmul : multiplicity q.asIdeal
          (Ideal.span {b} * Ideal.span {z₁})
        = multiplicity q.asIdeal (Ideal.span {b})
          + multiplicity q.asIdeal (Ideal.span {z₁}) := by
      rw [← IsDedekindDomain.HeightOneSpectrum.factorization_eq_multiplicity
            hmulne q,
        ← IsDedekindDomain.HeightOneSpectrum.factorization_eq_multiplicity
            hspanb q,
        ← IsDedekindDomain.HeightOneSpectrum.factorization_eq_multiplicity
            hspan₁ q,
        factorization_mul hspanb hspan₁, Finsupp.add_apply]
    rw [hmul,
      ← IsDedekindDomain.HeightOneSpectrum.factorization_eq_multiplicity
          hspanb q,
      ← IsDedekindDomain.HeightOneSpectrum.factorization_eq_multiplicity
          hspan₁ q,
      ← IsDedekindDomain.HeightOneSpectrum.factorization_eq_multiplicity
          hspan₂ q]
    by_cases hqS : q.asIdeal ∈ S
    · have heq : (factorization (Ideal.span {z₂}) q.asIdeal
          - factorization (Ideal.span {z₁}) q.asIdeal)
          ≤ factorization (Ideal.span {b}) q.asIdeal := by
        apply (BSD_le_factorization_of_prime_iff_Q q.prime hspanb _).mpr
        apply Ideal.dvd_iff_le.mpr
        exact le_trans
          (Ideal.span_le.mpr
            (Set.singleton_subset_iff.mpr hbJ)) (hJle q.asIdeal hqS)
      omega
    · have hf0 : factorization (Ideal.span {z₂}) q.asIdeal = 0 := by
        by_contra hc
        apply hqS
        rw [hS, Finset.mem_union]
        exact Or.inr (Finsupp.mem_support_iff.mpr hc)
      omega
  obtain ⟨s, hs⟩ : z₂ ∣ b * z₁ := by
    have hmem : b * z₁ ∈ Ideal.span {z₂} :=
      hle (Ideal.mul_mem_mul
        (Ideal.subset_span (Set.mem_singleton b))
        (Ideal.subset_span (Set.mem_singleton z₁)))
    rwa [Ideal.mem_span_singleton] at hmem
  have hs0 : s ≠ 0 := by
    intro h
    apply mul_ne_zero hb0 hz₁
    rw [hs, h, mul_zero]
  have hsnot : s ∉ BSD_contractToL_Q 𝔮 := by
    intro hs𝔭
    have hspans : Ideal.span {s} ≠ ⊥ :=
      fun h => hs0 (Ideal.span_singleton_eq_bot.mp h)
    have hfactb : factorization (Ideal.span {b}) (BSD_contractToL_Q 𝔮)
        = 0 := by
      have hnd : ¬ (BSD_contractToL_Q 𝔮 ∣ Ideal.span {b}) :=
        fun hd => hbnot ((Ideal.span_singleton_le_iff_mem _).mp
          (Ideal.dvd_iff_le.mp hd))
      have hfin := Ideal.finiteMultiplicity
        (BSD_contractToL_isPrime_Q 𝔮).ne_top hspanb
      rw [BSD_factorization_contract_Q 𝔮 hspanb]
      by_contra hm
      exact hnd (by
        rw [← pow_one (BSD_contractToL_Q 𝔮)]
        exact hfin.pow_dvd_iff_le_multiplicity.mpr
          (Nat.one_le_iff_ne_zero.mpr hm))
    have hfacts : 1 ≤ factorization (Ideal.span {s})
        (BSD_contractToL_Q 𝔮) :=
      (BSD_le_factorization_contract_iff_Q 𝔮 hspans 1).mpr (by
        rw [pow_one]
        exact Ideal.dvd_iff_le.mpr
          ((Ideal.span_singleton_le_iff_mem _).mpr hs𝔭))
    have hfact : factorization (Ideal.span {z₂}) (BSD_contractToL_Q 𝔮)
          + factorization (Ideal.span {s}) (BSD_contractToL_Q 𝔮)
        = factorization (Ideal.span {b}) (BSD_contractToL_Q 𝔮)
          + factorization (Ideal.span {z₁}) (BSD_contractToL_Q 𝔮) := by
      have hspan : Ideal.span {z₂} * Ideal.span {s}
          = Ideal.span {b} * Ideal.span {z₁} := by
        rw [Ideal.span_singleton_mul_span_singleton,
          Ideal.span_singleton_mul_span_singleton, hs]
      have h := congrArg (fun I : Ideal BSD_SchaeferOL_Q =>
        factorization I (BSD_contractToL_Q 𝔮)) hspan
      rwa [factorization_mul hspan₂ hspans, Finsupp.add_apply,
        factorization_mul hspanb hspan₁, Finsupp.add_apply] at h
    omega
  refine ⟨s, b, hs0, hb0, hsnot, hbnot, ?_⟩
  have hkey : (z₁ : BSD_SchaeferL_Q) * (b : BSD_SchaeferL_Q)
      = (z₂ : BSD_SchaeferL_Q) * (s : BSD_SchaeferL_Q) := by
    have h := congrArg (fun x : BSD_SchaeferOL_Q =>
      (x : BSD_SchaeferL_Q)) hs
    push_cast at h
    rw [mul_comm] at h
    exact h
  rw [hpres]
  show (z₁ : BSD_SchaeferL_Q) / (z₂ : BSD_SchaeferL_Q)
    = (s : BSD_SchaeferL_Q) / (b : BSD_SchaeferL_Q)
  field_simp [BSD_OL_coe_ne_zero_Q hz₂, BSD_OL_coe_ne_zero_Q hb0]
  linear_combination hkey

/-- The finite residue field `κ(𝔮) = 𝓞_L ⧸ (contracted
    𝔭)` is a field: the contracted prime is maximal. -/
noncomputable instance (𝔮 : BSD_PlaceQ) :
    Field (BSD_SchaeferOL_Q ⧸ BSD_contractToL_Q 𝔮) := by
  haveI := BSD_contractToL_isMaximal_Q 𝔮
  exact Ideal.Quotient.field (BSD_contractToL_Q 𝔮)

/-- The numerator of the unit-part presentation of a
    square class at the contracted prime. -/
noncomputable def BSD_unitPartZ_Q (𝔮 : BSD_PlaceQ)
    (a : BSD_SchaeferSqClasses_Q) : BSD_SchaeferOL_Q :=
  Classical.choose (BSD_exists_unitRep_Q 𝔮 (BSD_unitAdjust_Q 𝔮 a)
    (BSD_valuationFrac_unitAdjust_Q 𝔮 a))

/-- The denominator of the unit-part presentation of a
    square class at the contracted prime. -/
noncomputable def BSD_unitPartB_Q (𝔮 : BSD_PlaceQ)
    (a : BSD_SchaeferSqClasses_Q) : BSD_SchaeferOL_Q :=
  Classical.choose (Classical.choose_spec
    (BSD_exists_unitRep_Q 𝔮 (BSD_unitAdjust_Q 𝔮 a)
      (BSD_valuationFrac_unitAdjust_Q 𝔮 a)))

/-- The unit-part presentation: the adjusted
    representative is `z / b` with `z, b ∈ 𝓞_L` both
    outside the contracted prime. -/
theorem BSD_unitPart_spec_Q (𝔮 : BSD_PlaceQ)
    (a : BSD_SchaeferSqClasses_Q) :
    BSD_unitPartZ_Q 𝔮 a ≠ 0 ∧ BSD_unitPartB_Q 𝔮 a ≠ 0
      ∧ BSD_unitPartZ_Q 𝔮 a ∉ BSD_contractToL_Q 𝔮
      ∧ BSD_unitPartB_Q 𝔮 a ∉ BSD_contractToL_Q 𝔮
      ∧ (BSD_unitAdjust_Q 𝔮 a : BSD_SchaeferL_Q)
        = (BSD_unitPartZ_Q 𝔮 a : BSD_SchaeferL_Q)
          / (BSD_unitPartB_Q 𝔮 a : BSD_SchaeferL_Q) :=
  Classical.choose_spec (Classical.choose_spec
    (BSD_exists_unitRep_Q 𝔮 (BSD_unitAdjust_Q 𝔮 a)
      (BSD_valuationFrac_unitAdjust_Q 𝔮 a)))

/-- The unit part of a square class: the residue in the
    finite field `κ(𝔮) = 𝓞_L ⧸ (contracted 𝔭)` of a
    `𝔭`-unit representative of the class. -/
noncomputable def BSD_unitPart_Q (𝔮 : BSD_PlaceQ)
    (a : BSD_SchaeferSqClasses_Q) :
    BSD_SchaeferOL_Q ⧸ BSD_contractToL_Q 𝔮 :=
  Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) (BSD_unitPartZ_Q 𝔮 a)
    / Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
      (BSD_unitPartB_Q 𝔮 a)

theorem BSD_unitPart_eq_Q (𝔮 : BSD_PlaceQ)
    (a : BSD_SchaeferSqClasses_Q) :
    BSD_unitPart_Q 𝔮 a
      = Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
          (BSD_unitPartZ_Q 𝔮 a)
        / Ideal.Quotient.mk (BSD_contractToL_Q 𝔮)
          (BSD_unitPartB_Q 𝔮 a) := rfl

/-- A chosen square root in `ℚ̄` (which is algebraically
    closed). -/
noncomputable def BSD_sqrt_Q (x : BSD_KbarQ) : BSD_KbarQ :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq x
    (show 0 < 2 by norm_num))

theorem BSD_sqrt_sq_Q (x : BSD_KbarQ) :
    (BSD_sqrt_Q x) ^ 2 = x :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq x
    (show 0 < 2 by norm_num))

/-- The residue-square condition at the contracted
    prime, in the finite field `κ(𝔮)`: even valuation
    parity and a square unit part. This is the right-hand
    side of the amended S-G2. -/
def BSD_resSq_Q (𝔮 : BSD_PlaceQ) (a : BSD_SchaeferSqClasses_Q) :
    Prop :=
  Even (BSD_valuationParity_Q (BSD_contractToL_Q 𝔮) a)
    ∧ IsSquare (BSD_unitPart_Q 𝔮 a)

/-- The splitting condition of the amended S-G2: every
    element of the relative decomposition group at `L`
    fixes the chosen square root of `ι₀ ã`. -/
def BSD_splitsAt_Q (𝔮 : BSD_PlaceQ)
    (a : BSD_SchaeferSqClasses_Q) : Prop :=
  ∀ σ ∈ BSD_decompGroupRel_Q 𝔮 BSD_Lfield_Q,
    σ (BSD_sqrt_Q (BSD_schaeferEmb0_Q
        (BSD_classRep_Q a : BSD_SchaeferL_Q)))
      = BSD_sqrt_Q (BSD_schaeferEmb0_Q
        (BSD_classRep_Q a : BSD_SchaeferL_Q))

/-- The canonical embedding of the finite residue field
    `κ(𝔮) = 𝓞_L ⧸ (contracted 𝔭)` into the residue field
    `BSD_residueField_Q 𝔮` of the absolute integral
    closure. -/
noncomputable def BSD_toResidueFieldL_Q (𝔮 : BSD_PlaceQ) :
    (BSD_SchaeferOL_Q ⧸ BSD_contractToL_Q 𝔮)
      →+* BSD_residueField_Q 𝔮 :=
  Ideal.Quotient.lift (BSD_contractToL_Q 𝔮)
    ((Ideal.Quotient.mk 𝔮.1).comp BSD_OLtoIntClosure_Q)
    (by
      intro x hx
      show Ideal.Quotient.mk 𝔮.1 (BSD_OLtoIntClosure_Q x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_comap.mp hx)

theorem BSD_toResidueFieldL_mk_Q (𝔮 : BSD_PlaceQ)
    (z : BSD_SchaeferOL_Q) :
    BSD_toResidueFieldL_Q 𝔮 (Ideal.Quotient.mk _ z)
      = Ideal.Quotient.mk 𝔮.1 (BSD_OLtoIntClosure_Q z) := rfl

/-- The automorphism of the residue field
    `BSD_residueField_Q 𝔮` induced by a place-stabilizing
    `σ`. -/
noncomputable def BSD_residueAut_Q (𝔮 : BSD_PlaceQ)
    (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)
    (hσ : Ideal.map (BSD_intClosureEquiv_Q σ).toRingHom 𝔮.1
      = 𝔮.1) :
    BSD_residueField_Q 𝔮 →+* BSD_residueField_Q 𝔮 :=
  Ideal.Quotient.lift 𝔮.1
    ((Ideal.Quotient.mk 𝔮.1).comp
      (BSD_intClosureEquiv_Q σ).toRingHom)
    (by
      intro x hx
      show Ideal.Quotient.mk 𝔮.1
          ((BSD_intClosureEquiv_Q σ) x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have hx2 : (BSD_intClosureEquiv_Q σ).toRingHom x
          ∈ Ideal.map (BSD_intClosureEquiv_Q σ).toRingHom
            𝔮.1 :=
        Ideal.mem_map_of_mem _ hx
      rwa [hσ] at hx2)

theorem BSD_residueAut_mk_Q (𝔮 : BSD_PlaceQ)
    (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)
    (hσ : Ideal.map (BSD_intClosureEquiv_Q σ).toRingHom 𝔮.1
      = 𝔮.1) (x : BSD_IntClosureQ) :
    BSD_residueAut_Q 𝔮 σ hσ (Ideal.Quotient.mk 𝔮.1 x)
      = Ideal.Quotient.mk 𝔮.1 ((BSD_intClosureEquiv_Q σ) x) :=
  rfl

/-- The square root of `ι₀ z` in `ℚ̄`, as an element of
    the absolute integral closure (a root of a monic
    polynomial over `𝓞_L` is integral). -/
noncomputable def BSD_sqrtIntClosure_Q (z : BSD_SchaeferOL_Q) :
    BSD_IntClosureQ :=
  ⟨BSD_sqrt_Q (BSD_schaeferEmb0_Q (z : BSD_SchaeferL_Q)), by
    have hz : IsIntegral ℤ (z : BSD_SchaeferL_Q) := z.2
    have h2 : IsIntegral ℤ
        ((BSD_sqrt_Q (BSD_schaeferEmb0_Q
          (z : BSD_SchaeferL_Q))) ^ 2) := by
      rw [BSD_sqrt_sq_Q]
      exact (isIntegral_algHom_iff
        BSD_schaeferEmb0_Q.toRingHom.toIntAlgHom
        BSD_schaeferEmb0_Q.injective).mpr hz
    exact (mem_integralClosure_iff ℤ BSD_KbarQ).mpr
      (IsIntegral.of_pow (show 0 < 2 by norm_num) h2)⟩

theorem BSD_sqrtIntClosure_val_Q (z : BSD_SchaeferOL_Q) :
    (BSD_sqrtIntClosure_Q z : BSD_KbarQ)
      = BSD_sqrt_Q (BSD_schaeferEmb0_Q
        (z : BSD_SchaeferL_Q)) := rfl

/-- The square of the integral-closure square root is
    the canonical image of `z`. -/
theorem BSD_sqrtIntClosure_sq_Q (z : BSD_SchaeferOL_Q) :
    (BSD_sqrtIntClosure_Q z) ^ 2 = BSD_OLtoIntClosure_Q z := by
  apply Subtype.ext
  show (BSD_sqrtIntClosure_Q z : BSD_KbarQ) ^ 2
    = (BSD_OLtoIntClosure_Q z : BSD_KbarQ)
  rw [BSD_sqrtIntClosure_val_Q, BSD_sqrt_sq_Q,
    BSD_OLtoIntClosure_apply_Q]

/-- The square of the integral-closure square root, at
    the level of `ℚ̄` values. -/
theorem BSD_sqrtIntClosure_sq_val_Q (z : BSD_SchaeferOL_Q) :
    (BSD_sqrtIntClosure_Q z : BSD_KbarQ) ^ 2
      = BSD_schaeferEmb0_Q (z : BSD_SchaeferL_Q) := by
  have h2 := congrArg Subtype.val (BSD_sqrtIntClosure_sq_Q z)
  rw [BSD_OLtoIntClosure_apply_Q] at h2
  exact h2

/-- A member of the relative decomposition group at `L`
    fixes the embedded field `L` pointwise. -/
theorem BSD_emb0_fixed_of_mem_decompGroupRel_Q (𝔮 : BSD_PlaceQ)
    {σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ}
    (hσ : σ ∈ BSD_decompGroupRel_Q 𝔮 BSD_Lfield_Q)
    (x : BSD_SchaeferL_Q) :
    σ (BSD_schaeferEmb0_Q x) = BSD_schaeferEmb0_Q x := by
  have hmem : σ ∈ BSD_Lfield_Q.fixingSubgroup := hσ.2
  rw [IntermediateField.mem_fixingSubgroup_iff] at hmem
  apply hmem
  rw [BSD_Lfield_Q, AlgHom.mem_fieldRange]
  exact ⟨x, rfl⟩

/-- A member of the relative decomposition group sends a
    square root of an element of `ι₀(L)` to itself or its
    negative. -/
theorem BSD_sqrt_fixed_or_neg_Q (𝔮 : BSD_PlaceQ)
    {σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ}
    (hσ : σ ∈ BSD_decompGroupRel_Q 𝔮 BSD_Lfield_Q)
    (x : BSD_SchaeferL_Q) :
    σ (BSD_sqrt_Q (BSD_schaeferEmb0_Q x))
        = BSD_sqrt_Q (BSD_schaeferEmb0_Q x)
      ∨ σ (BSD_sqrt_Q (BSD_schaeferEmb0_Q x))
        = - BSD_sqrt_Q (BSD_schaeferEmb0_Q x) := by
  have hsq : (σ (BSD_sqrt_Q (BSD_schaeferEmb0_Q x))) ^ 2
      = (BSD_sqrt_Q (BSD_schaeferEmb0_Q x)) ^ 2 := by
    rw [← map_pow, BSD_sqrt_sq_Q,
      BSD_emb0_fixed_of_mem_decompGroupRel_Q 𝔮 hσ]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq

/-- The induced residue-field automorphism fixes the
    embedded finite residue field `κ(𝔮)` pointwise. -/
theorem BSD_residueAut_toResidueFieldL_Q (𝔮 : BSD_PlaceQ)
    {σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ}
    (hmap : Ideal.map (BSD_intClosureEquiv_Q σ).toRingHom
      𝔮.1 = 𝔮.1)
    (hfix : ∀ x : BSD_SchaeferL_Q,
      σ (BSD_schaeferEmb0_Q x) = BSD_schaeferEmb0_Q x)
    (x : BSD_SchaeferOL_Q ⧸ BSD_contractToL_Q 𝔮) :
    BSD_residueAut_Q 𝔮 σ hmap (BSD_toResidueFieldL_Q 𝔮 x)
      = BSD_toResidueFieldL_Q 𝔮 x := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [BSD_toResidueFieldL_mk_Q, BSD_residueAut_mk_Q]
  congr 1
  apply Subtype.ext
  show σ ((BSD_OLtoIntClosure_Q z : BSD_KbarQ))
    = (BSD_OLtoIntClosure_Q z : BSD_KbarQ)
  rw [BSD_OLtoIntClosure_apply_Q]
  exact hfix (z : BSD_SchaeferL_Q)

/-- The residue in `BSD_residueField_Q 𝔮` of the ratio
    of the two integral-closure square roots of the
    unit-part presentation: its square is the embedded
    unit part. -/
noncomputable def BSD_residueSqrtQuotient_Q (𝔮 : BSD_PlaceQ)
    (a : BSD_SchaeferSqClasses_Q) : BSD_residueField_Q 𝔮 :=
  BSD_toResidueField_Q 𝔮
      (BSD_sqrtIntClosure_Q (BSD_unitPartZ_Q 𝔮 a))
    / BSD_toResidueField_Q 𝔮
      (BSD_sqrtIntClosure_Q (BSD_unitPartB_Q 𝔮 a))

theorem BSD_residueSqrtQuotient_eq_Q (𝔮 : BSD_PlaceQ)
    (a : BSD_SchaeferSqClasses_Q) :
    BSD_residueSqrtQuotient_Q 𝔮 a
      = BSD_toResidueField_Q 𝔮
          (BSD_sqrtIntClosure_Q (BSD_unitPartZ_Q 𝔮 a))
        / BSD_toResidueField_Q 𝔮
          (BSD_sqrtIntClosure_Q (BSD_unitPartB_Q 𝔮 a)) := rfl

/-- **S-G2 AMENDED, the (⇐) direction.** If a square
    class has even valuation parity at the contracted
    prime and a square unit part in the finite residue
    field `κ(𝔮)`, and the residue characteristic is not
    `2`, then every element of the relative decomposition
    group at `L` fixes `√(ι₀ ã)`: the class splits at the
    place. This is one direction only; the converse is
    (LIFT), the open socket named in the module header. -/
theorem BSD_splitsAt_of_resSq_Q (𝔮 : BSD_PlaceQ)
    (a : BSD_SchaeferSqClasses_Q)
    (h2 : (2 : BSD_SchaeferOL_Q) ∉ BSD_contractToL_Q 𝔮)
    (h : BSD_resSq_Q 𝔮 a) : BSD_splitsAt_Q 𝔮 a := by
  obtain ⟨hpar, hsq⟩ := h
  obtain ⟨w, hw⟩ := hsq
  obtain ⟨k, hk⟩ := hpar
  obtain ⟨hz0, hb0, hz𝔭, hb𝔭, hzeq⟩ := BSD_unitPart_spec_Q 𝔮 a
  have hmkne : ∀ z : BSD_SchaeferOL_Q, z ∉ BSD_contractToL_Q 𝔮 →
      Ideal.Quotient.mk 𝔮.1 (BSD_sqrtIntClosure_Q z) ≠ 0 := by
    intro z hz𝔭
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem]
    intro hmem
    have h2mem : (BSD_sqrtIntClosure_Q z) ^ 2 ∈ 𝔮.1 := by
      rw [pow_two]
      exact 𝔮.1.mul_mem_left _ hmem
    rw [BSD_sqrtIntClosure_sq_Q] at h2mem
    exact hz𝔭 h2mem
  have hRne : BSD_residueSqrtQuotient_Q 𝔮 a ≠ 0 := by
    rw [BSD_residueSqrtQuotient_eq_Q]
    exact div_ne_zero (hmkne _ hz𝔭) (hmkne _ hb𝔭)
  have htoRes : ∀ z : BSD_SchaeferOL_Q,
      BSD_toResidueField_Q 𝔮 (BSD_OLtoIntClosure_Q z)
        = BSD_toResidueFieldL_Q 𝔮
          (Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) z) := by
    intro z
    rw [BSD_toResidueField_Q_apply, BSD_toResidueFieldL_mk_Q]
  have hRsq : (BSD_residueSqrtQuotient_Q 𝔮 a) ^ 2
      = BSD_toResidueFieldL_Q 𝔮 (BSD_unitPart_Q 𝔮 a) := by
    rw [BSD_residueSqrtQuotient_eq_Q, div_pow, ← map_pow,
      ← map_pow, BSD_sqrtIntClosure_sq_Q,
      BSD_sqrtIntClosure_sq_Q, htoRes, htoRes, ← map_div₀,
      ← BSD_unitPart_eq_Q]
  have hReq : BSD_residueSqrtQuotient_Q 𝔮 a
      = BSD_toResidueFieldL_Q 𝔮 w
    ∨ BSD_residueSqrtQuotient_Q 𝔮 a
      = - BSD_toResidueFieldL_Q 𝔮 w := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [hRsq, hw, map_mul, pow_two]
  have hchar : (2 : BSD_residueField_Q 𝔮) ≠ 0 := by
    have hcast : ((2 : ℕ) : BSD_residueField_Q 𝔮) ≠ 0 := by
      intro hc
      have hmem : ((2 : ℕ) : BSD_IntClosureQ) ∈ 𝔮.1 := by
        have h0 : Ideal.Quotient.mk 𝔮.1
            ((2 : ℕ) : BSD_IntClosureQ) = 0 := by
          rw [map_natCast]; exact hc
        exact Ideal.Quotient.eq_zero_iff_mem.mp h0
      have hOL : BSD_OLtoIntClosure_Q ((2 : ℕ) : BSD_SchaeferOL_Q)
          = ((2 : ℕ) : BSD_IntClosureQ) := map_natCast _ _
      have hmem2 : ((2 : ℕ) : BSD_SchaeferOL_Q)
          ∈ BSD_contractToL_Q 𝔮 :=
        Ideal.mem_comap.mpr (hOL.symm ▸ hmem)
      have h2' : ((2 : ℕ) : BSD_SchaeferOL_Q)
          = (2 : BSD_SchaeferOL_Q) := Nat.cast_ofNat
      exact h2 (h2' ▸ hmem2)
    intro h20
    exact hcast (by rw [Nat.cast_ofNat]; exact h20)
  have hratio2 : (((BSD_sqrtIntClosure_Q
        (BSD_unitPartZ_Q 𝔮 a)) : BSD_KbarQ)
      / ((BSD_sqrtIntClosure_Q
        (BSD_unitPartB_Q 𝔮 a)) : BSD_KbarQ)) ^ 2
      = BSD_schaeferEmb0_Q
        ((BSD_unitAdjust_Q 𝔮 a : BSD_SchaeferL_Q)) := by
    rw [div_pow, BSD_sqrtIntClosure_sq_val_Q,
      BSD_sqrtIntClosure_sq_val_Q, ← map_div₀, ← hzeq]
  have hratio : BSD_sqrt_Q (BSD_schaeferEmb0_Q
        ((BSD_unitAdjust_Q 𝔮 a : BSD_SchaeferL_Q)))
      = ((BSD_sqrtIntClosure_Q (BSD_unitPartZ_Q 𝔮 a))
          : BSD_KbarQ)
        / ((BSD_sqrtIntClosure_Q (BSD_unitPartB_Q 𝔮 a))
          : BSD_KbarQ)
    ∨ BSD_sqrt_Q (BSD_schaeferEmb0_Q
        ((BSD_unitAdjust_Q 𝔮 a : BSD_SchaeferL_Q)))
      = - (((BSD_sqrtIntClosure_Q (BSD_unitPartZ_Q 𝔮 a))
          : BSD_KbarQ)
        / ((BSD_sqrtIntClosure_Q (BSD_unitPartB_Q 𝔮 a))
          : BSD_KbarQ)) := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [BSD_sqrt_sq_Q, hratio2]
  have hpow : (BSD_uniformizerUnit_Q 𝔮)
        ^ (BSD_valuationParity_Q (BSD_contractToL_Q 𝔮) a)
      = ((BSD_uniformizerUnit_Q 𝔮) ^ k) ^ 2 := by
    rw [hk, zpow_add, pow_two]
  have hunit : BSD_classRep_Q a = BSD_unitAdjust_Q 𝔮 a
      * ((BSD_uniformizerUnit_Q 𝔮 ^ k) ^ 2) := by
    have hã : BSD_classRep_Q a = BSD_unitAdjust_Q 𝔮 a
        * (BSD_uniformizerUnit_Q 𝔮)
          ^ (BSD_valuationParity_Q (BSD_contractToL_Q 𝔮) a) := by
      unfold BSD_unitAdjust_Q
      rw [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero,
        mul_one]
    rw [hpow] at hã
    exact hã
  have hι : BSD_schaeferEmb0_Q
        ((BSD_classRep_Q a : BSD_SchaeferL_Q))
      = BSD_schaeferEmb0_Q
          ((BSD_unitAdjust_Q 𝔮 a : BSD_SchaeferL_Q))
        * (BSD_schaeferEmb0_Q
            (((BSD_uniformizerUnit_Q 𝔮 ^ k
              : BSD_SchaeferL_Qˣ)) : BSD_SchaeferL_Q)) ^ 2 := by
    have hval := congrArg
      (fun u : BSD_SchaeferL_Qˣ => (u : BSD_SchaeferL_Q)) hunit
    rw [Units.val_mul, Units.val_pow_eq_pow_val] at hval
    rw [hval, map_mul, map_pow]
  have hsqrtã : BSD_sqrt_Q (BSD_schaeferEmb0_Q
        ((BSD_classRep_Q a : BSD_SchaeferL_Q)))
      = BSD_sqrt_Q (BSD_schaeferEmb0_Q
          ((BSD_unitAdjust_Q 𝔮 a : BSD_SchaeferL_Q)))
        * BSD_schaeferEmb0_Q
          (((BSD_uniformizerUnit_Q 𝔮 ^ k
            : BSD_SchaeferL_Qˣ)) : BSD_SchaeferL_Q)
    ∨ BSD_sqrt_Q (BSD_schaeferEmb0_Q
        ((BSD_classRep_Q a : BSD_SchaeferL_Q)))
      = - (BSD_sqrt_Q (BSD_schaeferEmb0_Q
          ((BSD_unitAdjust_Q 𝔮 a : BSD_SchaeferL_Q)))
        * BSD_schaeferEmb0_Q
          (((BSD_uniformizerUnit_Q 𝔮 ^ k
            : BSD_SchaeferL_Qˣ)) : BSD_SchaeferL_Q)) := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [BSD_sqrt_sq_Q, mul_pow, BSD_sqrt_sq_Q, hι]
  intro σ hσ
  have hmap : Ideal.map (BSD_intClosureEquiv_Q σ).toRingHom
      𝔮.1 = 𝔮.1 :=
    ((BSD_mem_decompGroupRel_Q 𝔮 BSD_Lfield_Q σ).mp hσ).1
  have hfix : ∀ x : BSD_SchaeferL_Q, σ (BSD_schaeferEmb0_Q x)
      = BSD_schaeferEmb0_Q x :=
    fun x => BSD_emb0_fixed_of_mem_decompGroupRel_Q 𝔮 hσ x
  have hσtoRes : ∀ x : BSD_IntClosureQ,
      BSD_residueAut_Q 𝔮 σ hmap (BSD_toResidueField_Q 𝔮 x)
        = BSD_toResidueField_Q 𝔮
          ((BSD_intClosureEquiv_Q σ) x) := by
    intro x
    rw [BSD_toResidueField_Q_apply, BSD_residueAut_mk_Q,
      BSD_toResidueField_Q_apply]
  have hσR : BSD_residueAut_Q 𝔮 σ hmap
        (BSD_residueSqrtQuotient_Q 𝔮 a)
      = BSD_residueSqrtQuotient_Q 𝔮 a := by
    rcases hReq with hR | hR
    · rw [hR]
      exact BSD_residueAut_toResidueFieldL_Q 𝔮 hmap hfix w
    · rw [hR, map_neg,
        BSD_residueAut_toResidueFieldL_Q 𝔮 hmap hfix w]
  have hcase : ∀ z : BSD_SchaeferOL_Q,
      (BSD_intClosureEquiv_Q σ) (BSD_sqrtIntClosure_Q z)
          = BSD_sqrtIntClosure_Q z
        ∨ (BSD_intClosureEquiv_Q σ) (BSD_sqrtIntClosure_Q z)
          = - BSD_sqrtIntClosure_Q z := by
    intro z
    rcases BSD_sqrt_fixed_or_neg_Q 𝔮 hσ
      (z : BSD_SchaeferL_Q) with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  have hσRneg : ∀ (hz : (BSD_intClosureEquiv_Q σ)
        (BSD_sqrtIntClosure_Q (BSD_unitPartZ_Q 𝔮 a))
        = BSD_sqrtIntClosure_Q (BSD_unitPartZ_Q 𝔮 a))
      (hb : (BSD_intClosureEquiv_Q σ)
        (BSD_sqrtIntClosure_Q (BSD_unitPartB_Q 𝔮 a))
        = - BSD_sqrtIntClosure_Q (BSD_unitPartB_Q 𝔮 a)),
      BSD_residueAut_Q 𝔮 σ hmap
          (BSD_residueSqrtQuotient_Q 𝔮 a)
        = - (BSD_residueSqrtQuotient_Q 𝔮 a) := by
    intro hz hb
    rw [BSD_residueSqrtQuotient_eq_Q, map_div₀, hσtoRes,
      hσtoRes, hz, hb, map_neg, div_neg]
  have hσRneg' : ∀ (hz : (BSD_intClosureEquiv_Q σ)
        (BSD_sqrtIntClosure_Q (BSD_unitPartZ_Q 𝔮 a))
        = - BSD_sqrtIntClosure_Q (BSD_unitPartZ_Q 𝔮 a))
      (hb : (BSD_intClosureEquiv_Q σ)
        (BSD_sqrtIntClosure_Q (BSD_unitPartB_Q 𝔮 a))
        = BSD_sqrtIntClosure_Q (BSD_unitPartB_Q 𝔮 a)),
      BSD_residueAut_Q 𝔮 σ hmap
          (BSD_residueSqrtQuotient_Q 𝔮 a)
        = - (BSD_residueSqrtQuotient_Q 𝔮 a) := by
    intro hz hb
    rw [BSD_residueSqrtQuotient_eq_Q, map_div₀, hσtoRes,
      hσtoRes, hz, hb, map_neg, neg_div]
  have hcontra : ∀ (hneg : BSD_residueAut_Q 𝔮 σ hmap
        (BSD_residueSqrtQuotient_Q 𝔮 a)
      = - (BSD_residueSqrtQuotient_Q 𝔮 a)), False := by
    intro hneg
    have hρeq2 : (BSD_residueSqrtQuotient_Q 𝔮 a)
      = - (BSD_residueSqrtQuotient_Q 𝔮 a) :=
      hσR.symm.trans hneg
    have h20 : (2 : BSD_residueField_Q 𝔮)
        * (BSD_residueSqrtQuotient_Q 𝔮 a)
        = 0 := by
      rw [two_mul]
      exact eq_neg_iff_add_eq_zero.mp hρeq2
    rcases mul_eq_zero.mp h20 with h20' | h20'
    · exact hchar h20'
    · exact hRne h20'
  rcases hcase (BSD_unitPartZ_Q 𝔮 a) with hz | hz <;>
    rcases hcase (BSD_unitPartB_Q 𝔮 a) with hb | hb
  · have hσz : σ ((BSD_sqrtIntClosure_Q
          (BSD_unitPartZ_Q 𝔮 a)) : BSD_KbarQ)
        = ((BSD_sqrtIntClosure_Q
          (BSD_unitPartZ_Q 𝔮 a)) : BSD_KbarQ) :=
      congrArg Subtype.val hz
    have hσb : σ ((BSD_sqrtIntClosure_Q
          (BSD_unitPartB_Q 𝔮 a)) : BSD_KbarQ)
        = ((BSD_sqrtIntClosure_Q
          (BSD_unitPartB_Q 𝔮 a)) : BSD_KbarQ) :=
      congrArg Subtype.val hb
    have hsqrtu : σ (BSD_sqrt_Q (BSD_schaeferEmb0_Q
          ((BSD_unitAdjust_Q 𝔮 a : BSD_SchaeferL_Q))))
        = BSD_sqrt_Q (BSD_schaeferEmb0_Q
          ((BSD_unitAdjust_Q 𝔮 a : BSD_SchaeferL_Q))) := by
      rcases hratio with hr | hr
      · rw [hr, map_div₀, hσz, hσb]
      · rw [hr, map_neg, map_div₀, hσz, hσb]
    rcases hsqrtã with hã | hã
    · rw [hã, map_mul, hsqrtu, hfix]
    · rw [hã, map_neg, map_mul, hsqrtu, hfix]
  · exact absurd (hσRneg hz hb) (fun hneg => hcontra hneg)
  · exact absurd (hσRneg' hz hb) (fun hneg => hcontra hneg)
  · have hσz : σ ((BSD_sqrtIntClosure_Q
          (BSD_unitPartZ_Q 𝔮 a)) : BSD_KbarQ)
        = - ((BSD_sqrtIntClosure_Q
          (BSD_unitPartZ_Q 𝔮 a)) : BSD_KbarQ) :=
      congrArg Subtype.val hz
    have hσb : σ ((BSD_sqrtIntClosure_Q
          (BSD_unitPartB_Q 𝔮 a)) : BSD_KbarQ)
        = - ((BSD_sqrtIntClosure_Q
          (BSD_unitPartB_Q 𝔮 a)) : BSD_KbarQ) :=
      congrArg Subtype.val hb
    have hsqrtu : σ (BSD_sqrt_Q (BSD_schaeferEmb0_Q
          ((BSD_unitAdjust_Q 𝔮 a : BSD_SchaeferL_Q))))
        = BSD_sqrt_Q (BSD_schaeferEmb0_Q
          ((BSD_unitAdjust_Q 𝔮 a : BSD_SchaeferL_Q))) := by
      rcases hratio with hr | hr
      · rw [hr, map_div₀, hσz, hσb, div_neg, neg_div, neg_neg]
      · rw [hr, map_neg, map_div₀, hσz, hσb, div_neg, neg_div, neg_neg]
    rcases hsqrtã with hã | hã
    · rw [hã, map_mul, hsqrtu, hfix]
    · rw [hã, map_neg, map_mul, hsqrtu, hfix]

end Towers.BSD
