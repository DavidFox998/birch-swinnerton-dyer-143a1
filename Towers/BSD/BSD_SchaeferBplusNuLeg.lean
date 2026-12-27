import Towers.BSD.BSD_SchaeferBplusBetaCriteria
import Towers.BSD.BSD_SchaeferG3Norm
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# (d) BUILD, (A1) — `BSD_SchaeferBplusNuLeg`

The L/ℚ residue-norm character formula (BUILD-D-RECORD-2026-12-26
§3, the (A1) piece): the ν-leg forms as class statements at 11
and 13, generalizing ACoreRows' landed ν-par statements
(DESIGN-D3-RECORD-2026-12-26 §3–§4).

* ν-leg-11: `legPinA_11a (ratClassOf (NormSq x)) = legPinA_11a x`
  (the `𝔭₁₁ᵦ` contribution vanishes: its ramification index
  is `2`);
* ν-leg-13: `legPinA_13a (ratClassOf (NormSq x))
    = legPinA_13a x + legPinA_13b x`
  (both ramification indices are `1`; the `𝔭₁₃ᵦ` character is
  read back through the `𝔽₁₆₉/𝔽₁₃` residue-norm identity).

Hypothesis-free machinery: none of the four named B-L5
hypotheses is used.
-/

namespace Towers.BSD

open scoped TensorProduct

/-! ## Part 1: the computation lemma (C1)

The pinned leg of `classOf u` is the quadratic character of
the residue quotient of ANY presentation of the pinned
adjust of `u` itself (not just of the chosen class
representative): the two adjusts differ by the square of a
contract-unit. -/

open Classical in
/-- **(A1) computation lemma (C1)**: the pinned leg of a
    class `classOf u` is read off any presentation of the
    pinned adjust of `u`. -/
theorem BSD_legPinA_classOf_of_presentation_Q
    (𝔮 : BSD_PlaceQ) (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮) π = 1)
    (u : BSD_SchaeferL_Qˣ) {z b : BSD_SchaeferOL_Q}
    (hz : z ≠ 0) (hb : b ≠ 0)
    (hzm : z ∉ BSD_contractToL_Q 𝔮)
    (hbm : b ∉ BSD_contractToL_Q 𝔮)
    (hpres : ((u * π ^ (-(BSD_valuationFrac_Q
        (BSD_contractToL_Q 𝔮) u)) : BSD_SchaeferL_Qˣ)
        : BSD_SchaeferL_Q)
      = (z : BSD_SchaeferL_Q) / (b : BSD_SchaeferL_Q)) :
    BSD_legPinA_Q 𝔮 π hπ (BSD_SchaeferClassOf_Q u)
      = if IsSquare (Ideal.Quotient.mk
            (BSD_contractToL_Q 𝔮) z
          / Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) b)
        then 0 else 1 := by
  classical
  haveI : NeZero (BSD_contractToL_Q 𝔮) :=
    ⟨BSD_contractToL_ne_bot_Q 𝔮⟩
  haveI : (BSD_contractToL_Q 𝔮).IsMaximal :=
    BSD_contractToL_isMaximal_Q 𝔮
  haveI : Fintype (BSD_SchaeferOL_Q
      ⧸ BSD_contractToL_Q 𝔮) := Fintype.ofFinite _
  set 𝔓 := BSD_contractToL_Q 𝔮 with h𝔓
  -- the chosen representative differs from `u` by a square
  set rep := BSD_classRep_Q (BSD_SchaeferClassOf_Q u) with hrep
  have hclass : BSD_SchaeferClassOf_Q rep
      = BSD_SchaeferClassOf_Q u := BSD_classOf_classRep_Q _
  have hmem : rep⁻¹ * u ∈ BSD_SchaeferSqSub_Q :=
    (QuotientGroup.eq).mp hclass
  obtain ⟨s, hs⟩ := (BSD_SchaeferSqSub_mem_Q _).mp hmem
  have hu_eq : u = rep * (s * s) := by
    rw [hs]; exact (mul_inv_cancel_left rep u).symm
  -- valuations
  have hpar : BSD_valuationParity_Q 𝔓
        (BSD_SchaeferClassOf_Q u)
      = BSD_valuationFrac_Q 𝔓 rep := rfl
  have hval : BSD_valuationFrac_Q 𝔓 u
      = BSD_valuationFrac_Q 𝔓 rep
        + 2 * BSD_valuationFrac_Q 𝔓 s := by
    conv_lhs => rw [hu_eq]
    rw [BSD_valuationFrac_mul_Q, BSD_valuationFrac_mul_Q]
    ring
  -- the adjust of `u` is the adjust of `rep` times a square
  set t : BSD_SchaeferL_Qˣ :=
    s * π ^ (-(BSD_valuationFrac_Q 𝔓 s)) with ht
  have htval : BSD_valuationFrac_Q 𝔓 t = 0 := by
    rw [ht, BSD_valuationFrac_mul_Q,
      BSD_valuationFrac_zpow_Q, hπ]
    simp
  have hval' : BSD_valuationFrac_Q 𝔓 (rep * (s * s))
      = BSD_valuationFrac_Q 𝔓 rep
        + 2 * BSD_valuationFrac_Q 𝔓 s := by
    rw [BSD_valuationFrac_mul_Q, BSD_valuationFrac_mul_Q]
    ring
  have hadj : (u * π ^ (-(BSD_valuationFrac_Q 𝔓 u))
        : BSD_SchaeferL_Qˣ)
      = (rep * π ^ (-(BSD_valuationFrac_Q 𝔓 rep)))
        * (t * t) := by
    have e1 : π ^ (-(BSD_valuationFrac_Q 𝔓 rep
          + 2 * BSD_valuationFrac_Q 𝔓 s))
        = π ^ (-(BSD_valuationFrac_Q 𝔓 rep))
          * (π ^ (-(BSD_valuationFrac_Q 𝔓 s))
            * π ^ (-(BSD_valuationFrac_Q 𝔓 s))) := by
      rw [← zpow_add, ← zpow_add]; congr 1; ring
    have e2 : (rep * (s * s))
          * π ^ (-(BSD_valuationFrac_Q 𝔓 rep
            + 2 * BSD_valuationFrac_Q 𝔓 s))
        = (rep * π ^ (-(BSD_valuationFrac_Q 𝔓 rep)))
          * ((s * π ^ (-(BSD_valuationFrac_Q 𝔓 s)))
            * (s * π ^ (-(BSD_valuationFrac_Q 𝔓 s)))) := by
      rw [e1]; ac_rfl
    rw [← hval', ← hu_eq, ← ht] at e2
    exact e2
  -- a unit presentation of `t`
  obtain ⟨zt, bt, hzt0, hbt0, hztm, hbtm, htpres⟩ :=
    BSD_exists_unitRep_Q 𝔮 t htval
  -- hence a presentation of the adjust of `rep`
  have hrepPres : ((rep * π ^ (-(BSD_valuationFrac_Q 𝔓 rep))
        : BSD_SchaeferL_Qˣ) : BSD_SchaeferL_Q)
      = ((z * bt * bt : BSD_SchaeferOL_Q)
          : BSD_SchaeferL_Q)
        / ((b * zt * zt : BSD_SchaeferOL_Q)
          : BSD_SchaeferL_Q) := by
    have htL : ((t : BSD_SchaeferL_Qˣ) : BSD_SchaeferL_Q)
        = (zt : BSD_SchaeferL_Q) / (bt : BSD_SchaeferL_Q) :=
      htpres
    have hztL : (zt : BSD_SchaeferL_Q) ≠ 0 :=
      BSD_OL_coe_ne_zero_Q hzt0
    have hbtL : (bt : BSD_SchaeferL_Q) ≠ 0 :=
      BSD_OL_coe_ne_zero_Q hbt0
    have hbL : (b : BSD_SchaeferL_Q) ≠ 0 :=
      BSD_OL_coe_ne_zero_Q hb
    have hzL : (z : BSD_SchaeferL_Q) ≠ 0 :=
      BSD_OL_coe_ne_zero_Q hz
    have h1b := congrArg
      (fun v : BSD_SchaeferL_Qˣ => (v : BSD_SchaeferL_Q)) hadj
    simp only [Units.val_mul, htL] at h1b
    have h1 : ((rep * π ^ (-(BSD_valuationFrac_Q 𝔓 rep))
          : BSD_SchaeferL_Qˣ) : BSD_SchaeferL_Q)
        * (((zt : BSD_SchaeferL_Q) / (bt : BSD_SchaeferL_Q))
          * ((zt : BSD_SchaeferL_Q)
            / (bt : BSD_SchaeferL_Q)))
        = (z : BSD_SchaeferL_Q) / (b : BSD_SchaeferL_Q) :=
      h1b.symm.trans hpres
    have hX : ((rep * π ^ (-(BSD_valuationFrac_Q 𝔓 rep))
          : BSD_SchaeferL_Qˣ) : BSD_SchaeferL_Q)
        = ((z : BSD_SchaeferL_Q) / (b : BSD_SchaeferL_Q))
          / (((zt : BSD_SchaeferL_Q) / (bt : BSD_SchaeferL_Q))
            * ((zt : BSD_SchaeferL_Q)
              / (bt : BSD_SchaeferL_Q))) := by
      rw [eq_div_iff (mul_ne_zero (div_ne_zero hztL hbtL)
        (div_ne_zero hztL hbtL))]
      exact h1
    rw [hX]; push_cast; field_simp
  -- the unit part of the class, via this presentation
  have hup : BSD_unitPartPinA_Q 𝔮 π hπ
        (BSD_SchaeferClassOf_Q u)
      = Ideal.Quotient.mk 𝔓 (z * bt * bt)
        / Ideal.Quotient.mk 𝔓 (b * zt * zt) := by
    have hpres' : (BSD_unitAdjustPinA_Q 𝔮 π
          (BSD_SchaeferClassOf_Q u) : BSD_SchaeferL_Q)
        = ((z * bt * bt : BSD_SchaeferOL_Q)
            : BSD_SchaeferL_Q)
          / ((b * zt * zt : BSD_SchaeferOL_Q)
            : BSD_SchaeferL_Q) := by
      rw [BSD_unitAdjustPinA_Q, hpar]; exact hrepPres
    have hprime : 𝔓.IsPrime :=
      BSD_contractToL_isMaximal_Q 𝔮 |>.isPrime
    have hnum0 : z * bt * bt ≠ 0 :=
      mul_ne_zero (mul_ne_zero hz hbt0) hbt0
    have hden0 : b * zt * zt ≠ 0 :=
      mul_ne_zero (mul_ne_zero hb hzt0) hzt0
    have hnumm : z * bt * bt ∉ 𝔓 := by
      intro hmem
      rw [hprime.mul_mem_iff_mem_or_mem] at hmem
      rcases hmem with h | h
      · rw [hprime.mul_mem_iff_mem_or_mem] at h
        exact h.elim hzm hbtm
      · exact hbtm h
    have hdenm : b * zt * zt ∉ 𝔓 := by
      intro hmem
      rw [hprime.mul_mem_iff_mem_or_mem] at hmem
      rcases hmem with h | h
      · rw [hprime.mul_mem_iff_mem_or_mem] at h
        exact h.elim hbm hztm
      · exact hztm h
    exact BSD_unitPartPinA_eq_of_presentation_Q 𝔮 π hπ _
      hnum0 hden0 hnumm hdenm hpres'
  -- the two residue quotients differ by a square
  have hmkz : Ideal.Quotient.mk 𝔓 z ≠ 0 :=
    fun h => hzm (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hmkb : Ideal.Quotient.mk 𝔓 b ≠ 0 :=
    fun h => hbm (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hmkzt : Ideal.Quotient.mk 𝔓 zt ≠ 0 :=
    fun h => hztm (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hmkbt : Ideal.Quotient.mk 𝔓 bt ≠ 0 :=
    fun h => hbtm (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hquot : Ideal.Quotient.mk 𝔓 (z * bt * bt)
        / Ideal.Quotient.mk 𝔓 (b * zt * zt)
      = (Ideal.Quotient.mk 𝔓 z / Ideal.Quotient.mk 𝔓 b)
        * ((Ideal.Quotient.mk 𝔓 bt
            / Ideal.Quotient.mk 𝔓 zt)
          * (Ideal.Quotient.mk 𝔓 bt
            / Ideal.Quotient.mk 𝔓 zt)) := by
    simp only [map_mul]
    field_simp
  have hsq : IsSquare ((Ideal.Quotient.mk 𝔓 bt
        / Ideal.Quotient.mk 𝔓 zt)
      * (Ideal.Quotient.mk 𝔓 bt
        / Ideal.Quotient.mk 𝔓 zt)) :=
    ⟨Ideal.Quotient.mk 𝔓 bt / Ideal.Quotient.mk 𝔓 zt,
      by ring⟩
  have hww : (Ideal.Quotient.mk 𝔓 bt
        / Ideal.Quotient.mk 𝔓 zt)
      * (Ideal.Quotient.mk 𝔓 bt
        / Ideal.Quotient.mk 𝔓 zt) ≠ 0 :=
    mul_ne_zero (div_ne_zero hmkbt hmkzt)
      (div_ne_zero hmkbt hmkzt)
  have hpa : Ideal.Quotient.mk 𝔓 z
      / Ideal.Quotient.mk 𝔓 b ≠ 0 := div_ne_zero hmkz hmkb
  have hiff : IsSquare (Ideal.Quotient.mk 𝔓 (z * bt * bt)
        / Ideal.Quotient.mk 𝔓 (b * zt * zt))
      ↔ IsSquare (Ideal.Quotient.mk 𝔓 z
        / Ideal.Quotient.mk 𝔓 b) := by
    rw [hquot, BSD_isSquare_mul_iff_finA_Q hpa hww]
    constructor
    · intro h; exact h.mpr hsq
    · intro h; exact ⟨fun _ => hsq, fun _ => h⟩
  unfold BSD_legPinA_Q
  rw [hup]
  by_cases h : IsSquare (Ideal.Quotient.mk 𝔓 z
      / Ideal.Quotient.mk 𝔓 b)
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun hh => h (hiff.mp hh)), if_neg h]

/-! ## Part 2: valuations of rational integers at the
    primes above `p` (C0 helpers)

For a prime `𝔓` of `𝓞_L` above the rational prime `p`
with ramification index `1`, the `𝔓`-adic valuation of a
rational integer is its `p`-adic valuation. -/

/-- The norm of an integral rational integer: for
    `m : ℕ`, `N_{L/ℚ}((m : 𝓞_L)) = m ^ 3` as an integer
    norm (the field has degree `3`). -/
theorem BSD_norm_intCast_natCast_Q (m : ℕ) :
    Algebra.norm ℤ ((m : BSD_SchaeferOL_Q)) = (m : ℤ) ^ 3 := by
  have h1 : ((Algebra.norm ℤ ((m : BSD_SchaeferOL_Q)) : ℤ)
        : ℚ)
      = Algebra.norm ℚ (((m : BSD_SchaeferOL_Q)
          : BSD_SchaeferL_Q)) := Algebra.coe_norm_int _
  have h2 : (((m : BSD_SchaeferOL_Q)) : BSD_SchaeferL_Q)
      = BSD_SchaeferElt_Q (m : ℚ) 0 0 := by
    have h3 : ((m : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q)
        = ((BSD_SchaeferIntEltO_Q (m : ℤ) 0 0
            : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q) := by
      congr 1
      apply Subtype.ext
      simp [BSD_SchaeferIntEltO_Q]
    rw [h3, BSD_SchaeferIntEltO_coe_Q]
    simp [BSD_SchaeferElt_Q]
  rw [h2, BSD_SchaeferNorm_formula_Q] at h1
  have h3 : (Algebra.norm ℤ ((m : BSD_SchaeferOL_Q)) : ℚ)
      = ((m : ℤ) ^ 3 : ℚ) := by
    rw [h1]; push_cast; ring
  exact_mod_cast h3

/-- **Vanishing at `𝔭₁₁ₐ`**: a rational integer prime to
    `11` has vanishing `𝔭₁₁ₐ`-factorization (from the
    integral ν-par identity at `11` and the vanishing of
    the `11`-adic valuation of its norm). -/
theorem BSD_factorization_natCast_eq_zero_at_pi11aO_Q
    (m : ℕ) (hm : m ≠ 0) (hndvd : ¬ 11 ∣ m) :
    factorization (Ideal.span {(m : BSD_SchaeferOL_Q)})
        (Ideal.span {BSD_SchaeferPi11aO_Q}) = 0 := by
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have hz : (m : BSD_SchaeferOL_Q) ≠ 0 := by exact_mod_cast hm
  have h := BSD_padicValRat_norm_elevenA_Q
    (m : BSD_SchaeferOL_Q) hz
  rw [BSD_norm_intCast_natCast_Q] at h
  have hval : padicValRat 11 (((m : ℤ) ^ 3 : ℤ) : ℚ) = 0 := by
    have h1 : (((m : ℤ) ^ 3 : ℤ) : ℚ) = (m : ℚ) ^ 3 := by
      push_cast; ring
    rw [h1, padicValRat.pow, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd hndvd]
    simp
  rw [hval] at h
  omega

/-- **Vanishing at `𝔭₁₃ₐ`**: a rational integer prime to
    `13` has vanishing `𝔭₁₃ₐ`-factorization. -/
theorem BSD_factorization_natCast_eq_zero_at_pi13aO_Q
    (m : ℕ) (hm : m ≠ 0) (hndvd : ¬ 13 ∣ m) :
    factorization (Ideal.span {(m : BSD_SchaeferOL_Q)})
        (Ideal.span {BSD_SchaeferPi13aO_Q}) = 0 := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have hz : (m : BSD_SchaeferOL_Q) ≠ 0 := by exact_mod_cast hm
  have h := BSD_padicValRat_norm_thirteenA_Q
    (m : BSD_SchaeferOL_Q) hz
  rw [BSD_norm_intCast_natCast_Q] at h
  have hval : padicValRat 13 (((m : ℤ) ^ 3 : ℤ) : ℚ) = 0 := by
    have h1 : (((m : ℤ) ^ 3 : ℤ) : ℚ) = (m : ℚ) ^ 3 := by
      push_cast; ring
    rw [h1, padicValRat.pow, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd hndvd]
    simp
  rw [hval] at h
  omega

/-- **Factorization of a rational integer at a prime
    above `p` of ramification index `1`**, given the
    vanishing at integers prime to `p`: the
    `𝔓`-factorization of `(n)` is the `p`-adic
    factorization of `n`. -/
theorem BSD_factorization_natCast_at_Q
    {p : ℕ} (hp : Nat.Prime p)
    {𝔓 : Ideal BSD_SchaeferOL_Q}
    (hpfact : factorization (Ideal.span
        {(p : BSD_SchaeferOL_Q)}) 𝔓 = 1)
    (hvanish : ∀ m : ℕ, m ≠ 0 → ¬ p ∣ m →
      factorization (Ideal.span {(m : BSD_SchaeferOL_Q)}) 𝔓
        = 0)
    (n : ℕ) (hn : n ≠ 0) :
    factorization (Ideal.span {(n : BSD_SchaeferOL_Q)}) 𝔓
      = n.factorization p := by
  classical
  set k := n.factorization p with hk
  set m := n / p ^ k with hm
  have hpkdvd : p ^ k ∣ n := by
    have hle : (p ^ k).factorization ≤ n.factorization := by
      rw [hp.factorization_pow]
      exact Finsupp.single_le_iff.mpr le_rfl
    exact (Nat.factorization_le_iff_dvd
      (pow_ne_zero k hp.ne_zero) hn).mp hle
  have hdecomp : n = p ^ k * m :=
    (Nat.mul_div_cancel' hpkdvd).symm
  have hm0 : m ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hdecomp; exact hn hdecomp
  have hndvd : ¬ p ∣ m := by
    intro hdvd
    have h1 : p ^ (k + 1) ∣ n := by
      rw [hdecomp, pow_succ]
      exact mul_dvd_mul_left _ hdvd
    exact Nat.pow_succ_factorization_not_dvd hn hp h1
  have hp0 : (p : BSD_SchaeferOL_Q) ≠ 0 := by
    exact_mod_cast hp.ne_zero
  have hm0' : (m : BSD_SchaeferOL_Q) ≠ 0 := by
    exact_mod_cast hm0
  have hcast : (n : BSD_SchaeferOL_Q)
      = (p : BSD_SchaeferOL_Q) ^ k
        * (m : BSD_SchaeferOL_Q) := by
    rw [hdecomp]; push_cast; ring
  rw [hcast, BSD_factorization_span_mul_Q
      (pow_ne_zero k hp0) hm0' 𝔓,
    show Ideal.span {((p : BSD_SchaeferOL_Q)) ^ k}
        = (Ideal.span {(p : BSD_SchaeferOL_Q)}) ^ k from
      (Ideal.span_singleton_pow ..).symm,
    factorization_pow, hvanish m hm0 hndvd]
  simp [hpfact]

/-- The `ℤ`-cast form of the factorization computation. -/
theorem BSD_factorization_intCast_at_Q
    {p : ℕ} (hp : Nat.Prime p)
    {𝔓 : Ideal BSD_SchaeferOL_Q}
    (hpfact : factorization (Ideal.span
        {(p : BSD_SchaeferOL_Q)}) 𝔓 = 1)
    (hvanish : ∀ m : ℕ, m ≠ 0 → ¬ p ∣ m →
      factorization (Ideal.span {(m : BSD_SchaeferOL_Q)}) 𝔓
        = 0)
    (n : ℤ) (hn : n ≠ 0) :
    factorization (Ideal.span {(n : BSD_SchaeferOL_Q)}) 𝔓
      = n.natAbs.factorization p := by
  have hna0 : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
  by_cases hn0 : 0 ≤ n
  · have hcast : (n : BSD_SchaeferOL_Q)
        = ((n.natAbs : ℕ) : BSD_SchaeferOL_Q) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hn0]
    rw [hcast]
    exact BSD_factorization_natCast_at_Q hp hpfact hvanish _
      hna0
  · have hcast : (n : BSD_SchaeferOL_Q)
        = -((n.natAbs : ℕ) : BSD_SchaeferOL_Q) := by
      rw [← Int.cast_natCast,
        Int.ofNat_natAbs_of_nonpos (le_of_not_ge hn0)]
      simp
    rw [hcast, Ideal.span_singleton_neg]
    exact BSD_factorization_natCast_at_Q hp hpfact hvanish _
      hna0

/-- The `𝔭₁₁ₐ`-factorization of the rational prime `11`
    is `1` (from `(11) = 𝔭₁₁ₐ · 𝔭₁₁ᵦ²`). -/
theorem BSD_factorization_eleven_at_pi11aO_Q :
    factorization (Ideal.span {(11 : BSD_SchaeferOL_Q)})
        (Ideal.span {BSD_SchaeferPi11aO_Q}) = 1 := by
  rw [BSD_SchaeferFactorization_eleven_Q]
  simp [BSD_span_pi11aO_ne_pi11bO_Q]

/-- The `𝔭₁₃ₐ`-factorization of the rational prime `13`
    is `1` (from `(13) = 𝔭₁₃ₐ · 𝔭₁₃ᵦ`). -/
theorem BSD_factorization_thirteen_at_pi13aO_Q :
    factorization (Ideal.span {(13 : BSD_SchaeferOL_Q)})
        (Ideal.span {BSD_SchaeferPi13aO_Q}) = 1 := by
  rw [BSD_SchaeferFactorization_thirteen_Q]
  simp [BSD_span_pi13aO_ne_pi13bO_Q]

/-- **(C0) at `𝔭₁₁ₐ`**: the fractional valuation of an
    embedded rational unit is its `11`-adic valuation. -/
theorem BSD_valuationFrac_algebraMap_units_elevenA_Q
    (q : ℚˣ) :
    BSD_valuationFrac_Q (Ideal.span {BSD_SchaeferPi11aO_Q})
        (Units.map (algebraMap ℚ BSD_SchaeferL_Q) q)
      = padicValRat 11 (q : ℚ) := by
  classical
  have hq0 : (q : ℚ) ≠ 0 := Units.ne_zero q
  have hnum0 : (q : ℚ).num ≠ 0 := Rat.num_ne_zero.mpr hq0
  have hden0 : ((q : ℚ).den : ℤ) ≠ 0 := by
    exact_mod_cast (Rat.den_ne_zero (q : ℚ))
  have hpres : ((Units.map (algebraMap ℚ BSD_SchaeferL_Q) q
        : BSD_SchaeferL_Qˣ) : BSD_SchaeferL_Q)
      = (((q : ℚ).num : BSD_SchaeferOL_Q)
          : BSD_SchaeferL_Q)
        / (((q : ℚ).den : BSD_SchaeferOL_Q)
          : BSD_SchaeferL_Q) := by
    have h1 : ((Units.map (algebraMap ℚ BSD_SchaeferL_Q) q
          : BSD_SchaeferL_Qˣ) : BSD_SchaeferL_Q)
        = algebraMap ℚ BSD_SchaeferL_Q (q : ℚ) :=
      Units.coe_map _ _
    rw [h1]
    conv_lhs => rw [← Rat.num_div_den (q : ℚ), map_div₀]
    congr 1 <;> simp [BSD_algebraMap_coe_Q]
  rw [BSD_valuationFrac_spec_Q _ (by
      exact_mod_cast hden0) hpres,
    BSD_factorization_intCast_at_Q (by norm_num)
      BSD_factorization_eleven_at_pi11aO_Q
      (fun m hm hndvd =>
        BSD_factorization_natCast_eq_zero_at_pi11aO_Q m hm
          hndvd) _ hnum0,
    show ((q : ℚ).den : BSD_SchaeferOL_Q)
        = (((q : ℚ).den : ℤ) : BSD_SchaeferOL_Q) by
      push_cast; ring,
    BSD_factorization_intCast_at_Q (by norm_num)
      BSD_factorization_eleven_at_pi11aO_Q
      (fun m hm hndvd =>
        BSD_factorization_natCast_eq_zero_at_pi11aO_Q m hm
          hndvd) _ hden0]
  rw [padicValRat_def, padicValInt,
    ← Nat.factorization_def _ (by norm_num : Nat.Prime 11),
    ← Nat.factorization_def _ (by norm_num : Nat.Prime 11),
    Int.natAbs_natCast]

/-- **(C0) at `𝔭₁₃ₐ`**: the fractional valuation of an
    embedded rational unit is its `13`-adic valuation. -/
theorem BSD_valuationFrac_algebraMap_units_thirteenA_Q
    (q : ℚˣ) :
    BSD_valuationFrac_Q (Ideal.span {BSD_SchaeferPi13aO_Q})
        (Units.map (algebraMap ℚ BSD_SchaeferL_Q) q)
      = padicValRat 13 (q : ℚ) := by
  classical
  have hq0 : (q : ℚ) ≠ 0 := Units.ne_zero q
  have hnum0 : (q : ℚ).num ≠ 0 := Rat.num_ne_zero.mpr hq0
  have hden0 : ((q : ℚ).den : ℤ) ≠ 0 := by
    exact_mod_cast (Rat.den_ne_zero (q : ℚ))
  have hpres : ((Units.map (algebraMap ℚ BSD_SchaeferL_Q) q
        : BSD_SchaeferL_Qˣ) : BSD_SchaeferL_Q)
      = (((q : ℚ).num : BSD_SchaeferOL_Q)
          : BSD_SchaeferL_Q)
        / (((q : ℚ).den : BSD_SchaeferOL_Q)
          : BSD_SchaeferL_Q) := by
    have h1 : ((Units.map (algebraMap ℚ BSD_SchaeferL_Q) q
          : BSD_SchaeferL_Qˣ) : BSD_SchaeferL_Q)
        = algebraMap ℚ BSD_SchaeferL_Q (q : ℚ) :=
      Units.coe_map _ _
    rw [h1]
    conv_lhs => rw [← Rat.num_div_den (q : ℚ), map_div₀]
    congr 1 <;> simp [BSD_algebraMap_coe_Q]
  rw [BSD_valuationFrac_spec_Q _ (by
      exact_mod_cast hden0) hpres,
    BSD_factorization_intCast_at_Q (by norm_num)
      BSD_factorization_thirteen_at_pi13aO_Q
      (fun m hm hndvd =>
        BSD_factorization_natCast_eq_zero_at_pi13aO_Q m hm
          hndvd) _ hnum0,
    show ((q : ℚ).den : BSD_SchaeferOL_Q)
        = (((q : ℚ).den : ℤ) : BSD_SchaeferOL_Q) by
      push_cast; ring,
    BSD_factorization_intCast_at_Q (by norm_num)
      BSD_factorization_thirteen_at_pi13aO_Q
      (fun m hm hndvd =>
        BSD_factorization_natCast_eq_zero_at_pi13aO_Q m hm
          hndvd) _ hden0]
  rw [padicValRat_def, padicValInt,
    ← Nat.factorization_def _ (by norm_num : Nat.Prime 13),
    ← Nat.factorization_def _ (by norm_num : Nat.Prime 13),
    Int.natAbs_natCast]

/-! ## Part 3a: characteristic and base change -/

/-- **Characteristic of a quotient**: if the rational
    prime `p` lies in the ideal `I ≠ ⊤` of `𝓞_L`, the
    quotient ring `𝓞_L ⧸ I` has characteristic `p`
    (its characteristic divides `p` and is neither `0`
    nor `1`). -/
theorem BSD_charP_quotient_of_mem_Q (I : Ideal BSD_SchaeferOL_Q)
    (hI : I ≠ ⊤) {p : ℕ} (hp : Nat.Prime p)
    (hmem : (p : BSD_SchaeferOL_Q) ∈ I) :
    CharP (BSD_SchaeferOL_Q ⧸ I) p := by
  have h1ne : (1 : BSD_SchaeferOL_Q ⧸ I) ≠ 0 := by
    have h2 : (1 : BSD_SchaeferOL_Q ⧸ I)
        = Ideal.Quotient.mk I 1 := (map_one _).symm
    rw [h2, Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact fun h => hI (Ideal.eq_top_iff_one I |>.mpr h)
  have h0 : (p : BSD_SchaeferOL_Q ⧸ I) = 0 := by
    have h2 : (p : BSD_SchaeferOL_Q ⧸ I)
        = Ideal.Quotient.mk I (p : BSD_SchaeferOL_Q) := by
      simp
    rw [h2, Ideal.Quotient.eq_zero_iff_mem]
    exact hmem
  have hdvd : ringChar (BSD_SchaeferOL_Q ⧸ I) ∣ p :=
    (ringChar.spec _ p).mp (by exact_mod_cast h0)
  rcases (Nat.dvd_prime hp).mp hdvd with h | h
  · exfalso
    have h1 : (1 : BSD_SchaeferOL_Q ⧸ I) = 0 :=
      (ringChar.spec _ 1).mpr (by rw [h])
    exact h1ne h1
  · exact ringChar.of_eq h

/-- The quotient of `𝓞_L` by the principal ideal `(p)`
    has characteristic `p`. -/
instance BSD_charP_span_natCast_Q (p : ℕ) [Fact (Nat.Prime p)] :
    CharP (BSD_SchaeferOL_Q ⧸ Ideal.span {(p : BSD_SchaeferOL_Q)}) p := by
  apply BSD_charP_quotient_of_mem_Q _ _ (Fact.out)
    (Ideal.mem_span_singleton_self _)
  intro htop
  have habs : Ideal.absNorm (Ideal.span {(p : BSD_SchaeferOL_Q)}) = 1 := by
    rw [htop]; exact Ideal.absNorm_eq_one_iff.mpr rfl
  have h2 := BSD_SchaeferAbsNorm_intCast_Q (p : ℤ)
  rw [show ((p : ℤ) : BSD_SchaeferOL_Q) = (p : BSD_SchaeferOL_Q) by
    push_cast; ring] at h2
  rw [h2, Int.natAbs_natCast] at habs
  have hp : Nat.Prime p := Fact.out
  have h6 : 2 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp.two_le 3
  omega

/-- The `ZMod p`-algebra structure on a quotient of
    `𝓞_L` of characteristic `p` (the canonical one; the
    type of such structures is a subsingleton). -/
noncomputable instance BSD_zmodAlgebra_quotient_Q (p : ℕ)
    (I : Ideal BSD_SchaeferOL_Q) [CharP (BSD_SchaeferOL_Q ⧸ I) p] :
    Algebra (ZMod p) (BSD_SchaeferOL_Q ⧸ I) :=
  ZMod.algebra _ p

/-- The scalar tower `ℤ → ZMod p → 𝓞_L ⧸ I` commutes
    (both composites are the integer cast). -/
instance BSD_isScalarTower_zmod_quotient_Q (p : ℕ)
    (I : Ideal BSD_SchaeferOL_Q) [CharP (BSD_SchaeferOL_Q ⧸ I) p] :
    IsScalarTower ℤ (ZMod p) (BSD_SchaeferOL_Q ⧸ I) := by
  have key : ∀ x : ℤ, algebraMap (ZMod p) (BSD_SchaeferOL_Q ⧸ I)
        (algebraMap ℤ (ZMod p) x) = algebraMap ℤ (BSD_SchaeferOL_Q ⧸ I) x := by
    intro x
    rw [show algebraMap ℤ (ZMod p) x = (x : ZMod p) by
        simp [algebraMap_int_eq],
      show algebraMap ℤ (BSD_SchaeferOL_Q ⧸ I) x
          = (x : BSD_SchaeferOL_Q ⧸ I) by simp [algebraMap_int_eq],
      map_intCast]
  refine ⟨fun x y w => ?_⟩
  simp only [Algebra.smul_def, map_mul, key, mul_assoc]

/-- The base-change algebra map
    `ZMod p ⊗[ℤ] 𝓞_L → 𝓞_L ⧸ (p)`. -/
noncomputable def BSD_baseChangeQuotientAlgHom_Q (p : ℕ)
    [Fact (Nat.Prime p)] :
    (ZMod p ⊗[ℤ] BSD_SchaeferOL_Q) →ₐ[ZMod p]
      (BSD_SchaeferOL_Q ⧸ Ideal.span {(p : BSD_SchaeferOL_Q)}) :=
  Algebra.TensorProduct.lift (Algebra.ofId (ZMod p) _)
    (Ideal.Quotient.mkₐ ℤ _) (fun x y => mul_comm _ _)

/-- The base-change map on pure tensors. -/
theorem BSD_baseChangeQuotientAlgHom_tmul_Q (p : ℕ)
    [Fact (Nat.Prime p)] (r : ZMod p) (x : BSD_SchaeferOL_Q) :
    BSD_baseChangeQuotientAlgHom_Q p (r ⊗ₜ[ℤ] x)
      = algebraMap (ZMod p)
          (BSD_SchaeferOL_Q ⧸ Ideal.span {(p : BSD_SchaeferOL_Q)}) r
        * Ideal.Quotient.mk _ x := by
  rw [BSD_baseChangeQuotientAlgHom_Q]
  rfl

/-- The base-change map on `1 ⊗ₜ x`. -/
theorem BSD_baseChangeQuotientAlgHom_one_tmul_Q (p : ℕ)
    [Fact (Nat.Prime p)] (x : BSD_SchaeferOL_Q) :
    BSD_baseChangeQuotientAlgHom_Q p (1 ⊗ₜ[ℤ] x)
      = Ideal.Quotient.mk _ x := by
  rw [BSD_baseChangeQuotientAlgHom_tmul_Q, map_one, one_mul]

/-- Base change of left multiplication: multiplication
    by `1 ⊗ₜ z` on `ZMod p ⊗[ℤ] 𝓞_L` is the base change
    of multiplication by `z` on `𝓞_L`. -/
theorem BSD_lmul_baseChange_one_tmul_Q (p : ℕ)
    (z : BSD_SchaeferOL_Q) :
    (Algebra.lmul ℤ BSD_SchaeferOL_Q z).baseChange (ZMod p)
      = Algebra.lmul (ZMod p) (ZMod p ⊗[ℤ] BSD_SchaeferOL_Q)
          (1 ⊗ₜ[ℤ] z) := by
  apply LinearMap.ext
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul r x =>
    rw [LinearMap.baseChange_tmul, BSD_lmul_apply_Q,
      BSD_lmul_apply_Q, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- **Norm base change**: the `ZMod p`-norm of the
    reduction of `z : 𝓞_L` modulo `(p)` is the
    reduction of the integral norm of `z`. -/
theorem BSD_norm_mk_span_natCast_Q {p : ℕ} [Fact (Nat.Prime p)]
    (z : BSD_SchaeferOL_Q) :
    Algebra.norm (ZMod p)
        (Ideal.Quotient.mk (Ideal.span {(p : BSD_SchaeferOL_Q)}) z)
      = ((Algebra.norm ℤ z : ℤ) : ZMod p) := by
  classical
  have hsurj : Function.Surjective
      (BSD_baseChangeQuotientAlgHom_Q p) := by
    intro c
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨1 ⊗ₜ[ℤ] x,
      (BSD_baseChangeQuotientAlgHom_one_tmul_Q p x).trans hx⟩
  haveI : Module.Finite (ZMod p)
      (BSD_SchaeferOL_Q ⧸ Ideal.span {(p : BSD_SchaeferOL_Q)}) :=
    Module.Finite.of_surjective
      (BSD_baseChangeQuotientAlgHom_Q p).toLinearMap hsurj
  have hfrZ : Module.finrank ℤ BSD_SchaeferOL_Q = 3 := by
    rw [NumberField.RingOfIntegers.rank]
    exact BSD_SchaeferL_finrank_Q
  have hfrT : Module.finrank (ZMod p)
      (ZMod p ⊗[ℤ] BSD_SchaeferOL_Q) = 3 := by
    have hb := (Module.Free.chooseBasis ℤ BSD_SchaeferOL_Q).baseChange
      (ZMod p)
    rw [Module.finrank_eq_card_basis hb,
      ← Module.finrank_eq_card_chooseBasisIndex, hfrZ]
  have hfrC : Module.finrank (ZMod p)
      (BSD_SchaeferOL_Q ⧸ Ideal.span {(p : BSD_SchaeferOL_Q)}) = 3 := by
    have hcard : Nat.card (BSD_SchaeferOL_Q ⧸
        Ideal.span {(p : BSD_SchaeferOL_Q)}) = p ^ 3 := by
      have h1 : Nat.card (BSD_SchaeferOL_Q ⧸
            Ideal.span {(p : BSD_SchaeferOL_Q)})
          = Ideal.absNorm (Ideal.span {(p : BSD_SchaeferOL_Q)}) :=
        (Ideal.absNorm_eq_natCard _).symm
      rw [h1]
      have h2 := BSD_SchaeferAbsNorm_intCast_Q (p : ℤ)
      rwa [show ((p : ℤ) : BSD_SchaeferOL_Q)
          = (p : BSD_SchaeferOL_Q) by push_cast; ring,
        Int.natAbs_natCast] at h2
    have h2 := Module.natCard_eq_pow_finrank (K := ZMod p)
      (V := BSD_SchaeferOL_Q ⧸ Ideal.span {(p : BSD_SchaeferOL_Q)})
    rw [hcard, Nat.card_zmod] at h2
    have hp : Nat.Prime p := Fact.out
    exact Nat.pow_right_injective hp.two_le h2.symm
  have hinj : Function.Injective
      (BSD_baseChangeQuotientAlgHom_Q p) := by
    haveI : FiniteDimensional (ZMod p)
        (BSD_SchaeferOL_Q ⧸ Ideal.span {(p : BSD_SchaeferOL_Q)}) :=
      Module.Finite.of_surjective
        (BSD_baseChangeQuotientAlgHom_Q p).toLinearMap hsurj
    haveI : FiniteDimensional (ZMod p)
        (ZMod p ⊗[ℤ] BSD_SchaeferOL_Q) :=
      inferInstanceAs (Module.Finite (ZMod p)
        (ZMod p ⊗[ℤ] BSD_SchaeferOL_Q))
    have h := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (K := ZMod p)
      (f := (BSD_baseChangeQuotientAlgHom_Q p).toLinearMap)
      (H := by rw [hfrT, hfrC])).mpr hsurj
    exact h
  let Φ : (ZMod p ⊗[ℤ] BSD_SchaeferOL_Q) ≃ₐ[ZMod p]
      (BSD_SchaeferOL_Q ⧸ Ideal.span {(p : BSD_SchaeferOL_Q)}) :=
    AlgEquiv.ofBijective (BSD_baseChangeQuotientAlgHom_Q p)
      ⟨hinj, hsurj⟩
  have hΦ : Φ (1 ⊗ₜ[ℤ] z) = Ideal.Quotient.mk _ z :=
    BSD_baseChangeQuotientAlgHom_one_tmul_Q p z
  calc Algebra.norm (ZMod p) (Ideal.Quotient.mk _ z)
      = Algebra.norm (ZMod p) (Φ (1 ⊗ₜ[ℤ] z)) := by rw [hΦ]
    _ = Algebra.norm (ZMod p) (1 ⊗ₜ[ℤ] z) :=
        BSD_norm_algEquiv_Q Φ _
    _ = LinearMap.det (Algebra.lmul (ZMod p)
          (ZMod p ⊗[ℤ] BSD_SchaeferOL_Q) (1 ⊗ₜ[ℤ] z)) :=
        BSD_norm_eq_det_lmul_Q _
    _ = LinearMap.det ((Algebra.lmul ℤ BSD_SchaeferOL_Q z).baseChange
          (ZMod p)) := by rw [BSD_lmul_baseChange_one_tmul_Q]
    _ = algebraMap ℤ (ZMod p)
          (LinearMap.det (Algebra.lmul ℤ BSD_SchaeferOL_Q z)) :=
        LinearMap.det_baseChange _
    _ = algebraMap ℤ (ZMod p) (Algebra.norm ℤ z) := by
        congr 1
    _ = ((Algebra.norm ℤ z : ℤ) : ZMod p) := by
        simpa using map_intCast (algebraMap ℤ (ZMod p))
          (Algebra.norm ℤ z)

/-! ## Part 3b-i: ideal identities and quotient
    equivalences -/

/-- The `𝓞_L`-level G1 identity at `11`:
    `π₁₁ₐ · π₁₁ᵦ² = -11`. -/
theorem BSD_pi11aO_mul_pi11bO_sq_OQ :
    BSD_SchaeferPi11aO_Q * BSD_SchaeferPi11bO_Q ^ 2 = -11 := by
  apply Subtype.ext
  show BSD_SchaeferPi11a_Q * BSD_SchaeferPi11b_Q ^ 2
      = -((11 : BSD_SchaeferL_Q))
  rw [BSD_pi11a_mul_pi11b_sq_Q]; ring

/-- The principal ideal `(11)` in `𝓞_L` is
    `𝔭₁₁ₐ · 𝔭₁₁ᵦ²`. -/
theorem BSD_span_eleven_eq_Q :
    Ideal.span {(11 : BSD_SchaeferOL_Q)}
      = Ideal.span {BSD_SchaeferPi11aO_Q}
        * (Ideal.span {BSD_SchaeferPi11bO_Q}) ^ 2 := by
  have h1 : (11 : BSD_SchaeferOL_Q)
      = -(BSD_SchaeferPi11aO_Q * BSD_SchaeferPi11bO_Q ^ 2) := by
    rw [BSD_pi11aO_mul_pi11bO_sq_OQ]; ring
  rw [h1, Ideal.span_singleton_neg, Ideal.span_singleton_pow,
    Ideal.span_singleton_mul_span_singleton]

/-- The quotient equivalence `𝓞_L ⧸ I ≃ 𝓞_L ⧸ J`
    for `I = J`, as a `ZMod p`-algebra equivalence. -/
noncomputable def BSD_quotEquivOfEqAlgEquiv_Q {p : ℕ}
    [Fact (Nat.Prime p)] {I J : Ideal BSD_SchaeferOL_Q}
    [CharP (BSD_SchaeferOL_Q ⧸ I) p]
    [CharP (BSD_SchaeferOL_Q ⧸ J) p] (h : I = J) :
    (BSD_SchaeferOL_Q ⧸ I) ≃ₐ[ZMod p] (BSD_SchaeferOL_Q ⧸ J) :=
  AlgEquiv.ofRingEquiv (f := Ideal.quotEquivOfEq h) (by
    intro r
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective r
    simp [map_natCast, Ideal.quotEquivOfEq_mk])

/-- The quotient equivalence on representatives. -/
theorem BSD_quotEquivOfEqAlgEquiv_mk_Q {p : ℕ}
    [Fact (Nat.Prime p)] {I J : Ideal BSD_SchaeferOL_Q}
    [CharP (BSD_SchaeferOL_Q ⧸ I) p]
    [CharP (BSD_SchaeferOL_Q ⧸ J) p] (h : I = J)
    (x : BSD_SchaeferOL_Q) :
    BSD_quotEquivOfEqAlgEquiv_Q h (Ideal.Quotient.mk I x)
      = Ideal.Quotient.mk J x :=
  Ideal.quotEquivOfEq_mk h x

/-- The Chinese remainder equivalence
    `𝓞_L ⧸ (I * J) ≃ (𝓞_L ⧸ I) × (𝓞_L ⧸ J)`, as a
    `ZMod p`-algebra equivalence. -/
noncomputable def BSD_crtAlgEquiv_Q {p : ℕ}
    [Fact (Nat.Prime p)] {I J : Ideal BSD_SchaeferOL_Q}
    [CharP (BSD_SchaeferOL_Q ⧸ I) p]
    [CharP (BSD_SchaeferOL_Q ⧸ J) p]
    [CharP (BSD_SchaeferOL_Q ⧸ (I * J)) p]
    (hcop : IsCoprime I J) :
    (BSD_SchaeferOL_Q ⧸ (I * J)) ≃ₐ[ZMod p]
      (BSD_SchaeferOL_Q ⧸ I) × (BSD_SchaeferOL_Q ⧸ J) :=
  AlgEquiv.ofRingEquiv (f := Ideal.quotientMulEquivQuotientProd I J hcop)
    (by
      intro r
      obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective r
      have e1 : algebraMap (ZMod p) (BSD_SchaeferOL_Q ⧸ (I * J))
            ((n : ZMod p))
          = Ideal.Quotient.mk (I * J) ((n : BSD_SchaeferOL_Q)) := by
        rw [map_natCast]
        exact (map_natCast (Ideal.Quotient.mk (I * J)) n).symm
      rw [e1]
      apply Prod.ext
      · show ((Ideal.quotientMulEquivQuotientProd I J hcop)
            (Ideal.Quotient.mk (I * J) ((n : BSD_SchaeferOL_Q)))).1
          = (algebraMap (ZMod p)
              ((BSD_SchaeferOL_Q ⧸ I) × (BSD_SchaeferOL_Q ⧸ J))
              ((n : ZMod p))).1
        rw [Ideal.quotientMulEquivQuotientProd_fst,
          Ideal.Quotient.factor_mk, Prod.algebraMap_apply]
        exact (map_natCast (Ideal.Quotient.mk I) n).trans
          (map_natCast (algebraMap (ZMod p) (BSD_SchaeferOL_Q ⧸ I))
            n).symm
      · show ((Ideal.quotientMulEquivQuotientProd I J hcop)
            (Ideal.Quotient.mk (I * J) ((n : BSD_SchaeferOL_Q)))).2
          = (algebraMap (ZMod p)
              ((BSD_SchaeferOL_Q ⧸ I) × (BSD_SchaeferOL_Q ⧸ J))
              ((n : ZMod p))).2
        rw [Ideal.quotientMulEquivQuotientProd_snd,
          Ideal.Quotient.factor_mk, Prod.algebraMap_apply]
        exact (map_natCast (Ideal.Quotient.mk J) n).trans
          (map_natCast (algebraMap (ZMod p) (BSD_SchaeferOL_Q ⧸ J))
            n).symm)

/-- The CRT equivalence on representatives. -/
theorem BSD_crtAlgEquiv_mk_Q {p : ℕ} [Fact (Nat.Prime p)]
    {I J : Ideal BSD_SchaeferOL_Q}
    [CharP (BSD_SchaeferOL_Q ⧸ I) p]
    [CharP (BSD_SchaeferOL_Q ⧸ J) p]
    [CharP (BSD_SchaeferOL_Q ⧸ (I * J)) p]
    (hcop : IsCoprime I J) (x : BSD_SchaeferOL_Q) :
    BSD_crtAlgEquiv_Q hcop (Ideal.Quotient.mk (I * J) x)
      = (Ideal.Quotient.mk I x, Ideal.Quotient.mk J x) := by
  apply Prod.ext
  · show ((Ideal.quotientMulEquivQuotientProd I J hcop)
        (Ideal.Quotient.mk (I * J) x)).1
      = (Ideal.Quotient.mk I x, Ideal.Quotient.mk J x).1
    rw [Ideal.quotientMulEquivQuotientProd_fst,
      Ideal.Quotient.factor_mk]
  · show ((Ideal.quotientMulEquivQuotientProd I J hcop)
        (Ideal.Quotient.mk (I * J) x)).2
      = (Ideal.Quotient.mk I x, Ideal.Quotient.mk J x).2
    rw [Ideal.quotientMulEquivQuotientProd_snd,
      Ideal.Quotient.factor_mk]

/-- The algebra map from `ZMod p` to a residue field of
    cardinality `p` is the inverse of the canonical
    ring equivalence. -/
theorem BSD_algebraMap_zmod_eq_ringEquiv_Q {p : ℕ}
    [Fact (Nat.Prime p)] {𝔓 : Ideal BSD_SchaeferOL_Q}
    [CharP (BSD_SchaeferOL_Q ⧸ 𝔓) p] [Fintype (BSD_SchaeferOL_Q ⧸ 𝔓)]
    (hcard : Fintype.card (BSD_SchaeferOL_Q ⧸ 𝔓) = p) :
    ⇑(algebraMap (ZMod p) (BSD_SchaeferOL_Q ⧸ 𝔓))
      = ⇑(ZMod.ringEquiv (BSD_SchaeferOL_Q ⧸ 𝔓) hcard) := by
  funext r
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective r
  rw [map_natCast]
  simp [ZMod.ringEquiv, RingEquiv.coe_ofBijective, ZMod.castHom_apply, ZMod.cast_natCast]

/-- **The `f = 1` factor**: at a prime of residue
    degree `1`, the `ZMod p`-norm of a residue is the
    residue itself, read through the canonical
    identification of the residue field with `ZMod p`. -/
theorem BSD_norm_eq_ringEquiv_of_card_eq_Q {p : ℕ}
    [Fact (Nat.Prime p)] {𝔓 : Ideal BSD_SchaeferOL_Q}
    [𝔓.IsMaximal] [CharP (BSD_SchaeferOL_Q ⧸ 𝔓) p]
    [Fintype (BSD_SchaeferOL_Q ⧸ 𝔓)]
    (hcard : Fintype.card (BSD_SchaeferOL_Q ⧸ 𝔓) = p)
    (z : BSD_SchaeferOL_Q) :
    Algebra.norm (ZMod p) (Ideal.Quotient.mk 𝔓 z)
      = (ZMod.ringEquiv (BSD_SchaeferOL_Q ⧸ 𝔓) hcard).symm
          (Ideal.Quotient.mk 𝔓 z) := by
  have hfr : Module.finrank (ZMod p) (BSD_SchaeferOL_Q ⧸ 𝔓) = 1 := by
    have h2 := Module.natCard_eq_pow_finrank (K := ZMod p)
      (V := BSD_SchaeferOL_Q ⧸ 𝔓)
    rw [Nat.card_eq_fintype_card, hcard, Nat.card_zmod] at h2
    have hp : Nat.Prime p := Fact.out
    apply Nat.pow_right_injective hp.two_le
    show p ^ Module.finrank (ZMod p) (BSD_SchaeferOL_Q ⧸ 𝔓) = p ^ 1
    rw [← h2, pow_one]
  have hval : algebraMap (ZMod p) (BSD_SchaeferOL_Q ⧸ 𝔓)
        ((ZMod.ringEquiv (BSD_SchaeferOL_Q ⧸ 𝔓) hcard).symm
          (Ideal.Quotient.mk 𝔓 z))
      = Ideal.Quotient.mk 𝔓 z := by
    rw [BSD_algebraMap_zmod_eq_ringEquiv_Q hcard]
    exact RingEquiv.apply_symm_apply _ _
  calc Algebra.norm (ZMod p) (Ideal.Quotient.mk 𝔓 z)
      = Algebra.norm (ZMod p) (algebraMap (ZMod p)
          (BSD_SchaeferOL_Q ⧸ 𝔓)
          ((ZMod.ringEquiv (BSD_SchaeferOL_Q ⧸ 𝔓) hcard).symm
            (Ideal.Quotient.mk 𝔓 z))) := by rw [hval]
    _ = ((ZMod.ringEquiv (BSD_SchaeferOL_Q ⧸ 𝔓) hcard).symm
            (Ideal.Quotient.mk 𝔓 z))
          ^ Module.finrank (ZMod p) (BSD_SchaeferOL_Q ⧸ 𝔓) :=
        Algebra.norm_algebraMap _
    _ = (ZMod.ringEquiv (BSD_SchaeferOL_Q ⧸ 𝔓) hcard).symm
          (Ideal.Quotient.mk 𝔓 z) := by rw [hfr, pow_one]


end Towers.BSD
