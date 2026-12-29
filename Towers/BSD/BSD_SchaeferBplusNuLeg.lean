import Towers.BSD.BSD_SchaeferBplusBetaCriteria
import Towers.BSD.BSD_SchaeferG3Norm
import Towers.BSD.BSD_SchaeferJFiltration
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


/-! ## Part 3c: instances at `11`, coprimality, the
    `𝔭₁₁ᵦ²` factor, and the core identity at `11` -/

/-- The residue field at `𝔭₁₁ₐ` is a field. -/
noncomputable instance BSD_field_pi11aO_Q :
    Field (BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi11aO_Q}) := by
  haveI : (Ideal.span {BSD_SchaeferPi11aO_Q}).IsMaximal :=
    BSD_SchaeferPi11aO_prime_Q.isMaximal (by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact BSD_SchaeferPi11aO_ne_zero_Q)
  exact Ideal.Quotient.field _

/-- The residue field at `𝔭₁₁ₐ` is finite. -/
instance BSD_finite_pi11aO_Q :
    Finite (BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi11aO_Q}) :=
  BSD_finite_quotient_Q (by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact BSD_SchaeferPi11aO_ne_zero_Q)

/-- The residue field at `𝔭₁₁ₐ` has a `Fintype`. -/
noncomputable instance BSD_fintype_pi11aO_Q :
    Fintype (BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi11aO_Q}) :=
  Fintype.ofFinite _

/-- The residue field at `𝔭₁₁ₐ` has characteristic
    `11`. -/
instance BSD_charP_pi11aO_Q :
    CharP (BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi11aO_Q}) 11 := by
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact charP_of_card_eq_prime
    (Nat.card_eq_fintype_card.symm.trans
      ((Ideal.absNorm_eq_natCard _).symm.trans
        BSD_SchaeferPi11aO_absNorm_Q))

/-- The residue field at `𝔭₁₁ᵦ` is finite. -/
instance BSD_finite_pi11bO_Q :
    Finite (BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi11bO_Q}) :=
  BSD_finite_quotient_Q (by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact BSD_SchaeferPi11bO_ne_zero_Q)

/-- The residue field at `𝔭₁₁ᵦ` has a `Fintype`. -/
noncomputable instance BSD_fintype_pi11bO_Q :
    Fintype (BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi11bO_Q}) :=
  Fintype.ofFinite _

/-- The residue field at `𝔭₁₁ᵦ` has characteristic
    `11`. -/
instance BSD_charP_pi11bO_Q :
    CharP (BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi11bO_Q}) 11 := by
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact charP_of_card_eq_prime
    (Nat.card_eq_fintype_card.symm.trans
      ((Ideal.absNorm_eq_natCard _).symm.trans
        BSD_SchaeferPi11bO_absNorm_Q))

/-- The quotient by `𝔭₁₁ᵦ²` has characteristic `11`. -/
instance BSD_charP_pi11bO_sq_Q :
    CharP (BSD_SchaeferOL_Q
      ⧸ (Ideal.span {BSD_SchaeferPi11bO_Q}) ^ 2) 11 := by
  apply BSD_charP_quotient_of_mem_Q _ _ (by norm_num)
  · have hmem : (11 : BSD_SchaeferOL_Q)
        ∈ Ideal.span {BSD_SchaeferPi11aO_Q}
          * (Ideal.span {BSD_SchaeferPi11bO_Q}) ^ 2 :=
      BSD_span_eleven_eq_Q ▸ Ideal.mem_span_singleton_self _
    exact Ideal.mul_le_right hmem
  · intro htop
    have hle : (Ideal.span {BSD_SchaeferPi11bO_Q}) ^ 2
        ≤ Ideal.span {BSD_SchaeferPi11bO_Q} := by
      rw [pow_two]; exact Ideal.mul_le_left
    rw [htop] at hle
    exact BSD_SchaeferPi11bO_prime_Q.ne_top (top_unique hle)

/-- Primality facts for `11` and `13`, so the
    `ZMod` residue rings are fields throughout this
    module. -/
instance BSD_fact_prime_eleven_Q : Fact (Nat.Prime 11) :=
  ⟨by norm_num⟩

/-- Primality fact for `13`. -/
instance BSD_fact_prime_thirteen_Q : Fact (Nat.Prime 13) :=
  ⟨by norm_num⟩

/-- The quotient by `𝔭₁₁ᵦ²` is finite. -/
instance BSD_finite_pi11bO_sq_Q :
    Finite (BSD_SchaeferOL_Q
      ⧸ (Ideal.span {BSD_SchaeferPi11bO_Q}) ^ 2) :=
  BSD_finite_quotient_Q (by
    have h1 : (Ideal.span {BSD_SchaeferPi11bO_Q}) ^ 2
        = Ideal.span {BSD_SchaeferPi11bO_Q ^ 2} :=
      Ideal.span_singleton_pow _ _
    rw [h1, Ne, Ideal.span_singleton_eq_bot]
    exact pow_ne_zero 2 BSD_SchaeferPi11bO_ne_zero_Q)

/-- Coprimality from a maximal ideal: an integer
    outside a maximal ideal is coprime to it. -/
theorem BSD_isCoprime_span_intCast_of_not_mem_Q
    {𝔓 : Ideal BSD_SchaeferOL_Q} (hmax : 𝔓.IsMaximal)
    (k : ℤ) (hk : ((k : ℤ) : BSD_SchaeferOL_Q) ∉ 𝔓) :
    IsCoprime (Ideal.span {((k : ℤ) : BSD_SchaeferOL_Q)}) 𝔓 := by
  rw [Ideal.isCoprime_iff_add, add_comm]
  by_contra hne
  have hne' : 𝔓 + Ideal.span {((k : ℤ) : BSD_SchaeferOL_Q)} ≠ ⊤ := by
    intro htop
    apply hne
    rw [htop, Ideal.one_eq_top]
  have heq : 𝔓 = 𝔓 + Ideal.span {((k : ℤ) : BSD_SchaeferOL_Q)} :=
    hmax.eq_of_le hne' (by rw [Ideal.add_eq_sup]; exact le_sup_left)
  have hle : Ideal.span {((k : ℤ) : BSD_SchaeferOL_Q)} ≤ 𝔓 := by
    have h2 : Ideal.span {((k : ℤ) : BSD_SchaeferOL_Q)}
        ≤ 𝔓 + Ideal.span {((k : ℤ) : BSD_SchaeferOL_Q)} := by
      rw [Ideal.add_eq_sup]; exact le_sup_right
    rwa [← heq] at h2
  exact hk (hle (Ideal.mem_span_singleton_self _))

/-- The primes above `11` are coprime. -/
theorem BSD_isCoprime_pi11aO_pi11bO_Q :
    IsCoprime (Ideal.span {BSD_SchaeferPi11aO_Q})
      (Ideal.span {BSD_SchaeferPi11bO_Q}) := by
  rw [Ideal.isCoprime_iff_add]
  by_contra hne
  have hmax : (Ideal.span {BSD_SchaeferPi11aO_Q}).IsMaximal :=
    BSD_SchaeferPi11aO_prime_Q.isMaximal (by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact BSD_SchaeferPi11aO_ne_zero_Q)
  have hne' : Ideal.span {BSD_SchaeferPi11aO_Q}
      + Ideal.span {BSD_SchaeferPi11bO_Q} ≠ ⊤ := by
    intro htop
    apply hne
    rw [htop, Ideal.one_eq_top]
  have heq : Ideal.span {BSD_SchaeferPi11aO_Q}
      = Ideal.span {BSD_SchaeferPi11aO_Q}
        + Ideal.span {BSD_SchaeferPi11bO_Q} :=
    hmax.eq_of_le hne' (by rw [Ideal.add_eq_sup]; exact le_sup_left)
  have hle : Ideal.span {BSD_SchaeferPi11bO_Q}
      ≤ Ideal.span {BSD_SchaeferPi11aO_Q} := by
    have h2 : Ideal.span {BSD_SchaeferPi11bO_Q}
        ≤ Ideal.span {BSD_SchaeferPi11aO_Q}
          + Ideal.span {BSD_SchaeferPi11bO_Q} := by
      rw [Ideal.add_eq_sup]; exact le_sup_right
    rwa [← heq] at h2
  exact BSD_SchaeferPi11bO_not_mem_pi11aO_Q
    (hle (Ideal.mem_span_singleton_self _))

/-- The norm of `π₁₁ᵦ²` is `121`. -/
theorem BSD_norm_pi11bO_sq_Q :
    Algebra.norm ℤ (BSD_SchaeferPi11bO_Q ^ 2) = 121 := by
  have h1 : ((Algebra.norm ℤ (BSD_SchaeferPi11bO_Q ^ 2) : ℤ) : ℚ)
      = Algebra.norm ℚ ((BSD_SchaeferPi11bO_Q ^ 2
          : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q) :=
    Algebra.coe_norm_int _
  have h2 : ((BSD_SchaeferPi11bO_Q ^ 2 : BSD_SchaeferOL_Q)
        : BSD_SchaeferL_Q)
      = BSD_SchaeferElt_Q (-15 / 13) (-9 / 13) (5 / 26) := by
    show BSD_SchaeferPi11b_Q ^ 2
      = BSD_SchaeferElt_Q (-15 / 13) (-9 / 13) (5 / 26)
    simp only [BSD_SchaeferPi11b_Q, BSD_SchaeferElt_Q, map_div₀,
      map_neg, map_one, map_ofNat, map_zero]
    linear_combination ((9 * BSD_SchaeferTheta_Q / 2704
      - 15 / 676 : BSD_SchaeferL_Q)) * BSD_SchaeferTheta_rel_Q
  rw [h2, BSD_SchaeferNorm_formula_Q] at h1
  have h3 : (Algebra.norm ℤ (BSD_SchaeferPi11bO_Q ^ 2) : ℚ)
      = 121 := by
    rw [h1]; norm_num
  exact_mod_cast h3

/-- `π₁₁ᵦ ∉ 𝔭₁₁ᵦ²` (its norm `11` is not divisible by
    `121`). -/
theorem BSD_pi11bO_not_mem_sq_Q :
    BSD_SchaeferPi11bO_Q
      ∉ (Ideal.span {BSD_SchaeferPi11bO_Q}) ^ 2 := by
  intro h
  have hdvd := Ideal.absNorm_dvd_norm_of_mem h
  rw [Ideal.span_singleton_pow, Ideal.absNorm_span_singleton,
    BSD_norm_pi11bO_sq_Q, BSD_SchaeferPi11bO_norm_Q] at hdvd
  norm_num at hdvd

/-- **The `𝔭₁₁ᵦ²` factor**: the `ZMod 11`-norm of a
    residue modulo `𝔭₁₁ᵦ²` of an element outside
    `𝔭₁₁ᵦ` is a nonzero square in `ZMod 11` (the
    constant term of the residue, squared). -/
theorem BSD_norm_pi11bO_sq_factor_Q (z : BSD_SchaeferOL_Q)
    (hz : z ∉ Ideal.span {BSD_SchaeferPi11bO_Q}) :
    ∃ a₀ : ZMod 11, a₀ ≠ 0 ∧
      Algebra.norm (ZMod 11)
          (Ideal.Quotient.mk
            ((Ideal.span {BSD_SchaeferPi11bO_Q}) ^ 2) z)
        = a₀ ^ 2 := by
  classical
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  set 𝔓 := Ideal.span {BSD_SchaeferPi11bO_Q} with h𝔓
  have h𝔓0 : 𝔓 ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact BSD_SchaeferPi11bO_ne_zero_Q
  haveI : 𝔓.IsMaximal := BSD_SchaeferPi11bO_prime_Q.isMaximal h𝔓0
  haveI : Finite (BSD_SchaeferOL_Q ⧸ 𝔓) :=
    BSD_finite_quotient_Q h𝔓0
  haveI : Fintype (BSD_SchaeferOL_Q ⧸ 𝔓) := Fintype.ofFinite _
  haveI : Finite (BSD_SchaeferOL_Q ⧸ 𝔓 ^ 2) :=
    BSD_finite_quotient_Q (by
      have h1 : 𝔓 ^ 2 = Ideal.span {BSD_SchaeferPi11bO_Q ^ 2} := by
        rw [h𝔓, Ideal.span_singleton_pow]
      rw [h1, Ne, Ideal.span_singleton_eq_bot]
      exact pow_ne_zero 2 BSD_SchaeferPi11bO_ne_zero_Q)
  have hcard𝔓 : Fintype.card (BSD_SchaeferOL_Q ⧸ 𝔓) = 11 := by
    rw [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard, h𝔓]
    exact BSD_SchaeferPi11bO_absNorm_Q
  -- the constant term and its lift
  set e := (ZMod.ringEquiv (BSD_SchaeferOL_Q ⧸ 𝔓) hcard𝔓).symm with he
  set a₀ := e (Ideal.Quotient.mk 𝔓 z) with ha₀
  have hmk0 : Ideal.Quotient.mk 𝔓 z ≠ 0 :=
    fun h => hz (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have ha₀0 : a₀ ≠ 0 := by
    intro h
    apply hmk0
    have h2 := congrArg (ZMod.ringEquiv (BSD_SchaeferOL_Q ⧸ 𝔓)
      hcard𝔓) h
    simpa [ha₀] using h2
  obtain ⟨k₀, hk₀⟩ := ZMod.intCast_surjective a₀
  have hval : algebraMap (ZMod 11) (BSD_SchaeferOL_Q ⧸ 𝔓) a₀
      = Ideal.Quotient.mk 𝔓 z := by
    rw [BSD_algebraMap_zmod_eq_ringEquiv_Q hcard𝔓]
    exact RingEquiv.apply_symm_apply _ _
  have hmem1 : z - ((k₀ : ℤ) : BSD_SchaeferOL_Q) ∈ 𝔓 := by
    have h1 : Ideal.Quotient.mk 𝔓
          (z - ((k₀ : ℤ) : BSD_SchaeferOL_Q)) = 0 := by
      rw [map_sub, map_intCast]
      have h2 : ((k₀ : ℤ) : BSD_SchaeferOL_Q ⧸ 𝔓)
          = algebraMap (ZMod 11) (BSD_SchaeferOL_Q ⧸ 𝔓) a₀ := by
        rw [← hk₀]
        exact (map_intCast (algebraMap (ZMod 11)
          (BSD_SchaeferOL_Q ⧸ 𝔓)) k₀).symm
      rw [h2, hval, sub_self]
    exact Ideal.Quotient.eq_zero_iff_mem.mp h1
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hmem1
  -- decompose s the same way
  set a₁ := e (Ideal.Quotient.mk 𝔓 s) with ha₁
  obtain ⟨k₁, hk₁⟩ := ZMod.intCast_surjective a₁
  have hval₁ : algebraMap (ZMod 11) (BSD_SchaeferOL_Q ⧸ 𝔓) a₁
      = Ideal.Quotient.mk 𝔓 s := by
    rw [BSD_algebraMap_zmod_eq_ringEquiv_Q hcard𝔓]
    exact RingEquiv.apply_symm_apply _ _
  have hmem2 : s - ((k₁ : ℤ) : BSD_SchaeferOL_Q) ∈ 𝔓 := by
    have h1 : Ideal.Quotient.mk 𝔓
          (s - ((k₁ : ℤ) : BSD_SchaeferOL_Q)) = 0 := by
      rw [map_sub, map_intCast]
      have h2 : ((k₁ : ℤ) : BSD_SchaeferOL_Q ⧸ 𝔓)
          = algebraMap (ZMod 11) (BSD_SchaeferOL_Q ⧸ 𝔓) a₁ := by
        rw [← hk₁]
        exact (map_intCast (algebraMap (ZMod 11)
          (BSD_SchaeferOL_Q ⧸ 𝔓)) k₁).symm
      rw [h2, hval₁, sub_self]
    exact Ideal.Quotient.eq_zero_iff_mem.mp h1
  obtain ⟨s', hs'⟩ := Ideal.mem_span_singleton.mp hmem2
  -- the nilpotent generator
  set pibar := Ideal.Quotient.mk (𝔓 ^ 2) BSD_SchaeferPi11bO_Q with hpibar
  have hπ2 : pibar ^ 2 = 0 := by
    rw [hpibar, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    have h1 : BSD_SchaeferPi11bO_Q ^ 2 ∈ 𝔓 ^ 2 := by
      rw [h𝔓, Ideal.span_singleton_pow]
      exact Ideal.mem_span_singleton_self _
    exact h1
  -- the two-step decomposition in the square quotient
  have hcast : ∀ (a : ZMod 11) (k : ℤ), ((k : ℤ) : ZMod 11) = a →
      ∀ (I : Ideal BSD_SchaeferOL_Q) [CharP (BSD_SchaeferOL_Q ⧸ I) 11],
      Ideal.Quotient.mk I (((k : ℤ) : BSD_SchaeferOL_Q))
        = algebraMap (ZMod 11) (BSD_SchaeferOL_Q ⧸ I) a := by
    intro a k hk I hI
    rw [map_intCast, ← hk, map_intCast]
  have hdec : Ideal.Quotient.mk (𝔓 ^ 2) z
      = algebraMap (ZMod 11) (BSD_SchaeferOL_Q ⧸ 𝔓 ^ 2) a₀
        + algebraMap (ZMod 11) (BSD_SchaeferOL_Q ⧸ 𝔓 ^ 2) a₁
          * pibar := by
    have hz2 : z = ((k₀ : ℤ) : BSD_SchaeferOL_Q)
        + BSD_SchaeferPi11bO_Q * s := by
      rw [sub_eq_iff_eq_add] at hs
      rw [hs, add_comm]
    have hs2 : s = ((k₁ : ℤ) : BSD_SchaeferOL_Q)
        + BSD_SchaeferPi11bO_Q * s' := by
      rw [sub_eq_iff_eq_add] at hs'
      rw [hs', add_comm]
    rw [hz2, hs2, map_add, map_mul, map_add, map_mul,
      hcast a₀ k₀ hk₀, hcast a₁ k₁ hk₁, ← hpibar]
    linear_combination (Ideal.Quotient.mk (𝔓 ^ 2) s') * hπ2
  -- linear independence of {1, pibar}
  have hli : LinearIndependent (ZMod 11)
      ![1, pibar] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] at hg
    -- apply the factor map to 𝔓
    set ρ := Ideal.Quotient.factor (show 𝔓 ^ 2 ≤ 𝔓 by
      rw [pow_two]; exact Ideal.mul_le_left) with hρ
    have hρ0 : ρ (g 0 • (1 : BSD_SchaeferOL_Q ⧸ 𝔓 ^ 2)
        + g 1 • pibar) = 0 := by rw [hg]; exact map_zero _
    rw [map_add] at hρ0
    have hρ1 : ρ (g 0 • (1 : BSD_SchaeferOL_Q ⧸ 𝔓 ^ 2))
        = algebraMap (ZMod 11) (BSD_SchaeferOL_Q ⧸ 𝔓) (g 0) := by
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective (g 0)
      have e2 : ∀ (I : Ideal BSD_SchaeferOL_Q)
          [CharP (BSD_SchaeferOL_Q ⧸ I) 11],
          algebraMap (ZMod 11) (BSD_SchaeferOL_Q ⧸ I) (g 0)
            = ((k : ℤ) : BSD_SchaeferOL_Q ⧸ I) := by
        intro I hI
        rw [← hk]
        exact map_intCast _ k
      rw [← Algebra.algebraMap_eq_smul_one, e2, map_intCast, ← e2]
    have hρ2 : ρ (g 1 • pibar) = 0 := by
      have hfac : ρ pibar = 0 := by
        rw [hpibar, hρ, Ideal.Quotient.factor_mk,
          Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_span_singleton_self _
      rw [Algebra.smul_def, map_mul, hfac, mul_zero]
    rw [hρ1, hρ2, add_zero] at hρ0
    have hg0 : g 0 = 0 := by
      have hinj := FaithfulSMul.algebraMap_injective (ZMod 11)
        (BSD_SchaeferOL_Q ⧸ 𝔓)
      apply hinj
      rw [hρ0, map_zero]
    have hg1 : g 1 = 0 := by
      by_contra hne
      rw [hg0, zero_smul, zero_add] at hg
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective (g 1)
      have hmem : ((k : ℤ) : BSD_SchaeferOL_Q)
          * BSD_SchaeferPi11bO_Q ∈ 𝔓 ^ 2 := by
        have h1 : Ideal.Quotient.mk (𝔓 ^ 2)
            (((k : ℤ) : BSD_SchaeferOL_Q)
              * BSD_SchaeferPi11bO_Q) = 0 := by
          rw [map_mul, ← hpibar]
          have h2 : Ideal.Quotient.mk (𝔓 ^ 2)
                (((k : ℤ) : BSD_SchaeferOL_Q))
              = algebraMap (ZMod 11) (BSD_SchaeferOL_Q ⧸ 𝔓 ^ 2)
                  (g 1) := hcast (g 1) k hk _
          rw [h2, ← Algebra.smul_def]
          exact hg
        exact Ideal.Quotient.eq_zero_iff_mem.mp h1
      have hkP : ((k : ℤ) : BSD_SchaeferOL_Q) ∉ 𝔓 := by
        intro hkm
        have hdvd : (11 : ℕ) ∣ k.natAbs ^ 3 := by
          have hle : Ideal.span {((k : ℤ) : BSD_SchaeferOL_Q)} ≤ 𝔓 :=
            Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hkm)
          have h2 := Ideal.absNorm_dvd_absNorm_of_le hle
          rw [BSD_SchaeferPi11bO_absNorm_Q,
            BSD_SchaeferAbsNorm_intCast_Q] at h2
          exact h2
        have h11k : (11 : ℤ) ∣ k := by
          have h3 : (11 : ℕ) ∣ k.natAbs :=
            (by norm_num : Nat.Prime 11).dvd_of_dvd_pow hdvd
          apply Int.dvd_natAbs.mp
          exact_mod_cast h3
        have : (g 1) = 0 := by
          rw [← hk, ZMod.intCast_zmod_eq_zero_iff_dvd]
          exact h11k
        exact hne this
      have hcop : IsCoprime
          (Ideal.span {((k : ℤ) : BSD_SchaeferOL_Q)}) (𝔓 ^ 2) :=
        (BSD_isCoprime_span_intCast_of_not_mem_Q
          (by rwa [h𝔓] at ‹𝔓.IsMaximal›) k hkP).pow_right
      have htop : Ideal.span {((k : ℤ) : BSD_SchaeferOL_Q)}
          + 𝔓 ^ 2 = 1 := Ideal.isCoprime_iff_add.mp hcop
      have h1mem : (1 : BSD_SchaeferOL_Q)
          ∈ Ideal.span {((k : ℤ) : BSD_SchaeferOL_Q)} + 𝔓 ^ 2 := by
        rw [htop, Ideal.one_eq_top]
        exact Submodule.mem_top
      rw [Ideal.add_eq_sup] at h1mem
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h1mem
      have hcontra : BSD_SchaeferPi11bO_Q ∈ 𝔓 ^ 2 := by
        have e1 : BSD_SchaeferPi11bO_Q
            = BSD_SchaeferPi11bO_Q * u
              + BSD_SchaeferPi11bO_Q * v := by
          rw [← mul_add, huv, mul_one]
        rw [e1]
        apply Ideal.add_mem
        · obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hu
          rw [hw, ← mul_assoc, mul_comm BSD_SchaeferPi11bO_Q
            (((k : ℤ) : BSD_SchaeferOL_Q))]
          exact (𝔓 ^ 2).mul_mem_right w hmem
        · exact (𝔓 ^ 2).mul_mem_left _ hv
      exact BSD_pi11bO_not_mem_sq_Q (by rwa [h𝔓] at hcontra)
    intro i
    fin_cases i <;> assumption
  -- finrank of the square quotient
  have hfr2 : Module.finrank (ZMod 11)
      (BSD_SchaeferOL_Q ⧸ 𝔓 ^ 2) = 2 := by
    have hcard : Nat.card (BSD_SchaeferOL_Q ⧸ 𝔓 ^ 2) = 121 := by
      have hN2abs : (Algebra.norm ℤ (BSD_SchaeferPi11bO_Q ^ 2)).natAbs
          = 121 := by
        simp [BSD_norm_pi11bO_sq_Q]
      rw [← Ideal.absNorm_eq_natCard, h𝔓, Ideal.span_singleton_pow,
        Ideal.absNorm_span_singleton, hN2abs]
    have h2 := Module.natCard_eq_pow_finrank (K := ZMod 11)
      (V := BSD_SchaeferOL_Q ⧸ 𝔓 ^ 2)
    rw [hcard, Nat.card_zmod] at h2
    apply Nat.pow_right_injective (by norm_num : 2 ≤ 11)
    show (11 : ℕ) ^ Module.finrank (ZMod 11)
        (BSD_SchaeferOL_Q ⧸ 𝔓 ^ 2) = 11 ^ 2
    rw [← h2]
  -- the basis and the norm computation
  have hcardEq : Fintype.card (Fin 2) = Module.finrank (ZMod 11)
      (BSD_SchaeferOL_Q ⧸ 𝔓 ^ 2) := by rw [hfr2, Fintype.card_fin]
  set B2 := basisOfLinearIndependentOfCardEqFinrank hli hcardEq
    with hB2
  have hB20 : B2 0 = 1 := by
    have h := congrFun
      (coe_basisOfLinearIndependentOfCardEqFinrank hli hcardEq) 0
    rw [Matrix.cons_val_zero] at h
    rw [hB2]
    exact h
  have hB21 : B2 1 = pibar := by
    have h := congrFun
      (coe_basisOfLinearIndependentOfCardEqFinrank hli hcardEq) 1
    rw [Matrix.cons_val_one, Matrix.cons_val_zero] at h
    rw [hB2]
    exact h
  have hrepr : ∀ (w : BSD_SchaeferOL_Q ⧸ 𝔓 ^ 2) (c₀ c₁ : ZMod 11),
      w = c₀ • B2 0 + c₁ • B2 1 →
      B2.repr w = Finsupp.single 0 c₀ + Finsupp.single 1 c₁ := by
    intro w c₀ c₁ hw
    rw [hw, map_add, map_smul, map_smul, B2.repr_self,
      B2.repr_self, Finsupp.smul_single, Finsupp.smul_single]
    simp
  have hw0 : Ideal.Quotient.mk (𝔓 ^ 2) z * B2 0
      = a₀ • B2 0 + a₁ • B2 1 := by
    rw [hB20, mul_one, hdec, hB21,
      ← Algebra.algebraMap_eq_smul_one, Algebra.smul_def]
  have hw1 : Ideal.Quotient.mk (𝔓 ^ 2) z * B2 1
      = (0 : ZMod 11) • B2 0 + a₀ • B2 1 := by
    rw [hB21, hdec, add_mul, mul_assoc, ← pow_two, hπ2, mul_zero,
      add_zero, zero_smul, zero_add, Algebra.smul_def]
  refine ⟨a₀, ha₀0, ?_⟩
  rw [Algebra.norm_eq_matrix_det B2, Matrix.det_fin_two]
  have e00 : (Algebra.leftMulMatrix B2
        (Ideal.Quotient.mk (𝔓 ^ 2) z)) 0 0 = a₀ := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hw0, hrepr _ _ _ rfl]
    simp [Finsupp.single_apply]
  have e01 : (Algebra.leftMulMatrix B2
        (Ideal.Quotient.mk (𝔓 ^ 2) z)) 0 1 = 0 := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hw1, hrepr _ _ _ rfl]
    simp [Finsupp.single_apply]
  have e10 : (Algebra.leftMulMatrix B2
        (Ideal.Quotient.mk (𝔓 ^ 2) z)) 1 0 = a₁ := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hw0, hrepr _ _ _ rfl]
    simp [Finsupp.single_apply]
  have e11 : (Algebra.leftMulMatrix B2
        (Ideal.Quotient.mk (𝔓 ^ 2) z)) 1 1 = a₀ := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hw1, hrepr _ _ _ rfl]
    simp [Finsupp.single_apply]
  rw [e00, e01, e10, e11]
  ring


/-! ## Part 3d: the core identity at `11` -/

/-- **Core identity at `11`**: for `z` outside both
    primes above `11`, the quadratic character of the
    rational norm `N_{L/ℚ}(z)` at `11` equals the
    character of the residue at `𝔭₁₁ₐ` alone — the
    `𝔭₁₁ᵦ²` factor contributes a square. -/
theorem BSD_chi_norm_eleven_Q (z : BSD_SchaeferOL_Q)
    (hza : z ∉ Ideal.span {BSD_SchaeferPi11aO_Q})
    (hzb : z ∉ Ideal.span {BSD_SchaeferPi11bO_Q}) :
    BSD_chi_Q ((Algebra.norm ℤ z : ZMod 11))
      = BSD_chi_Q (Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi11aO_Q}) z) := by
  classical
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have h𝔓a0 : Ideal.span {BSD_SchaeferPi11aO_Q} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact BSD_SchaeferPi11aO_ne_zero_Q
  have h𝔓b0 : Ideal.span {BSD_SchaeferPi11bO_Q} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact BSD_SchaeferPi11bO_ne_zero_Q
  haveI : (Ideal.span {BSD_SchaeferPi11aO_Q}).IsMaximal :=
    BSD_SchaeferPi11aO_prime_Q.isMaximal h𝔓a0
  haveI : (Ideal.span {BSD_SchaeferPi11bO_Q}).IsMaximal :=
    BSD_SchaeferPi11bO_prime_Q.isMaximal h𝔓b0
  haveI : CharP (BSD_SchaeferOL_Q ⧸ (Ideal.span
      {BSD_SchaeferPi11aO_Q}
        * (Ideal.span {BSD_SchaeferPi11bO_Q}) ^ 2)) 11 := by
    apply BSD_charP_quotient_of_mem_Q _ _ (by norm_num)
    · have hmem : (11 : BSD_SchaeferOL_Q)
          ∈ Ideal.span {(11 : BSD_SchaeferOL_Q)} :=
        Ideal.mem_span_singleton_self _
      rwa [BSD_span_eleven_eq_Q] at hmem
    · intro htop
      have hle : Ideal.span {BSD_SchaeferPi11aO_Q}
          * (Ideal.span {BSD_SchaeferPi11bO_Q}) ^ 2
          ≤ Ideal.span {BSD_SchaeferPi11aO_Q} := Ideal.mul_le_left
      rw [htop] at hle
      exact BSD_SchaeferPi11aO_prime_Q.ne_top (top_unique hle)
  have hcop : IsCoprime (Ideal.span {BSD_SchaeferPi11aO_Q})
      ((Ideal.span {BSD_SchaeferPi11bO_Q}) ^ 2) :=
    BSD_isCoprime_pi11aO_pi11bO_Q.pow_right
  haveI : CharP (BSD_SchaeferOL_Q
      ⧸ Ideal.span {(11 : BSD_SchaeferOL_Q)}) 11 := by
    have h := BSD_charP_span_natCast_Q (p := 11)
    rwa [Nat.cast_ofNat] at h
  set Ψ := (BSD_quotEquivOfEqAlgEquiv_Q (p := 11)
    BSD_span_eleven_eq_Q).trans
    (BSD_crtAlgEquiv_Q (p := 11) hcop) with hΨdef
  have hΨ : Ψ (Ideal.Quotient.mk
        (Ideal.span {(11 : BSD_SchaeferOL_Q)}) z)
      = (Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi11aO_Q}) z,
        Ideal.Quotient.mk
          ((Ideal.span {BSD_SchaeferPi11bO_Q}) ^ 2) z) := by
    rw [hΨdef, AlgEquiv.trans_apply,
      BSD_quotEquivOfEqAlgEquiv_mk_Q, BSD_crtAlgEquiv_mk_Q]
  have hspan11 : Ideal.span {((11 : ℕ) : BSD_SchaeferOL_Q)}
      = Ideal.span {(11 : BSD_SchaeferOL_Q)} := by
    rw [Nat.cast_ofNat]
  haveI hfin11 : Module.Finite (ZMod 11) (BSD_SchaeferOL_Q
      ⧸ Ideal.span {((11 : ℕ) : BSD_SchaeferOL_Q)}) :=
    Module.Finite.of_surjective
      (BSD_baseChangeQuotientAlgHom_Q 11).toLinearMap (by
        intro y
        obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective y
        refine ⟨1 ⊗ₜ[ℤ] x, ?_⟩
        show (BSD_baseChangeQuotientAlgHom_Q 11) (1 ⊗ₜ[ℤ] x) = y
        rw [BSD_baseChangeQuotientAlgHom_one_tmul_Q]; exact hx)
  haveI : Module.Finite (ZMod 11) (BSD_SchaeferOL_Q
      ⧸ Ideal.span {(11 : BSD_SchaeferOL_Q)}) :=
    Module.Finite.of_surjective
      (BSD_quotEquivOfEqAlgEquiv_Q (p := 11) hspan11).toLinearMap
      (AlgEquiv.surjective _)
  have hprod : Algebra.norm (ZMod 11)
        (Ideal.Quotient.mk (Ideal.span {(11 : BSD_SchaeferOL_Q)}) z)
      = Algebra.norm (ZMod 11) (Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi11aO_Q}) z)
        * Algebra.norm (ZMod 11) (Ideal.Quotient.mk
          ((Ideal.span {BSD_SchaeferPi11bO_Q}) ^ 2) z) := by
    have h := (BSD_norm_algEquiv_Q Ψ (Ideal.Quotient.mk
      (Ideal.span {(11 : BSD_SchaeferOL_Q)}) z)).symm
    rwa [hΨ, BSD_norm_prod_Q] at h
  have hcard_a : Fintype.card (BSD_SchaeferOL_Q
      ⧸ Ideal.span {BSD_SchaeferPi11aO_Q}) = 11 := by
    rw [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard]
    exact BSD_SchaeferPi11aO_absNorm_Q
  have ha : Algebra.norm (ZMod 11) (Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi11aO_Q}) z)
      = (ZMod.ringEquiv (BSD_SchaeferOL_Q
          ⧸ Ideal.span {BSD_SchaeferPi11aO_Q}) hcard_a).symm
        (Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi11aO_Q}) z) :=
    BSD_norm_eq_ringEquiv_of_card_eq_Q hcard_a z
  obtain ⟨a₀, ha₀0, hb2⟩ := BSD_norm_pi11bO_sq_factor_Q z hzb
  have hnormC := BSD_norm_mk_span_natCast_Q (p := 11) z
  have hnormC' : Algebra.norm (ZMod 11)
        (Ideal.Quotient.mk (Ideal.span {(11 : BSD_SchaeferOL_Q)}) z)
      = ((Algebra.norm ℤ z : ℤ) : ZMod 11) := by
    have h := BSD_norm_algEquiv_Q
      (BSD_quotEquivOfEqAlgEquiv_Q (p := 11) hspan11)
      (Ideal.Quotient.mk
        (Ideal.span {((11 : ℕ) : BSD_SchaeferOL_Q)}) z)
    rw [BSD_quotEquivOfEqAlgEquiv_mk_Q] at h
    rw [h]
    exact hnormC
  have hfin : ((Algebra.norm ℤ z : ℤ) : ZMod 11)
      = (ZMod.ringEquiv (BSD_SchaeferOL_Q
          ⧸ Ideal.span {BSD_SchaeferPi11aO_Q}) hcard_a).symm
          (Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi11aO_Q}) z)
        * a₀ ^ 2 := by
    rw [← hnormC', hprod, ha, hb2]
  have hsq : IsSquare ((Algebra.norm ℤ z : ℤ) : ZMod 11)
      ↔ IsSquare (Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi11aO_Q}) z) := by
    rw [hfin, pow_two, BSD_isSquare_mul_sq_iff_Q ha₀0]
    constructor
    · intro h
      have h2 := h.map (ZMod.ringEquiv (BSD_SchaeferOL_Q
        ⧸ Ideal.span {BSD_SchaeferPi11aO_Q}) hcard_a).toRingHom
      rwa [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        RingEquiv.apply_symm_apply] at h2
    · intro h
      exact h.map (ZMod.ringEquiv (BSD_SchaeferOL_Q
        ⧸ Ideal.span {BSD_SchaeferPi11aO_Q}) hcard_a).symm.toRingHom
  unfold BSD_chi_Q
  by_cases hX : IsSquare ((Algebra.norm ℤ z : ℤ) : ZMod 11)
  · rw [if_pos hX, if_pos (hsq.mp hX)]
  · rw [if_neg hX, if_neg (fun h => hX (hsq.mpr h))]


/-! ## Part 4: the core identity at `13` -/

/-- The residue field at `𝔭₁₃ₐ` is a field. -/
noncomputable instance BSD_field_pi13aO_Q :
    Field (BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13aO_Q}) := by
  haveI : (Ideal.span {BSD_SchaeferPi13aO_Q}).IsMaximal :=
    BSD_SchaeferPi13aO_prime_Q.isMaximal (by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact BSD_SchaeferPi13aO_ne_zero_Q)
  exact Ideal.Quotient.field _

/-- The residue field at `𝔭₁₃ᵦ` is a field. -/
noncomputable instance BSD_field_pi13bO_Q :
    Field (BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) := by
  haveI : (Ideal.span {BSD_SchaeferPi13bO_Q}).IsMaximal :=
    BSD_SchaeferPi13bO_prime_Q.isMaximal (by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact BSD_SchaeferPi13bO_ne_zero_Q)
  exact Ideal.Quotient.field _

/-- The residue field at `𝔭₁₃ₐ` is finite. -/
instance BSD_finite_pi13aO_Q :
    Finite (BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13aO_Q}) :=
  BSD_finite_quotient_Q (by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact BSD_SchaeferPi13aO_ne_zero_Q)

/-- The residue field at `𝔭₁₃ₐ` has a `Fintype`. -/
noncomputable instance BSD_fintype_pi13aO_Q :
    Fintype (BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13aO_Q}) :=
  Fintype.ofFinite _

/-- The residue field at `𝔭₁₃ₐ` has characteristic
    `13`. -/
instance BSD_charP_pi13aO_Q :
    CharP (BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13aO_Q}) 13 := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  exact charP_of_card_eq_prime
    (Nat.card_eq_fintype_card.symm.trans
      ((Ideal.absNorm_eq_natCard _).symm.trans
        BSD_SchaeferPi13aO_absNorm_Q))

/-- The residue field at `𝔭₁₃ᵦ` is finite. -/
instance BSD_finite_pi13bO_Q :
    Finite (BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) :=
  BSD_finite_quotient_Q (by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact BSD_SchaeferPi13bO_ne_zero_Q)

/-- The residue field at `𝔭₁₃ᵦ` has a `Fintype`. -/
noncomputable instance BSD_fintype_pi13bO_Q :
    Fintype (BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) :=
  Fintype.ofFinite _

/-- The `𝓞_L`-level G1 identity at `13`:
    `π₁₃ₐ · π₁₃ᵦ = -13`. -/
theorem BSD_pi13aO_mul_pi13bO_OQ :
    BSD_SchaeferPi13aO_Q * BSD_SchaeferPi13bO_Q = -13 := by
  apply Subtype.ext
  show BSD_SchaeferPi13a_Q * BSD_SchaeferPi13b_Q
      = -((13 : BSD_SchaeferL_Q))
  rw [BSD_pi13a_mul_pi13b_Q]; ring

/-- The principal ideal `(13)` in `𝓞_L` is
    `𝔭₁₃ₐ · 𝔭₁₃ᵦ`. -/
theorem BSD_span_thirteen_eq_Q :
    Ideal.span {(13 : BSD_SchaeferOL_Q)}
      = Ideal.span {BSD_SchaeferPi13aO_Q}
        * Ideal.span {BSD_SchaeferPi13bO_Q} := by
  have h1 : (13 : BSD_SchaeferOL_Q)
      = -(BSD_SchaeferPi13aO_Q * BSD_SchaeferPi13bO_Q) := by
    rw [BSD_pi13aO_mul_pi13bO_OQ]; ring
  rw [h1, Ideal.span_singleton_neg,
    Ideal.span_singleton_mul_span_singleton]

/-- The residue field at `𝔭₁₃ᵦ` has characteristic
    `13` (via `13 ∈ 𝔭₁₃ᵦ`, since `13 = -π₁₃ₐ·π₁₃ᵦ`). -/
instance BSD_charP_pi13bO_Q :
    CharP (BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) 13 := by
  apply BSD_charP_quotient_of_mem_Q _ _ (by norm_num)
  · have hmem : (13 : BSD_SchaeferOL_Q)
        ∈ Ideal.span {BSD_SchaeferPi13aO_Q}
          * Ideal.span {BSD_SchaeferPi13bO_Q} :=
      BSD_span_thirteen_eq_Q ▸ Ideal.mem_span_singleton_self _
    exact Ideal.mul_le_right hmem
  · exact BSD_SchaeferPi13bO_prime_Q.ne_top

/-- The primes above `13` are coprime. -/
theorem BSD_isCoprime_pi13aO_pi13bO_Q :
    IsCoprime (Ideal.span {BSD_SchaeferPi13aO_Q})
      (Ideal.span {BSD_SchaeferPi13bO_Q}) := by
  rw [Ideal.isCoprime_iff_add]
  by_contra hne
  have hne' : Ideal.span {BSD_SchaeferPi13aO_Q}
      + Ideal.span {BSD_SchaeferPi13bO_Q} ≠ ⊤ := by
    intro htop
    apply hne
    rw [htop, Ideal.one_eq_top]
  have hmax : (Ideal.span {BSD_SchaeferPi13aO_Q}).IsMaximal :=
    BSD_SchaeferPi13aO_prime_Q.isMaximal (by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact BSD_SchaeferPi13aO_ne_zero_Q)
  have heq : Ideal.span {BSD_SchaeferPi13aO_Q}
      = Ideal.span {BSD_SchaeferPi13aO_Q}
        + Ideal.span {BSD_SchaeferPi13bO_Q} :=
    hmax.eq_of_le hne' (by rw [Ideal.add_eq_sup]; exact le_sup_left)
  have hle : Ideal.span {BSD_SchaeferPi13bO_Q}
      ≤ Ideal.span {BSD_SchaeferPi13aO_Q} := by
    have h2 : Ideal.span {BSD_SchaeferPi13bO_Q}
        ≤ Ideal.span {BSD_SchaeferPi13aO_Q}
          + Ideal.span {BSD_SchaeferPi13bO_Q} := by
      rw [Ideal.add_eq_sup]; exact le_sup_right
    rwa [← heq] at h2
  exact BSD_SchaeferPi13bO_not_mem_pi13aO_Q
    (hle (Ideal.mem_span_singleton_self _))

/-- The `ZMod 13`-dimension of the residue field at
    `𝔭₁₃ᵦ` is `2`. -/
theorem BSD_finrank_pi13bO_Q :
    Module.finrank (ZMod 13)
      (BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) = 2 := by
  have hcard : Nat.card (BSD_SchaeferOL_Q
      ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) = 169 := by
    rw [← Ideal.absNorm_eq_natCard]
    exact BSD_SchaeferPi13bO_absNorm_Q
  have h2 := Module.natCard_eq_pow_finrank (K := ZMod 13)
    (V := BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})
  rw [hcard, Nat.card_zmod] at h2
  apply Nat.pow_right_injective (by norm_num : 2 ≤ 13)
  show (13 : ℕ) ^ Module.finrank (ZMod 13)
      (BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})
    = 13 ^ 2
  rw [← h2]

/-- The norm from `𝔽₁₆₉` raises to the `14`th power
    under the embedding of `ZMod 13`. -/
theorem BSD_norm_pi13bO_pow_Q
    (w : BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) :
    algebraMap (ZMod 13) (BSD_SchaeferOL_Q
        ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})
      (Algebra.norm (ZMod 13) w) = w ^ 14 := by
  have h := FiniteField.algebraMap_norm_eq_pow_sum (ZMod 13)
    (BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) w
  rw [BSD_finrank_pi13bO_Q] at h
  rw [h]
  congr 1
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  simp [Nat.card_zmod]

/-- The norm from `𝔽₁₆₉` of a nonzero element is
    nonzero. -/
theorem BSD_norm_pi13bO_ne_zero_Q
    (w : BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})
    (hw : w ≠ 0) :
    Algebra.norm (ZMod 13) w ≠ 0 := by
  intro hn
  have h := BSD_norm_pi13bO_pow_Q w
  rw [hn, map_zero] at h
  exact hw ((pow_eq_zero_iff (by norm_num : (14 : ℕ) ≠ 0)).mp
    h.symm)

/-- **The `𝔭₁₃ᵦ` factor**: the quadratic character of
    the `ZMod 13`-norm from `𝔽₁₆₉` equals the
    character of the element itself (the residue-norm
    character identity at `f = 2`). -/
theorem BSD_chi_norm_thirteenB_Q (z : BSD_SchaeferOL_Q)
    (hz : z ∉ Ideal.span {BSD_SchaeferPi13bO_Q}) :
    BSD_chi_Q (Algebra.norm (ZMod 13) (Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi13bO_Q}) z))
      = BSD_chi_Q (Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi13bO_Q}) z) := by
  classical
  set w := Ideal.Quotient.mk
    (Ideal.span {BSD_SchaeferPi13bO_Q}) z with hw
  have hw0 : w ≠ 0 :=
    fun h => hz (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hn0 : Algebra.norm (ZMod 13) w ≠ 0 :=
    BSD_norm_pi13bO_ne_zero_Q w hw0
  have hsq : IsSquare (Algebra.norm (ZMod 13) w) ↔ IsSquare w := by
    have hiff1 : IsSquare (Algebra.norm (ZMod 13) w)
        ↔ (Algebra.norm (ZMod 13) w) ^ 6 = 1 := by
      have h := FiniteField.isSquare_iff
        (F := ZMod 13) (a := Algebra.norm (ZMod 13) w)
        (by rw [ringChar.eq (ZMod 13) (p := 13)]; norm_num) hn0
      rwa [ZMod.card 13] at h
    have hiff2 : IsSquare w ↔ w ^ 84 = 1 := by
      have h := FiniteField.isSquare_iff
        (F := BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})
        (a := w)
        (by rw [ringChar.eq (BSD_SchaeferOL_Q
          ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) (p := 13)]; norm_num)
        hw0
      have hcard : Fintype.card (BSD_SchaeferOL_Q
          ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) = 169 := by
        rw [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard]
        exact BSD_SchaeferPi13bO_absNorm_Q
      rwa [hcard] at h
    rw [hiff1, hiff2]
    have hpow := BSD_norm_pi13bO_pow_Q w
    have h84 : w ^ 84 = 1
        ↔ (Algebra.norm (ZMod 13) w) ^ 6 = 1 := by
      constructor
      · intro h
        have hinj := FaithfulSMul.algebraMap_injective (ZMod 13)
          (BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})
        apply hinj
        rw [map_pow, hpow, map_one]
        have h2 : w ^ 84 = (w ^ 14) ^ 6 := by
          rw [← pow_mul]
        rw [h2] at h
        exact h
      · intro h
        have h2 : w ^ 84 = (w ^ 14) ^ 6 := by
          rw [← pow_mul]
        rw [h2, ← hpow, ← map_pow, h, map_one]
    exact h84.symm
  unfold BSD_chi_Q
  by_cases hX : IsSquare (Algebra.norm (ZMod 13) w)
  · rw [if_pos hX, if_pos (hsq.mp hX)]
  · rw [if_neg hX, if_neg (fun h => hX (hsq.mpr h))]

/-- **Core identity at `13`**: for `z` outside both
    primes above `13`, the quadratic character of the
    rational norm `N_{L/ℚ}(z)` at `13` is the sum of
    the characters of the residues at `𝔭₁₃ₐ` and
    `𝔭₁₃ᵦ`. -/
theorem BSD_chi_norm_thirteen_Q (z : BSD_SchaeferOL_Q)
    (hza : z ∉ Ideal.span {BSD_SchaeferPi13aO_Q})
    (hzb : z ∉ Ideal.span {BSD_SchaeferPi13bO_Q}) :
    BSD_chi_Q ((Algebra.norm ℤ z : ZMod 13))
      = BSD_chi_Q (Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi13aO_Q}) z)
        + BSD_chi_Q (Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi13bO_Q}) z) := by
  classical
  haveI : FiniteDimensional ℚ ↥BSD_Lfield_Q :=
    BSD_LfieldEquiv_Q.toLinearEquiv.finiteDimensional
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have h𝔓a0 : Ideal.span {BSD_SchaeferPi13aO_Q} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact BSD_SchaeferPi13aO_ne_zero_Q
  have h𝔓b0 : Ideal.span {BSD_SchaeferPi13bO_Q} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact BSD_SchaeferPi13bO_ne_zero_Q
  haveI : (Ideal.span {BSD_SchaeferPi13aO_Q}).IsMaximal :=
    BSD_SchaeferPi13aO_prime_Q.isMaximal h𝔓a0
  haveI : (Ideal.span {BSD_SchaeferPi13bO_Q}).IsMaximal :=
    BSD_SchaeferPi13bO_prime_Q.isMaximal h𝔓b0
  haveI : CharP (BSD_SchaeferOL_Q ⧸ (Ideal.span
      {BSD_SchaeferPi13aO_Q}
        * Ideal.span {BSD_SchaeferPi13bO_Q})) 13 := by
    apply BSD_charP_quotient_of_mem_Q _ _ (by norm_num)
    · have hmem : (13 : BSD_SchaeferOL_Q)
          ∈ Ideal.span {(13 : BSD_SchaeferOL_Q)} :=
        Ideal.mem_span_singleton_self _
      rwa [BSD_span_thirteen_eq_Q] at hmem
    · intro htop
      have hle : Ideal.span {BSD_SchaeferPi13aO_Q}
          * Ideal.span {BSD_SchaeferPi13bO_Q}
          ≤ Ideal.span {BSD_SchaeferPi13aO_Q} := Ideal.mul_le_left
      rw [htop] at hle
      exact BSD_SchaeferPi13aO_prime_Q.ne_top (top_unique hle)
  haveI : CharP (BSD_SchaeferOL_Q
      ⧸ Ideal.span {(13 : BSD_SchaeferOL_Q)}) 13 := by
    have h := BSD_charP_span_natCast_Q (p := 13)
    rwa [Nat.cast_ofNat] at h
  set Ψ := (BSD_quotEquivOfEqAlgEquiv_Q (p := 13)
    BSD_span_thirteen_eq_Q).trans
    (BSD_crtAlgEquiv_Q (p := 13) BSD_isCoprime_pi13aO_pi13bO_Q)
    with hΨdef
  have hΨ : Ψ (Ideal.Quotient.mk
        (Ideal.span {(13 : BSD_SchaeferOL_Q)}) z)
      = (Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13aO_Q}) z,
        Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13bO_Q}) z) := by
    rw [hΨdef, AlgEquiv.trans_apply,
      BSD_quotEquivOfEqAlgEquiv_mk_Q, BSD_crtAlgEquiv_mk_Q]
  have hspan13 : Ideal.span {((13 : ℕ) : BSD_SchaeferOL_Q)}
      = Ideal.span {(13 : BSD_SchaeferOL_Q)} := by
    rw [Nat.cast_ofNat]
  haveI hfin13 : Module.Finite (ZMod 13) (BSD_SchaeferOL_Q
      ⧸ Ideal.span {((13 : ℕ) : BSD_SchaeferOL_Q)}) :=
    Module.Finite.of_surjective
      (BSD_baseChangeQuotientAlgHom_Q 13).toLinearMap (by
        intro y
        obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective y
        refine ⟨1 ⊗ₜ[ℤ] x, ?_⟩
        show (BSD_baseChangeQuotientAlgHom_Q 13) (1 ⊗ₜ[ℤ] x) = y
        rw [BSD_baseChangeQuotientAlgHom_one_tmul_Q]; exact hx)
  haveI : Module.Finite (ZMod 13) (BSD_SchaeferOL_Q
      ⧸ Ideal.span {(13 : BSD_SchaeferOL_Q)}) :=
    Module.Finite.of_surjective
      (BSD_quotEquivOfEqAlgEquiv_Q (p := 13) hspan13).toLinearMap
      (AlgEquiv.surjective _)
  have hprod : Algebra.norm (ZMod 13)
        (Ideal.Quotient.mk (Ideal.span {(13 : BSD_SchaeferOL_Q)}) z)
      = Algebra.norm (ZMod 13) (Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi13aO_Q}) z)
        * Algebra.norm (ZMod 13) (Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi13bO_Q}) z) := by
    have h := (BSD_norm_algEquiv_Q Ψ (Ideal.Quotient.mk
      (Ideal.span {(13 : BSD_SchaeferOL_Q)}) z)).symm
    rwa [hΨ, BSD_norm_prod_Q] at h
  have hcard_a : Fintype.card (BSD_SchaeferOL_Q
      ⧸ Ideal.span {BSD_SchaeferPi13aO_Q}) = 13 := by
    rw [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard]
    exact BSD_SchaeferPi13aO_absNorm_Q
  have ha : Algebra.norm (ZMod 13) (Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi13aO_Q}) z)
      = (ZMod.ringEquiv (BSD_SchaeferOL_Q
          ⧸ Ideal.span {BSD_SchaeferPi13aO_Q}) hcard_a).symm
        (Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13aO_Q}) z) :=
    BSD_norm_eq_ringEquiv_of_card_eq_Q hcard_a z
  have hnormC := BSD_norm_mk_span_natCast_Q (p := 13) z
  have hnormC' : Algebra.norm (ZMod 13)
        (Ideal.Quotient.mk (Ideal.span {(13 : BSD_SchaeferOL_Q)}) z)
      = ((Algebra.norm ℤ z : ℤ) : ZMod 13) := by
    have h := BSD_norm_algEquiv_Q
      (BSD_quotEquivOfEqAlgEquiv_Q (p := 13) hspan13)
      (Ideal.Quotient.mk
        (Ideal.span {((13 : ℕ) : BSD_SchaeferOL_Q)}) z)
    rw [BSD_quotEquivOfEqAlgEquiv_mk_Q] at h
    rw [h]
    exact hnormC
  have hfin : ((Algebra.norm ℤ z : ℤ) : ZMod 13)
      = (ZMod.ringEquiv (BSD_SchaeferOL_Q
          ⧸ Ideal.span {BSD_SchaeferPi13aO_Q}) hcard_a).symm
          (Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13aO_Q}) z)
        * Algebra.norm (ZMod 13) (Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi13bO_Q}) z) := by
    rw [← hnormC', hprod, ha]
  have hna : (ZMod.ringEquiv (BSD_SchaeferOL_Q
        ⧸ Ideal.span {BSD_SchaeferPi13aO_Q}) hcard_a).symm
        (Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13aO_Q}) z)
      ≠ 0 := by
    intro h
    have h2 := congrArg (ZMod.ringEquiv (BSD_SchaeferOL_Q
      ⧸ Ideal.span {BSD_SchaeferPi13aO_Q}) hcard_a) h
    rw [RingEquiv.apply_symm_apply, map_zero] at h2
    exact hza (Ideal.Quotient.eq_zero_iff_mem.mp h2)
  have hnb : Algebra.norm (ZMod 13) (Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi13bO_Q}) z) ≠ 0 :=
    BSD_norm_pi13bO_ne_zero_Q _
      (fun h => hzb (Ideal.Quotient.eq_zero_iff_mem.mp h))
  have hchi_a : BSD_chi_Q ((ZMod.ringEquiv (BSD_SchaeferOL_Q
        ⧸ Ideal.span {BSD_SchaeferPi13aO_Q}) hcard_a).symm
        (Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13aO_Q}) z))
      = BSD_chi_Q (Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi13aO_Q}) z) := by
    have hiff : IsSquare ((ZMod.ringEquiv (BSD_SchaeferOL_Q
          ⧸ Ideal.span {BSD_SchaeferPi13aO_Q}) hcard_a).symm
          (Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13aO_Q}) z))
        ↔ IsSquare (Ideal.Quotient.mk
            (Ideal.span {BSD_SchaeferPi13aO_Q}) z) := by
      constructor
      · intro hs
        have h2 := hs.map (ZMod.ringEquiv (BSD_SchaeferOL_Q
          ⧸ Ideal.span {BSD_SchaeferPi13aO_Q}) hcard_a).toRingHom
        rwa [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
          RingEquiv.apply_symm_apply] at h2
      · intro hs
        exact hs.map (ZMod.ringEquiv (BSD_SchaeferOL_Q
          ⧸ Ideal.span {BSD_SchaeferPi13aO_Q}) hcard_a).symm.toRingHom
    unfold BSD_chi_Q
    by_cases h : IsSquare (Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi13aO_Q}) z)
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun hs => h (hiff.mp hs)), if_neg h]
  rw [hfin, BSD_chi_mul_Q hna hnb, hchi_a,
    BSD_chi_norm_thirteenB_Q z hzb]


/-! ## Part 5a: integrality witnesses and residue
    presentations for the constants -/

/-- The element `y₁₁ = (π₁₁ᵦ − 16)/π₁₁ₐ` of `L`,
    integral over `ℤ` (charpoly
    `x³ − 5x² + 31x − 271`). -/
theorem BSD_y11_integral_Q :
    IsIntegral ℤ (BSD_SchaeferElt_Q (-1) (-1) (1 / 4)) := by
  refine ⟨Polynomial.X ^ 3 + (Polynomial.C (-5) * Polynomial.X ^ 2
    + Polynomial.C 31 * Polynomial.X + Polynomial.C (-271)),
    Polynomial.monic_X_pow_add (by compute_degree!), ?_⟩
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub,
    Polynomial.eval₂_neg, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one,
    Polynomial.eval₂_C, Polynomial.eval₂_ofNat, map_ofNat,
    BSD_SchaeferElt_Q, map_div₀, map_neg, map_one, map_zero]
  linear_combination ((BSD_SchaeferTheta_Q ^ 3 / 64
    - BSD_SchaeferTheta_Q ^ 2 / 8 + 11 / 4 : BSD_SchaeferL_Q))
    * BSD_SchaeferTheta_rel_Q

/-- `y₁₁` as an element of `𝓞_L`. -/
noncomputable def BSD_y11O_Q : BSD_SchaeferOL_Q :=
  ⟨BSD_SchaeferElt_Q (-1) (-1) (1 / 4),
    (mem_integralClosure_iff ℤ BSD_SchaeferL_Q).mpr
      BSD_y11_integral_Q⟩

/-- The element `y₁₃ = (θ + 2)/π₁₃ₐ` of `L`, integral
    over `ℤ` (charpoly `x³ − 2x² − 4x − 8`). -/
theorem BSD_y13_integral_Q :
    IsIntegral ℤ (BSD_SchaeferElt_Q (-6 / 13) (-1 / 13)
      (1 / 13)) := by
  refine ⟨Polynomial.X ^ 3 + (Polynomial.C (-2) * Polynomial.X ^ 2
    + Polynomial.C (-4) * Polynomial.X + Polynomial.C (-8)),
    Polynomial.monic_X_pow_add (by compute_degree!), ?_⟩
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub,
    Polynomial.eval₂_neg, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one,
    Polynomial.eval₂_C, Polynomial.eval₂_ofNat, map_ofNat,
    BSD_SchaeferElt_Q, map_div₀, map_neg, map_one, map_zero]
  linear_combination ((BSD_SchaeferTheta_Q ^ 3 / 2197
    + BSD_SchaeferTheta_Q ^ 2 / 2197
    - 21 * BSD_SchaeferTheta_Q / 2197 + 131 / 2197
    : BSD_SchaeferL_Q)) * BSD_SchaeferTheta_rel_Q

/-- `y₁₃` as an element of `𝓞_L`. -/
noncomputable def BSD_y13O_Q : BSD_SchaeferOL_Q :=
  ⟨BSD_SchaeferElt_Q (-6 / 13) (-1 / 13) (1 / 13),
    (mem_integralClosure_iff ℤ BSD_SchaeferL_Q).mpr
      BSD_y13_integral_Q⟩

/-- `π₁₁ₐ · y₁₁ = π₁₁ᵦ − 16` in `𝓞_L`, so the residue
    of `π₁₁ᵦ` at `𝔭₁₁ₐ` is `16 = 4²`. -/
theorem BSD_pi11aO_mul_y11O_Q :
    BSD_SchaeferPi11aO_Q * BSD_y11O_Q
      = BSD_SchaeferPi11bO_Q - 16 := by
  apply Subtype.ext
  show BSD_SchaeferPi11a_Q * BSD_SchaeferElt_Q (-1) (-1) (1 / 4)
    = BSD_SchaeferPi11b_Q - 16
  simp only [BSD_SchaeferPi11a_Q, BSD_SchaeferPi11b_Q,
    BSD_SchaeferElt_Q, map_div₀, map_neg, map_one, map_ofNat,
    map_zero, map_sub]
  linear_combination ((BSD_SchaeferTheta_Q / 104 - 7 / 52
    : BSD_SchaeferL_Q)) * BSD_SchaeferTheta_rel_Q

/-- `π₁₃ᵦ − 5 = π₁₃ₐ · (−y₁₃)` in `𝓞_L`, so the
    residue of `π₁₃ᵦ` at `𝔭₁₃ₐ` is `5`. -/
theorem BSD_pi13bO_sub_five_Q :
    BSD_SchaeferPi13bO_Q - 5
      = BSD_SchaeferPi13aO_Q * (-BSD_y13O_Q) := by
  apply Subtype.ext
  show BSD_SchaeferPi13b_Q - 5
    = BSD_SchaeferPi13a_Q * (-BSD_SchaeferElt_Q (-6 / 13)
        (-1 / 13) (1 / 13))
  simp only [BSD_SchaeferPi13a_Q, BSD_SchaeferPi13b_Q,
    BSD_SchaeferElt_Q, map_div₀, map_neg, map_one, map_ofNat,
    map_zero, map_sub]
  linear_combination ((BSD_SchaeferTheta_Q / 169 + 2 / 169
    : BSD_SchaeferL_Q)) * BSD_SchaeferTheta_rel_Q

/-- `π₁₃ₐ² + 27π₁₃ₐ + 21 = π₁₃ᵦ · (−5 − 2θ)` in
    `𝓞_L`, so in `𝔽₁₆₉` the residue `π̄₁₃ₐ` satisfies
    `π̄² = −π̄ + 5`. -/
theorem BSD_pi13aO_sq_rel_Q :
    BSD_SchaeferPi13aO_Q ^ 2 + 27 * BSD_SchaeferPi13aO_Q + 21
      = BSD_SchaeferPi13bO_Q
        * BSD_SchaeferIntEltO_Q (-5) (-2) 0 := by
  apply Subtype.ext
  show BSD_SchaeferPi13a_Q ^ 2 + 27 * BSD_SchaeferPi13a_Q + 21
    = BSD_SchaeferPi13b_Q * BSD_SchaeferElt_Q (-5) (-2) 0
  simp only [BSD_SchaeferPi13a_Q, BSD_SchaeferPi13b_Q,
    BSD_SchaeferElt_Q, BSD_SchaeferIntEltO_coe_Q, map_div₀,
    map_neg, map_one, map_ofNat, map_zero, map_sub, map_add,
    map_mul, map_pow, map_intCast]
  linear_combination ((BSD_SchaeferTheta_Q / 169 + 2 / 169
    : BSD_SchaeferL_Q)) * BSD_SchaeferTheta_rel_Q

/-- A unit of `𝓞_L` lies outside every prime
    ideal. -/
theorem BSD_not_mem_of_isUnit_of_prime_Q
    {𝔓 : Ideal BSD_SchaeferOL_Q} (hprime : 𝔓.IsPrime)
    {x : BSD_SchaeferOL_Q} (hx : IsUnit x) : x ∉ 𝔓 :=
  fun h => hprime.ne_top (𝔓.eq_top_of_isUnit_mem h hx)

/-- The valuation of `π₁₁ᵦ` at `𝔭₁₁ₐ` (contract
    form) vanishes. -/
theorem BSD_valuationFrac_pi11bUnit_at_place11aA_Q :
    BSD_valuationFrac_Q (BSD_contractToL_Q BSD_place11aA_Q)
      BSD_SchaeferPi11bUnit_Q = 0 := by
  rw [BSD_place11aA_contract_Q,
    BSD_valuationFrac_coeUnit_Q (Ideal.span {BSD_SchaeferPi11aO_Q})
      BSD_SchaeferPi11bO_ne_zero_Q BSD_SchaeferPi11bUnit_Q rfl,
    BSD_SchaeferFactorization_pi11bO_Q]
  simp [BSD_span_pi11aO_ne_pi11bO_Q]

/-- The valuation of `-1` at `𝔭₁₁ₐ` (contract form)
    vanishes. -/
theorem BSD_valuationFrac_neg_one_at_place11aA_Q :
    BSD_valuationFrac_Q (BSD_contractToL_Q BSD_place11aA_Q)
      (-1 : BSD_SchaeferL_Qˣ) = 0 := by
  rw [BSD_place11aA_contract_Q,
    BSD_valuationFrac_coeUnit_Q (Ideal.span {BSD_SchaeferPi11aO_Q})
      (by norm_num : (-1 : BSD_SchaeferOL_Q) ≠ 0)
      (-1 : BSD_SchaeferL_Qˣ) rfl,
    BSD_SchaeferFactorization_neg_one_Q]
  simp

/-- The valuation of `π₁₃ᵦ` at `𝔭₁₃ₐ` (contract
    form) vanishes. -/
theorem BSD_valuationFrac_pi13bUnit_at_place13aA_Q :
    BSD_valuationFrac_Q (BSD_contractToL_Q BSD_place13aA_Q)
      BSD_SchaeferPi13bUnit_Q = 0 := by
  rw [BSD_place13aA_contract_Q,
    BSD_valuationFrac_coeUnit_Q (Ideal.span {BSD_SchaeferPi13aO_Q})
      BSD_SchaeferPi13bO_ne_zero_Q BSD_SchaeferPi13bUnit_Q rfl,
    BSD_SchaeferFactorization_pi13bO_Q]
  simp [BSD_span_pi13aO_ne_pi13bO_Q]

/-- The valuation of `-1` at `𝔭₁₃ₐ` (contract form)
    vanishes. -/
theorem BSD_valuationFrac_neg_one_at_place13aA_Q :
    BSD_valuationFrac_Q (BSD_contractToL_Q BSD_place13aA_Q)
      (-1 : BSD_SchaeferL_Qˣ) = 0 := by
  rw [BSD_place13aA_contract_Q,
    BSD_valuationFrac_coeUnit_Q (Ideal.span {BSD_SchaeferPi13aO_Q})
      (by norm_num : (-1 : BSD_SchaeferOL_Q) ≠ 0)
      (-1 : BSD_SchaeferL_Qˣ) rfl,
    BSD_SchaeferFactorization_neg_one_Q]
  simp

/-- The valuation of `π₁₃ₐ` at `𝔭₁₃ᵦ` (contract
    form) vanishes. -/
theorem BSD_valuationFrac_pi13aUnit_at_place13bA_Q :
    BSD_valuationFrac_Q (BSD_contractToL_Q BSD_place13bA_Q)
      BSD_SchaeferPi13aUnit_Q = 0 := by
  rw [BSD_place13bA_contract_Q,
    BSD_valuationFrac_coeUnit_Q (Ideal.span {BSD_SchaeferPi13bO_Q})
      BSD_SchaeferPi13aO_ne_zero_Q BSD_SchaeferPi13aUnit_Q rfl,
    BSD_SchaeferFactorization_pi13aO_Q]
  simp [BSD_span_pi13bO_ne_pi13aO_Q]

/-- Squareness at the `11a` residue field is the
    same at the contract ideal and at
    `span {π₁₁ₐ}`. -/
theorem BSD_isSquare_mk_contract_pi11aO_Q
    (x : BSD_SchaeferOL_Q) :
    IsSquare (Ideal.Quotient.mk
        (BSD_contractToL_Q BSD_place11aA_Q) x)
      ↔ IsSquare (Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi11aO_Q}) x) := by
  constructor
  · intro h
    have h2 := h.map (Ideal.quotEquivOfEq
      BSD_place11aA_contract_Q).toRingHom
    rwa [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      Ideal.quotEquivOfEq_mk] at h2
  · intro h
    have h2 := h.map (Ideal.quotEquivOfEq
      BSD_place11aA_contract_Q.symm).toRingHom
    rwa [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      Ideal.quotEquivOfEq_mk] at h2

/-- Squareness at the `13a` residue field is the
    same at the contract ideal and at
    `span {π₁₃ₐ}`. -/
theorem BSD_isSquare_mk_contract_pi13aO_Q
    (x : BSD_SchaeferOL_Q) :
    IsSquare (Ideal.Quotient.mk
        (BSD_contractToL_Q BSD_place13aA_Q) x)
      ↔ IsSquare (Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi13aO_Q}) x) := by
  constructor
  · intro h
    have h2 := h.map (Ideal.quotEquivOfEq
      BSD_place13aA_contract_Q).toRingHom
    rwa [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      Ideal.quotEquivOfEq_mk] at h2
  · intro h
    have h2 := h.map (Ideal.quotEquivOfEq
      BSD_place13aA_contract_Q.symm).toRingHom
    rwa [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      Ideal.quotEquivOfEq_mk] at h2

/-- Squareness at the `13b` residue field is the
    same at the contract ideal and at
    `span {π₁₃ᵦ}`. -/
theorem BSD_isSquare_mk_contract_pi13bO_Q
    (x : BSD_SchaeferOL_Q) :
    IsSquare (Ideal.Quotient.mk
        (BSD_contractToL_Q BSD_place13bA_Q) x)
      ↔ IsSquare (Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi13bO_Q}) x) := by
  constructor
  · intro h
    have h2 := h.map (Ideal.quotEquivOfEq
      BSD_place13bA_contract_Q).toRingHom
    rwa [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      Ideal.quotEquivOfEq_mk] at h2
  · intro h
    have h2 := h.map (Ideal.quotEquivOfEq
      BSD_place13bA_contract_Q.symm).toRingHom
    rwa [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      Ideal.quotEquivOfEq_mk] at h2


/-! ## Part 5b: residue evaluations and the five
    constants -/

/-- Squareness of a residue is read off from its
    prime-field representative. -/
theorem BSD_isSquare_mk_iff_of_algebraMap_Q {p : ℕ}
    [Fact (Nat.Prime p)] {𝔓 : Ideal BSD_SchaeferOL_Q}
    [CharP (BSD_SchaeferOL_Q ⧸ 𝔓) p]
    [Fintype (BSD_SchaeferOL_Q ⧸ 𝔓)]
    (hcard : Fintype.card (BSD_SchaeferOL_Q ⧸ 𝔓) = p)
    (x : BSD_SchaeferOL_Q) (a : ZMod p)
    (h : Ideal.Quotient.mk 𝔓 x
      = algebraMap (ZMod p) (BSD_SchaeferOL_Q ⧸ 𝔓) a) :
    IsSquare (Ideal.Quotient.mk 𝔓 x) ↔ IsSquare a := by
  have e2 : algebraMap (ZMod p) (BSD_SchaeferOL_Q ⧸ 𝔓) a
      = (ZMod.ringEquiv (BSD_SchaeferOL_Q ⧸ 𝔓) hcard) a :=
    congrFun (BSD_algebraMap_zmod_eq_ringEquiv_Q hcard) a
  rw [h, e2]
  constructor
  · intro hs
    have h2 := hs.map (ZMod.ringEquiv (BSD_SchaeferOL_Q ⧸ 𝔓)
      hcard).symm.toRingHom
    rwa [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.symm_apply_apply] at h2
  · intro hs
    exact hs.map (ZMod.ringEquiv (BSD_SchaeferOL_Q ⧸ 𝔓)
      hcard).toRingHom

/-- `-1` is not a square at `𝔭₁₁ₐ`. -/
theorem BSD_not_isSquare_mk_pi11aO_neg_one_Q :
    ¬ IsSquare (Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi11aO_Q}) (-1 : BSD_SchaeferOL_Q)) := by
  have hcard : Fintype.card (BSD_SchaeferOL_Q
      ⧸ Ideal.span {BSD_SchaeferPi11aO_Q}) = 11 := by
    rw [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard]
    exact BSD_SchaeferPi11aO_absNorm_Q
  have hiff := BSD_isSquare_mk_iff_of_algebraMap_Q hcard
    (-1 : BSD_SchaeferOL_Q) (-1 : ZMod 11) (by simp)
  exact fun h => BSD_zmod11_not_isSquare_neg_one_Q (hiff.mp h)

/-- The residue of `π₁₁ᵦ` at `𝔭₁₁ₐ` is a square
    (it is `16 = 4²`). -/
theorem BSD_isSquare_mk_pi11aO_pi11bO_Q :
    IsSquare (Ideal.Quotient.mk
      (Ideal.span {BSD_SchaeferPi11aO_Q}) BSD_SchaeferPi11bO_Q) := by
  have hmk : Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi11aO_Q}) BSD_SchaeferPi11bO_Q
      = Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi11aO_Q})
          ((4 : BSD_SchaeferOL_Q) * 4) := by
    rw [Ideal.Quotient.eq]
    have hA : BSD_SchaeferPi11bO_Q - 4 * 4
        = BSD_SchaeferPi11aO_Q * BSD_y11O_Q := by
      have h := BSD_pi11aO_mul_y11O_Q
      rw [h]
      ring
    rw [hA]
    exact (Ideal.span {BSD_SchaeferPi11aO_Q}).mul_mem_right _
      (Ideal.mem_span_singleton_self _)
  have hmul : Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi11aO_Q})
        ((4 : BSD_SchaeferOL_Q) * 4)
      = Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi11aO_Q}) 4
        * Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi11aO_Q}) 4 :=
    map_mul _ _ _
  exact ⟨Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi11aO_Q}) 4,
    hmk.trans hmul⟩

/-- `-1` is a square at `𝔭₁₃ₐ`. -/
theorem BSD_isSquare_mk_pi13aO_neg_one_Q :
    IsSquare (Ideal.Quotient.mk
      (Ideal.span {BSD_SchaeferPi13aO_Q}) (-1 : BSD_SchaeferOL_Q)) := by
  have hcard : Fintype.card (BSD_SchaeferOL_Q
      ⧸ Ideal.span {BSD_SchaeferPi13aO_Q}) = 13 := by
    rw [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard]
    exact BSD_SchaeferPi13aO_absNorm_Q
  have hiff := BSD_isSquare_mk_iff_of_algebraMap_Q hcard
    (-1 : BSD_SchaeferOL_Q) (-1 : ZMod 13) (by simp)
  exact hiff.mpr (by decide)

/-- The residue of `π₁₃ᵦ` at `𝔭₁₃ₐ` is `5`, not a
    square mod `13`. -/
theorem BSD_not_isSquare_mk_pi13aO_pi13bO_Q :
    ¬ IsSquare (Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi13aO_Q}) BSD_SchaeferPi13bO_Q) := by
  have hcard : Fintype.card (BSD_SchaeferOL_Q
      ⧸ Ideal.span {BSD_SchaeferPi13aO_Q}) = 13 := by
    rw [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard]
    exact BSD_SchaeferPi13aO_absNorm_Q
  have hmk : Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi13aO_Q}) BSD_SchaeferPi13bO_Q
      = algebraMap (ZMod 13) (BSD_SchaeferOL_Q
          ⧸ Ideal.span {BSD_SchaeferPi13aO_Q}) 5 := by
    have h1 : Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi13aO_Q}) BSD_SchaeferPi13bO_Q
        = Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13aO_Q})
            (5 : BSD_SchaeferOL_Q) := by
      rw [Ideal.Quotient.eq, BSD_pi13bO_sub_five_Q]
      exact (Ideal.span {BSD_SchaeferPi13aO_Q}).mul_mem_right _
        (Ideal.mem_span_singleton_self _)
    rw [h1]
    simp [map_ofNat]
  have hiff := BSD_isSquare_mk_iff_of_algebraMap_Q hcard
    BSD_SchaeferPi13bO_Q 5 hmk
  exact fun h => (by decide : ¬ IsSquare (5 : ZMod 13)) (hiff.mp h)

/-- In `𝔽₁₆₉`, `π̄₁₃ₐ² + 27π̄₁₃ₐ + 21 = 0`. -/
theorem BSD_pi13aO_mk_sq_rel_Q :
    (Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13bO_Q})
        BSD_SchaeferPi13aO_Q) ^ 2
      + 27 * (Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi13bO_Q}) BSD_SchaeferPi13aO_Q)
      + 21 = 0 := by
  have h0 : Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi13bO_Q}) BSD_SchaeferPi13bO_Q
      = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self _)
  have h := congrArg (Ideal.Quotient.mk
    (Ideal.span {BSD_SchaeferPi13bO_Q})) BSD_pi13aO_sq_rel_Q
  simp only [map_add, map_mul, map_pow, map_ofNat] at h
  rw [h0, zero_mul] at h
  exact h

/-- Numeral casts in `𝔽₁₆₉`: `27 = 1`. -/
theorem BSD_cast_27_pi13bO_Q :
    (27 : BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})
      = 1 := by
  have h13 : ((13 : ℕ) : BSD_SchaeferOL_Q
      ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) = 0 :=
    CharP.cast_eq_zero _ 13
  have h : ((27 : ℕ) : BSD_SchaeferOL_Q
      ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) = 1 := by
    have h27n : (27 : ℕ) = 13 + 13 + 1 := rfl
    rw [h27n, Nat.cast_add, Nat.cast_add, h13, Nat.cast_one,
      add_zero, zero_add]
  rwa [Nat.cast_ofNat] at h

/-- Numeral casts in `𝔽₁₆₉`: `21 = 8`. -/
theorem BSD_cast_21_pi13bO_Q :
    (21 : BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})
      = 8 := by
  have h13 : ((13 : ℕ) : BSD_SchaeferOL_Q
      ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) = 0 :=
    CharP.cast_eq_zero _ 13
  have h : ((21 : ℕ) : BSD_SchaeferOL_Q
      ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) = 8 := by
    have h21n : (21 : ℕ) = 13 + 8 := rfl
    rw [h21n, Nat.cast_add, h13, zero_add, Nat.cast_ofNat]
  rwa [Nat.cast_ofNat] at h

/-- Numeral casts in `𝔽₁₆₉`: `8 = -5`. -/
theorem BSD_cast_8_pi13bO_Q :
    (8 : BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})
      = -5 := by
  have hsum : ((8 : ℕ) : BSD_SchaeferOL_Q
        ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})
      + ((5 : ℕ) : BSD_SchaeferOL_Q
        ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) = 0 := by
    rw [← Nat.cast_add, show (8 : ℕ) + 5 = 13 from rfl]
    exact CharP.cast_eq_zero _ 13
  rw [Nat.cast_ofNat, Nat.cast_ofNat] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

/-- In `𝔽₁₆₉`, `π̄₁₃ₐ² = -π̄₁₃ₐ + 5`. -/
theorem BSD_pi13aO_mk_sq_Q :
    (Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13bO_Q})
        BSD_SchaeferPi13aO_Q) ^ 2
      = -(Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13bO_Q})
          BSD_SchaeferPi13aO_Q) + 5 := by
  have h := BSD_pi13aO_mk_sq_rel_Q
  rw [BSD_cast_27_pi13bO_Q, BSD_cast_21_pi13bO_Q,
    BSD_cast_8_pi13bO_Q] at h
  linear_combination h

/-- `π̄₁₃ₐ ≠ 0` in `𝔽₁₆₉`. -/
theorem BSD_pi13aO_mk_ne_zero_Q :
    (Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13bO_Q})
      BSD_SchaeferPi13aO_Q) ≠ 0 := by
  intro h
  have hrel := BSD_pi13aO_mk_sq_Q
  rw [h] at hrel
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, neg_zero, zero_add] at hrel
  have h5 : (5 : BSD_SchaeferOL_Q
      ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) ≠ 0 := by
    rw [← map_ofNat (algebraMap (ZMod 13) (BSD_SchaeferOL_Q
      ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})) 5]
    intro hh
    have hinj := FaithfulSMul.algebraMap_injective (ZMod 13)
      (BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})
    exact (by decide : (5 : ZMod 13) ≠ 0)
      (hinj (hh.trans (map_zero _).symm))
  exact h5 hrel.symm

/-- `{1, π̄₁₃ₐ}` is linearly independent over
    `ZMod 13` in `𝔽₁₆₉` (else `π̄₁₃ₐ` would satisfy a
    linear equation, but `c² = -c + 5` has no solution
    mod `13`). -/
theorem BSD_linearIndependent_pi13aO_mk_Q :
    LinearIndependent (ZMod 13)
      ![1, Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13bO_Q})
          BSD_SchaeferPi13aO_Q] := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] at hg
  have hg' : algebraMap (ZMod 13) (BSD_SchaeferOL_Q
        ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) (g 0)
      + algebraMap (ZMod 13) (BSD_SchaeferOL_Q
        ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) (g 1)
        * (Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13bO_Q})
            BSD_SchaeferPi13aO_Q) = 0 := by
    have h := hg
    rw [Algebra.smul_def, Algebra.smul_def] at h
    rwa [mul_one] at h
  by_cases h1 : g 1 = 0
  · have hg0 : g 0 = 0 := by
      rw [h1, map_zero, zero_mul, add_zero] at hg'
      have hinj := FaithfulSMul.algebraMap_injective (ZMod 13)
        (BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})
      apply hinj
      rw [hg', map_zero]
    intro i
    fin_cases i <;> assumption
  · exfalso
    have hg'' : algebraMap (ZMod 13) (BSD_SchaeferOL_Q
          ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) (g 1)
        * (Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13bO_Q})
            BSD_SchaeferPi13aO_Q)
      + algebraMap (ZMod 13) (BSD_SchaeferOL_Q
          ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) (g 0) = 0 := by
      rw [add_comm]
      exact hg'
    have hgg : algebraMap (ZMod 13) (BSD_SchaeferOL_Q
          ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) (g 1)
        * (Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13bO_Q})
            BSD_SchaeferPi13aO_Q)
      = -algebraMap (ZMod 13) (BSD_SchaeferOL_Q
          ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) (g 0) :=
      eq_neg_of_add_eq_zero_left hg''
    have hg1A : algebraMap (ZMod 13) (BSD_SchaeferOL_Q
        ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) (g 1) ≠ 0 := by
      intro hh
      have hinj := FaithfulSMul.algebraMap_injective (ZMod 13)
        (BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})
      exact h1 (hinj (hh.trans (map_zero _).symm))
    have hū : (Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi13bO_Q}) BSD_SchaeferPi13aO_Q)
        = algebraMap (ZMod 13) (BSD_SchaeferOL_Q
            ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})
            (-((g 1)⁻¹ * g 0)) := by
      have h2 : (Ideal.Quotient.mk
            (Ideal.span {BSD_SchaeferPi13bO_Q}) BSD_SchaeferPi13aO_Q)
          = (algebraMap (ZMod 13) (BSD_SchaeferOL_Q
              ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) (g 1))⁻¹
            * (algebraMap (ZMod 13) (BSD_SchaeferOL_Q
              ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) (g 1)
              * (Ideal.Quotient.mk
                  (Ideal.span {BSD_SchaeferPi13bO_Q})
                  BSD_SchaeferPi13aO_Q)) := by
        rw [inv_mul_cancel_left₀ hg1A]
      rw [h2, hgg, map_neg, map_mul, map_inv₀, mul_neg]
    have hrel := BSD_pi13aO_mk_sq_Q
    rw [hū] at hrel
    have hinj := FaithfulSMul.algebraMap_injective (ZMod 13)
      (BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})
    have hneg : -(algebraMap (ZMod 13) (BSD_SchaeferOL_Q
          ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) (-((g 1)⁻¹ * g 0)))
        = algebraMap (ZMod 13) (BSD_SchaeferOL_Q
            ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) ((g 1)⁻¹ * g 0) := by
      rw [map_neg, neg_neg]
    have hcon : (-((g 1)⁻¹ * g 0)) ^ 2
        = -(-((g 1)⁻¹ * g 0)) + 5 := by
      apply hinj
      rw [map_pow, map_add, map_ofNat, neg_neg, ← hneg]
      exact hrel
    exact (by decide : ∀ c : ZMod 13, c ^ 2 ≠ -c + 5)
      (-((g 1)⁻¹ * g 0)) hcon

/-- The `ZMod 13`-norm of `π̄₁₃ₐ` from `𝔽₁₆₉` is
    `8` (the determinant of `ū · -` in the basis
    `{1, ū}`, with `ū² = -ū + 5`). -/
theorem BSD_norm_pi13aO_mk_Q :
    Algebra.norm (ZMod 13) (Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi13bO_Q}) BSD_SchaeferPi13aO_Q)
      = 8 := by
  classical
  have hcardEq : Fintype.card (Fin 2) = Module.finrank (ZMod 13)
      (BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) := by
    rw [BSD_finrank_pi13bO_Q, Fintype.card_fin]
  set B13 := basisOfLinearIndependentOfCardEqFinrank
    BSD_linearIndependent_pi13aO_mk_Q hcardEq with hB13
  have hB130 : B13 0 = 1 := by
    have h := congrFun
      (coe_basisOfLinearIndependentOfCardEqFinrank
        BSD_linearIndependent_pi13aO_mk_Q hcardEq) 0
    rw [Matrix.cons_val_zero] at h
    rw [hB13]
    exact h
  have hB131 : B13 1 = Ideal.Quotient.mk
      (Ideal.span {BSD_SchaeferPi13bO_Q}) BSD_SchaeferPi13aO_Q := by
    have h := congrFun
      (coe_basisOfLinearIndependentOfCardEqFinrank
        BSD_linearIndependent_pi13aO_mk_Q hcardEq) 1
    rw [Matrix.cons_val_one, Matrix.cons_val_zero] at h
    rw [hB13]
    exact h
  have hrepr : ∀ (w : BSD_SchaeferOL_Q
        ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) (c₀ c₁ : ZMod 13),
      w = c₀ • B13 0 + c₁ • B13 1 →
      B13.repr w = Finsupp.single 0 c₀ + Finsupp.single 1 c₁ := by
    intro w c₀ c₁ hw
    rw [hw, map_add, map_smul, map_smul, B13.repr_self,
      B13.repr_self, Finsupp.smul_single, Finsupp.smul_single]
    simp
  have hw0 : (Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi13bO_Q}) BSD_SchaeferPi13aO_Q)
        * B13 0
      = (0 : ZMod 13) • B13 0 + (1 : ZMod 13) • B13 1 := by
    rw [hB130, mul_one, hB131, zero_smul, one_smul, zero_add]
  have hw1 : (Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi13bO_Q}) BSD_SchaeferPi13aO_Q)
        * B13 1
      = (5 : ZMod 13) • B13 0 + (-1 : ZMod 13) • B13 1 := by
    rw [hB131, ← pow_two, BSD_pi13aO_mk_sq_Q, hB130]
    simp only [Algebra.smul_def, map_neg, map_one, neg_mul,
      one_mul, mul_one, map_ofNat]
    exact add_comm _ _
  rw [Algebra.norm_eq_matrix_det B13, Matrix.det_fin_two]
  have e00 : (Algebra.leftMulMatrix B13 (Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi13bO_Q}) BSD_SchaeferPi13aO_Q))
        0 0 = 0 := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hw0, hrepr _ _ _ rfl]
    simp [Finsupp.single_apply]
  have e01 : (Algebra.leftMulMatrix B13 (Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi13bO_Q}) BSD_SchaeferPi13aO_Q))
        0 1 = 5 := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hw1, hrepr _ _ _ rfl]
    simp [Finsupp.single_apply]
  have e10 : (Algebra.leftMulMatrix B13 (Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi13bO_Q}) BSD_SchaeferPi13aO_Q))
        1 0 = 1 := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hw0, hrepr _ _ _ rfl]
    simp [Finsupp.single_apply]
  have e11 : (Algebra.leftMulMatrix B13 (Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi13bO_Q}) BSD_SchaeferPi13aO_Q))
        1 1 = -1 := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hw1, hrepr _ _ _ rfl]
    simp [Finsupp.single_apply]
  rw [e00, e01, e10, e11]
  decide

/-- The residue of `π₁₃ₐ` at `𝔭₁₃ᵦ` is not a square
    in `𝔽₁₆₉` (its norm is `8`, and `8⁶ = 12 ≠ 1`). -/
theorem BSD_not_isSquare_mk_pi13bO_pi13aO_Q :
    ¬ IsSquare (Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi13bO_Q}) BSD_SchaeferPi13aO_Q) := by
  classical
  intro hs
  have hcard : Fintype.card (BSD_SchaeferOL_Q
      ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) = 169 := by
    rw [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard]
    exact BSD_SchaeferPi13bO_absNorm_Q
  have h84 : (Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi13bO_Q}) BSD_SchaeferPi13aO_Q)
        ^ 84 = 1 := by
    have h := (FiniteField.isSquare_iff
      (F := BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})
      (a := Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13bO_Q})
        BSD_SchaeferPi13aO_Q)
      (by rw [ringChar.eq (BSD_SchaeferOL_Q
        ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) (p := 13)]; norm_num)
      BSD_pi13aO_mk_ne_zero_Q).mp hs
    rwa [hcard] at h
  have h14 : (Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi13bO_Q}) BSD_SchaeferPi13aO_Q)
        ^ 14
      = algebraMap (ZMod 13) (BSD_SchaeferOL_Q
          ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) 8 := by
    rw [← BSD_norm_pi13aO_mk_Q]
    exact (BSD_norm_pi13bO_pow_Q _).symm
  have h6 : (Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi13bO_Q}) BSD_SchaeferPi13aO_Q)
        ^ 84
      = algebraMap (ZMod 13) (BSD_SchaeferOL_Q
          ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) 12 := by
    have e : (Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi13bO_Q}) BSD_SchaeferPi13aO_Q)
          ^ 84
        = ((Ideal.Quotient.mk
            (Ideal.span {BSD_SchaeferPi13bO_Q})
            BSD_SchaeferPi13aO_Q) ^ 14) ^ 6 := by
      rw [← pow_mul]
    rw [e, h14, ← map_pow]
    have h86 : (8 : ZMod 13) ^ 6 = 12 := by decide
    rw [h86]
  rw [h84] at h6
  have hinj := FaithfulSMul.algebraMap_injective (ZMod 13)
    (BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi13bO_Q})
  have hcon : (12 : ZMod 13) = 1 := by
    apply hinj
    rw [map_one]
    exact h6.symm
  exact (by decide : (12 : ZMod 13) ≠ 1) hcon

/-- **(K11a)** `legPinA` at `𝔭₁₁ₐ` of the class of
    `-1` is `1` (`-1` is a nonsquare mod `11`). -/
theorem BSD_legPinA_elevenA_neg_one_Q :
    BSD_legPinA_Q BSD_place11aA_Q BSD_pin11aA_Q
        BSD_pin11aA_valuationFrac_placeA_Q
      (BSD_SchaeferClassOf_Q (-1 : BSD_SchaeferL_Qˣ)) = 1 := by
  have hC1 := BSD_legPinA_classOf_of_presentation_Q
    BSD_place11aA_Q BSD_pin11aA_Q
    BSD_pin11aA_valuationFrac_placeA_Q (-1 : BSD_SchaeferL_Qˣ)
    (z := (-1 : BSD_SchaeferOL_Q)) (b := 1)
    (by norm_num) one_ne_zero
    (by rw [BSD_place11aA_contract_Q]
        exact BSD_not_mem_of_isUnit_of_prime_Q
          BSD_SchaeferPi11aO_prime_Q isUnit_one.neg)
    (by rw [BSD_place11aA_contract_Q]
        exact BSD_not_mem_of_isUnit_of_prime_Q
          BSD_SchaeferPi11aO_prime_Q isUnit_one)
    (by rw [BSD_valuationFrac_neg_one_at_place11aA_Q]; simp)
  have h2 : ¬ IsSquare (Ideal.Quotient.mk
        (BSD_contractToL_Q BSD_place11aA_Q) (-1 : BSD_SchaeferOL_Q)
      / Ideal.Quotient.mk (BSD_contractToL_Q BSD_place11aA_Q)
          (1 : BSD_SchaeferOL_Q)) := by
    rw [map_one, div_one]
    exact fun h => BSD_not_isSquare_mk_pi11aO_neg_one_Q
      ((BSD_isSquare_mk_contract_pi11aO_Q _).mp h)
  rw [hC1, if_neg h2]

/-- **(K11b)** `legPinA` at `𝔭₁₁ₐ` of the class of
    `π₁₁ᵦ` is `0` (its residue is `16 = 4²`). -/
theorem BSD_legPinA_elevenA_pi11b_Q :
    BSD_legPinA_Q BSD_place11aA_Q BSD_pin11aA_Q
        BSD_pin11aA_valuationFrac_placeA_Q
      (BSD_SchaeferClassOf_Q BSD_SchaeferPi11bUnit_Q) = 0 := by
  have hC1 := BSD_legPinA_classOf_of_presentation_Q
    BSD_place11aA_Q BSD_pin11aA_Q
    BSD_pin11aA_valuationFrac_placeA_Q BSD_SchaeferPi11bUnit_Q
    (z := BSD_SchaeferPi11bO_Q) (b := 1)
    BSD_SchaeferPi11bO_ne_zero_Q one_ne_zero
    (by rw [BSD_place11aA_contract_Q]
        exact BSD_SchaeferPi11bO_not_mem_pi11aO_Q)
    (by rw [BSD_place11aA_contract_Q]
        exact BSD_not_mem_of_isUnit_of_prime_Q
          BSD_SchaeferPi11aO_prime_Q isUnit_one)
    (by rw [BSD_valuationFrac_pi11bUnit_at_place11aA_Q]
        simp only [neg_zero, zpow_zero, mul_one, map_one, div_one]
        rfl)
  have h2 : IsSquare (Ideal.Quotient.mk
        (BSD_contractToL_Q BSD_place11aA_Q) BSD_SchaeferPi11bO_Q
      / Ideal.Quotient.mk (BSD_contractToL_Q BSD_place11aA_Q)
          (1 : BSD_SchaeferOL_Q)) := by
    rw [map_one, div_one]
    exact (BSD_isSquare_mk_contract_pi11aO_Q _).mpr
      BSD_isSquare_mk_pi11aO_pi11bO_Q
  rw [hC1, if_pos h2]

/-- **(K13a-leg)** `legPinA` at `𝔭₁₃ₐ` of the class
    of `-1` is `0` (`-1` is a square mod `13`). -/
theorem BSD_legPinA_thirteenA_neg_one_Q :
    BSD_legPinA_Q BSD_place13aA_Q BSD_pin13aA_Q
        BSD_pin13aA_valuationFrac_placeA_Q
      (BSD_SchaeferClassOf_Q (-1 : BSD_SchaeferL_Qˣ)) = 0 := by
  have hC1 := BSD_legPinA_classOf_of_presentation_Q
    BSD_place13aA_Q BSD_pin13aA_Q
    BSD_pin13aA_valuationFrac_placeA_Q (-1 : BSD_SchaeferL_Qˣ)
    (z := (-1 : BSD_SchaeferOL_Q)) (b := 1)
    (by norm_num) one_ne_zero
    (by rw [BSD_place13aA_contract_Q]
        exact BSD_not_mem_of_isUnit_of_prime_Q
          BSD_SchaeferPi13aO_prime_Q isUnit_one.neg)
    (by rw [BSD_place13aA_contract_Q]
        exact BSD_not_mem_of_isUnit_of_prime_Q
          BSD_SchaeferPi13aO_prime_Q isUnit_one)
    (by rw [BSD_valuationFrac_neg_one_at_place13aA_Q]; simp)
  have h2 : IsSquare (Ideal.Quotient.mk
        (BSD_contractToL_Q BSD_place13aA_Q) (-1 : BSD_SchaeferOL_Q)
      / Ideal.Quotient.mk (BSD_contractToL_Q BSD_place13aA_Q)
          (1 : BSD_SchaeferOL_Q)) := by
    rw [map_one, div_one]
    exact (BSD_isSquare_mk_contract_pi13aO_Q _).mpr
      BSD_isSquare_mk_pi13aO_neg_one_Q
  rw [hC1, if_pos h2]

/-- **(K13a)** `legPinA` at `𝔭₁₃ₐ` of the class of
    `π₁₃ᵦ` is `1` (its residue is `5`, a nonsquare
    mod `13`). -/
theorem BSD_legPinA_thirteenA_pi13b_Q :
    BSD_legPinA_Q BSD_place13aA_Q BSD_pin13aA_Q
        BSD_pin13aA_valuationFrac_placeA_Q
      (BSD_SchaeferClassOf_Q BSD_SchaeferPi13bUnit_Q) = 1 := by
  have hC1 := BSD_legPinA_classOf_of_presentation_Q
    BSD_place13aA_Q BSD_pin13aA_Q
    BSD_pin13aA_valuationFrac_placeA_Q BSD_SchaeferPi13bUnit_Q
    (z := BSD_SchaeferPi13bO_Q) (b := 1)
    BSD_SchaeferPi13bO_ne_zero_Q one_ne_zero
    (by rw [BSD_place13aA_contract_Q]
        exact BSD_SchaeferPi13bO_not_mem_pi13aO_Q)
    (by rw [BSD_place13aA_contract_Q]
        exact BSD_not_mem_of_isUnit_of_prime_Q
          BSD_SchaeferPi13aO_prime_Q isUnit_one)
    (by rw [BSD_valuationFrac_pi13bUnit_at_place13aA_Q]
        simp only [neg_zero, zpow_zero, mul_one, map_one, div_one]
        rfl)
  have h2 : ¬ IsSquare (Ideal.Quotient.mk
        (BSD_contractToL_Q BSD_place13aA_Q) BSD_SchaeferPi13bO_Q
      / Ideal.Quotient.mk (BSD_contractToL_Q BSD_place13aA_Q)
          (1 : BSD_SchaeferOL_Q)) := by
    rw [map_one, div_one]
    exact fun h => BSD_not_isSquare_mk_pi13aO_pi13bO_Q
      ((BSD_isSquare_mk_contract_pi13aO_Q _).mp h)
  rw [hC1, if_neg h2]

/-- **(K13b)** `legPinA` at `𝔭₁₃ᵦ` of the class of
    `π₁₃ₐ` is `1` (its residue is a nonsquare in
    `𝔽₁₆₉`). -/
theorem BSD_legPinA_thirteenB_pi13a_Q :
    BSD_legPinA_Q BSD_place13bA_Q BSD_pin13bA_Q
        BSD_pin13bA_valuationFrac_placeA_Q
      (BSD_SchaeferClassOf_Q BSD_SchaeferPi13aUnit_Q) = 1 := by
  have hC1 := BSD_legPinA_classOf_of_presentation_Q
    BSD_place13bA_Q BSD_pin13bA_Q
    BSD_pin13bA_valuationFrac_placeA_Q BSD_SchaeferPi13aUnit_Q
    (z := BSD_SchaeferPi13aO_Q) (b := 1)
    BSD_SchaeferPi13aO_ne_zero_Q one_ne_zero
    (by rw [BSD_place13bA_contract_Q]
        exact BSD_SchaeferPi13aO_not_mem_pi13bO_Q)
    (by rw [BSD_place13bA_contract_Q]
        exact BSD_not_mem_of_isUnit_of_prime_Q
          BSD_SchaeferPi13bO_prime_Q isUnit_one)
    (by rw [BSD_valuationFrac_pi13aUnit_at_place13bA_Q]
        simp only [neg_zero, zpow_zero, mul_one, map_one, div_one]
        rfl)
  have h2 : ¬ IsSquare (Ideal.Quotient.mk
        (BSD_contractToL_Q BSD_place13bA_Q) BSD_SchaeferPi13aO_Q
      / Ideal.Quotient.mk (BSD_contractToL_Q BSD_place13bA_Q)
          (1 : BSD_SchaeferOL_Q)) := by
    rw [map_one, div_one]
    exact fun h => BSD_not_isSquare_mk_pi13bO_pi13aO_Q
      ((BSD_isSquare_mk_contract_pi13bO_Q _).mp h)
  rw [hC1, if_neg h2]


/-! ## Part 6a: assembly helpers — factorization
    vanishing, parity of `legPinA` under powers, the
    presentation-to-chi bridge (B0), and integer chi
    transports -/

/-- If the `𝔓`-factorization of `(z)` is positive,
    then `z ∈ 𝔓` (some normalized factor equal to
    `𝔓` divides `(z)`). -/
theorem BSD_mem_of_factorization_pos_Q {z : BSD_SchaeferOL_Q}
    {𝔓 : Ideal BSD_SchaeferOL_Q}
    (h : 1 ≤ factorization (Ideal.span {z}) 𝔓) : z ∈ 𝔓 := by
  have hne : factorization (Ideal.span {z}) 𝔓 ≠ 0 := by omega
  have hmem : 𝔓 ∈ (factorization (Ideal.span {z})).support :=
    Finsupp.mem_support_iff.mpr hne
  rw [support_factorization] at hmem
  have hdvd : 𝔓 ∣ Ideal.span {z} :=
    UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors
      (Multiset.mem_toFinset.mp hmem)
  obtain ⟨C, hC⟩ := hdvd
  have hle : Ideal.span {z} ≤ 𝔓 := by
    rw [hC]
    exact Ideal.mul_le_left
  exact hle (Ideal.mem_span_singleton_self z)

/-- The `𝔓`-factorization of `(z)` vanishes when
    `z ∉ 𝔓`. -/
theorem BSD_factorization_eq_zero_of_not_mem_Q
    {z : BSD_SchaeferOL_Q} {𝔓 : Ideal BSD_SchaeferOL_Q}
    (hz : z ∉ 𝔓) :
    factorization (Ideal.span {z}) 𝔓 = 0 := by
  by_contra h
  exact hz (BSD_mem_of_factorization_pos_Q
    (Nat.pos_of_ne_zero h))

/-- `legPinA` of the trivial class is `0`. -/
theorem BSD_legPinA_one_Q (𝔮 : BSD_PlaceQ)
    (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮) π = 1) :
    BSD_legPinA_Q 𝔮 π hπ 1 = 0 := by
  have h := BSD_legPinA_add_Q 𝔮 π hπ 1 1
  rw [mul_one] at h
  have hxx : ∀ x : ZMod 2, x + x = 0 := by decide
  rw [hxx (BSD_legPinA_Q 𝔮 π hπ 1)] at h
  exact h

/-- **Parity**: `legPinA` of `classOf (w ^ k)` is the
    parity of `k` times `legPinA` of `classOf w`. -/
theorem BSD_legPinA_classOf_zpow_Q (𝔮 : BSD_PlaceQ)
    (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮) π = 1)
    (w : BSD_SchaeferL_Qˣ) (k : ℤ) :
    BSD_legPinA_Q 𝔮 π hπ (BSD_SchaeferClassOf_Q (w ^ k))
      = (k : ZMod 2)
        * BSD_legPinA_Q 𝔮 π hπ (BSD_SchaeferClassOf_Q w) := by
  have hxx : ∀ x : ZMod 2, x + x = 0 := by decide
  obtain (⟨m, rfl⟩ | ⟨m, rfl⟩) := Int.even_or_odd k
  · have hsq1 : BSD_SchaeferClassOf_Q (w ^ (m + m)) = 1 := by
      have e1 : w ^ (m + m) = w ^ m * w ^ m := zpow_add w m m
      rw [e1]
      exact (QuotientGroup.eq_one_iff _).mpr
        ((BSD_SchaeferSqSub_mem_Q _).mpr ⟨w ^ m, rfl⟩)
    rw [hsq1, BSD_legPinA_one_Q]
    simp only [Int.cast_add, hxx, zero_mul]
  · have hsq : BSD_SchaeferClassOf_Q (w ^ m * w ^ m) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr
        ((BSD_SchaeferSqSub_mem_Q _).mpr ⟨w ^ m, rfl⟩)
    have hodd : BSD_SchaeferClassOf_Q (w ^ (2 * m + 1))
        = BSD_SchaeferClassOf_Q w := by
      have e1 : w ^ (2 * m + 1) = w * (w ^ m * w ^ m) := by
        rw [show (2 * m + 1 : ℤ) = (m + m) + 1 by ring,
          zpow_add, zpow_one, zpow_add]
        exact mul_comm _ _
      rw [e1, BSD_classOf_mulA_Q, hsq, mul_one]
    rw [hodd]
    have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
    simp only [Int.cast_add, Int.cast_mul, Int.cast_one, h2,
      zero_mul, zero_add, one_mul]

/-- The character at the contract of `𝔭₁₁ₐ` is the
    character at the span. -/
theorem BSD_chi_contract_pi11aO_Q (x : BSD_SchaeferOL_Q) :
    BSD_chi_Q (Ideal.Quotient.mk
        (BSD_contractToL_Q BSD_place11aA_Q) x)
      = BSD_chi_Q (Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi11aO_Q}) x) := by
  unfold BSD_chi_Q
  by_cases h : IsSquare (Ideal.Quotient.mk
      (BSD_contractToL_Q BSD_place11aA_Q) x)
  · rw [if_pos h,
      if_pos ((BSD_isSquare_mk_contract_pi11aO_Q x).mp h)]
  · rw [if_neg h, if_neg
      (fun hs => h ((BSD_isSquare_mk_contract_pi11aO_Q x).mpr hs))]

/-- The character at the contract of `𝔭₁₃ₐ` is the
    character at the span. -/
theorem BSD_chi_contract_pi13aO_Q (x : BSD_SchaeferOL_Q) :
    BSD_chi_Q (Ideal.Quotient.mk
        (BSD_contractToL_Q BSD_place13aA_Q) x)
      = BSD_chi_Q (Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi13aO_Q}) x) := by
  unfold BSD_chi_Q
  by_cases h : IsSquare (Ideal.Quotient.mk
      (BSD_contractToL_Q BSD_place13aA_Q) x)
  · rw [if_pos h,
      if_pos ((BSD_isSquare_mk_contract_pi13aO_Q x).mp h)]
  · rw [if_neg h, if_neg
      (fun hs => h ((BSD_isSquare_mk_contract_pi13aO_Q x).mpr hs))]

/-- The character at the contract of `𝔭₁₃ᵦ` is the
    character at the span. -/
theorem BSD_chi_contract_pi13bO_Q (x : BSD_SchaeferOL_Q) :
    BSD_chi_Q (Ideal.Quotient.mk
        (BSD_contractToL_Q BSD_place13bA_Q) x)
      = BSD_chi_Q (Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi13bO_Q}) x) := by
  unfold BSD_chi_Q
  by_cases h : IsSquare (Ideal.Quotient.mk
      (BSD_contractToL_Q BSD_place13bA_Q) x)
  · rw [if_pos h,
      if_pos ((BSD_isSquare_mk_contract_pi13bO_Q x).mp h)]
  · rw [if_neg h, if_neg
      (fun hs => h ((BSD_isSquare_mk_contract_pi13bO_Q x).mpr hs))]

/-- **(B0) bridge**: `legPinA` of `classOf w` is the
    sum of the residue characters of any presentation
    of the pinned adjust of `w`. -/
theorem BSD_legPinA_chi_of_presentation_Q (𝔮 : BSD_PlaceQ)
    (π : BSD_SchaeferL_Qˣ)
    (hπ : BSD_valuationFrac_Q (BSD_contractToL_Q 𝔮) π = 1)
    (w : BSD_SchaeferL_Qˣ) {z b : BSD_SchaeferOL_Q}
    (hz : z ≠ 0) (hb : b ≠ 0)
    (hzm : z ∉ BSD_contractToL_Q 𝔮)
    (hbm : b ∉ BSD_contractToL_Q 𝔮)
    (hpres : ((w * π ^ (-(BSD_valuationFrac_Q
        (BSD_contractToL_Q 𝔮) w)) : BSD_SchaeferL_Qˣ)
        : BSD_SchaeferL_Q)
      = (z : BSD_SchaeferL_Q) / (b : BSD_SchaeferL_Q)) :
    BSD_legPinA_Q 𝔮 π hπ (BSD_SchaeferClassOf_Q w)
      = BSD_chi_Q (Ideal.Quotient.mk
            (BSD_contractToL_Q 𝔮) z)
        + BSD_chi_Q (Ideal.Quotient.mk
            (BSD_contractToL_Q 𝔮) b) := by
  classical
  haveI : FiniteDimensional ℚ ↥BSD_Lfield_Q :=
    BSD_LfieldEquiv_Q.toLinearEquiv.finiteDimensional
  haveI : NeZero (BSD_contractToL_Q 𝔮) :=
    ⟨BSD_contractToL_ne_bot_Q 𝔮⟩
  haveI : (BSD_contractToL_Q 𝔮).IsMaximal :=
    BSD_contractToL_isMaximal_Q 𝔮
  haveI : Fintype (BSD_SchaeferOL_Q
      ⧸ BSD_contractToL_Q 𝔮) := Fintype.ofFinite _
  have hC1 := BSD_legPinA_classOf_of_presentation_Q 𝔮 π hπ w
    hz hb hzm hbm hpres
  have hzb : Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) b ≠ 0 :=
    fun h => hbm (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hza : Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) z ≠ 0 :=
    fun h => hzm (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hiff : IsSquare (Ideal.Quotient.mk
          (BSD_contractToL_Q 𝔮) z
        / Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) b)
      ↔ IsSquare (Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) z
          * Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) b) := by
    have hmul : Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) z
          * Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) b
        = (Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) z
            / Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) b)
          * (Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) b
            * Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) b) := by
      field_simp
    rw [hmul]
    exact (BSD_isSquare_mul_sq_iff_Q hzb).symm
  rw [hC1]
  by_cases h : IsSquare (Ideal.Quotient.mk
      (BSD_contractToL_Q 𝔮) z
      / Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) b)
  · rw [if_pos h]
    have h1 : BSD_chi_Q (Ideal.Quotient.mk
          (BSD_contractToL_Q 𝔮) z
          * Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) b) = 0 := by
      unfold BSD_chi_Q
      rw [if_pos (hiff.mp h)]
    rw [BSD_chi_mul_Q hza hzb] at h1
    exact h1.symm
  · rw [if_neg h]
    have h1 : BSD_chi_Q (Ideal.Quotient.mk
          (BSD_contractToL_Q 𝔮) z
          * Ideal.Quotient.mk (BSD_contractToL_Q 𝔮) b) = 1 := by
      unfold BSD_chi_Q
      rw [if_neg (fun hs => h (hiff.mpr hs))]
    rw [BSD_chi_mul_Q hza hzb] at h1
    exact h1.symm

/-- The character of an integer at `𝔭₁₁ₐ` is its
    character in `ZMod 11`. -/
theorem BSD_chi_mk_intCast_eleven_Q (n : ℤ) :
    BSD_chi_Q (Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi11aO_Q})
        ((n : BSD_SchaeferOL_Q)))
      = BSD_chi_Q ((n : ZMod 11)) := by
  classical
  have hcard : Fintype.card (BSD_SchaeferOL_Q
      ⧸ Ideal.span {BSD_SchaeferPi11aO_Q}) = 11 := by
    rw [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard]
    exact BSD_SchaeferPi11aO_absNorm_Q
  have h : Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi11aO_Q})
        ((n : BSD_SchaeferOL_Q))
      = algebraMap (ZMod 11) (BSD_SchaeferOL_Q
          ⧸ Ideal.span {BSD_SchaeferPi11aO_Q}) ((n : ZMod 11)) := by
    have e1 : ((n : ℤ) : ZMod 11)
        = algebraMap ℤ (ZMod 11) n :=
      (eq_intCast (algebraMap ℤ (ZMod 11)) n).symm
    rw [e1]
    have e2 : algebraMap (ZMod 11) (BSD_SchaeferOL_Q
          ⧸ Ideal.span {BSD_SchaeferPi11aO_Q})
        (algebraMap ℤ (ZMod 11) n)
        = ((n : ℤ) : BSD_SchaeferOL_Q
            ⧸ Ideal.span {BSD_SchaeferPi11aO_Q}) := by
      simp [algebraMap_int_eq]
    rw [e2, map_intCast]
  have hiff := BSD_isSquare_mk_iff_of_algebraMap_Q hcard
    ((n : BSD_SchaeferOL_Q)) ((n : ZMod 11)) h
  unfold BSD_chi_Q
  by_cases hs : IsSquare (Ideal.Quotient.mk
      (Ideal.span {BSD_SchaeferPi11aO_Q}) ((n : BSD_SchaeferOL_Q)))
  · rw [if_pos hs, if_pos (hiff.mp hs)]
  · rw [if_neg hs, if_neg (fun h2 => hs (hiff.mpr h2))]

/-- The character of an integer at `𝔭₁₃ₐ` is its
    character in `ZMod 13`. -/
theorem BSD_chi_mk_intCast_thirteen_Q (n : ℤ) :
    BSD_chi_Q (Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi13aO_Q})
        ((n : BSD_SchaeferOL_Q)))
      = BSD_chi_Q ((n : ZMod 13)) := by
  classical
  have hcard : Fintype.card (BSD_SchaeferOL_Q
      ⧸ Ideal.span {BSD_SchaeferPi13aO_Q}) = 13 := by
    rw [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard]
    exact BSD_SchaeferPi13aO_absNorm_Q
  have h : Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi13aO_Q})
        ((n : BSD_SchaeferOL_Q))
      = algebraMap (ZMod 13) (BSD_SchaeferOL_Q
          ⧸ Ideal.span {BSD_SchaeferPi13aO_Q}) ((n : ZMod 13)) := by
    have e1 : ((n : ℤ) : ZMod 13)
        = algebraMap ℤ (ZMod 13) n :=
      (eq_intCast (algebraMap ℤ (ZMod 13)) n).symm
    rw [e1]
    have e2 : algebraMap (ZMod 13) (BSD_SchaeferOL_Q
          ⧸ Ideal.span {BSD_SchaeferPi13aO_Q})
        (algebraMap ℤ (ZMod 13) n)
        = ((n : ℤ) : BSD_SchaeferOL_Q
            ⧸ Ideal.span {BSD_SchaeferPi13aO_Q}) := by
      simp [algebraMap_int_eq]
    rw [e2, map_intCast]
  have hiff := BSD_isSquare_mk_iff_of_algebraMap_Q hcard
    ((n : BSD_SchaeferOL_Q)) ((n : ZMod 13)) h
  unfold BSD_chi_Q
  by_cases hs : IsSquare (Ideal.Quotient.mk
      (Ideal.span {BSD_SchaeferPi13aO_Q}) ((n : BSD_SchaeferOL_Q)))
  · rw [if_pos hs, if_pos (hiff.mp hs)]
  · rw [if_neg hs, if_neg (fun h2 => hs (hiff.mpr h2))]


/-! ## Part 6b: the three diagonal constants
    `legPinA` of a prime element at its own place -/

/-- `π₁₁ᵦ ≠ 0` in `L`. -/
theorem BSD_pi11b_ne_zero_Q : BSD_SchaeferPi11b_Q ≠ 0 :=
  fun h => BSD_SchaeferPi11bO_ne_zero_Q (Subtype.ext h)

/-- `π₁₃ₐ ≠ 0` in `L`. -/
theorem BSD_pi13a_ne_zero_Q : BSD_SchaeferPi13a_Q ≠ 0 :=
  fun h => BSD_SchaeferPi13aO_ne_zero_Q (Subtype.ext h)

/-- `π₁₃ᵦ ≠ 0` in `L`. -/
theorem BSD_pi13b_ne_zero_Q : BSD_SchaeferPi13b_Q ≠ 0 :=
  fun h => BSD_SchaeferPi13bO_ne_zero_Q (Subtype.ext h)

/-- **(K11a′)** `legPinA` at `𝔭₁₁ₐ` of the class of
    `π₁₁ₐ` is `1` (its adjust is `-1/π₁₁ᵦ²`). -/
theorem BSD_legPinA_elevenA_pi11a_Q :
    BSD_legPinA_Q BSD_place11aA_Q BSD_pin11aA_Q
        BSD_pin11aA_valuationFrac_placeA_Q
      (BSD_SchaeferClassOf_Q BSD_SchaeferPi11aUnit_Q) = 1 := by
  have hv : BSD_valuationFrac_Q
        (BSD_contractToL_Q BSD_place11aA_Q)
        BSD_SchaeferPi11aUnit_Q = 1 := by
    rw [BSD_place11aA_contract_Q,
      BSD_valuationFrac_coeUnit_Q
        (Ideal.span {BSD_SchaeferPi11aO_Q})
        BSD_SchaeferPi11aO_ne_zero_Q BSD_SchaeferPi11aUnit_Q rfl,
      BSD_SchaeferFactorization_pi11aO_Q, Finsupp.single_eq_same]
    exact Nat.cast_one
  have hbm : BSD_SchaeferPi11bO_Q ^ 2
      ∉ Ideal.span {BSD_SchaeferPi11aO_Q} := by
    intro hmem
    have h0 : Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi11aO_Q})
          (BSD_SchaeferPi11bO_Q ^ 2) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [map_pow] at h0
    have h1 : Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi11aO_Q})
          BSD_SchaeferPi11bO_Q = 0 :=
      (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp h0
    exact BSD_SchaeferPi11bO_not_mem_pi11aO_Q
      (Ideal.Quotient.eq_zero_iff_mem.mp h1)
  have hB0 := BSD_legPinA_chi_of_presentation_Q
    BSD_place11aA_Q BSD_pin11aA_Q
    BSD_pin11aA_valuationFrac_placeA_Q BSD_SchaeferPi11aUnit_Q
    (z := (-1 : BSD_SchaeferOL_Q))
    (b := BSD_SchaeferPi11bO_Q ^ 2)
    (by norm_num) (pow_ne_zero 2 BSD_SchaeferPi11bO_ne_zero_Q)
    (by rw [BSD_place11aA_contract_Q]
        exact BSD_not_mem_of_isUnit_of_prime_Q
          BSD_SchaeferPi11aO_prime_Q isUnit_one.neg)
    (by rw [BSD_place11aA_contract_Q]; exact hbm)
    (by
      rw [hv]
      have e1 : ((BSD_SchaeferPi11aUnit_Q
            * BSD_pin11aA_Q ^ (-(1 : ℤ)) : BSD_SchaeferL_Qˣ)
            : BSD_SchaeferL_Q)
          = BSD_SchaeferPi11a_Q * (11 : BSD_SchaeferL_Q)⁻¹ := by
        simp [BSD_pin11aA_Q, BSD_SchaeferPi11aUnit_Q,
          BSD_SchaeferUnitOf_Q]
      have e2 : ((-1 : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q)
            / ((BSD_SchaeferPi11bO_Q ^ 2 : BSD_SchaeferOL_Q)
              : BSD_SchaeferL_Q)
          = (-1) / (BSD_SchaeferPi11b_Q) ^ 2 := rfl
      rw [e1, e2, ← div_eq_mul_inv,
        div_eq_div_iff (by norm_num)
          (pow_ne_zero 2 BSD_pi11b_ne_zero_Q),
        mul_comm (-1 : BSD_SchaeferL_Q) 11]
      exact BSD_pi11a_mul_pi11b_sq_Q)
  simp only [BSD_chi_contract_pi11aO_Q] at hB0
  have hc1 : BSD_chi_Q (Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi11aO_Q})
        (-1 : BSD_SchaeferOL_Q)) = 1 := by
    unfold BSD_chi_Q
    rw [if_neg BSD_not_isSquare_mk_pi11aO_neg_one_Q]
  have hc2 : BSD_chi_Q (Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi11aO_Q})
        (BSD_SchaeferPi11bO_Q ^ 2)) = 0 := by
    rw [map_pow]
    unfold BSD_chi_Q
    rw [if_pos ⟨Ideal.Quotient.mk
      (Ideal.span {BSD_SchaeferPi11aO_Q}) BSD_SchaeferPi11bO_Q,
      pow_two _⟩]
  rw [hB0, hc1, hc2, add_zero]

/-- **(K13a′)** `legPinA` at `𝔭₁₃ₐ` of the class of
    `π₁₃ₐ` is `1` (its adjust is `-1/π₁₃ᵦ`). -/
theorem BSD_legPinA_thirteenA_pi13a_Q :
    BSD_legPinA_Q BSD_place13aA_Q BSD_pin13aA_Q
        BSD_pin13aA_valuationFrac_placeA_Q
      (BSD_SchaeferClassOf_Q BSD_SchaeferPi13aUnit_Q) = 1 := by
  have hv : BSD_valuationFrac_Q
        (BSD_contractToL_Q BSD_place13aA_Q)
        BSD_SchaeferPi13aUnit_Q = 1 := by
    rw [BSD_place13aA_contract_Q,
      BSD_valuationFrac_coeUnit_Q
        (Ideal.span {BSD_SchaeferPi13aO_Q})
        BSD_SchaeferPi13aO_ne_zero_Q BSD_SchaeferPi13aUnit_Q rfl,
      BSD_SchaeferFactorization_pi13aO_Q, Finsupp.single_eq_same]
    exact Nat.cast_one
  have hB0 := BSD_legPinA_chi_of_presentation_Q
    BSD_place13aA_Q BSD_pin13aA_Q
    BSD_pin13aA_valuationFrac_placeA_Q BSD_SchaeferPi13aUnit_Q
    (z := (-1 : BSD_SchaeferOL_Q)) (b := BSD_SchaeferPi13bO_Q)
    (by norm_num) BSD_SchaeferPi13bO_ne_zero_Q
    (by rw [BSD_place13aA_contract_Q]
        exact BSD_not_mem_of_isUnit_of_prime_Q
          BSD_SchaeferPi13aO_prime_Q isUnit_one.neg)
    (by rw [BSD_place13aA_contract_Q]
        exact BSD_SchaeferPi13bO_not_mem_pi13aO_Q)
    (by
      rw [hv]
      have e1 : ((BSD_SchaeferPi13aUnit_Q
            * BSD_pin13aA_Q ^ (-(1 : ℤ)) : BSD_SchaeferL_Qˣ)
            : BSD_SchaeferL_Q)
          = BSD_SchaeferPi13a_Q * (13 : BSD_SchaeferL_Q)⁻¹ := by
        simp [BSD_pin13aA_Q, BSD_SchaeferPi13aUnit_Q,
          BSD_SchaeferUnitOf_Q]
      have e2 : ((-1 : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q)
            / (BSD_SchaeferPi13bO_Q : BSD_SchaeferL_Q)
          = (-1) / BSD_SchaeferPi13b_Q := rfl
      rw [e1, e2, ← div_eq_mul_inv,
        div_eq_div_iff (by norm_num) BSD_pi13b_ne_zero_Q,
        mul_comm (-1 : BSD_SchaeferL_Q) 13]
      exact BSD_pi13a_mul_pi13b_Q)
  simp only [BSD_chi_contract_pi13aO_Q] at hB0
  have hc1 : BSD_chi_Q (Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi13aO_Q})
        (-1 : BSD_SchaeferOL_Q)) = 0 := by
    unfold BSD_chi_Q
    rw [if_pos BSD_isSquare_mk_pi13aO_neg_one_Q]
  have hc2 : BSD_chi_Q (Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi13aO_Q})
        BSD_SchaeferPi13bO_Q) = 1 := by
    unfold BSD_chi_Q
    rw [if_neg BSD_not_isSquare_mk_pi13aO_pi13bO_Q]
  rw [hB0, hc1, hc2, zero_add]

/-- **(K13b′)** `legPinA` at `𝔭₁₃ᵦ` of the class of
    `π₁₃ᵦ` is `1` (its adjust is `-1/π₁₃ₐ`). -/
theorem BSD_legPinA_thirteenB_pi13b_Q :
    BSD_legPinA_Q BSD_place13bA_Q BSD_pin13bA_Q
        BSD_pin13bA_valuationFrac_placeA_Q
      (BSD_SchaeferClassOf_Q BSD_SchaeferPi13bUnit_Q) = 1 := by
  have hv : BSD_valuationFrac_Q
        (BSD_contractToL_Q BSD_place13bA_Q)
        BSD_SchaeferPi13bUnit_Q = 1 := by
    rw [BSD_place13bA_contract_Q,
      BSD_valuationFrac_coeUnit_Q
        (Ideal.span {BSD_SchaeferPi13bO_Q})
        BSD_SchaeferPi13bO_ne_zero_Q BSD_SchaeferPi13bUnit_Q rfl,
      BSD_SchaeferFactorization_pi13bO_Q, Finsupp.single_eq_same]
    exact Nat.cast_one
  have hB0 := BSD_legPinA_chi_of_presentation_Q
    BSD_place13bA_Q BSD_pin13bA_Q
    BSD_pin13bA_valuationFrac_placeA_Q BSD_SchaeferPi13bUnit_Q
    (z := (-1 : BSD_SchaeferOL_Q)) (b := BSD_SchaeferPi13aO_Q)
    (by norm_num) BSD_SchaeferPi13aO_ne_zero_Q
    (by rw [BSD_place13bA_contract_Q]
        exact BSD_not_mem_of_isUnit_of_prime_Q
          BSD_SchaeferPi13bO_prime_Q isUnit_one.neg)
    (by rw [BSD_place13bA_contract_Q]
        exact BSD_SchaeferPi13aO_not_mem_pi13bO_Q)
    (by
      rw [hv]
      have e1 : ((BSD_SchaeferPi13bUnit_Q
            * BSD_pin13bA_Q ^ (-(1 : ℤ)) : BSD_SchaeferL_Qˣ)
            : BSD_SchaeferL_Q)
          = BSD_SchaeferPi13b_Q * (13 : BSD_SchaeferL_Q)⁻¹ := by
        simp [BSD_pin13bA_Q, BSD_SchaeferPi13bUnit_Q,
          BSD_SchaeferUnitOf_Q]
      have e2 : ((-1 : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q)
            / (BSD_SchaeferPi13aO_Q : BSD_SchaeferL_Q)
          = (-1) / BSD_SchaeferPi13a_Q := rfl
      rw [e1, e2, ← div_eq_mul_inv,
        div_eq_div_iff (by norm_num) BSD_pi13a_ne_zero_Q,
        mul_comm (BSD_SchaeferPi13b_Q) (BSD_SchaeferPi13a_Q),
        mul_comm (-1 : BSD_SchaeferL_Q) 13]
      exact BSD_pi13a_mul_pi13b_Q)
  simp only [BSD_chi_contract_pi13bO_Q] at hB0
  have hc1 : BSD_chi_Q (Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi13bO_Q})
        (-1 : BSD_SchaeferOL_Q)) = 0 := by
    have hmk : Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi13bO_Q})
          (-1 : BSD_SchaeferOL_Q)
        = (-1 : BSD_SchaeferOL_Q
            ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) := by
      simp
    have hcard : Fintype.card (BSD_SchaeferOL_Q
        ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) = 169 := by
      rw [← Nat.card_eq_fintype_card,
        ← Ideal.absNorm_eq_natCard]
      exact BSD_SchaeferPi13bO_absNorm_Q
    have hrc : ringChar (BSD_SchaeferOL_Q
        ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) ≠ 2 := by
      rw [ringChar.eq (BSD_SchaeferOL_Q
        ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) (p := 13)]
      norm_num
    have hsqm1 : IsSquare (-1 : BSD_SchaeferOL_Q
        ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) := by
      refine (FiniteField.isSquare_iff hrc
        (neg_ne_zero.mpr one_ne_zero)).mpr ?_
      rw [hcard]
      show (-1 : BSD_SchaeferOL_Q
          ⧸ Ideal.span {BSD_SchaeferPi13bO_Q}) ^ 84 = 1
      rw [show (84 : ℕ) = 2 * 42 from rfl, pow_mul, pow_two,
        neg_mul_neg, one_mul, one_pow]
    rw [hmk]
    unfold BSD_chi_Q
    rw [if_pos hsqm1]
  have hc2 : BSD_chi_Q (Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi13bO_Q})
        BSD_SchaeferPi13aO_Q) = 1 := by
    unfold BSD_chi_Q
    rw [if_neg BSD_not_isSquare_mk_pi13bO_pi13aO_Q]
  rw [hB0, hc1, hc2, zero_add]


/-! ## Part 6c: descent + the unit-presentation lemma at 11 -/

/-- Descent step (auxiliary, strong induction on the `𝔔`-factorization
of the numerator): a presentation of a `𝔔`-unit can be stripped of the
prime `ϖ` generating `𝔔` until both entries avoid `𝔔` as well. -/
theorem BSD_presentation_avoiding_aux_Q {𝔓 𝔔 : Ideal BSD_SchaeferOL_Q}
    {ϖ : BSD_SchaeferOL_Q} (h𝔔 : 𝔔 = Ideal.span {ϖ})
    (hϖ : factorization (Ideal.span {ϖ}) 𝔔 = 1) (hϖ𝔓 : ϖ ∉ 𝔓)
    {w : BSD_SchaeferL_Qˣ} (hw : BSD_valuationFrac_Q 𝔔 w = 0) :
    ∀ (n : ℕ) (z b : BSD_SchaeferOL_Q),
      factorization (Ideal.span {z}) 𝔔 = n →
      z ≠ 0 → b ≠ 0 → z ∉ 𝔓 → b ∉ 𝔓 →
      (w : BSD_SchaeferL_Q) = (z : BSD_SchaeferL_Q) / (b : BSD_SchaeferL_Q) →
      ∃ z' b' : BSD_SchaeferOL_Q, z' ≠ 0 ∧ b' ≠ 0 ∧ z' ∉ 𝔓 ∧ b' ∉ 𝔓
        ∧ z' ∉ 𝔔 ∧ b' ∉ 𝔔
        ∧ (w : BSD_SchaeferL_Q) = (z' : BSD_SchaeferL_Q)
          / (b' : BSD_SchaeferL_Q) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro z b hn hz0 hb0 hz𝔓 hb𝔓 hpres
    have hspec := BSD_valuationFrac_spec_Q 𝔔 hb0 hpres
    rw [hw] at hspec
    have hfb : factorization (Ideal.span {z}) 𝔔
        = factorization (Ideal.span {b}) 𝔔 := by
      have h2 : (factorization (Ideal.span {z}) 𝔔 : ℤ)
          = (factorization (Ideal.span {b}) 𝔔 : ℤ) := by linarith
      exact_mod_cast h2
    have hϖ0 : ϖ ≠ 0 := fun h => hϖ𝔓 (h ▸ Ideal.zero_mem 𝔓)
    by_cases hz𝔔 : z ∈ 𝔔
    · rw [h𝔔] at hz𝔔
      obtain ⟨z₁, hz₁⟩ := Ideal.mem_span_singleton.mp hz𝔔
      have hz₁0 : z₁ ≠ 0 := fun h => hz0 (by rw [hz₁, h, mul_zero])
      have hfz : factorization (Ideal.span {z}) 𝔔
          = 1 + factorization (Ideal.span {z₁}) 𝔔 := by
        rw [hz₁, BSD_factorization_span_mul_Q hϖ0 hz₁0 𝔔, hϖ]
      have hfb1 : 1 ≤ factorization (Ideal.span {b}) 𝔔 := by omega
      have hb𝔔' : b ∈ 𝔔 := BSD_mem_of_factorization_pos_Q hfb1
      rw [h𝔔] at hb𝔔'
      obtain ⟨b₁, hb₁⟩ := Ideal.mem_span_singleton.mp hb𝔔'
      have hb₁0 : b₁ ≠ 0 := fun h => hb0 (by rw [hb₁, h, mul_zero])
      have hz₁𝔓 : z₁ ∉ 𝔓 := by
        intro h
        exact hz𝔓 (by rw [hz₁]; exact Ideal.mul_mem_left 𝔓 ϖ h)
      have hb₁𝔓 : b₁ ∉ 𝔓 := by
        intro h
        exact hb𝔓 (by rw [hb₁]; exact Ideal.mul_mem_left 𝔓 ϖ h)
      have hϖL : (ϖ : BSD_SchaeferL_Q) ≠ 0 := fun h => hϖ0 (Subtype.ext h)
      have hpres' : (w : BSD_SchaeferL_Q)
          = (z₁ : BSD_SchaeferL_Q) / (b₁ : BSD_SchaeferL_Q) := by
        rw [hpres]
        have e1 : (z : BSD_SchaeferL_Q)
            = (ϖ : BSD_SchaeferL_Q) * (z₁ : BSD_SchaeferL_Q) := by
          rw [hz₁]; rfl
        have e2 : (b : BSD_SchaeferL_Q)
            = (ϖ : BSD_SchaeferL_Q) * (b₁ : BSD_SchaeferL_Q) := by
          rw [hb₁]; rfl
        rw [e1, e2, mul_div_mul_left _ _ hϖL]
      exact ih (factorization (Ideal.span {z₁}) 𝔔) (by omega)
        z₁ b₁ rfl hz₁0 hb₁0 hz₁𝔓 hb₁𝔓 hpres'
    · have hb𝔔 : b ∉ 𝔔 := by
        intro hbQ
        rw [h𝔔] at hbQ
        obtain ⟨b₁, hb₁⟩ := Ideal.mem_span_singleton.mp hbQ
        have hb₁0 : b₁ ≠ 0 := fun h => hb0 (by rw [hb₁, h, mul_zero])
        have hfb' : factorization (Ideal.span {b}) 𝔔
            = 1 + factorization (Ideal.span {b₁}) 𝔔 := by
          rw [hb₁, BSD_factorization_span_mul_Q hϖ0 hb₁0 𝔔, hϖ]
        have h1 : 1 ≤ factorization (Ideal.span {z}) 𝔔 := by omega
        exact hz𝔔 (BSD_mem_of_factorization_pos_Q h1)
      exact ⟨z, b, hz0, hb0, hz𝔓, hb𝔓, hz𝔔, hb𝔔, hpres⟩

/-- Descent: any presentation of a `𝔔`-unit by entries outside `𝔓` can
be improved to one whose entries avoid `𝔔` as well. -/
theorem BSD_presentation_avoiding_Q {𝔓 𝔔 : Ideal BSD_SchaeferOL_Q}
    {ϖ : BSD_SchaeferOL_Q} (h𝔔 : 𝔔 = Ideal.span {ϖ})
    (hϖ : factorization (Ideal.span {ϖ}) 𝔔 = 1) (hϖ𝔓 : ϖ ∉ 𝔓)
    {w : BSD_SchaeferL_Qˣ} (hw : BSD_valuationFrac_Q 𝔔 w = 0)
    {z b : BSD_SchaeferOL_Q} (hz0 : z ≠ 0) (hb0 : b ≠ 0)
    (hz𝔓 : z ∉ 𝔓) (hb𝔓 : b ∉ 𝔓)
    (hpres : (w : BSD_SchaeferL_Q)
      = (z : BSD_SchaeferL_Q) / (b : BSD_SchaeferL_Q)) :
    ∃ z' b' : BSD_SchaeferOL_Q, z' ≠ 0 ∧ b' ≠ 0 ∧ z' ∉ 𝔓 ∧ b' ∉ 𝔓
      ∧ z' ∉ 𝔔 ∧ b' ∉ 𝔔
      ∧ (w : BSD_SchaeferL_Q) = (z' : BSD_SchaeferL_Q)
        / (b' : BSD_SchaeferL_Q) :=
  BSD_presentation_avoiding_aux_Q h𝔔 hϖ hϖ𝔓 hw
    (factorization (Ideal.span {z}) 𝔔) z b rfl hz0 hb0 hz𝔓 hb𝔓 hpres

/-- The integer norm of an element avoiding both primes above `11`
avoids `𝔭₁₁ₐ` as an integer of `𝓞_L`: its `11`-adic valuation is the
sum of the two (vanishing) factorizations. -/
theorem BSD_intCast_norm_not_mem_pi11aO_Q {z : BSD_SchaeferOL_Q}
    (hz0 : z ≠ 0)
    (hza : z ∉ Ideal.span {BSD_SchaeferPi11aO_Q})
    (hzb : z ∉ Ideal.span {BSD_SchaeferPi11bO_Q}) :
    ((Algebra.norm ℤ z : ℤ) : BSD_SchaeferOL_Q)
      ∉ Ideal.span {BSD_SchaeferPi11aO_Q} := by
  have hNz0 : Algebra.norm ℤ z ≠ 0 := by
    intro h
    have h1 : Ideal.absNorm (Ideal.span {z}) = 0 := by
      rw [Ideal.absNorm_span_singleton, h]
      rfl
    have h2 : Ideal.span {z} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact hz0
    exact h2 (Ideal.absNorm_eq_zero_iff.mp h1)
  have hfact : (Algebra.norm ℤ z).natAbs.factorization 11 = 0 := by
    have hpv : padicValRat 11 ((Algebra.norm ℤ z : ℤ) : ℚ) = 0 := by
      rw [BSD_padicValRat_norm_elevenA_Q z hz0,
        BSD_factorization_eq_zero_of_not_mem_Q hza,
        BSD_factorization_eq_zero_of_not_mem_Q hzb]
      simp
    rw [padicValRat_def] at hpv
    simp only [Rat.num_intCast, Rat.den_intCast, multiplicity_one_right,
      Nat.cast_zero, sub_zero] at hpv
    have hpvN : padicValInt 11 (Algebra.norm ℤ z) = 0 :=
      Nat.cast_eq_zero.mp hpv
    have h1 : padicValInt 11 (Algebra.norm ℤ z)
        = multiplicity 11 (Algebra.norm ℤ z).natAbs := rfl
    rw [h1, ← Nat.factorization_def _ (by norm_num : Nat.Prime 11)]
      at hpvN
    exact hpvN
  have hndvd : ¬ (11 : ℕ) ∣ (Algebra.norm ℤ z).natAbs := by
    intro hdvd
    have hpos := Nat.Prime.factorization_pos_of_dvd
      (by norm_num : Nat.Prime 11) (Int.natAbs_ne_zero.mpr hNz0) hdvd
    rw [hfact] at hpos
    exact Nat.lt_irrefl 0 hpos
  intro hmem
  have hdvd := Ideal.absNorm_dvd_norm_of_mem hmem
  rw [BSD_SchaeferPi11aO_absNorm_Q] at hdvd
  have hnorm3 : Algebra.norm ℤ ((Algebra.norm ℤ z : ℤ)
        : BSD_SchaeferOL_Q)
      = (Algebra.norm ℤ z) ^ 3 := by
    have e1 : ((Algebra.norm ℤ z : ℤ) : BSD_SchaeferOL_Q)
        = algebraMap ℤ BSD_SchaeferOL_Q (Algebra.norm ℤ z) :=
      (eq_intCast (algebraMap ℤ BSD_SchaeferOL_Q) _).symm
    rw [e1, Algebra.norm_algebraMap]
    congr 1
    rw [NumberField.RingOfIntegers.rank, BSD_SchaeferL_finrank_Q]
  rw [hnorm3] at hdvd
  have h6 : ((11 : ℕ) : ℤ) = (11 : ℤ) := by norm_num
  rw [h6] at hdvd
  have h5 : (11 : ℤ) ∣ (((Algebra.norm ℤ z) ^ 3).natAbs : ℤ) :=
    Int.dvd_natAbs.mpr hdvd
  rw [Int.natAbs_pow] at h5
  have h4 : (11 : ℕ) ∣ (Algebra.norm ℤ z).natAbs ^ 3 := by
    exact_mod_cast h5
  exact hndvd ((by norm_num : Nat.Prime 11).dvd_of_dvd_pow h4)

/-- The `𝔭₁₁ₐ` character of the norm-unit class: for a unit `w` with
zero valuation at both primes above `11`, the character of
`N_{L/ℚ}(w)` (read in `L`) equals the character of `w` — the two
characters of a two-prime-avoiding presentation agree prime by prime
via the core identity at `11`. -/
theorem BSD_legPinA_normUnit_elevenA_Q (w : BSD_SchaeferL_Qˣ)
    (hwa : BSD_valuationFrac_Q (Ideal.span {BSD_SchaeferPi11aO_Q}) w = 0)
    (hwb : BSD_valuationFrac_Q (Ideal.span {BSD_SchaeferPi11bO_Q}) w = 0) :
    BSD_legPinA_Q BSD_place11aA_Q BSD_pin11aA_Q
        BSD_pin11aA_valuationFrac_placeA_Q
        (BSD_SchaeferClassOf_Q (Units.map (algebraMap ℚ BSD_SchaeferL_Q)
          (BSD_SchaeferNormUnit_Q w)))
      = BSD_legPinA_Q BSD_place11aA_Q BSD_pin11aA_Q
        BSD_pin11aA_valuationFrac_placeA_Q (BSD_SchaeferClassOf_Q w) := by
  classical
  have hv0 : BSD_valuationFrac_Q (BSD_contractToL_Q BSD_place11aA_Q) w
      = 0 := by
    rw [BSD_place11aA_contract_Q]; exact hwa
  obtain ⟨z, b, hz0, hb0, hzC, hbC, hpres⟩ :=
    BSD_exists_unitRep_Q BSD_place11aA_Q w hv0
  have hz𝔓 : z ∉ Ideal.span {BSD_SchaeferPi11aO_Q} := by
    rwa [BSD_place11aA_contract_Q] at hzC
  have hb𝔓 : b ∉ Ideal.span {BSD_SchaeferPi11aO_Q} := by
    rwa [BSD_place11aA_contract_Q] at hbC
  have hϖ : factorization (Ideal.span {BSD_SchaeferPi11bO_Q})
      (Ideal.span {BSD_SchaeferPi11bO_Q}) = 1 := by
    rw [BSD_SchaeferFactorization_pi11bO_Q]
    exact Finsupp.single_eq_same
  obtain ⟨z', b', hz'0, hb'0, hz'𝔓, hb'𝔓, hz'𝔔, hb'𝔔, hpres'⟩ :=
    BSD_presentation_avoiding_Q rfl hϖ
      BSD_SchaeferPi11bO_not_mem_pi11aO_Q hwb hz0 hb0 hz𝔓 hb𝔓 hpres
  -- φ(w) through the avoiding presentation
  have hpresW : ((w * BSD_pin11aA_Q
        ^ (-(BSD_valuationFrac_Q (BSD_contractToL_Q BSD_place11aA_Q) w))
        : BSD_SchaeferL_Qˣ) : BSD_SchaeferL_Q)
      = (z' : BSD_SchaeferL_Q) / (b' : BSD_SchaeferL_Q) := by
    rw [hv0]
    simp only [neg_zero, zpow_zero, mul_one]
    exact hpres'
  have hB0w := BSD_legPinA_chi_of_presentation_Q BSD_place11aA_Q
    BSD_pin11aA_Q BSD_pin11aA_valuationFrac_placeA_Q w hz'0 hb'0
    (by rw [BSD_place11aA_contract_Q]; exact hz'𝔓)
    (by rw [BSD_place11aA_contract_Q]; exact hb'𝔓) hpresW
  simp only [BSD_chi_contract_pi11aO_Q] at hB0w
  -- φ(emb (NormUnit w)) through the integer-norm presentation;
  -- the embedded unit is abstracted to a local variable first (the
  -- compound term makes the (B0) application time out in `isDefEq`)
  obtain ⟨u, hu⟩ : ∃ u : BSD_SchaeferL_Qˣ,
      u = Units.map (algebraMap ℚ BSD_SchaeferL_Q)
        (BSD_SchaeferNormUnit_Q w) := ⟨_, rfl⟩
  have hv0' : BSD_valuationFrac_Q (BSD_contractToL_Q BSD_place11aA_Q) u
      = 0 := by
    rw [hu, BSD_place11aA_contract_Q,
      BSD_valuationFrac_algebraMap_units_elevenA_Q,
      BSD_padicValRat_normUnit_elevenA_Q, hwa, hwb, add_zero]
  have hNz'mem := BSD_intCast_norm_not_mem_pi11aO_Q hz'0 hz'𝔓 hz'𝔔
  have hNb'mem := BSD_intCast_norm_not_mem_pi11aO_Q hb'0 hb'𝔓 hb'𝔔
  have hz''0 : ((Algebra.norm ℤ z' : ℤ) : BSD_SchaeferOL_Q) ≠ 0 := by
    intro h
    exact hNz'mem (by rw [h]; exact Ideal.zero_mem _)
  have hb''0 : ((Algebra.norm ℤ b' : ℤ) : BSD_SchaeferOL_Q) ≠ 0 := by
    intro h
    exact hNb'mem (by rw [h]; exact Ideal.zero_mem _)
  have hcast : ∀ n : ℤ, algebraMap ℚ BSD_SchaeferL_Q (n : ℚ)
      = ((n : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q) := by
    intro n
    have h1 : algebraMap ℚ BSD_SchaeferL_Q (n : ℚ)
        = (n : BSD_SchaeferL_Q) := map_intCast _ _
    have h2 : ((n : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q)
        = (n : BSD_SchaeferL_Q) := by simp
    rw [h1, h2]
  have hpres'' : ((u : BSD_SchaeferL_Qˣ) : BSD_SchaeferL_Q)
      = (((Algebra.norm ℤ z' : ℤ) : BSD_SchaeferOL_Q)
          : BSD_SchaeferL_Q)
        / (((Algebra.norm ℤ b' : ℤ) : BSD_SchaeferOL_Q)
          : BSD_SchaeferL_Q) := by
    rw [hu]
    have e0 : ((Units.map (algebraMap ℚ BSD_SchaeferL_Q)
          (BSD_SchaeferNormUnit_Q w) : BSD_SchaeferL_Qˣ)
          : BSD_SchaeferL_Q)
        = algebraMap ℚ BSD_SchaeferL_Q
          ((BSD_SchaeferNormUnit_Q w : ℚˣ) : ℚ) :=
      Units.coe_map _ _
    rw [e0, BSD_normUnit_val_divA_Q w hb'0 hpres', map_div₀,
      hcast, hcast]
  have hpresL : ((u * BSD_pin11aA_Q ^ (-(BSD_valuationFrac_Q
          (BSD_contractToL_Q BSD_place11aA_Q) u)) : BSD_SchaeferL_Qˣ)
        : BSD_SchaeferL_Q)
      = (((Algebra.norm ℤ z' : ℤ) : BSD_SchaeferOL_Q)
          : BSD_SchaeferL_Q)
        / (((Algebra.norm ℤ b' : ℤ) : BSD_SchaeferOL_Q)
          : BSD_SchaeferL_Q) := by
    rw [hv0']
    simp only [neg_zero, zpow_zero, mul_one]
    exact hpres''
  have hB0L := BSD_legPinA_chi_of_presentation_Q BSD_place11aA_Q
    BSD_pin11aA_Q BSD_pin11aA_valuationFrac_placeA_Q u
    hz''0 hb''0
    (by rw [BSD_place11aA_contract_Q]; exact hNz'mem)
    (by rw [BSD_place11aA_contract_Q]; exact hNb'mem) hpresL
  simp only [BSD_chi_contract_pi11aO_Q] at hB0L
  rw [← hu, hB0L, BSD_chi_mk_intCast_eleven_Q,
    BSD_chi_norm_eleven_Q z' hz'𝔓 hz'𝔔, BSD_chi_mk_intCast_eleven_Q,
    BSD_chi_norm_eleven_Q b' hb'𝔓 hb'𝔔, hB0w]


/-! ## Part 6d: assembly at 11 — the headline `BSD_legPinA_normSq_elevenA_Q` -/

/-- The `𝔭₁₁ₐ`-component of the residue-norm character formula: the
character at `𝔭₁₁ₐ` of `N_{L/ℚ}(x)` (read back in `L`) equals the
character of `x` at `𝔭₁₁ₐ` — the `𝔭₁₁ᵦ` contribution vanishes since
`e(𝔭₁₁ᵦ) = 2`.  Proved by stripping the two valuations: the stripped
unit contributes equally on both sides (the unit-presentation lemma),
and the two prime powers contribute `(α, β) ↦ α·1 + β·0` on both
sides. -/
theorem BSD_legPinA_normSq_elevenA_Q (x : BSD_SchaeferSqClasses_Q) :
    BSD_legPinA_Q BSD_place11aA_Q BSD_pin11aA_Q
        BSD_pin11aA_valuationFrac_placeA_Q
        (BSD_ratClassOf_Q (BSD_SchaeferNormSq_Q x))
      = BSD_legPinA_Q BSD_place11aA_Q BSD_pin11aA_Q
        BSD_pin11aA_valuationFrac_placeA_Q x := by
  classical
  induction x using QuotientGroup.induction_on with
  | H u =>
    show BSD_legPinA_Q BSD_place11aA_Q BSD_pin11aA_Q
        BSD_pin11aA_valuationFrac_placeA_Q
        (BSD_ratClassOf_Q (BSD_SchaeferNormSq_Q
          (BSD_SchaeferClassOf_Q u)))
      = BSD_legPinA_Q BSD_place11aA_Q BSD_pin11aA_Q
        BSD_pin11aA_valuationFrac_placeA_Q (BSD_SchaeferClassOf_Q u)
    rw [BSD_SchaeferNormSq_mk_Q, BSD_ratClassOf_mk_Q]
    set α : ℤ := BSD_valuationFrac_Q
      (Ideal.span {BSD_SchaeferPi11aO_Q}) u with hαdef
    set β : ℤ := BSD_valuationFrac_Q
      (Ideal.span {BSD_SchaeferPi11bO_Q}) u with hβdef
    set w : BSD_SchaeferL_Qˣ := u * BSD_SchaeferPi11aUnit_Q ^ (-α)
      * BSD_SchaeferPi11bUnit_Q ^ (-β) with hwdef
    -- the four prime-unit valuations at the two spans
    have hva_a : BSD_valuationFrac_Q (Ideal.span {BSD_SchaeferPi11aO_Q})
        BSD_SchaeferPi11aUnit_Q = 1 := by
      rw [BSD_valuationFrac_coeUnit_Q (Ideal.span {BSD_SchaeferPi11aO_Q})
        BSD_SchaeferPi11aO_ne_zero_Q BSD_SchaeferPi11aUnit_Q rfl,
        BSD_SchaeferFactorization_pi11aO_Q]
      simp
    have hva_b : BSD_valuationFrac_Q (Ideal.span {BSD_SchaeferPi11bO_Q})
        BSD_SchaeferPi11aUnit_Q = 0 := by
      rw [BSD_valuationFrac_coeUnit_Q (Ideal.span {BSD_SchaeferPi11bO_Q})
        BSD_SchaeferPi11aO_ne_zero_Q BSD_SchaeferPi11aUnit_Q rfl,
        BSD_SchaeferFactorization_pi11aO_Q]
      simp [BSD_span_pi11bO_ne_pi11aO_Q]
    have hvb_a : BSD_valuationFrac_Q (Ideal.span {BSD_SchaeferPi11aO_Q})
        BSD_SchaeferPi11bUnit_Q = 0 := by
      rw [BSD_valuationFrac_coeUnit_Q (Ideal.span {BSD_SchaeferPi11aO_Q})
        BSD_SchaeferPi11bO_ne_zero_Q BSD_SchaeferPi11bUnit_Q rfl,
        BSD_SchaeferFactorization_pi11bO_Q]
      simp [BSD_span_pi11aO_ne_pi11bO_Q]
    have hvb_b : BSD_valuationFrac_Q (Ideal.span {BSD_SchaeferPi11bO_Q})
        BSD_SchaeferPi11bUnit_Q = 1 := by
      rw [BSD_valuationFrac_coeUnit_Q (Ideal.span {BSD_SchaeferPi11bO_Q})
        BSD_SchaeferPi11bO_ne_zero_Q BSD_SchaeferPi11bUnit_Q rfl,
        BSD_SchaeferFactorization_pi11bO_Q]
      simp
    have hwα : BSD_valuationFrac_Q (Ideal.span {BSD_SchaeferPi11aO_Q}) w
        = 0 := by
      rw [hwdef, BSD_valuationFrac_mul_Q, BSD_valuationFrac_mul_Q,
        BSD_valuationFrac_zpow_Q, BSD_valuationFrac_zpow_Q,
        hva_a, hvb_a]
      simp [hαdef]
    have hwβ : BSD_valuationFrac_Q (Ideal.span {BSD_SchaeferPi11bO_Q}) w
        = 0 := by
      rw [hwdef, BSD_valuationFrac_mul_Q, BSD_valuationFrac_mul_Q,
        BSD_valuationFrac_zpow_Q, BSD_valuationFrac_zpow_Q,
        hva_b, hvb_b]
      simp [hβdef]
    -- unit and class decompositions
    have hunit : BSD_SchaeferPi11aUnit_Q ^ α * BSD_SchaeferPi11bUnit_Q ^ β
        * w = u := by
      have e1 : BSD_SchaeferPi11aUnit_Q ^ α
          * BSD_SchaeferPi11aUnit_Q ^ (-α) = 1 := by
        rw [← zpow_add]; simp
      have e2 : BSD_SchaeferPi11bUnit_Q ^ β
          * BSD_SchaeferPi11bUnit_Q ^ (-β) = 1 := by
        rw [← zpow_add]; simp
      calc BSD_SchaeferPi11aUnit_Q ^ α * BSD_SchaeferPi11bUnit_Q ^ β * w
          = (BSD_SchaeferPi11aUnit_Q ^ α
              * BSD_SchaeferPi11aUnit_Q ^ (-α))
            * (BSD_SchaeferPi11bUnit_Q ^ β
              * BSD_SchaeferPi11bUnit_Q ^ (-β)) * u := by
            rw [hwdef]; ac_rfl
        _ = u := by rw [e1, e2, one_mul, one_mul]
    have hclass : BSD_SchaeferClassOf_Q u
        = BSD_SchaeferClassOf_Q (BSD_SchaeferPi11aUnit_Q ^ α)
          * BSD_SchaeferClassOf_Q (BSD_SchaeferPi11bUnit_Q ^ β)
          * BSD_SchaeferClassOf_Q w := by
      rw [← hunit, BSD_classOf_mulA_Q, BSD_classOf_mulA_Q]
    -- norm-unit decomposition and its two rational prime values
    set qm11 : ℚˣ := Units.mk0 (-11 : ℚ) (by norm_num) with hqm11
    set qp11 : ℚˣ := Units.mk0 (11 : ℚ) (by norm_num) with hqp11
    have hN11a : BSD_SchaeferNormUnit_Q BSD_SchaeferPi11aUnit_Q
        = qm11 := by
      apply Units.ext
      show ((BSD_SchaeferNormUnit_Q BSD_SchaeferPi11aUnit_Q : ℚˣ) : ℚ)
        = ((qm11 : ℚˣ) : ℚ)
      rw [BSD_SchaeferNormUnit_pi11a_Q]
      rfl
    have hN11b : BSD_SchaeferNormUnit_Q BSD_SchaeferPi11bUnit_Q
        = qp11 := by
      apply Units.ext
      show ((BSD_SchaeferNormUnit_Q BSD_SchaeferPi11bUnit_Q : ℚˣ) : ℚ)
        = ((qp11 : ℚˣ) : ℚ)
      rw [BSD_SchaeferNormUnit_pi11b_Q]
      rfl
    have hNu : BSD_SchaeferNormUnit_Q u
        = qm11 ^ α * qp11 ^ β * BSD_SchaeferNormUnit_Q w := by
      rw [← hunit, map_mul, map_mul, map_zpow, map_zpow, hN11a, hN11b]
    -- the embedded rational primes as unit products
    have hemb11 : Units.map (algebraMap ℚ BSD_SchaeferL_Q) qm11
        = BSD_SchaeferPi11aUnit_Q * BSD_SchaeferPi11bUnit_Q ^ 2 := by
      apply Units.ext
      have e1 : ((Units.map (algebraMap ℚ BSD_SchaeferL_Q) qm11
            : BSD_SchaeferL_Qˣ) : BSD_SchaeferL_Q)
          = algebraMap ℚ BSD_SchaeferL_Q ((qm11 : ℚˣ) : ℚ) :=
        Units.coe_map _ _
      have e2 : algebraMap ℚ BSD_SchaeferL_Q ((qm11 : ℚˣ) : ℚ)
          = (-11 : BSD_SchaeferL_Q) := by
        have hc : ((qm11 : ℚˣ) : ℚ) = -11 := rfl
        rw [hc]; simp
      have e3 : ((BSD_SchaeferPi11aUnit_Q * BSD_SchaeferPi11bUnit_Q ^ 2
            : BSD_SchaeferL_Qˣ) : BSD_SchaeferL_Q)
          = BSD_SchaeferPi11a_Q * BSD_SchaeferPi11b_Q ^ 2 := by
        simp [BSD_SchaeferPi11aUnit_Q, BSD_SchaeferPi11bUnit_Q,
          BSD_SchaeferUnitOf_Q]
      rw [e1, e2, e3, BSD_pi11a_mul_pi11b_sq_Q]
      ring
    have hemb11' : Units.map (algebraMap ℚ BSD_SchaeferL_Q) qp11
        = (-1 : BSD_SchaeferL_Qˣ) * BSD_SchaeferPi11aUnit_Q
          * BSD_SchaeferPi11bUnit_Q ^ 2 := by
      apply Units.ext
      have e1 : ((Units.map (algebraMap ℚ BSD_SchaeferL_Q) qp11
            : BSD_SchaeferL_Qˣ) : BSD_SchaeferL_Q)
          = algebraMap ℚ BSD_SchaeferL_Q ((qp11 : ℚˣ) : ℚ) :=
        Units.coe_map _ _
      have e2 : algebraMap ℚ BSD_SchaeferL_Q ((qp11 : ℚˣ) : ℚ)
          = (11 : BSD_SchaeferL_Q) := by
        have hc : ((qp11 : ℚˣ) : ℚ) = 11 := rfl
        rw [hc]; simp
      have e3 : (((-1 : BSD_SchaeferL_Qˣ) * BSD_SchaeferPi11aUnit_Q
            * BSD_SchaeferPi11bUnit_Q ^ 2 : BSD_SchaeferL_Qˣ)
            : BSD_SchaeferL_Q)
          = (-1) * BSD_SchaeferPi11a_Q * BSD_SchaeferPi11b_Q ^ 2 := by
        simp [BSD_SchaeferPi11aUnit_Q, BSD_SchaeferPi11bUnit_Q,
          BSD_SchaeferUnitOf_Q]
      rw [e1, e2, e3]
      linear_combination BSD_pi11a_mul_pi11b_sq_Q
    -- evaluations of the two embedded prime classes
    have hcast2 : (((2 : ℕ) : ℤ) : ZMod 2) = 0 := by decide
    have hφneg11 : BSD_legPinA_Q BSD_place11aA_Q BSD_pin11aA_Q
          BSD_pin11aA_valuationFrac_placeA_Q
          (BSD_SchaeferClassOf_Q
            (Units.map (algebraMap ℚ BSD_SchaeferL_Q) qm11)) = 1 := by
      rw [hemb11, BSD_classOf_mulA_Q, BSD_legPinA_add_Q,
        BSD_legPinA_elevenA_pi11a_Q]
      have h2 : BSD_SchaeferPi11bUnit_Q ^ (2 : ℕ)
          = BSD_SchaeferPi11bUnit_Q ^ ((2 : ℕ) : ℤ) :=
        (zpow_natCast _ _).symm
      rw [h2, BSD_legPinA_classOf_zpow_Q, hcast2, zero_mul, add_zero]
    have hφpos11 : BSD_legPinA_Q BSD_place11aA_Q BSD_pin11aA_Q
          BSD_pin11aA_valuationFrac_placeA_Q
          (BSD_SchaeferClassOf_Q
            (Units.map (algebraMap ℚ BSD_SchaeferL_Q) qp11)) = 0 := by
      rw [hemb11', BSD_classOf_mulA_Q, BSD_classOf_mulA_Q,
        BSD_legPinA_add_Q, BSD_legPinA_add_Q,
        BSD_legPinA_elevenA_neg_one_Q, BSD_legPinA_elevenA_pi11a_Q]
      have h2 : BSD_SchaeferPi11bUnit_Q ^ (2 : ℕ)
          = BSD_SchaeferPi11bUnit_Q ^ ((2 : ℕ) : ℤ) :=
        (zpow_natCast _ _).symm
      rw [h2, BSD_legPinA_classOf_zpow_Q, hcast2, zero_mul, add_zero]
      decide
    -- assemble: left side through the norm-unit decomposition
    have hLHS : BSD_legPinA_Q BSD_place11aA_Q BSD_pin11aA_Q
          BSD_pin11aA_valuationFrac_placeA_Q
          (BSD_SchaeferClassOf_Q (Units.map (algebraMap ℚ
            BSD_SchaeferL_Q) (BSD_SchaeferNormUnit_Q u)))
        = (α : ZMod 2) * 1 + (β : ZMod 2) * 0
          + BSD_legPinA_Q BSD_place11aA_Q BSD_pin11aA_Q
            BSD_pin11aA_valuationFrac_placeA_Q
            (BSD_SchaeferClassOf_Q w) := by
      rw [hNu, map_mul, map_mul, map_zpow, map_zpow, BSD_classOf_mulA_Q,
        BSD_classOf_mulA_Q, BSD_legPinA_add_Q, BSD_legPinA_add_Q,
        BSD_legPinA_classOf_zpow_Q, BSD_legPinA_classOf_zpow_Q,
        hφneg11, hφpos11, BSD_legPinA_normUnit_elevenA_Q w hwα hwβ]
    -- assemble: right side through the class decomposition
    have hRHS : BSD_legPinA_Q BSD_place11aA_Q BSD_pin11aA_Q
          BSD_pin11aA_valuationFrac_placeA_Q (BSD_SchaeferClassOf_Q u)
        = (α : ZMod 2) * 1 + (β : ZMod 2) * 0
          + BSD_legPinA_Q BSD_place11aA_Q BSD_pin11aA_Q
            BSD_pin11aA_valuationFrac_placeA_Q
            (BSD_SchaeferClassOf_Q w) := by
      rw [hclass, BSD_legPinA_add_Q, BSD_legPinA_add_Q,
        BSD_legPinA_classOf_zpow_Q, BSD_legPinA_classOf_zpow_Q,
        BSD_legPinA_elevenA_pi11a_Q, BSD_legPinA_elevenA_pi11b_Q]
    exact hLHS.trans hRHS.symm


/-! ## Part 6e: the unit-presentation lemma and assembly at 13 -/

/-- The integer norm of an element avoiding both primes above `13`
avoids `𝔭₁₃ₐ` as an integer of `𝓞_L`. -/
theorem BSD_intCast_norm_not_mem_pi13aO_Q {z : BSD_SchaeferOL_Q}
    (hz0 : z ≠ 0)
    (hza : z ∉ Ideal.span {BSD_SchaeferPi13aO_Q})
    (hzb : z ∉ Ideal.span {BSD_SchaeferPi13bO_Q}) :
    ((Algebra.norm ℤ z : ℤ) : BSD_SchaeferOL_Q)
      ∉ Ideal.span {BSD_SchaeferPi13aO_Q} := by
  have hNz0 : Algebra.norm ℤ z ≠ 0 := by
    intro h
    have h1 : Ideal.absNorm (Ideal.span {z}) = 0 := by
      rw [Ideal.absNorm_span_singleton, h]
      rfl
    have h2 : Ideal.span {z} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact hz0
    exact h2 (Ideal.absNorm_eq_zero_iff.mp h1)
  have hfact : (Algebra.norm ℤ z).natAbs.factorization 13 = 0 := by
    have hpv : padicValRat 13 ((Algebra.norm ℤ z : ℤ) : ℚ) = 0 := by
      rw [BSD_padicValRat_norm_thirteenA_Q z hz0,
        BSD_factorization_eq_zero_of_not_mem_Q hza,
        BSD_factorization_eq_zero_of_not_mem_Q hzb]
      simp
    rw [padicValRat_def] at hpv
    simp only [Rat.num_intCast, Rat.den_intCast, multiplicity_one_right,
      Nat.cast_zero, sub_zero] at hpv
    have hpvN : padicValInt 13 (Algebra.norm ℤ z) = 0 :=
      Nat.cast_eq_zero.mp hpv
    have h1 : padicValInt 13 (Algebra.norm ℤ z)
        = multiplicity 13 (Algebra.norm ℤ z).natAbs := rfl
    rw [h1, ← Nat.factorization_def _ (by norm_num : Nat.Prime 13)]
      at hpvN
    exact hpvN
  have hndvd : ¬ (13 : ℕ) ∣ (Algebra.norm ℤ z).natAbs := by
    intro hdvd
    have hpos := Nat.Prime.factorization_pos_of_dvd
      (by norm_num : Nat.Prime 13) (Int.natAbs_ne_zero.mpr hNz0) hdvd
    rw [hfact] at hpos
    exact Nat.lt_irrefl 0 hpos
  intro hmem
  have hdvd := Ideal.absNorm_dvd_norm_of_mem hmem
  rw [BSD_SchaeferPi13aO_absNorm_Q] at hdvd
  have hnorm3 : Algebra.norm ℤ ((Algebra.norm ℤ z : ℤ)
        : BSD_SchaeferOL_Q)
      = (Algebra.norm ℤ z) ^ 3 := by
    have e1 : ((Algebra.norm ℤ z : ℤ) : BSD_SchaeferOL_Q)
        = algebraMap ℤ BSD_SchaeferOL_Q (Algebra.norm ℤ z) :=
      (eq_intCast (algebraMap ℤ BSD_SchaeferOL_Q) _).symm
    rw [e1, Algebra.norm_algebraMap]
    congr 1
    rw [NumberField.RingOfIntegers.rank, BSD_SchaeferL_finrank_Q]
  rw [hnorm3] at hdvd
  have h6 : ((13 : ℕ) : ℤ) = (13 : ℤ) := by norm_num
  rw [h6] at hdvd
  have h5 : (13 : ℤ) ∣ (((Algebra.norm ℤ z) ^ 3).natAbs : ℤ) :=
    Int.dvd_natAbs.mpr hdvd
  rw [Int.natAbs_pow] at h5
  have h4 : (13 : ℕ) ∣ (Algebra.norm ℤ z).natAbs ^ 3 := by
    exact_mod_cast h5
  exact hndvd ((by norm_num : Nat.Prime 13).dvd_of_dvd_pow h4)

/-- The `𝔭₁₃ₐ` character of the norm-unit class at `13`: for a unit
`w` with zero valuation at both primes above `13`, the character of
`N_{L/ℚ}(w)` at `𝔭₁₃ₐ` equals the sum of the two characters of `w`
at `𝔭₁₃ₐ` and `𝔭₁₃ᵦ` — the core identity at `13` splits the integer
norm character into both residue characters, and the `𝔭₁₃ᵦ`
characters of the two presentations of `w` agree by the
cross-presentation identity. -/
theorem BSD_legPinA_normUnit_thirteenA_Q (w : BSD_SchaeferL_Qˣ)
    (hwa : BSD_valuationFrac_Q (Ideal.span {BSD_SchaeferPi13aO_Q}) w = 0)
    (hwb : BSD_valuationFrac_Q (Ideal.span {BSD_SchaeferPi13bO_Q}) w = 0) :
    BSD_legPinA_Q BSD_place13aA_Q BSD_pin13aA_Q
        BSD_pin13aA_valuationFrac_placeA_Q
        (BSD_SchaeferClassOf_Q (Units.map (algebraMap ℚ BSD_SchaeferL_Q)
          (BSD_SchaeferNormUnit_Q w)))
      = BSD_legPinA_Q BSD_place13aA_Q BSD_pin13aA_Q
          BSD_pin13aA_valuationFrac_placeA_Q (BSD_SchaeferClassOf_Q w)
        + BSD_legPinA_Q BSD_place13bA_Q BSD_pin13bA_Q
          BSD_pin13bA_valuationFrac_placeA_Q
          (BSD_SchaeferClassOf_Q w) := by
  classical
  haveI : FiniteDimensional ℚ ↥BSD_Lfield_Q :=
    BSD_LfieldEquiv_Q.toLinearEquiv.finiteDimensional
  have hxx : ∀ x : ZMod 2, x + x = 0 := by decide
  -- first presentation: from the 13a unit representation, descended at 13b
  have hv0a : BSD_valuationFrac_Q (BSD_contractToL_Q BSD_place13aA_Q) w
      = 0 := by
    rw [BSD_place13aA_contract_Q]; exact hwa
  obtain ⟨z, b, hz0, hb0, hzC, hbC, hpres⟩ :=
    BSD_exists_unitRep_Q BSD_place13aA_Q w hv0a
  have hz𝔓 : z ∉ Ideal.span {BSD_SchaeferPi13aO_Q} := by
    rwa [BSD_place13aA_contract_Q] at hzC
  have hb𝔓 : b ∉ Ideal.span {BSD_SchaeferPi13aO_Q} := by
    rwa [BSD_place13aA_contract_Q] at hbC
  have hϖb : factorization (Ideal.span {BSD_SchaeferPi13bO_Q})
      (Ideal.span {BSD_SchaeferPi13bO_Q}) = 1 := by
    rw [BSD_SchaeferFactorization_pi13bO_Q]
    exact Finsupp.single_eq_same
  obtain ⟨z', b', hz'0, hb'0, hz'a, hb'a, hz'b, hb'b, hpres'⟩ :=
    BSD_presentation_avoiding_Q rfl hϖb
      BSD_SchaeferPi13bO_not_mem_pi13aO_Q hwb hz0 hb0 hz𝔓 hb𝔓 hpres
  -- second presentation: from the 13b unit representation, descended at 13a
  have hv0b : BSD_valuationFrac_Q (BSD_contractToL_Q BSD_place13bA_Q) w
      = 0 := by
    rw [BSD_place13bA_contract_Q]; exact hwb
  obtain ⟨z₂, b₂, hz₂0, hb₂0, hz₂C, hb₂C, hpres₂⟩ :=
    BSD_exists_unitRep_Q BSD_place13bA_Q w hv0b
  have hz₂𝔓 : z₂ ∉ Ideal.span {BSD_SchaeferPi13bO_Q} := by
    rwa [BSD_place13bA_contract_Q] at hz₂C
  have hb₂𝔓 : b₂ ∉ Ideal.span {BSD_SchaeferPi13bO_Q} := by
    rwa [BSD_place13bA_contract_Q] at hb₂C
  have hϖa : factorization (Ideal.span {BSD_SchaeferPi13aO_Q})
      (Ideal.span {BSD_SchaeferPi13aO_Q}) = 1 := by
    rw [BSD_SchaeferFactorization_pi13aO_Q]
    exact Finsupp.single_eq_same
  obtain ⟨z₂', b₂', hz₂'0, hb₂'0, hz₂'b, hb₂'b, hz₂'a, hb₂'a, hpres₂'⟩ :=
    BSD_presentation_avoiding_Q rfl hϖa
      BSD_SchaeferPi13aO_not_mem_pi13bO_Q hwa hz₂0 hb₂0 hz₂𝔓 hb₂𝔓 hpres₂
  -- φ13a(w) and φ13b(w) through the two presentations
  have hpresW : ((w * BSD_pin13aA_Q
        ^ (-(BSD_valuationFrac_Q (BSD_contractToL_Q BSD_place13aA_Q) w))
        : BSD_SchaeferL_Qˣ) : BSD_SchaeferL_Q)
      = (z' : BSD_SchaeferL_Q) / (b' : BSD_SchaeferL_Q) := by
    rw [hv0a]
    simp only [neg_zero, zpow_zero, mul_one]
    exact hpres'
  have hB0a := BSD_legPinA_chi_of_presentation_Q BSD_place13aA_Q
    BSD_pin13aA_Q BSD_pin13aA_valuationFrac_placeA_Q w hz'0 hb'0
    (by rw [BSD_place13aA_contract_Q]; exact hz'a)
    (by rw [BSD_place13aA_contract_Q]; exact hb'a) hpresW
  simp only [BSD_chi_contract_pi13aO_Q] at hB0a
  have hpresW2 : ((w * BSD_pin13bA_Q
        ^ (-(BSD_valuationFrac_Q (BSD_contractToL_Q BSD_place13bA_Q) w))
        : BSD_SchaeferL_Qˣ) : BSD_SchaeferL_Q)
      = (z₂' : BSD_SchaeferL_Q) / (b₂' : BSD_SchaeferL_Q) := by
    rw [hv0b]
    simp only [neg_zero, zpow_zero, mul_one]
    exact hpres₂'
  have hB0b := BSD_legPinA_chi_of_presentation_Q BSD_place13bA_Q
    BSD_pin13bA_Q BSD_pin13bA_valuationFrac_placeA_Q w hz₂'0 hb₂'0
    (by rw [BSD_place13bA_contract_Q]; exact hz₂'b)
    (by rw [BSD_place13bA_contract_Q]; exact hb₂'b) hpresW2
  simp only [BSD_chi_contract_pi13bO_Q] at hB0b
  -- cross-presentation identity at 13b
  have hcross : z' * b₂' = z₂' * b' := by
    apply Subtype.ext
    have h1 : (z' : BSD_SchaeferL_Q) / (b' : BSD_SchaeferL_Q)
        = (z₂' : BSD_SchaeferL_Q) / (b₂' : BSD_SchaeferL_Q) := by
      rw [← hpres', ← hpres₂']
    have hb'L : (b' : BSD_SchaeferL_Q) ≠ 0 :=
      fun h => hb'0 (Subtype.ext h)
    have hb₂'L : (b₂' : BSD_SchaeferL_Q) ≠ 0 :=
      fun h => hb₂'0 (Subtype.ext h)
    have h2 : (z' : BSD_SchaeferL_Q) * (b₂' : BSD_SchaeferL_Q)
        = (z₂' : BSD_SchaeferL_Q) * (b' : BSD_SchaeferL_Q) := by
      rwa [div_eq_div_iff hb'L hb₂'L] at h1
    show (z' : BSD_SchaeferL_Q) * (b₂' : BSD_SchaeferL_Q)
      = (z₂' : BSD_SchaeferL_Q) * (b' : BSD_SchaeferL_Q)
    exact h2
  have hmkz' : Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13bO_Q}) z'
      ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem]; exact hz'b
  have hmkb' : Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13bO_Q}) b'
      ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem]; exact hb'b
  have hmkz₂' : Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13bO_Q}) z₂'
      ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem]; exact hz₂'b
  have hmkb₂' : Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13bO_Q}) b₂'
      ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem]; exact hb₂'b
  have hchi : BSD_chi_Q (Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi13bO_Q}) z')
      + BSD_chi_Q (Ideal.Quotient.mk
        (Ideal.span {BSD_SchaeferPi13bO_Q}) b')
      = BSD_chi_Q (Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi13bO_Q}) z₂')
        + BSD_chi_Q (Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi13bO_Q}) b₂') := by
    have hsum : BSD_chi_Q (Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi13bO_Q}) z')
        + BSD_chi_Q (Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi13bO_Q}) b₂')
        = BSD_chi_Q (Ideal.Quotient.mk
            (Ideal.span {BSD_SchaeferPi13bO_Q}) z₂')
          + BSD_chi_Q (Ideal.Quotient.mk
            (Ideal.span {BSD_SchaeferPi13bO_Q}) b') := by
      have e1 : Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13bO_Q})
            (z' * b₂')
          = Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13bO_Q}) z'
            * Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13bO_Q})
              b₂' := by
        rw [map_mul]
      have e2 : Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13bO_Q})
            (z₂' * b')
          = Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13bO_Q}) z₂'
            * Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13bO_Q})
              b' := by
        rw [map_mul]
      have e3 : Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13bO_Q})
            (z' * b₂')
          = Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi13bO_Q})
            (z₂' * b') := by
        rw [hcross]
      rw [← BSD_chi_mul_Q hmkz' hmkb₂', ← e1, e3, e2,
        BSD_chi_mul_Q hmkz₂' hmkb']
    have key : (BSD_chi_Q (Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi13bO_Q}) z')
        + BSD_chi_Q (Ideal.Quotient.mk
          (Ideal.span {BSD_SchaeferPi13bO_Q}) b'))
        + (BSD_chi_Q (Ideal.Quotient.mk
            (Ideal.span {BSD_SchaeferPi13bO_Q}) z₂')
          + BSD_chi_Q (Ideal.Quotient.mk
            (Ideal.span {BSD_SchaeferPi13bO_Q}) b₂')) = 0 := by
      calc (BSD_chi_Q (Ideal.Quotient.mk
              (Ideal.span {BSD_SchaeferPi13bO_Q}) z')
            + BSD_chi_Q (Ideal.Quotient.mk
              (Ideal.span {BSD_SchaeferPi13bO_Q}) b'))
            + (BSD_chi_Q (Ideal.Quotient.mk
                (Ideal.span {BSD_SchaeferPi13bO_Q}) z₂')
              + BSD_chi_Q (Ideal.Quotient.mk
                (Ideal.span {BSD_SchaeferPi13bO_Q}) b₂'))
          = (BSD_chi_Q (Ideal.Quotient.mk
                (Ideal.span {BSD_SchaeferPi13bO_Q}) z')
              + BSD_chi_Q (Ideal.Quotient.mk
                (Ideal.span {BSD_SchaeferPi13bO_Q}) b₂'))
            + (BSD_chi_Q (Ideal.Quotient.mk
                (Ideal.span {BSD_SchaeferPi13bO_Q}) z₂')
              + BSD_chi_Q (Ideal.Quotient.mk
                (Ideal.span {BSD_SchaeferPi13bO_Q}) b')) := by abel
        _ = (BSD_chi_Q (Ideal.Quotient.mk
                (Ideal.span {BSD_SchaeferPi13bO_Q}) z₂')
              + BSD_chi_Q (Ideal.Quotient.mk
                (Ideal.span {BSD_SchaeferPi13bO_Q}) b'))
            + (BSD_chi_Q (Ideal.Quotient.mk
                (Ideal.span {BSD_SchaeferPi13bO_Q}) z₂')
              + BSD_chi_Q (Ideal.Quotient.mk
                (Ideal.span {BSD_SchaeferPi13bO_Q}) b')) := by rw [hsum]
        _ = 0 := hxx _
    calc BSD_chi_Q (Ideal.Quotient.mk
            (Ideal.span {BSD_SchaeferPi13bO_Q}) z')
          + BSD_chi_Q (Ideal.Quotient.mk
            (Ideal.span {BSD_SchaeferPi13bO_Q}) b')
        = (BSD_chi_Q (Ideal.Quotient.mk
              (Ideal.span {BSD_SchaeferPi13bO_Q}) z')
            + BSD_chi_Q (Ideal.Quotient.mk
              (Ideal.span {BSD_SchaeferPi13bO_Q}) b'))
          + ((BSD_chi_Q (Ideal.Quotient.mk
                (Ideal.span {BSD_SchaeferPi13bO_Q}) z₂')
              + BSD_chi_Q (Ideal.Quotient.mk
                (Ideal.span {BSD_SchaeferPi13bO_Q}) b₂'))
            + (BSD_chi_Q (Ideal.Quotient.mk
                (Ideal.span {BSD_SchaeferPi13bO_Q}) z₂')
              + BSD_chi_Q (Ideal.Quotient.mk
                (Ideal.span {BSD_SchaeferPi13bO_Q}) b₂'))) := by
          rw [hxx, add_zero]
      _ = ((BSD_chi_Q (Ideal.Quotient.mk
                (Ideal.span {BSD_SchaeferPi13bO_Q}) z')
              + BSD_chi_Q (Ideal.Quotient.mk
                (Ideal.span {BSD_SchaeferPi13bO_Q}) b'))
            + (BSD_chi_Q (Ideal.Quotient.mk
                (Ideal.span {BSD_SchaeferPi13bO_Q}) z₂')
              + BSD_chi_Q (Ideal.Quotient.mk
                (Ideal.span {BSD_SchaeferPi13bO_Q}) b₂')))
          + (BSD_chi_Q (Ideal.Quotient.mk
                (Ideal.span {BSD_SchaeferPi13bO_Q}) z₂')
              + BSD_chi_Q (Ideal.Quotient.mk
                (Ideal.span {BSD_SchaeferPi13bO_Q}) b₂')) := by abel
      _ = BSD_chi_Q (Ideal.Quotient.mk
              (Ideal.span {BSD_SchaeferPi13bO_Q}) z₂')
            + BSD_chi_Q (Ideal.Quotient.mk
              (Ideal.span {BSD_SchaeferPi13bO_Q}) b₂') := by
          rw [key, zero_add]
  -- φ13a(emb (NormUnit w)) through the integer-norm presentation
  obtain ⟨u', hu'⟩ : ∃ u' : BSD_SchaeferL_Qˣ,
      u' = Units.map (algebraMap ℚ BSD_SchaeferL_Q)
        (BSD_SchaeferNormUnit_Q w) := ⟨_, rfl⟩
  have hv0' : BSD_valuationFrac_Q (BSD_contractToL_Q BSD_place13aA_Q) u'
      = 0 := by
    rw [hu', BSD_place13aA_contract_Q,
      BSD_valuationFrac_algebraMap_units_thirteenA_Q,
      BSD_padicValRat_normUnit_thirteenA_Q, hwa, hwb, mul_zero, add_zero]
  have hNz'mem := BSD_intCast_norm_not_mem_pi13aO_Q hz'0 hz'a hz'b
  have hNb'mem := BSD_intCast_norm_not_mem_pi13aO_Q hb'0 hb'a hb'b
  have hz''0 : ((Algebra.norm ℤ z' : ℤ) : BSD_SchaeferOL_Q) ≠ 0 := by
    intro h
    exact hNz'mem (by rw [h]; exact Ideal.zero_mem _)
  have hb''0 : ((Algebra.norm ℤ b' : ℤ) : BSD_SchaeferOL_Q) ≠ 0 := by
    intro h
    exact hNb'mem (by rw [h]; exact Ideal.zero_mem _)
  have hcast : ∀ n : ℤ, algebraMap ℚ BSD_SchaeferL_Q (n : ℚ)
      = ((n : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q) := by
    intro n
    have h1 : algebraMap ℚ BSD_SchaeferL_Q (n : ℚ)
        = (n : BSD_SchaeferL_Q) := map_intCast _ _
    have h2 : ((n : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q)
        = (n : BSD_SchaeferL_Q) := by simp
    rw [h1, h2]
  have hpres'' : ((u' : BSD_SchaeferL_Qˣ) : BSD_SchaeferL_Q)
      = (((Algebra.norm ℤ z' : ℤ) : BSD_SchaeferOL_Q)
          : BSD_SchaeferL_Q)
        / (((Algebra.norm ℤ b' : ℤ) : BSD_SchaeferOL_Q)
          : BSD_SchaeferL_Q) := by
    rw [hu']
    have e0 : ((Units.map (algebraMap ℚ BSD_SchaeferL_Q)
          (BSD_SchaeferNormUnit_Q w) : BSD_SchaeferL_Qˣ)
          : BSD_SchaeferL_Q)
        = algebraMap ℚ BSD_SchaeferL_Q
          ((BSD_SchaeferNormUnit_Q w : ℚˣ) : ℚ) :=
      Units.coe_map _ _
    rw [e0, BSD_normUnit_val_divA_Q w hb'0 hpres', map_div₀,
      hcast, hcast]
  have hpresL : ((u' * BSD_pin13aA_Q ^ (-(BSD_valuationFrac_Q
          (BSD_contractToL_Q BSD_place13aA_Q) u')) : BSD_SchaeferL_Qˣ)
        : BSD_SchaeferL_Q)
      = (((Algebra.norm ℤ z' : ℤ) : BSD_SchaeferOL_Q)
          : BSD_SchaeferL_Q)
        / (((Algebra.norm ℤ b' : ℤ) : BSD_SchaeferOL_Q)
          : BSD_SchaeferL_Q) := by
    rw [hv0']
    simp only [neg_zero, zpow_zero, mul_one]
    exact hpres''
  have hB0L := BSD_legPinA_chi_of_presentation_Q BSD_place13aA_Q
    BSD_pin13aA_Q BSD_pin13aA_valuationFrac_placeA_Q u'
    hz''0 hb''0
    (by rw [BSD_place13aA_contract_Q]; exact hNz'mem)
    (by rw [BSD_place13aA_contract_Q]; exact hNb'mem) hpresL
  simp only [BSD_chi_contract_pi13aO_Q] at hB0L
  rw [← hu', hB0L, BSD_chi_mk_intCast_thirteen_Q,
    BSD_chi_norm_thirteen_Q z' hz'a hz'b, BSD_chi_mk_intCast_thirteen_Q,
    BSD_chi_norm_thirteen_Q b' hb'a hb'b, hB0a, hB0b]
  -- goal: (chi_a z' + chi_b z') + (chi_a b' + chi_b b')
  --     = (chi_a z' + chi_a b') + (chi_b z₂' + chi_b b₂')
  -- fold the six residue characters and finish by the char-2 calculus
  set A1 : ZMod 2 := BSD_chi_Q (Ideal.Quotient.mk
    (Ideal.span {BSD_SchaeferPi13aO_Q}) z') with hA1
  set A2 : ZMod 2 := BSD_chi_Q (Ideal.Quotient.mk
    (Ideal.span {BSD_SchaeferPi13aO_Q}) b') with hA2
  set B1 : ZMod 2 := BSD_chi_Q (Ideal.Quotient.mk
    (Ideal.span {BSD_SchaeferPi13bO_Q}) z') with hB1
  set B2 : ZMod 2 := BSD_chi_Q (Ideal.Quotient.mk
    (Ideal.span {BSD_SchaeferPi13bO_Q}) b') with hB2
  set C1 : ZMod 2 := BSD_chi_Q (Ideal.Quotient.mk
    (Ideal.span {BSD_SchaeferPi13bO_Q}) z₂') with hC1
  set C2 : ZMod 2 := BSD_chi_Q (Ideal.Quotient.mk
    (Ideal.span {BSD_SchaeferPi13bO_Q}) b₂') with hC2
  have hchi' : B1 + B2 = C1 + C2 := hchi
  have key : ((A1 + B1) + (A2 + B2)) + ((A1 + A2) + (C1 + C2)) = 0 := by
    have e : ((A1 + B1) + (A2 + B2)) + ((A1 + A2) + (C1 + C2))
        = (A1 + A1) + ((A2 + A2) + ((B1 + B2) + (C1 + C2))) := by abel
    rw [e, hchi']
    simp only [hxx, add_zero, zero_add]
  calc (A1 + B1) + (A2 + B2)
      = ((A1 + B1) + (A2 + B2))
        + (((A1 + A2) + (C1 + C2)) + ((A1 + A2) + (C1 + C2))) := by
        rw [hxx, add_zero]
    _ = (((A1 + B1) + (A2 + B2)) + ((A1 + A2) + (C1 + C2)))
        + ((A1 + A2) + (C1 + C2)) := by abel
    _ = (A1 + A2) + (C1 + C2) := by rw [key, zero_add]


/-! ## Part 6f: assembly at 13 — the headline `BSD_legPinA_normSq_thirteenA_Q` -/

/-- The `𝔭₁₃ₐ`-component of the residue-norm character formula: the
character at `𝔭₁₃ₐ` of `N_{L/ℚ}(x)` (read back in `L`) equals the sum
of the characters of `x` at `𝔭₁₃ₐ` and `𝔭₁₃ᵦ` — both primes above
`13` are unramified, so both contribute with weight `1`.  Proved by
stripping the two valuations: the stripped unit contributes the sum
of its two characters (the unit-presentation lemma at `13`), and the
two prime powers contribute `(γ, δ) ↦ 0` on the norm side against
`(γ, δ) ↦ γ + δ` on each of the two character sides, balancing in
`ZMod 2`. -/
theorem BSD_legPinA_normSq_thirteenA_Q (x : BSD_SchaeferSqClasses_Q) :
    BSD_legPinA_Q BSD_place13aA_Q BSD_pin13aA_Q
        BSD_pin13aA_valuationFrac_placeA_Q
        (BSD_ratClassOf_Q (BSD_SchaeferNormSq_Q x))
      = BSD_legPinA_Q BSD_place13aA_Q BSD_pin13aA_Q
          BSD_pin13aA_valuationFrac_placeA_Q x
        + BSD_legPinA_Q BSD_place13bA_Q BSD_pin13bA_Q
          BSD_pin13bA_valuationFrac_placeA_Q x := by
  classical
  induction x using QuotientGroup.induction_on with
  | H u =>
    show BSD_legPinA_Q BSD_place13aA_Q BSD_pin13aA_Q
        BSD_pin13aA_valuationFrac_placeA_Q
        (BSD_ratClassOf_Q (BSD_SchaeferNormSq_Q
          (BSD_SchaeferClassOf_Q u)))
      = BSD_legPinA_Q BSD_place13aA_Q BSD_pin13aA_Q
          BSD_pin13aA_valuationFrac_placeA_Q (BSD_SchaeferClassOf_Q u)
        + BSD_legPinA_Q BSD_place13bA_Q BSD_pin13bA_Q
          BSD_pin13bA_valuationFrac_placeA_Q (BSD_SchaeferClassOf_Q u)
    rw [BSD_SchaeferNormSq_mk_Q, BSD_ratClassOf_mk_Q]
    set γ : ℤ := BSD_valuationFrac_Q
      (Ideal.span {BSD_SchaeferPi13aO_Q}) u with hγdef
    set δ : ℤ := BSD_valuationFrac_Q
      (Ideal.span {BSD_SchaeferPi13bO_Q}) u with hδdef
    set w : BSD_SchaeferL_Qˣ := u * BSD_SchaeferPi13aUnit_Q ^ (-γ)
      * BSD_SchaeferPi13bUnit_Q ^ (-δ) with hwdef
    have hva_a : BSD_valuationFrac_Q (Ideal.span {BSD_SchaeferPi13aO_Q})
        BSD_SchaeferPi13aUnit_Q = 1 := by
      rw [BSD_valuationFrac_coeUnit_Q (Ideal.span {BSD_SchaeferPi13aO_Q})
        BSD_SchaeferPi13aO_ne_zero_Q BSD_SchaeferPi13aUnit_Q rfl,
        BSD_SchaeferFactorization_pi13aO_Q]
      simp
    have hva_b : BSD_valuationFrac_Q (Ideal.span {BSD_SchaeferPi13bO_Q})
        BSD_SchaeferPi13aUnit_Q = 0 := by
      rw [BSD_valuationFrac_coeUnit_Q (Ideal.span {BSD_SchaeferPi13bO_Q})
        BSD_SchaeferPi13aO_ne_zero_Q BSD_SchaeferPi13aUnit_Q rfl,
        BSD_SchaeferFactorization_pi13aO_Q]
      simp [BSD_span_pi13bO_ne_pi13aO_Q]
    have hvb_a : BSD_valuationFrac_Q (Ideal.span {BSD_SchaeferPi13aO_Q})
        BSD_SchaeferPi13bUnit_Q = 0 := by
      rw [BSD_valuationFrac_coeUnit_Q (Ideal.span {BSD_SchaeferPi13aO_Q})
        BSD_SchaeferPi13bO_ne_zero_Q BSD_SchaeferPi13bUnit_Q rfl,
        BSD_SchaeferFactorization_pi13bO_Q]
      simp [BSD_span_pi13aO_ne_pi13bO_Q]
    have hvb_b : BSD_valuationFrac_Q (Ideal.span {BSD_SchaeferPi13bO_Q})
        BSD_SchaeferPi13bUnit_Q = 1 := by
      rw [BSD_valuationFrac_coeUnit_Q (Ideal.span {BSD_SchaeferPi13bO_Q})
        BSD_SchaeferPi13bO_ne_zero_Q BSD_SchaeferPi13bUnit_Q rfl,
        BSD_SchaeferFactorization_pi13bO_Q]
      simp
    have hwγ : BSD_valuationFrac_Q (Ideal.span {BSD_SchaeferPi13aO_Q}) w
        = 0 := by
      rw [hwdef, BSD_valuationFrac_mul_Q, BSD_valuationFrac_mul_Q,
        BSD_valuationFrac_zpow_Q, BSD_valuationFrac_zpow_Q,
        hva_a, hvb_a]
      simp [hγdef]
    have hwδ : BSD_valuationFrac_Q (Ideal.span {BSD_SchaeferPi13bO_Q}) w
        = 0 := by
      rw [hwdef, BSD_valuationFrac_mul_Q, BSD_valuationFrac_mul_Q,
        BSD_valuationFrac_zpow_Q, BSD_valuationFrac_zpow_Q,
        hva_b, hvb_b]
      simp [hδdef]
    have hunit : BSD_SchaeferPi13aUnit_Q ^ γ * BSD_SchaeferPi13bUnit_Q ^ δ
        * w = u := by
      have e1 : BSD_SchaeferPi13aUnit_Q ^ γ
          * BSD_SchaeferPi13aUnit_Q ^ (-γ) = 1 := by
        rw [← zpow_add]; simp
      have e2 : BSD_SchaeferPi13bUnit_Q ^ δ
          * BSD_SchaeferPi13bUnit_Q ^ (-δ) = 1 := by
        rw [← zpow_add]; simp
      calc BSD_SchaeferPi13aUnit_Q ^ γ * BSD_SchaeferPi13bUnit_Q ^ δ * w
          = (BSD_SchaeferPi13aUnit_Q ^ γ
              * BSD_SchaeferPi13aUnit_Q ^ (-γ))
            * (BSD_SchaeferPi13bUnit_Q ^ δ
              * BSD_SchaeferPi13bUnit_Q ^ (-δ)) * u := by
            rw [hwdef]; ac_rfl
        _ = u := by rw [e1, e2, one_mul, one_mul]
    have hclass : BSD_SchaeferClassOf_Q u
        = BSD_SchaeferClassOf_Q (BSD_SchaeferPi13aUnit_Q ^ γ)
          * BSD_SchaeferClassOf_Q (BSD_SchaeferPi13bUnit_Q ^ δ)
          * BSD_SchaeferClassOf_Q w := by
      rw [← hunit, BSD_classOf_mulA_Q, BSD_classOf_mulA_Q]
    set qp13 : ℚˣ := Units.mk0 (13 : ℚ) (by norm_num) with hqp13
    set qm169 : ℚˣ := Units.mk0 (-169 : ℚ) (by norm_num) with hqm169
    have hN13a : BSD_SchaeferNormUnit_Q BSD_SchaeferPi13aUnit_Q
        = qp13 := by
      apply Units.ext
      show ((BSD_SchaeferNormUnit_Q BSD_SchaeferPi13aUnit_Q : ℚˣ) : ℚ)
        = ((qp13 : ℚˣ) : ℚ)
      rw [BSD_SchaeferNormUnit_pi13a_Q]
      rfl
    have hN13b : BSD_SchaeferNormUnit_Q BSD_SchaeferPi13bUnit_Q
        = qm169 := by
      apply Units.ext
      show ((BSD_SchaeferNormUnit_Q BSD_SchaeferPi13bUnit_Q : ℚˣ) : ℚ)
        = ((qm169 : ℚˣ) : ℚ)
      rw [BSD_SchaeferNormUnit_pi13b_Q]
      rfl
    have hNu : BSD_SchaeferNormUnit_Q u
        = qp13 ^ γ * qm169 ^ δ * BSD_SchaeferNormUnit_Q w := by
      rw [← hunit, map_mul, map_mul, map_zpow, map_zpow, hN13a, hN13b]
    have hemb13 : Units.map (algebraMap ℚ BSD_SchaeferL_Q) qp13
        = (-1 : BSD_SchaeferL_Qˣ) * BSD_SchaeferPi13aUnit_Q
          * BSD_SchaeferPi13bUnit_Q := by
      apply Units.ext
      have e1 : ((Units.map (algebraMap ℚ BSD_SchaeferL_Q) qp13
            : BSD_SchaeferL_Qˣ) : BSD_SchaeferL_Q)
          = algebraMap ℚ BSD_SchaeferL_Q ((qp13 : ℚˣ) : ℚ) :=
        Units.coe_map _ _
      have e2 : algebraMap ℚ BSD_SchaeferL_Q ((qp13 : ℚˣ) : ℚ)
          = (13 : BSD_SchaeferL_Q) := by
        have hc : ((qp13 : ℚˣ) : ℚ) = 13 := rfl
        rw [hc]; simp
      have e3 : (((-1 : BSD_SchaeferL_Qˣ) * BSD_SchaeferPi13aUnit_Q
            * BSD_SchaeferPi13bUnit_Q : BSD_SchaeferL_Qˣ)
            : BSD_SchaeferL_Q)
          = (-1) * BSD_SchaeferPi13a_Q * BSD_SchaeferPi13b_Q := by
        simp [BSD_SchaeferPi13aUnit_Q, BSD_SchaeferPi13bUnit_Q,
          BSD_SchaeferUnitOf_Q]
      rw [e1, e2, e3]
      linear_combination BSD_pi13a_mul_pi13b_Q
    have hemb169 : Units.map (algebraMap ℚ BSD_SchaeferL_Q) qm169
        = (-1 : BSD_SchaeferL_Qˣ) * BSD_SchaeferPi13aUnit_Q ^ 2
          * BSD_SchaeferPi13bUnit_Q ^ 2 := by
      apply Units.ext
      have e1 : ((Units.map (algebraMap ℚ BSD_SchaeferL_Q) qm169
            : BSD_SchaeferL_Qˣ) : BSD_SchaeferL_Q)
          = algebraMap ℚ BSD_SchaeferL_Q ((qm169 : ℚˣ) : ℚ) :=
        Units.coe_map _ _
      have e2 : algebraMap ℚ BSD_SchaeferL_Q ((qm169 : ℚˣ) : ℚ)
          = (-169 : BSD_SchaeferL_Q) := by
        have hc : ((qm169 : ℚˣ) : ℚ) = -169 := rfl
        rw [hc]; simp
      have e3 : (((-1 : BSD_SchaeferL_Qˣ) * BSD_SchaeferPi13aUnit_Q ^ 2
            * BSD_SchaeferPi13bUnit_Q ^ 2 : BSD_SchaeferL_Qˣ)
            : BSD_SchaeferL_Q)
          = (-1) * BSD_SchaeferPi13a_Q ^ 2
            * BSD_SchaeferPi13b_Q ^ 2 := by
        simp [BSD_SchaeferPi13aUnit_Q, BSD_SchaeferPi13bUnit_Q,
          BSD_SchaeferUnitOf_Q]
      have hsq : BSD_SchaeferPi13a_Q ^ 2 * BSD_SchaeferPi13b_Q ^ 2
          = 169 := by
        rw [← mul_pow, BSD_pi13a_mul_pi13b_Q]; norm_num
      rw [e1, e2, e3]
      linear_combination hsq
    have hcast2 : (((2 : ℕ) : ℤ) : ZMod 2) = 0 := by decide
    have hφ13 : BSD_legPinA_Q BSD_place13aA_Q BSD_pin13aA_Q
          BSD_pin13aA_valuationFrac_placeA_Q
          (BSD_SchaeferClassOf_Q
            (Units.map (algebraMap ℚ BSD_SchaeferL_Q) qp13)) = 0 := by
      rw [hemb13, BSD_classOf_mulA_Q, BSD_classOf_mulA_Q,
        BSD_legPinA_add_Q, BSD_legPinA_add_Q,
        BSD_legPinA_thirteenA_neg_one_Q, BSD_legPinA_thirteenA_pi13a_Q,
        BSD_legPinA_thirteenA_pi13b_Q]
      decide
    have hφ169 : BSD_legPinA_Q BSD_place13aA_Q BSD_pin13aA_Q
          BSD_pin13aA_valuationFrac_placeA_Q
          (BSD_SchaeferClassOf_Q
            (Units.map (algebraMap ℚ BSD_SchaeferL_Q) qm169)) = 0 := by
      rw [hemb169, BSD_classOf_mulA_Q, BSD_classOf_mulA_Q,
        BSD_legPinA_add_Q, BSD_legPinA_add_Q,
        BSD_legPinA_thirteenA_neg_one_Q]
      have h2a : BSD_SchaeferPi13aUnit_Q ^ (2 : ℕ)
          = BSD_SchaeferPi13aUnit_Q ^ ((2 : ℕ) : ℤ) :=
        (zpow_natCast _ _).symm
      have h2b : BSD_SchaeferPi13bUnit_Q ^ (2 : ℕ)
          = BSD_SchaeferPi13bUnit_Q ^ ((2 : ℕ) : ℤ) :=
        (zpow_natCast _ _).symm
      rw [h2a, BSD_legPinA_classOf_zpow_Q, h2b,
        BSD_legPinA_classOf_zpow_Q, hcast2, zero_mul, zero_mul,
        add_zero, add_zero]
    have hLHS : BSD_legPinA_Q BSD_place13aA_Q BSD_pin13aA_Q
          BSD_pin13aA_valuationFrac_placeA_Q
          (BSD_SchaeferClassOf_Q (Units.map (algebraMap ℚ
            BSD_SchaeferL_Q) (BSD_SchaeferNormUnit_Q u)))
        = BSD_legPinA_Q BSD_place13aA_Q BSD_pin13aA_Q
            BSD_pin13aA_valuationFrac_placeA_Q
            (BSD_SchaeferClassOf_Q w)
          + BSD_legPinA_Q BSD_place13bA_Q BSD_pin13bA_Q
            BSD_pin13bA_valuationFrac_placeA_Q
            (BSD_SchaeferClassOf_Q w) := by
      rw [hNu, map_mul, map_mul, map_zpow, map_zpow,
        BSD_classOf_mulA_Q, BSD_classOf_mulA_Q, BSD_legPinA_add_Q,
        BSD_legPinA_add_Q, BSD_legPinA_classOf_zpow_Q,
        BSD_legPinA_classOf_zpow_Q, hφ13, hφ169,
        BSD_legPinA_normUnit_thirteenA_Q w hwγ hwδ, mul_zero, mul_zero,
        zero_add, zero_add]
    have hRHS : BSD_legPinA_Q BSD_place13aA_Q BSD_pin13aA_Q
          BSD_pin13aA_valuationFrac_placeA_Q (BSD_SchaeferClassOf_Q u)
        + BSD_legPinA_Q BSD_place13bA_Q BSD_pin13bA_Q
          BSD_pin13bA_valuationFrac_placeA_Q (BSD_SchaeferClassOf_Q u)
        = BSD_legPinA_Q BSD_place13aA_Q BSD_pin13aA_Q
            BSD_pin13aA_valuationFrac_placeA_Q
            (BSD_SchaeferClassOf_Q w)
          + BSD_legPinA_Q BSD_place13bA_Q BSD_pin13bA_Q
            BSD_pin13bA_valuationFrac_placeA_Q
            (BSD_SchaeferClassOf_Q w) := by
      rw [hclass, BSD_legPinA_add_Q, BSD_legPinA_add_Q,
        BSD_legPinA_add_Q, BSD_legPinA_add_Q,
        BSD_legPinA_classOf_zpow_Q, BSD_legPinA_classOf_zpow_Q,
        BSD_legPinA_classOf_zpow_Q, BSD_legPinA_classOf_zpow_Q,
        BSD_legPinA_thirteenA_pi13a_Q, BSD_legPinA_thirteenA_pi13b_Q,
        BSD_legPinA_thirteenB_pi13a_Q, BSD_legPinA_thirteenB_pi13b_Q,
        mul_one, mul_one]
      have hxx : ∀ x : ZMod 2, x + x = 0 := by decide
      set A : ZMod 2 := BSD_legPinA_Q BSD_place13aA_Q BSD_pin13aA_Q
        BSD_pin13aA_valuationFrac_placeA_Q (BSD_SchaeferClassOf_Q w)
        with hA
      set B : ZMod 2 := BSD_legPinA_Q BSD_place13bA_Q BSD_pin13bA_Q
        BSD_pin13bA_valuationFrac_placeA_Q (BSD_SchaeferClassOf_Q w)
        with hB
      have key : ((γ + δ + A) + (γ + δ + B)) + (A + B) = 0 := by
        calc ((γ + δ + A) + (γ + δ + B)) + (A + B)
            = ((γ + γ) + (δ + δ)) + ((A + A) + (B + B)) := by abel
          _ = 0 := by simp only [hxx, add_zero, zero_add]
      calc (γ + δ + A) + (γ + δ + B)
          = ((γ + δ + A) + (γ + δ + B)) + ((A + B) + (A + B)) := by
            rw [hxx, add_zero]
        _ = (((γ + δ + A) + (γ + δ + B)) + (A + B)) + (A + B) := by abel
        _ = A + B := by rw [key, zero_add]
    exact hLHS.trans hRHS.symm


end Towers.BSD
