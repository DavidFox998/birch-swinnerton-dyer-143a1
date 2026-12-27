import Towers.BSD.BSD_SchaeferBplusBetaCriteria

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

end Towers.BSD
