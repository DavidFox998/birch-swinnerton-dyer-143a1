import Towers.BSD.BSD_SchaeferSUnitGen
import Towers.BSD.BSD_SchaeferSpan
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace Towers.BSD

/-! # (γ-norm): the norm equations on coordinates

For a coordinate vector `e : Fin 7 → ZMod 2` whose
class `P e` has descended norm `1` — in particular for
the coordinates of `Φ c`, `c : BSD_H1_contQ`, since
`Φ c ∈ ker N` (landed) — the landed norm formula
`N(W0 e) = (-1)^(e0+e1+e3+e6) · 2^e2 · 11^(e3+e4)
· 13^e5 · 169^e6` is a square in `ℚˣ`, so every prime
exponent is even and the sign is positive:

* `e 2 = 0` (the 2-exponent),
* `e 5 = 0` (the 13-exponent, mod the `169^e6` part),
* `e 3 = e 4` (the 11-exponent),
* `e 0 + e 1 + e 3 + e 6 = 0` (the sign).

These are four of the inputs of the (γ) transport;
the remaining ones are the local statements at
`𝔭₁₁ₐ` (`e 3 = 0`), at `𝔭₁₃ₐ` (`e 1 = 0`), and the
parity outside `S`. Model-internal. No finiteness /
Sel² = 0 / Ш[2] = 0 claim. -/

/-- The coordinate class `P e` is the class of the
    `W0` unit. -/
theorem BSD_gammaNorm_P_eq_Q (e : Fin 7 → ZMod 2) :
    BSD_SchaeferP_Q e
      = BSD_SchaeferClassOf_Q (BSD_SchaeferW0Unit_Q e) := by
  have hmk : ∀ u : BSD_SchaeferL_Qˣ,
      BSD_SchaeferClassOf_Q u
        = QuotientGroup.mk' BSD_SchaeferSqSub_Q u :=
    fun u => rfl
  show BSD_SchaeferP_Q e = BSD_SchaeferClassOf_Q
    (∏ i, BSD_SchaeferU_Q i ^ (e i).val)
  rw [BSD_SchaeferP_Q]
  simp only [hmk]
  rw [map_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  exact (map_pow _ _ _).symm

/-- The `p`-adic valuation of a square in `ℚ` is
    even. -/
theorem BSD_gammaNorm_even_padicValRat_Q (p : ℕ)
    [Fact (Nat.Prime p)] (w : ℚ) (hw : w ≠ 0) :
    Even (padicValRat p (w * w)) := by
  rw [padicValRat.mul hw hw]
  exact ⟨padicValRat p w, by ring⟩

/-- `padicValRat` splits over the norm formula's
    five factors (bases in cast form). -/
theorem BSD_gammaNorm_padic_split_Q (p : ℕ)
    [Fact (Nat.Prime p)] (s a b c d : ℕ) :
    padicValRat p ((-1 : ℚ) ^ s
        * (((2 : ℕ) : ℚ) ^ a * ((11 : ℕ) : ℚ) ^ b
          * ((13 : ℕ) : ℚ) ^ c * ((169 : ℕ) : ℚ) ^ d))
      = padicValRat p ((-1 : ℚ) ^ s)
        + padicValRat p (((2 : ℕ) : ℚ) ^ a)
        + padicValRat p (((11 : ℕ) : ℚ) ^ b)
        + padicValRat p (((13 : ℕ) : ℚ) ^ c)
        + padicValRat p (((169 : ℕ) : ℚ) ^ d) := by
  have h1 : ((-1 : ℚ) ^ s) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2 : ((2 : ℕ) : ℚ) ^ a ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  have h11 : ((11 : ℕ) : ℚ) ^ b ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  have h13 : ((13 : ℕ) : ℚ) ^ c ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  have h169 : ((169 : ℕ) : ℚ) ^ d ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  rw [padicValRat.mul h1 (mul_ne_zero
      (mul_ne_zero (mul_ne_zero h2 h11) h13) h169),
    padicValRat.mul (mul_ne_zero (mul_ne_zero h2 h11)
      h13) h169,
    padicValRat.mul (mul_ne_zero h2 h11) h13,
    padicValRat.mul h2 h11]
  ring

/-- The sign factor has valuation `0` at every prime. -/
theorem BSD_gammaNorm_padic_sign_Q (p : ℕ)
    [Fact (Nat.Prime p)] (s : ℕ) :
    padicValRat p ((-1 : ℚ) ^ s) = 0 := by
  rw [padicValRat.pow,
    show (-1 : ℚ) = -(1 : ℚ) by norm_num,
    padicValRat.neg, padicValRat.one, mul_zero]

/-- A power of a rational of valuation `0` has
    valuation `0`. -/
theorem BSD_gammaNorm_padic_pow_of_eq_zero_Q {p : ℕ}
    [Fact (Nat.Prime p)] (q : ℚ)
    (h : padicValRat p q = 0) (k : ℕ) :
    padicValRat p (q ^ k) = 0 := by
  rw [padicValRat.pow, h, mul_zero]

/-- Valuation of a prime at a coprime rational
    integer is `0`. -/
theorem BSD_gammaNorm_padic_of_ne_Q {p q : ℕ}
    [Fact (Nat.Prime p)] (h : ¬ p ∣ q) :
    padicValRat p (q : ℚ) = 0 := by
  rw [padicValRat.of_nat,
    multiplicity_eq_zero_of_not_dvd h]
  exact Nat.cast_zero

/-- Valuation of a prime power at its own prime. -/
theorem BSD_gammaNorm_padic_self_pow_Q (p : ℕ)
    [Fact (Nat.Prime p)] (hp : 1 < p) (k : ℕ) :
    padicValRat p ((p : ℚ) ^ k) = (k : ℤ) := by
  rw [padicValRat.pow, padicValRat.self hp]
  simp

/-- Valuation of `169 = 13²` at `13`. -/
theorem BSD_gammaNorm_padic_169_at_13_Q (d : ℕ) :
    padicValRat 13 (((169 : ℕ) : ℚ) ^ d) = 2 * (d : ℤ) := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  rw [show ((169 : ℕ) : ℚ) = ((13 : ℕ) : ℚ) ^ (2 : ℕ)
      by norm_num,
    ← pow_mul,
    BSD_gammaNorm_padic_self_pow_Q 13 (by norm_num)]
  simp

/-- **(γ-norm).** The four norm equations on the
    coordinates of a class of descended norm `1`. -/
theorem BSD_gammaNorm_coords_Q (e : Fin 7 → ZMod 2)
    (h : BSD_SchaeferNormSq_Q (BSD_SchaeferP_Q e) = 1) :
    e 2 = 0 ∧ e 5 = 0 ∧ e 3 = e 4
      ∧ e 0 + e 1 + e 3 + e 6 = 0 := by
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  rw [BSD_gammaNorm_P_eq_Q, BSD_SchaeferNormSq_mk_Q,
    QuotientGroup.eq_one_iff,
    BSD_SchaeferSqSubRat_mem_Q] at h
  obtain ⟨v, hv⟩ := h
  have hv0 : (v : ℚ) ≠ 0 := Units.ne_zero v
  have hq : (BSD_SchaeferNormUnit_Q
        (BSD_SchaeferW0Unit_Q e) : ℚ)
      = (v : ℚ) * (v : ℚ) := by
    rw [← Units.val_mul]
    exact (congrArg Units.val hv).symm
  rw [BSD_normUnit_W0Unit_Q] at hq
  have hpos : (0 : ℚ) < (v : ℚ) * (v : ℚ) :=
    mul_self_pos.mpr hv0
  have hM : (0 : ℚ) < (2 : ℚ) ^ (e 2).val
      * 11 ^ ((e 3).val + (e 4).val) * 13 ^ (e 5).val
      * 169 ^ (e 6).val := by positivity
  -- the sign is positive: the sign exponent is even
  have hsign : Even ((e 0).val + (e 1).val + (e 3).val
      + (e 6).val) := by
    rcases Nat.even_or_odd _ with hs' | hs'
    · exact hs'
    · exfalso
      rw [hs'.neg_one_pow] at hq
      simp only [neg_mul, one_mul] at hq
      linarith
  -- the norm formula with bases in cast form
  have hq' : (v : ℚ) * (v : ℚ)
      = (-1 : ℚ) ^ ((e 0).val + (e 1).val + (e 3).val
          + (e 6).val)
        * (((2 : ℕ) : ℚ) ^ (e 2).val
          * ((11 : ℕ) : ℚ) ^ ((e 3).val + (e 4).val)
          * ((13 : ℕ) : ℚ) ^ (e 5).val
          * ((169 : ℕ) : ℚ) ^ (e 6).val) := by
    rw [← hq]
    push_cast
    ring
  -- the valuations of `v * v` at 2, 11, 13
  have hval2 : padicValRat 2 ((v : ℚ) * (v : ℚ))
      = ((e 2).val : ℤ) := by
    rw [hq', BSD_gammaNorm_padic_split_Q,
      BSD_gammaNorm_padic_sign_Q,
      BSD_gammaNorm_padic_pow_of_eq_zero_Q _
        (BSD_gammaNorm_padic_of_ne_Q (p := 2) (q := 11)
          (by norm_num)),
      BSD_gammaNorm_padic_pow_of_eq_zero_Q _
        (BSD_gammaNorm_padic_of_ne_Q (p := 2) (q := 13)
          (by norm_num)),
      BSD_gammaNorm_padic_pow_of_eq_zero_Q _
        (BSD_gammaNorm_padic_of_ne_Q (p := 2) (q := 169)
          (by norm_num)),
      BSD_gammaNorm_padic_self_pow_Q 2 (by norm_num)]
    simp
  have hval13 : padicValRat 13 ((v : ℚ) * (v : ℚ))
      = ((e 5).val : ℤ) + 2 * ((e 6).val : ℤ) := by
    rw [hq', BSD_gammaNorm_padic_split_Q,
      BSD_gammaNorm_padic_sign_Q,
      BSD_gammaNorm_padic_pow_of_eq_zero_Q _
        (BSD_gammaNorm_padic_of_ne_Q (p := 13) (q := 2)
          (by norm_num)),
      BSD_gammaNorm_padic_pow_of_eq_zero_Q _
        (BSD_gammaNorm_padic_of_ne_Q (p := 13) (q := 11)
          (by norm_num)),
      BSD_gammaNorm_padic_169_at_13_Q,
      BSD_gammaNorm_padic_self_pow_Q 13 (by norm_num)]
    simp
  have hval11 : padicValRat 11 ((v : ℚ) * (v : ℚ))
      = (((e 3).val + (e 4).val : ℕ) : ℤ) := by
    rw [hq', BSD_gammaNorm_padic_split_Q,
      BSD_gammaNorm_padic_sign_Q,
      BSD_gammaNorm_padic_pow_of_eq_zero_Q _
        (BSD_gammaNorm_padic_of_ne_Q (p := 11) (q := 2)
          (by norm_num)),
      BSD_gammaNorm_padic_pow_of_eq_zero_Q _
        (BSD_gammaNorm_padic_of_ne_Q (p := 11) (q := 13)
          (by norm_num)),
      BSD_gammaNorm_padic_pow_of_eq_zero_Q _
        (BSD_gammaNorm_padic_of_ne_Q (p := 11) (q := 169)
          (by norm_num)),
      BSD_gammaNorm_padic_self_pow_Q 11 (by norm_num)]
    simp
  have he2 : Even ((e 2).val : ℤ) := hval2 ▸
    BSD_gammaNorm_even_padicValRat_Q 2 (v : ℚ) hv0
  have he13 : Even (((e 5).val : ℤ)
      + 2 * ((e 6).val : ℤ)) := hval13 ▸
    BSD_gammaNorm_even_padicValRat_Q 13 (v : ℚ) hv0
  have he11 : Even (((e 3).val + (e 4).val : ℕ) : ℤ) :=
    hval11 ▸ BSD_gammaNorm_even_padicValRat_Q 11
      (v : ℚ) hv0
  -- descend to the coordinates
  have ha0 : (e 2).val = 0 := by
    have hlt : (e 2).val < 2 := ZMod.val_lt (e 2)
    obtain ⟨k, hk⟩ := he2
    omega
  have hc0 : (e 5).val = 0 := by
    have hlt : (e 5).val < 2 := ZMod.val_lt (e 5)
    have hev : Even ((e 5).val + 2 * (e 6).val) := by
      have h13' : Even (((e 5).val + 2 * (e 6).val
          : ℕ) : ℤ) := by
        push_cast
        exact he13
      exact (Int.even_natCast _).mp h13'
    obtain ⟨k, hk⟩ := hev
    omega
  have h34 : (e 3).val = (e 4).val := by
    have h3 : (e 3).val < 2 := ZMod.val_lt (e 3)
    have h4 : (e 4).val < 2 := ZMod.val_lt (e 4)
    obtain ⟨k, hk⟩ := he11
    rw [Nat.cast_add] at hk
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h2' : ((e 2).val : ZMod 2) = e 2 :=
      ZMod.natCast_zmod_val _
    rw [← h2', ha0]
    exact Nat.cast_zero
  · have h5' : ((e 5).val : ZMod 2) = e 5 :=
      ZMod.natCast_zmod_val _
    rw [← h5', hc0]
    exact Nat.cast_zero
  · have h3' : ((e 3).val : ZMod 2) = e 3 :=
      ZMod.natCast_zmod_val _
    have h4' : ((e 4).val : ZMod 2) = e 4 :=
      ZMod.natCast_zmod_val _
    rw [← h3', ← h4', h34]
  · -- the sign equation, by the landed cast pattern
    have hcast : ((e 0 + e 1 + e 3 + e 6 : ZMod 2))
        = (((e 0).val + (e 1).val + (e 3).val
          + (e 6).val : ℕ) : ZMod 2) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add,
        ZMod.natCast_val, ZMod.natCast_val,
        ZMod.natCast_val, ZMod.natCast_val,
        ZMod.cast_id, ZMod.cast_id, ZMod.cast_id,
        ZMod.cast_id]
    obtain ⟨k, hk⟩ := hsign
    rw [hcast, hk, Nat.cast_add]
    exact CharTwo.add_self_eq_zero _

end Towers.BSD
