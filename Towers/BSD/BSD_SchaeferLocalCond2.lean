/-
# BSD Schaefer local conditions at `2` (B-C1c2)

Formalize tree, pin v4.36.0. Model-internal.

The rows at `v = 2` of the descent certificate (masks `4, 2, 56,
83`), derived. At the prime `𝔭₂` above `2` (ramification index `3`,
residue field `F₂`) the residue-square test of the odd primes is
replaced by `𝔭₂`-adic digits: a `𝔭₂`-unit `u` is expanded by
successive division by `π₂ = 1 − ε`,

  `u = 1 + a₁π₂ + a₂π₂² + ⋯ + a₆π₂⁶ + π₂⁷ · (tail)`,   `aᵢ ∈ {0, 1}`,

and the three rows at `2` are the explicit digit functionals

  `Δ₂(u) = a₁`,
  `Δ₈₃(u) = a₁ + a₃ + a₁a₂`,
  `Δ₅₆(u) = a₅ + a₆ + a₁a₂ + a₁a₅ + a₂a₃ + a₂a₄`,

each a group homomorphism on `𝔭₂`-units (the digit recursion under
multiplication is proved from the presentation normalisation; the
carries are the integers `⌊c₁/2⌋`, `⌊c₂/2⌋`, `⌊c₃/2⌋` of the Cauchy
digit sums). The headline: the four rows at `2` hold of `e` iff
`W0 e` has valuation `0` at `𝔭₂` and the three detectors vanish on
the unit part of `W0 e` at `𝔭₂`.

Digit tables, detector formulas and presentations were computed by
exact arithmetic (PARI `bnfinit` via cypari2, plus exact rational
arithmetic) and every entry is re-proved in Lean below from exact
identities in `L` (banked at `landing-B-C1c2/`).

Honesty lines: model-internal, continuous part, global classes.
B-I1 OPEN, including the identification of the span-cut algebra
Selmer with the full S-unit Selmer group. (KLG)/(GEN₂) OPEN both
directions; bypassed. No h(L) = 1 statement in any form.
The identification of the certificate's local rows with the local
Kummer images is the certificate's computed data (its point
witnesses), exactly as the certificate itself records; what is
proved here is that the rows are the stated valuation-parity and
digit functionals on coordinates.
-/

import Towers.BSD.BSD_SchaeferLocalCondI
import Mathlib.Tactic.NormNum.Prime

namespace Towers.BSD

open Polynomial

/-! ## Cast API for `𝓞_L → L` -/

theorem BSD_SchaeferCoe_add_Q (x y : BSD_SchaeferOL_Q) :
    ((x + y : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q)
      = (x : BSD_SchaeferL_Q) + (y : BSD_SchaeferL_Q) := rfl

theorem BSD_SchaeferCoe_mul_Q (x y : BSD_SchaeferOL_Q) :
    ((x * y : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q)
      = (x : BSD_SchaeferL_Q) * (y : BSD_SchaeferL_Q) := rfl

theorem BSD_SchaeferCoe_sub_Q (x y : BSD_SchaeferOL_Q) :
    ((x - y : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q)
      = (x : BSD_SchaeferL_Q) - (y : BSD_SchaeferL_Q) := rfl

theorem BSD_SchaeferCoe_neg_Q (x : BSD_SchaeferOL_Q) :
    ((-x : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q)
      = -(x : BSD_SchaeferL_Q) := rfl

theorem BSD_SchaeferCoe_one_Q :
    ((1 : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q) = 1 := rfl

theorem BSD_SchaeferCoe_natCast_Q (n : ℕ) :
    ((n : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q)
      = (n : BSD_SchaeferL_Q) := rfl

theorem BSD_SchaeferCoe_intCast_Q (n : ℤ) :
    ((n : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q)
      = (n : BSD_SchaeferL_Q) := rfl

theorem BSD_SchaeferCoe_pow_Q (x : BSD_SchaeferOL_Q) (n : ℕ) :
    ((x ^ n : BSD_SchaeferOL_Q) : BSD_SchaeferL_Q)
      = (x : BSD_SchaeferL_Q) ^ n := by
  induction n with
  | zero => simp [BSD_SchaeferCoe_one_Q]
  | succ k ih => rw [pow_succ, BSD_SchaeferCoe_mul_Q, ih, pow_succ]

theorem BSD_SchaeferPi2O_coe_Q :
    (BSD_SchaeferPi2O_Q : BSD_SchaeferL_Q) = BSD_SchaeferPi2_Q := rfl

theorem BSD_SchaeferPi2O_coe_ne_zero_Q :
    (BSD_SchaeferPi2O_Q : BSD_SchaeferL_Q) ≠ 0 :=
  fun h => BSD_SchaeferPi2O_ne_zero_Q (Subtype.ext h)

/-! ## The residue map at `𝔭₂` -/

/-- The residue field at `𝔭₂` is `ZMod 2`. -/
noncomputable def BSD_SchaeferResidueEquiv2_Q :
    ZMod 2 ≃+*
      (BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi2O_Q}) := by
  haveI : Finite
      (BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi2O_Q}) :=
    (Nat.card_pos_iff.mp (by
      rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
        BSD_SchaeferPi2O_absNorm_Q]; norm_num)).2
  haveI : Fintype
      (BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi2O_Q}) :=
    Fintype.ofFinite _
  have hcard : Fintype.card
      (BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi2O_Q}) = 2 := by
    rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply,
      ← Ideal.absNorm_apply, BSD_SchaeferPi2O_absNorm_Q]
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  haveI : CharP (BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi2O_Q})
      2 := charP_of_card_eq_prime hcard
  exact ZMod.ringEquiv _ hcard

theorem BSD_SchaeferResidueEquiv2_cast_Q (n : ℕ) :
    BSD_SchaeferResidueEquiv2_Q (n : ZMod 2)
      = (n : BSD_SchaeferOL_Q ⧸ Ideal.span {BSD_SchaeferPi2O_Q}) := by
  induction n with
  | zero => rw [Nat.cast_zero, map_zero, Nat.cast_zero]
  | succ n ih =>
    rw [Nat.cast_succ, map_add, ih, map_one, Nat.cast_succ]

/-- The residue map at `𝔭₂`, as a ring homomorphism. -/
noncomputable def BSD_SchaeferRes2Hom_Q :
    BSD_SchaeferOL_Q →+* ZMod 2 :=
  (BSD_SchaeferResidueEquiv2_Q.symm.toRingHom).comp
    (Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi2O_Q}))

/-- The residue of `z` at `𝔭₂`, as a `ZMod 2` value. -/
noncomputable def BSD_SchaeferRes2_Q (z : BSD_SchaeferOL_Q) : ZMod 2 :=
  BSD_SchaeferRes2Hom_Q z

theorem BSD_SchaeferRes2_apply_Q (z : BSD_SchaeferOL_Q) :
    BSD_SchaeferRes2_Q z
      = BSD_SchaeferResidueEquiv2_Q.symm
          (Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi2O_Q}) z) :=
  rfl

theorem BSD_SchaeferRes2_pi2O_Q :
    BSD_SchaeferRes2_Q BSD_SchaeferPi2O_Q = 0 := by
  rw [BSD_SchaeferRes2_apply_Q,
    Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self _)]
  exact map_zero _

theorem BSD_SchaeferRes2_natCast_Q (n : ℕ) :
    BSD_SchaeferRes2_Q (n : BSD_SchaeferOL_Q) = (n : ZMod 2) := by
  rw [BSD_SchaeferRes2_apply_Q, map_natCast,
    ← BSD_SchaeferResidueEquiv2_cast_Q]
  exact RingEquiv.symm_apply_apply _ _

theorem BSD_SchaeferRes2_eq_iff_Q (z : BSD_SchaeferOL_Q) (A : ZMod 2) :
    BSD_SchaeferRes2_Q z = A ↔
      ∃ w : BSD_SchaeferOL_Q, z = (A.val : BSD_SchaeferOL_Q)
        + BSD_SchaeferPi2O_Q * w := by
  constructor
  · intro h
    have hmk : Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi2O_Q}) z
        = Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi2O_Q})
            (A.val : BSD_SchaeferOL_Q) := by
      have h2 : Ideal.Quotient.mk (Ideal.span {BSD_SchaeferPi2O_Q}) z
          = BSD_SchaeferResidueEquiv2_Q A := by
        rw [← h, BSD_SchaeferRes2_apply_Q,
          RingEquiv.apply_symm_apply]
      rw [h2, map_natCast, ← BSD_SchaeferResidueEquiv2_cast_Q,
        ZMod.natCast_zmod_val]
    have hmem : z - (A.val : BSD_SchaeferOL_Q)
        ∈ Ideal.span {BSD_SchaeferPi2O_Q} :=
      (Ideal.Quotient.eq).mp hmk
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨w, hw⟩ := hmem
    exact ⟨w, by linear_combination hw⟩
  · rintro ⟨w, rfl⟩
    have : BSD_SchaeferRes2_Q
        ((A.val : BSD_SchaeferOL_Q) + BSD_SchaeferPi2O_Q * w)
        = BSD_SchaeferRes2_Q (A.val : BSD_SchaeferOL_Q)
          + BSD_SchaeferRes2_Q BSD_SchaeferPi2O_Q
            * BSD_SchaeferRes2_Q w := by
      simp [BSD_SchaeferRes2_Q, map_add, map_mul]
    rw [this, BSD_SchaeferRes2_pi2O_Q, BSD_SchaeferRes2_natCast_Q,
      ZMod.natCast_zmod_val]
    simp

/-! ## The two exact identities at `𝔭₂` -/

/-- `π₂ = 1 − ε` in `L`. -/
theorem BSD_SchaeferPi2_eq_one_sub_eps_Q :
    BSD_SchaeferPi2_Q = 1 - BSD_SchaeferEps_Q := by
  simp only [BSD_SchaeferPi2_Q, BSD_SchaeferEps_Q, BSD_SchaeferElt_Q,
    map_div₀, map_neg, map_one, map_ofNat]
  ring

/-- `π₂ = 1 − ε` in `𝓞_L`. -/
theorem BSD_SchaeferPi2O_eq_Q :
    BSD_SchaeferPi2O_Q = 1 - BSD_SchaeferEpsO_Q := by
  apply Subtype.ext
  show BSD_SchaeferPi2_Q = 1 - BSD_SchaeferEps_Q
  exact BSD_SchaeferPi2_eq_one_sub_eps_Q

/-- `2 = −ε π₂³` in `L`. -/
theorem BSD_SchaeferTwo_eq_Q : (2 : BSD_SchaeferL_Q)
    = -BSD_SchaeferEps_Q * BSD_SchaeferPi2_Q ^ 3 := by
  rw [BSD_SchaeferPi2_eq_one_sub_eps_Q]
  linear_combination (2 - BSD_SchaeferEps_Q)
    * BSD_SchaeferEps_minpoly_Q

/-- `2 = −ε π₂³` in `𝓞_L`. -/
theorem BSD_SchaeferTwo_O_eq_Q : (2 : BSD_SchaeferOL_Q)
    = -BSD_SchaeferEpsO_Q * BSD_SchaeferPi2O_Q ^ 3 := by
  apply Subtype.ext
  show (2 : BSD_SchaeferL_Q)
    = -BSD_SchaeferEps_Q * BSD_SchaeferPi2_Q ^ 3
  exact BSD_SchaeferTwo_eq_Q

/-! ## `𝔭₂`-adic digits by successive division -/

open Classical in
/-- The first tail: the chosen `z₁` with `u = 1 + π₂ z₁` in `L`
    (`0` if `u ≢ 1 (mod 𝔭₂)`). -/
noncomputable def BSD_SchaeferTail1_Q (u : BSD_SchaeferOL_Q) :
    BSD_SchaeferOL_Q :=
  if h : ∃ z : BSD_SchaeferOL_Q, (z : BSD_SchaeferL_Q)
      = ((u : BSD_SchaeferL_Q) - 1)
        / (BSD_SchaeferPi2O_Q : BSD_SchaeferL_Q)
  then Classical.choose h else 0

/-- The first `𝔭₂`-adic digit of `u`: the residue of the first
    tail. -/
noncomputable def BSD_SchaeferDigit1_Q (u : BSD_SchaeferOL_Q) :
    ZMod 2 :=
  BSD_SchaeferRes2_Q (BSD_SchaeferTail1_Q u)

open Classical in
noncomputable def BSD_SchaeferTail2_Q (u : BSD_SchaeferOL_Q) :
    BSD_SchaeferOL_Q :=
  if h : ∃ z : BSD_SchaeferOL_Q, (z : BSD_SchaeferL_Q)
      = ((BSD_SchaeferTail1_Q u : BSD_SchaeferL_Q)
          - (BSD_SchaeferDigit1_Q u).val)
        / (BSD_SchaeferPi2O_Q : BSD_SchaeferL_Q)
  then Classical.choose h else 0

noncomputable def BSD_SchaeferDigit2_Q (u : BSD_SchaeferOL_Q) :
    ZMod 2 :=
  BSD_SchaeferRes2_Q (BSD_SchaeferTail2_Q u)

open Classical in
noncomputable def BSD_SchaeferTail3_Q (u : BSD_SchaeferOL_Q) :
    BSD_SchaeferOL_Q :=
  if h : ∃ z : BSD_SchaeferOL_Q, (z : BSD_SchaeferL_Q)
      = ((BSD_SchaeferTail2_Q u : BSD_SchaeferL_Q)
          - (BSD_SchaeferDigit2_Q u).val)
        / (BSD_SchaeferPi2O_Q : BSD_SchaeferL_Q)
  then Classical.choose h else 0

noncomputable def BSD_SchaeferDigit3_Q (u : BSD_SchaeferOL_Q) :
    ZMod 2 :=
  BSD_SchaeferRes2_Q (BSD_SchaeferTail3_Q u)

open Classical in
noncomputable def BSD_SchaeferTail4_Q (u : BSD_SchaeferOL_Q) :
    BSD_SchaeferOL_Q :=
  if h : ∃ z : BSD_SchaeferOL_Q, (z : BSD_SchaeferL_Q)
      = ((BSD_SchaeferTail3_Q u : BSD_SchaeferL_Q)
          - (BSD_SchaeferDigit3_Q u).val)
        / (BSD_SchaeferPi2O_Q : BSD_SchaeferL_Q)
  then Classical.choose h else 0

noncomputable def BSD_SchaeferDigit4_Q (u : BSD_SchaeferOL_Q) :
    ZMod 2 :=
  BSD_SchaeferRes2_Q (BSD_SchaeferTail4_Q u)

open Classical in
noncomputable def BSD_SchaeferTail5_Q (u : BSD_SchaeferOL_Q) :
    BSD_SchaeferOL_Q :=
  if h : ∃ z : BSD_SchaeferOL_Q, (z : BSD_SchaeferL_Q)
      = ((BSD_SchaeferTail4_Q u : BSD_SchaeferL_Q)
          - (BSD_SchaeferDigit4_Q u).val)
        / (BSD_SchaeferPi2O_Q : BSD_SchaeferL_Q)
  then Classical.choose h else 0

noncomputable def BSD_SchaeferDigit5_Q (u : BSD_SchaeferOL_Q) :
    ZMod 2 :=
  BSD_SchaeferRes2_Q (BSD_SchaeferTail5_Q u)

open Classical in
noncomputable def BSD_SchaeferTail6_Q (u : BSD_SchaeferOL_Q) :
    BSD_SchaeferOL_Q :=
  if h : ∃ z : BSD_SchaeferOL_Q, (z : BSD_SchaeferL_Q)
      = ((BSD_SchaeferTail5_Q u : BSD_SchaeferL_Q)
          - (BSD_SchaeferDigit5_Q u).val)
        / (BSD_SchaeferPi2O_Q : BSD_SchaeferL_Q)
  then Classical.choose h else 0

noncomputable def BSD_SchaeferDigit6_Q (u : BSD_SchaeferOL_Q) :
    ZMod 2 :=
  BSD_SchaeferRes2_Q (BSD_SchaeferTail6_Q u)

open Classical in
noncomputable def BSD_SchaeferTail7_Q (u : BSD_SchaeferOL_Q) :
    BSD_SchaeferOL_Q :=
  if h : ∃ z : BSD_SchaeferOL_Q, (z : BSD_SchaeferL_Q)
      = ((BSD_SchaeferTail6_Q u : BSD_SchaeferL_Q)
          - (BSD_SchaeferDigit6_Q u).val)
        / (BSD_SchaeferPi2O_Q : BSD_SchaeferL_Q)
  then Classical.choose h else 0

open Classical in
/-- The chosen tail for a quotient value `w` is the (unique)
    integral representative. -/
theorem BSD_SchaeferTail_spec_Q {w : BSD_SchaeferL_Q}
    {z : BSD_SchaeferOL_Q} (h : (z : BSD_SchaeferL_Q) = w) :
    (if h' : ∃ z' : BSD_SchaeferOL_Q, (z' : BSD_SchaeferL_Q) = w
     then Classical.choose h' else 0) = z := by
  rw [dif_pos ⟨z, h⟩]
  have hsp := Classical.choose_spec (⟨z, h⟩ :
    ∃ z' : BSD_SchaeferOL_Q, (z' : BSD_SchaeferL_Q) = w)
  exact Subtype.ext (hsp.trans h.symm)

/-- The chain lemma: an explicit chain of integral tails with
    residues `A₁, …, A₆` computes the digits of `u`. -/
theorem BSD_SchaeferDigits_chain_Q (u : BSD_SchaeferOL_Q)
    (Z1 Z2 Z3 Z4 Z5 Z6 Z7 : BSD_SchaeferOL_Q)
    (A1 A2 A3 A4 A5 A6 : ZMod 2)
    (h0 : u = 1 + BSD_SchaeferPi2O_Q * Z1)
    (h1 : Z1 = (A1.val : BSD_SchaeferOL_Q)
      + BSD_SchaeferPi2O_Q * Z2)
    (h2 : Z2 = (A2.val : BSD_SchaeferOL_Q)
      + BSD_SchaeferPi2O_Q * Z3)
    (h3 : Z3 = (A3.val : BSD_SchaeferOL_Q)
      + BSD_SchaeferPi2O_Q * Z4)
    (h4 : Z4 = (A4.val : BSD_SchaeferOL_Q)
      + BSD_SchaeferPi2O_Q * Z5)
    (h5 : Z5 = (A5.val : BSD_SchaeferOL_Q)
      + BSD_SchaeferPi2O_Q * Z6)
    (h6 : Z6 = (A6.val : BSD_SchaeferOL_Q)
      + BSD_SchaeferPi2O_Q * Z7) :
    BSD_SchaeferDigit1_Q u = A1 ∧ BSD_SchaeferTail1_Q u = Z1
    ∧ BSD_SchaeferDigit2_Q u = A2 ∧ BSD_SchaeferTail2_Q u = Z2
    ∧ BSD_SchaeferDigit3_Q u = A3 ∧ BSD_SchaeferTail3_Q u = Z3
    ∧ BSD_SchaeferDigit4_Q u = A4 ∧ BSD_SchaeferTail4_Q u = Z4
    ∧ BSD_SchaeferDigit5_Q u = A5 ∧ BSD_SchaeferTail5_Q u = Z5
    ∧ BSD_SchaeferDigit6_Q u = A6 ∧ BSD_SchaeferTail6_Q u = Z6
    ∧ BSD_SchaeferTail7_Q u = Z7 := by
  have hπL : (BSD_SchaeferPi2O_Q : BSD_SchaeferL_Q) ≠ 0 :=
    BSD_SchaeferPi2O_coe_ne_zero_Q
  have step : ∀ (Z Z' : BSD_SchaeferOL_Q) (A : ZMod 2),
      Z = (A.val : BSD_SchaeferOL_Q) + BSD_SchaeferPi2O_Q * Z' →
      (Z' : BSD_SchaeferL_Q) = ((Z : BSD_SchaeferL_Q) - (A.val))
        / (BSD_SchaeferPi2O_Q : BSD_SchaeferL_Q) := by
    intro Z Z' A hZ
    rw [eq_div_iff hπL]
    have hZ' : (Z : BSD_SchaeferL_Q) = (A.val : BSD_SchaeferL_Q)
        + (BSD_SchaeferPi2O_Q : BSD_SchaeferL_Q)
          * (Z' : BSD_SchaeferL_Q) := by
      have h := congrArg (fun x : BSD_SchaeferOL_Q =>
        (x : BSD_SchaeferL_Q)) hZ
      simpa only [BSD_SchaeferCoe_add_Q, BSD_SchaeferCoe_mul_Q,
        BSD_SchaeferCoe_natCast_Q] using h
    rw [hZ']; ring
  have hZ1 : (Z1 : BSD_SchaeferL_Q)
      = ((u : BSD_SchaeferL_Q) - 1)
        / (BSD_SchaeferPi2O_Q : BSD_SchaeferL_Q) := by
    rw [eq_div_iff hπL]
    have h0' : (u : BSD_SchaeferL_Q) = 1
        + (BSD_SchaeferPi2O_Q : BSD_SchaeferL_Q)
          * (Z1 : BSD_SchaeferL_Q) := by
      have h := congrArg (fun x : BSD_SchaeferOL_Q =>
        (x : BSD_SchaeferL_Q)) h0
      simpa only [BSD_SchaeferCoe_add_Q, BSD_SchaeferCoe_mul_Q,
        BSD_SchaeferCoe_one_Q] using h
    rw [h0']; ring
  have ht1 : BSD_SchaeferTail1_Q u = Z1 :=
    BSD_SchaeferTail_spec_Q hZ1
  have hd1 : BSD_SchaeferDigit1_Q u = A1 := by
    show BSD_SchaeferRes2_Q (BSD_SchaeferTail1_Q u) = A1
    rw [ht1]
    exact (BSD_SchaeferRes2_eq_iff_Q Z1 A1).mpr ⟨Z2, h1⟩
  have hZ2 : (Z2 : BSD_SchaeferL_Q)
      = ((BSD_SchaeferTail1_Q u : BSD_SchaeferL_Q)
          - (BSD_SchaeferDigit1_Q u).val)
        / (BSD_SchaeferPi2O_Q : BSD_SchaeferL_Q) := by
    rw [ht1, hd1]; exact step Z1 Z2 A1 h1
  have ht2 : BSD_SchaeferTail2_Q u = Z2 :=
    BSD_SchaeferTail_spec_Q hZ2
  have hd2 : BSD_SchaeferDigit2_Q u = A2 := by
    show BSD_SchaeferRes2_Q (BSD_SchaeferTail2_Q u) = A2
    rw [ht2]
    exact (BSD_SchaeferRes2_eq_iff_Q Z2 A2).mpr ⟨Z3, h2⟩
  have hZ3 : (Z3 : BSD_SchaeferL_Q)
      = ((BSD_SchaeferTail2_Q u : BSD_SchaeferL_Q)
          - (BSD_SchaeferDigit2_Q u).val)
        / (BSD_SchaeferPi2O_Q : BSD_SchaeferL_Q) := by
    rw [ht2, hd2]; exact step Z2 Z3 A2 h2
  have ht3 : BSD_SchaeferTail3_Q u = Z3 :=
    BSD_SchaeferTail_spec_Q hZ3
  have hd3 : BSD_SchaeferDigit3_Q u = A3 := by
    show BSD_SchaeferRes2_Q (BSD_SchaeferTail3_Q u) = A3
    rw [ht3]
    exact (BSD_SchaeferRes2_eq_iff_Q Z3 A3).mpr ⟨Z4, h3⟩
  have hZ4 : (Z4 : BSD_SchaeferL_Q)
      = ((BSD_SchaeferTail3_Q u : BSD_SchaeferL_Q)
          - (BSD_SchaeferDigit3_Q u).val)
        / (BSD_SchaeferPi2O_Q : BSD_SchaeferL_Q) := by
    rw [ht3, hd3]; exact step Z3 Z4 A3 h3
  have ht4 : BSD_SchaeferTail4_Q u = Z4 :=
    BSD_SchaeferTail_spec_Q hZ4
  have hd4 : BSD_SchaeferDigit4_Q u = A4 := by
    show BSD_SchaeferRes2_Q (BSD_SchaeferTail4_Q u) = A4
    rw [ht4]
    exact (BSD_SchaeferRes2_eq_iff_Q Z4 A4).mpr ⟨Z5, h4⟩
  have hZ5 : (Z5 : BSD_SchaeferL_Q)
      = ((BSD_SchaeferTail4_Q u : BSD_SchaeferL_Q)
          - (BSD_SchaeferDigit4_Q u).val)
        / (BSD_SchaeferPi2O_Q : BSD_SchaeferL_Q) := by
    rw [ht4, hd4]; exact step Z4 Z5 A4 h4
  have ht5 : BSD_SchaeferTail5_Q u = Z5 :=
    BSD_SchaeferTail_spec_Q hZ5
  have hd5 : BSD_SchaeferDigit5_Q u = A5 := by
    show BSD_SchaeferRes2_Q (BSD_SchaeferTail5_Q u) = A5
    rw [ht5]
    exact (BSD_SchaeferRes2_eq_iff_Q Z5 A5).mpr ⟨Z6, h5⟩
  have hZ6 : (Z6 : BSD_SchaeferL_Q)
      = ((BSD_SchaeferTail5_Q u : BSD_SchaeferL_Q)
          - (BSD_SchaeferDigit5_Q u).val)
        / (BSD_SchaeferPi2O_Q : BSD_SchaeferL_Q) := by
    rw [ht5, hd5]; exact step Z5 Z6 A5 h5
  have ht6 : BSD_SchaeferTail6_Q u = Z6 :=
    BSD_SchaeferTail_spec_Q hZ6
  have hd6 : BSD_SchaeferDigit6_Q u = A6 := by
    show BSD_SchaeferRes2_Q (BSD_SchaeferTail6_Q u) = A6
    rw [ht6]
    exact (BSD_SchaeferRes2_eq_iff_Q Z6 A6).mpr ⟨Z7, h6⟩
  have hZ7 : (Z7 : BSD_SchaeferL_Q)
      = ((BSD_SchaeferTail6_Q u : BSD_SchaeferL_Q)
          - (BSD_SchaeferDigit6_Q u).val)
        / (BSD_SchaeferPi2O_Q : BSD_SchaeferL_Q) := by
    rw [ht6, hd6]; exact step Z6 Z7 A6 h6
  have ht7 : BSD_SchaeferTail7_Q u = Z7 :=
    BSD_SchaeferTail_spec_Q hZ7
  exact ⟨hd1, ht1, hd2, ht2, hd3, ht3, hd4, ht4, hd5, ht5, hd6,
    ht6, ht7⟩

/-! ## Presentation normalisation -/

/-- The first normalised tail of a presentation
    `1 + c₁π₂ + ⋯ + c₆π₂⁶ + π₂⁷ T`. -/
noncomputable def BSD_SchaeferNormZ1_Q (c1 c2 c3 c4 c5 c6 : ℤ)
    (T : BSD_SchaeferOL_Q) : BSD_SchaeferOL_Q :=
  (c1 : BSD_SchaeferOL_Q)
    + (c2 : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q
    + (c3 : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 2
    + (c4 : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 3
    + (c5 : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 4
    + (c6 : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 5
    + BSD_SchaeferPi2O_Q ^ 6 * T

noncomputable def BSD_SchaeferNormZ2_Q (c1 c2 c3 c4 c5 c6 : ℤ)
    (T : BSD_SchaeferOL_Q) : BSD_SchaeferOL_Q :=
  (c2 : BSD_SchaeferOL_Q)
    + (c3 : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q
    + (c4 : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 2
    + (c5 : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 3
    + (c6 : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 4
    + BSD_SchaeferPi2O_Q ^ 5 * T
    - ((c1 / 2 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferEpsO_Q
      * BSD_SchaeferPi2O_Q ^ 2

noncomputable def BSD_SchaeferNormZ3_Q (c1 c2 c3 c4 c5 c6 : ℤ)
    (T : BSD_SchaeferOL_Q) : BSD_SchaeferOL_Q :=
  (c3 : BSD_SchaeferOL_Q)
    + (c4 : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q
    + (c5 : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 2
    + (c6 : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 3
    + BSD_SchaeferPi2O_Q ^ 4 * T
    - ((c1 / 2 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferEpsO_Q
      * BSD_SchaeferPi2O_Q
    - ((c2 / 2 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferEpsO_Q
      * BSD_SchaeferPi2O_Q ^ 2

noncomputable def BSD_SchaeferNormZ4_Q (c1 c2 c3 c4 c5 c6 : ℤ)
    (T : BSD_SchaeferOL_Q) : BSD_SchaeferOL_Q :=
  (c4 : BSD_SchaeferOL_Q)
    + (c5 : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q
    + (c6 : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 2
    + BSD_SchaeferPi2O_Q ^ 3 * T
    - ((c1 / 2 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferEpsO_Q
    - ((c2 / 2 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferEpsO_Q
      * BSD_SchaeferPi2O_Q
    - ((c3 / 2 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferEpsO_Q
      * BSD_SchaeferPi2O_Q ^ 2

noncomputable def BSD_SchaeferNormZ5_Q (c1 c2 c3 c4 c5 c6 : ℤ)
    (T : BSD_SchaeferOL_Q) : BSD_SchaeferOL_Q :=
  ((c5 : BSD_SchaeferOL_Q)
      + ((c1 / 2 : ℤ) : BSD_SchaeferOL_Q))
    + (c6 : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q
    + BSD_SchaeferPi2O_Q ^ 2 * T
    - ((c2 / 2 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferEpsO_Q
    - ((c3 / 2 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferEpsO_Q
      * BSD_SchaeferPi2O_Q
    - (((c4 - c1 / 2) / 2 : ℤ) : BSD_SchaeferOL_Q)
      * BSD_SchaeferEpsO_Q * BSD_SchaeferPi2O_Q ^ 2

noncomputable def BSD_SchaeferNormZ6_Q (c1 c2 c3 c4 c5 c6 : ℤ)
    (T : BSD_SchaeferOL_Q) : BSD_SchaeferOL_Q :=
  ((c6 : BSD_SchaeferOL_Q)
      + ((c2 / 2 : ℤ) : BSD_SchaeferOL_Q))
    + BSD_SchaeferPi2O_Q * T
    - ((c3 / 2 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferEpsO_Q
    - (((c4 - c1 / 2) / 2 : ℤ) : BSD_SchaeferOL_Q)
      * BSD_SchaeferEpsO_Q * BSD_SchaeferPi2O_Q
    - (((c5 + c1 / 2 - c2 / 2) / 2 : ℤ) : BSD_SchaeferOL_Q)
      * BSD_SchaeferEpsO_Q * BSD_SchaeferPi2O_Q ^ 2

noncomputable def BSD_SchaeferNormZ7_Q (c1 c2 c3 c4 c5 c6 : ℤ)
    (T : BSD_SchaeferOL_Q) : BSD_SchaeferOL_Q :=
  T + ((c3 / 2 : ℤ) : BSD_SchaeferOL_Q)
    - (((c4 - c1 / 2) / 2 : ℤ) : BSD_SchaeferOL_Q)
      * BSD_SchaeferEpsO_Q
    - (((c5 + c1 / 2 - c2 / 2) / 2 : ℤ) : BSD_SchaeferOL_Q)
      * BSD_SchaeferEpsO_Q * BSD_SchaeferPi2O_Q
    - (((c6 + c2 / 2 - c3 / 2) / 2 : ℤ) : BSD_SchaeferOL_Q)
      * BSD_SchaeferEpsO_Q * BSD_SchaeferPi2O_Q ^ 2

/-- Every integer is its residue mod `2` plus twice its half. -/
theorem BSD_SchaeferVal_add_two_mul_Q (x : ℤ) :
    (x : BSD_SchaeferOL_Q)
      = ((x : ZMod 2).val : BSD_SchaeferOL_Q)
        + 2 * ((x / 2 : ℤ) : BSD_SchaeferOL_Q) := by
  have hℤ : x = ((x : ZMod 2).val : ℤ) + 2 * (x / 2) := by
    rw [ZMod.val_intCast]; omega
  have hcast : ((x : ZMod 2).val : BSD_SchaeferOL_Q)
      = (((x : ZMod 2).val : ℤ) : BSD_SchaeferOL_Q) :=
    (Int.cast_natCast _).symm
  rw [hcast]
  exact_mod_cast hℤ

/-- **Presentation normalisation.** If
    `u = 1 + c₁π₂ + c₂π₂² + ⋯ + c₆π₂⁶ + π₂⁷ T` in `𝓞_L`, the
    `𝔭₂`-adic digits of `u` are `c₁, c₂, c₃ (mod 2)` and
    `c₄ − ⌊c₁/2⌋`, `c₅ + ⌊c₁/2⌋ − ⌊c₂/2⌋`,
    `c₆ + ⌊c₂/2⌋ − ⌊c₃/2⌋ (mod 2)`: the carries come from
    `2 = −ε π₂³` and `ε = 1 − π₂` moving through the tail chain. -/
theorem BSD_SchaeferDigits_of_presentation_Q (u : BSD_SchaeferOL_Q)
    (c1 c2 c3 c4 c5 c6 : ℤ) (T : BSD_SchaeferOL_Q)
    (hu : u = 1 + (c1 : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q
      + (c2 : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 2
      + (c3 : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 3
      + (c4 : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 4
      + (c5 : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 5
      + (c6 : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 6
      + BSD_SchaeferPi2O_Q ^ 7 * T) :
    BSD_SchaeferDigit1_Q u = (c1 : ZMod 2)
    ∧ BSD_SchaeferDigit2_Q u = (c2 : ZMod 2)
    ∧ BSD_SchaeferDigit3_Q u = (c3 : ZMod 2)
    ∧ BSD_SchaeferDigit4_Q u = ((c4 - c1 / 2 : ℤ) : ZMod 2)
    ∧ BSD_SchaeferDigit5_Q u = ((c5 + c1 / 2 - c2 / 2 : ℤ) : ZMod 2)
    ∧ BSD_SchaeferDigit6_Q u
      = ((c6 + c2 / 2 - c3 / 2 : ℤ) : ZMod 2) := by
  have h0 : u = 1 + BSD_SchaeferPi2O_Q
      * BSD_SchaeferNormZ1_Q c1 c2 c3 c4 c5 c6 T := by
    rw [hu]; simp only [BSD_SchaeferNormZ1_Q]; ring
  have h1 : BSD_SchaeferNormZ1_Q c1 c2 c3 c4 c5 c6 T
      = ((c1 : ZMod 2).val : BSD_SchaeferOL_Q)
        + BSD_SchaeferPi2O_Q
          * BSD_SchaeferNormZ2_Q c1 c2 c3 c4 c5 c6 T := by
    simp only [BSD_SchaeferNormZ1_Q, BSD_SchaeferNormZ2_Q]
    linear_combination BSD_SchaeferVal_add_two_mul_Q c1
      + ((c1 / 2 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferTwo_O_eq_Q
  have h2 : BSD_SchaeferNormZ2_Q c1 c2 c3 c4 c5 c6 T
      = ((c2 : ZMod 2).val : BSD_SchaeferOL_Q)
        + BSD_SchaeferPi2O_Q
          * BSD_SchaeferNormZ3_Q c1 c2 c3 c4 c5 c6 T := by
    simp only [BSD_SchaeferNormZ2_Q, BSD_SchaeferNormZ3_Q]
    linear_combination BSD_SchaeferVal_add_two_mul_Q c2
      + ((c2 / 2 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferTwo_O_eq_Q
  have h3 : BSD_SchaeferNormZ3_Q c1 c2 c3 c4 c5 c6 T
      = ((c3 : ZMod 2).val : BSD_SchaeferOL_Q)
        + BSD_SchaeferPi2O_Q
          * BSD_SchaeferNormZ4_Q c1 c2 c3 c4 c5 c6 T := by
    simp only [BSD_SchaeferNormZ3_Q, BSD_SchaeferNormZ4_Q]
    linear_combination BSD_SchaeferVal_add_two_mul_Q c3
      + ((c3 / 2 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferTwo_O_eq_Q
  have h4 : BSD_SchaeferNormZ4_Q c1 c2 c3 c4 c5 c6 T
      = (((c4 - c1 / 2 : ℤ) : ZMod 2).val : BSD_SchaeferOL_Q)
        + BSD_SchaeferPi2O_Q
          * BSD_SchaeferNormZ5_Q c1 c2 c3 c4 c5 c6 T := by
    simp only [BSD_SchaeferNormZ4_Q, BSD_SchaeferNormZ5_Q]
    linear_combination
      BSD_SchaeferVal_add_two_mul_Q (c4 - c1 / 2)
      + (((c4 - c1 / 2) / 2 : ℤ) : BSD_SchaeferOL_Q)
        * BSD_SchaeferTwo_O_eq_Q
      - ((c1 / 2 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_eq_Q
      - (Int.cast_sub c4 (c1 / 2) :
          ((c4 - c1 / 2 : ℤ) : BSD_SchaeferOL_Q)
            = (c4 : BSD_SchaeferOL_Q)
              - ((c1 / 2 : ℤ) : BSD_SchaeferOL_Q))
  have h5 : BSD_SchaeferNormZ5_Q c1 c2 c3 c4 c5 c6 T
      = (((c5 + c1 / 2 - c2 / 2 : ℤ) : ZMod 2).val
          : BSD_SchaeferOL_Q)
        + BSD_SchaeferPi2O_Q
          * BSD_SchaeferNormZ6_Q c1 c2 c3 c4 c5 c6 T := by
    simp only [BSD_SchaeferNormZ5_Q, BSD_SchaeferNormZ6_Q]
    linear_combination
      BSD_SchaeferVal_add_two_mul_Q (c5 + c1 / 2 - c2 / 2)
      + (((c5 + c1 / 2 - c2 / 2) / 2 : ℤ) : BSD_SchaeferOL_Q)
        * BSD_SchaeferTwo_O_eq_Q
      - ((c2 / 2 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_eq_Q
      - (Int.cast_sub (c5 + c1 / 2) (c2 / 2) :
          ((c5 + c1 / 2 - c2 / 2 : ℤ) : BSD_SchaeferOL_Q)
            = ((c5 + c1 / 2 : ℤ) : BSD_SchaeferOL_Q)
              - ((c2 / 2 : ℤ) : BSD_SchaeferOL_Q))
      - (Int.cast_add c5 (c1 / 2) :
          ((c5 + c1 / 2 : ℤ) : BSD_SchaeferOL_Q)
            = (c5 : BSD_SchaeferOL_Q)
              + ((c1 / 2 : ℤ) : BSD_SchaeferOL_Q))
  have h6 : BSD_SchaeferNormZ6_Q c1 c2 c3 c4 c5 c6 T
      = (((c6 + c2 / 2 - c3 / 2 : ℤ) : ZMod 2).val
          : BSD_SchaeferOL_Q)
        + BSD_SchaeferPi2O_Q
          * BSD_SchaeferNormZ7_Q c1 c2 c3 c4 c5 c6 T := by
    simp only [BSD_SchaeferNormZ6_Q, BSD_SchaeferNormZ7_Q]
    linear_combination
      BSD_SchaeferVal_add_two_mul_Q (c6 + c2 / 2 - c3 / 2)
      + (((c6 + c2 / 2 - c3 / 2) / 2 : ℤ) : BSD_SchaeferOL_Q)
        * BSD_SchaeferTwo_O_eq_Q
      - ((c3 / 2 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_eq_Q
      - (Int.cast_sub (c6 + c2 / 2) (c3 / 2) :
          ((c6 + c2 / 2 - c3 / 2 : ℤ) : BSD_SchaeferOL_Q)
            = ((c6 + c2 / 2 : ℤ) : BSD_SchaeferOL_Q)
              - ((c3 / 2 : ℤ) : BSD_SchaeferOL_Q))
      - (Int.cast_add c6 (c2 / 2) :
          ((c6 + c2 / 2 : ℤ) : BSD_SchaeferOL_Q)
            = (c6 : BSD_SchaeferOL_Q)
              + ((c2 / 2 : ℤ) : BSD_SchaeferOL_Q))
  obtain ⟨hd1, -, hd2, -, hd3, -, hd4, -, hd5, -, hd6, -⟩ :=
    BSD_SchaeferDigits_chain_Q u
      (BSD_SchaeferNormZ1_Q c1 c2 c3 c4 c5 c6 T)
      (BSD_SchaeferNormZ2_Q c1 c2 c3 c4 c5 c6 T)
      (BSD_SchaeferNormZ3_Q c1 c2 c3 c4 c5 c6 T)
      (BSD_SchaeferNormZ4_Q c1 c2 c3 c4 c5 c6 T)
      (BSD_SchaeferNormZ5_Q c1 c2 c3 c4 c5 c6 T)
      (BSD_SchaeferNormZ6_Q c1 c2 c3 c4 c5 c6 T)
      (BSD_SchaeferNormZ7_Q c1 c2 c3 c4 c5 c6 T)
      (c1 : ZMod 2) (c2 : ZMod 2) (c3 : ZMod 2)
      ((c4 - c1 / 2 : ℤ) : ZMod 2)
      ((c5 + c1 / 2 - c2 / 2 : ℤ) : ZMod 2)
      ((c6 + c2 / 2 - c3 / 2 : ℤ) : ZMod 2)
      h0 h1 h2 h3 h4 h5 h6
  exact ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩

/-! ## Telescoping for `𝔭₂`-units -/

/-- The telescoped expansion of a `𝔭₂`-unit: its digits and its
    seventh tail rebuild it. -/
theorem BSD_SchaeferTelescope_Q (u : BSD_SchaeferOL_Q)
    (hu : u ∉ Ideal.span {BSD_SchaeferPi2O_Q}) :
    u = 1 + ((BSD_SchaeferDigit1_Q u).val : BSD_SchaeferOL_Q)
          * BSD_SchaeferPi2O_Q
      + ((BSD_SchaeferDigit2_Q u).val : BSD_SchaeferOL_Q)
          * BSD_SchaeferPi2O_Q ^ 2
      + ((BSD_SchaeferDigit3_Q u).val : BSD_SchaeferOL_Q)
          * BSD_SchaeferPi2O_Q ^ 3
      + ((BSD_SchaeferDigit4_Q u).val : BSD_SchaeferOL_Q)
          * BSD_SchaeferPi2O_Q ^ 4
      + ((BSD_SchaeferDigit5_Q u).val : BSD_SchaeferOL_Q)
          * BSD_SchaeferPi2O_Q ^ 5
      + ((BSD_SchaeferDigit6_Q u).val : BSD_SchaeferOL_Q)
          * BSD_SchaeferPi2O_Q ^ 6
      + BSD_SchaeferPi2O_Q ^ 7 * BSD_SchaeferTail7_Q u := by
  have hval1 : ((1 : ZMod 2).val : BSD_SchaeferOL_Q) = 1 := by
    have h1 : (1 : ZMod 2).val = 1 := rfl
    rw [h1]; exact Nat.cast_one
  have hres : BSD_SchaeferRes2_Q u = 1 := by
    have hne : BSD_SchaeferRes2_Q u ≠ 0 := by
      intro h0
      obtain ⟨w, hw⟩ := (BSD_SchaeferRes2_eq_iff_Q u 0).mp h0
      simp only [ZMod.val_zero, Nat.cast_zero, zero_add] at hw
      exact hu (hw ▸ Ideal.mem_span_singleton.mpr
        (dvd_mul_right _ _))
    have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h01 (BSD_SchaeferRes2_Q u) with h | h
    · exact absurd h hne
    · exact h
  obtain ⟨w, hw⟩ := (BSD_SchaeferRes2_eq_iff_Q u 1).mp hres
  rw [hval1] at hw
  have ht1 : BSD_SchaeferTail1_Q u = w := by
    apply BSD_SchaeferTail_spec_Q
    rw [eq_div_iff BSD_SchaeferPi2O_coe_ne_zero_Q]
    have hw' : (u : BSD_SchaeferL_Q) = 1
        + (BSD_SchaeferPi2O_Q : BSD_SchaeferL_Q)
          * (w : BSD_SchaeferL_Q) := by
      have h := congrArg (fun x : BSD_SchaeferOL_Q =>
        (x : BSD_SchaeferL_Q)) hw
      simpa only [BSD_SchaeferCoe_add_Q, BSD_SchaeferCoe_mul_Q,
        BSD_SchaeferCoe_one_Q] using h
    rw [hw']; ring
  have g0 : u = 1 + BSD_SchaeferPi2O_Q * BSD_SchaeferTail1_Q u := by
    rw [ht1]; exact hw
  have succ : ∀ (t : BSD_SchaeferOL_Q) (a : ZMod 2)
      (w : BSD_SchaeferOL_Q),
      t = (a.val : BSD_SchaeferOL_Q) + BSD_SchaeferPi2O_Q * w →
      (w : BSD_SchaeferL_Q) = ((t : BSD_SchaeferL_Q) - (a.val))
        / (BSD_SchaeferPi2O_Q : BSD_SchaeferL_Q) := by
    intro t a w ht
    rw [eq_div_iff BSD_SchaeferPi2O_coe_ne_zero_Q]
    have ht' : (t : BSD_SchaeferL_Q) = (a.val : BSD_SchaeferL_Q)
        + (BSD_SchaeferPi2O_Q : BSD_SchaeferL_Q)
          * (w : BSD_SchaeferL_Q) := by
      have h := congrArg (fun x : BSD_SchaeferOL_Q =>
        (x : BSD_SchaeferL_Q)) ht
      simpa only [BSD_SchaeferCoe_add_Q, BSD_SchaeferCoe_mul_Q,
        BSD_SchaeferCoe_natCast_Q] using h
    rw [ht']; ring
  have g1 : BSD_SchaeferTail1_Q u
      = ((BSD_SchaeferDigit1_Q u).val : BSD_SchaeferOL_Q)
        + BSD_SchaeferPi2O_Q * BSD_SchaeferTail2_Q u := by
    obtain ⟨w, hw⟩ := (BSD_SchaeferRes2_eq_iff_Q
      (BSD_SchaeferTail1_Q u) (BSD_SchaeferDigit1_Q u)).mp rfl
    have htw : BSD_SchaeferTail2_Q u = w :=
      BSD_SchaeferTail_spec_Q (succ _ _ _ hw)
    rw [← htw] at hw; exact hw
  have g2 : BSD_SchaeferTail2_Q u
      = ((BSD_SchaeferDigit2_Q u).val : BSD_SchaeferOL_Q)
        + BSD_SchaeferPi2O_Q * BSD_SchaeferTail3_Q u := by
    obtain ⟨w, hw⟩ := (BSD_SchaeferRes2_eq_iff_Q
      (BSD_SchaeferTail2_Q u) (BSD_SchaeferDigit2_Q u)).mp rfl
    have htw : BSD_SchaeferTail3_Q u = w :=
      BSD_SchaeferTail_spec_Q (succ _ _ _ hw)
    rw [← htw] at hw; exact hw
  have g3 : BSD_SchaeferTail3_Q u
      = ((BSD_SchaeferDigit3_Q u).val : BSD_SchaeferOL_Q)
        + BSD_SchaeferPi2O_Q * BSD_SchaeferTail4_Q u := by
    obtain ⟨w, hw⟩ := (BSD_SchaeferRes2_eq_iff_Q
      (BSD_SchaeferTail3_Q u) (BSD_SchaeferDigit3_Q u)).mp rfl
    have htw : BSD_SchaeferTail4_Q u = w :=
      BSD_SchaeferTail_spec_Q (succ _ _ _ hw)
    rw [← htw] at hw; exact hw
  have g4 : BSD_SchaeferTail4_Q u
      = ((BSD_SchaeferDigit4_Q u).val : BSD_SchaeferOL_Q)
        + BSD_SchaeferPi2O_Q * BSD_SchaeferTail5_Q u := by
    obtain ⟨w, hw⟩ := (BSD_SchaeferRes2_eq_iff_Q
      (BSD_SchaeferTail4_Q u) (BSD_SchaeferDigit4_Q u)).mp rfl
    have htw : BSD_SchaeferTail5_Q u = w :=
      BSD_SchaeferTail_spec_Q (succ _ _ _ hw)
    rw [← htw] at hw; exact hw
  have g5 : BSD_SchaeferTail5_Q u
      = ((BSD_SchaeferDigit5_Q u).val : BSD_SchaeferOL_Q)
        + BSD_SchaeferPi2O_Q * BSD_SchaeferTail6_Q u := by
    obtain ⟨w, hw⟩ := (BSD_SchaeferRes2_eq_iff_Q
      (BSD_SchaeferTail5_Q u) (BSD_SchaeferDigit5_Q u)).mp rfl
    have htw : BSD_SchaeferTail6_Q u = w :=
      BSD_SchaeferTail_spec_Q (succ _ _ _ hw)
    rw [← htw] at hw; exact hw
  have g6 : BSD_SchaeferTail6_Q u
      = ((BSD_SchaeferDigit6_Q u).val : BSD_SchaeferOL_Q)
        + BSD_SchaeferPi2O_Q * BSD_SchaeferTail7_Q u := by
    obtain ⟨w, hw⟩ := (BSD_SchaeferRes2_eq_iff_Q
      (BSD_SchaeferTail6_Q u) (BSD_SchaeferDigit6_Q u)).mp rfl
    have htw : BSD_SchaeferTail7_Q u = w :=
      BSD_SchaeferTail_spec_Q (succ _ _ _ hw)
    rw [← htw] at hw; exact hw
  linear_combination g0 + BSD_SchaeferPi2O_Q * g1
    + BSD_SchaeferPi2O_Q ^ 2 * g2 + BSD_SchaeferPi2O_Q ^ 3 * g3
    + BSD_SchaeferPi2O_Q ^ 4 * g4 + BSD_SchaeferPi2O_Q ^ 5 * g5
    + BSD_SchaeferPi2O_Q ^ 6 * g6

/-! ## The carries -/

/-- The first carry: `⌊(a + b)/2⌋ = ab` for bits `a, b`. -/
theorem BSD_SchaeferCarry1_Q :
    ∀ a b : ZMod 2,
      ((((a.val : ℤ) + (b.val : ℤ)) / 2 : ℤ) : ZMod 2)
        = a * b := by decide

/-- The second carry, mod `2`. -/
theorem BSD_SchaeferCarry2_Q :
    ∀ a1 a2 b1 b2 : ZMod 2,
      ((((a2.val : ℤ) + (b2.val : ℤ)
          + (a1.val : ℤ) * (b1.val : ℤ)) / 2 : ℤ) : ZMod 2)
        = a2 * b2 + a1 * a2 * b1 + a1 * b1 * b2 := by decide

/-- The third carry, mod `2`: the second elementary symmetric
    function of the four Cauchy summands. -/
theorem BSD_SchaeferCarry3_Q :
    ∀ a1 a2 a3 b1 b2 b3 : ZMod 2,
      ((((a3.val : ℤ) + (b3.val : ℤ)
          + (a1.val : ℤ) * (b2.val : ℤ)
          + (a2.val : ℤ) * (b1.val : ℤ)) / 2 : ℤ) : ZMod 2)
        = a3 * b3 + a1 * a3 * b2 + a2 * a3 * b1 + a1 * b2 * b3
          + a2 * b1 * b3 + a1 * a2 * b1 * b2 := by decide

/-- The fourth digit of a product, from the normalisation and the
    first carry. -/
theorem BSD_SchaeferPhi4_eq_Q :
    ∀ a1 a2 a3 a4 b1 b2 b3 b4 : ZMod 2,
      (a4 + b4 + a1 * b3 + a2 * b2 + a3 * b1) - a1 * b1
        = a4 + b4 + a1 * b1 + a1 * b3 + a2 * b2 + a3 * b1 := by
  decide

/-- The fifth digit of a product. -/
theorem BSD_SchaeferPhi5_eq_Q :
    ∀ a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 : ZMod 2,
      (a5 + b5 + a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1)
        + a1 * b1 - (a2 * b2 + a1 * a2 * b1 + a1 * b1 * b2)
        = a5 + b5 + a1 * b1 + a1 * b4 + a2 * b2 + a2 * b3
          + a3 * b2 + a4 * b1 + a1 * a2 * b1 + a1 * b1 * b2 := by
  decide

/-- The sixth digit of a product. -/
theorem BSD_SchaeferPhi6_eq_Q :
    ∀ a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ZMod 2,
      (a6 + b6 + a1 * b5 + a2 * b4 + a3 * b3 + a4 * b2 + a5 * b1)
        + (a2 * b2 + a1 * a2 * b1 + a1 * b1 * b2)
        - (a3 * b3 + a1 * a3 * b2 + a2 * a3 * b1 + a1 * b2 * b3
          + a2 * b1 * b3 + a1 * a2 * b1 * b2)
        = a6 + b6 + a1 * b5 + a2 * b2 + a2 * b4 + a4 * b2
          + a5 * b1 + a1 * a2 * b1 + a1 * a3 * b2 + a1 * b1 * b2
          + a1 * b2 * b3 + a2 * a3 * b1 + a2 * b1 * b3
          + a1 * a2 * b1 * b2 := by
  decide

/-! ## Digits of a product -/

/-- The digit recursion: the digits of `u v` are the explicit
    polynomials `R₁, …, R₆` in the digits of `u` and of `v`
    (Cauchy digit sums, normalised by the carries). -/
theorem BSD_SchaeferDigits_mul_Q (u v : BSD_SchaeferOL_Q)
    (hu : u ∉ Ideal.span {BSD_SchaeferPi2O_Q})
    (hv : v ∉ Ideal.span {BSD_SchaeferPi2O_Q}) :
    BSD_SchaeferDigit1_Q (u * v)
      = BSD_SchaeferDigit1_Q u + BSD_SchaeferDigit1_Q v
    ∧ BSD_SchaeferDigit2_Q (u * v)
      = BSD_SchaeferDigit2_Q u + BSD_SchaeferDigit2_Q v
        + BSD_SchaeferDigit1_Q u * BSD_SchaeferDigit1_Q v
    ∧ BSD_SchaeferDigit3_Q (u * v)
      = BSD_SchaeferDigit3_Q u + BSD_SchaeferDigit3_Q v
        + BSD_SchaeferDigit1_Q u * BSD_SchaeferDigit2_Q v
        + BSD_SchaeferDigit2_Q u * BSD_SchaeferDigit1_Q v
    ∧ BSD_SchaeferDigit4_Q (u * v)
      = BSD_SchaeferDigit4_Q u + BSD_SchaeferDigit4_Q v
        + BSD_SchaeferDigit1_Q u * BSD_SchaeferDigit1_Q v
        + BSD_SchaeferDigit1_Q u * BSD_SchaeferDigit3_Q v
        + BSD_SchaeferDigit2_Q u * BSD_SchaeferDigit2_Q v
        + BSD_SchaeferDigit3_Q u * BSD_SchaeferDigit1_Q v
    ∧ BSD_SchaeferDigit5_Q (u * v)
      = BSD_SchaeferDigit5_Q u + BSD_SchaeferDigit5_Q v
        + BSD_SchaeferDigit1_Q u * BSD_SchaeferDigit1_Q v
        + BSD_SchaeferDigit1_Q u * BSD_SchaeferDigit4_Q v
        + BSD_SchaeferDigit2_Q u * BSD_SchaeferDigit2_Q v
        + BSD_SchaeferDigit2_Q u * BSD_SchaeferDigit3_Q v
        + BSD_SchaeferDigit3_Q u * BSD_SchaeferDigit2_Q v
        + BSD_SchaeferDigit4_Q u * BSD_SchaeferDigit1_Q v
        + BSD_SchaeferDigit1_Q u * BSD_SchaeferDigit2_Q u
          * BSD_SchaeferDigit1_Q v
        + BSD_SchaeferDigit1_Q u * BSD_SchaeferDigit1_Q v
          * BSD_SchaeferDigit2_Q v
    ∧ BSD_SchaeferDigit6_Q (u * v)
      = BSD_SchaeferDigit6_Q u + BSD_SchaeferDigit6_Q v
        + BSD_SchaeferDigit1_Q u * BSD_SchaeferDigit5_Q v
        + BSD_SchaeferDigit2_Q u * BSD_SchaeferDigit2_Q v
        + BSD_SchaeferDigit2_Q u * BSD_SchaeferDigit4_Q v
        + BSD_SchaeferDigit4_Q u * BSD_SchaeferDigit2_Q v
        + BSD_SchaeferDigit5_Q u * BSD_SchaeferDigit1_Q v
        + BSD_SchaeferDigit1_Q u * BSD_SchaeferDigit2_Q u
          * BSD_SchaeferDigit1_Q v
        + BSD_SchaeferDigit1_Q u * BSD_SchaeferDigit3_Q u
          * BSD_SchaeferDigit2_Q v
        + BSD_SchaeferDigit1_Q u * BSD_SchaeferDigit1_Q v
          * BSD_SchaeferDigit2_Q v
        + BSD_SchaeferDigit1_Q u * BSD_SchaeferDigit2_Q v
          * BSD_SchaeferDigit3_Q v
        + BSD_SchaeferDigit2_Q u * BSD_SchaeferDigit3_Q u
          * BSD_SchaeferDigit1_Q v
        + BSD_SchaeferDigit2_Q u * BSD_SchaeferDigit1_Q v
          * BSD_SchaeferDigit3_Q v
        + BSD_SchaeferDigit1_Q u * BSD_SchaeferDigit2_Q u
          * BSD_SchaeferDigit1_Q v * BSD_SchaeferDigit2_Q v := by
  have hu_t := BSD_SchaeferTelescope_Q u hu
  have hv_t := BSD_SchaeferTelescope_Q v hv
  have huv : u * v = 1
      + ((((BSD_SchaeferDigit1_Q u).val : ℤ)
          + ((BSD_SchaeferDigit1_Q v).val : ℤ)
          : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q
      + ((((BSD_SchaeferDigit2_Q u).val : ℤ)
          + ((BSD_SchaeferDigit2_Q v).val : ℤ)
          + ((BSD_SchaeferDigit1_Q u).val : ℤ)
            * ((BSD_SchaeferDigit1_Q v).val : ℤ)
          : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 2
      + ((((BSD_SchaeferDigit3_Q u).val : ℤ)
          + ((BSD_SchaeferDigit3_Q v).val : ℤ)
          + ((BSD_SchaeferDigit1_Q u).val : ℤ)
            * ((BSD_SchaeferDigit2_Q v).val : ℤ)
          + ((BSD_SchaeferDigit2_Q u).val : ℤ)
            * ((BSD_SchaeferDigit1_Q v).val : ℤ)
          : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 3
      + ((((BSD_SchaeferDigit4_Q u).val : ℤ)
          + ((BSD_SchaeferDigit4_Q v).val : ℤ)
          + ((BSD_SchaeferDigit1_Q u).val : ℤ)
            * ((BSD_SchaeferDigit3_Q v).val : ℤ)
          + ((BSD_SchaeferDigit2_Q u).val : ℤ)
            * ((BSD_SchaeferDigit2_Q v).val : ℤ)
          + ((BSD_SchaeferDigit3_Q u).val : ℤ)
            * ((BSD_SchaeferDigit1_Q v).val : ℤ)
          : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 4
      + ((((BSD_SchaeferDigit5_Q u).val : ℤ)
          + ((BSD_SchaeferDigit5_Q v).val : ℤ)
          + ((BSD_SchaeferDigit1_Q u).val : ℤ)
            * ((BSD_SchaeferDigit4_Q v).val : ℤ)
          + ((BSD_SchaeferDigit2_Q u).val : ℤ)
            * ((BSD_SchaeferDigit3_Q v).val : ℤ)
          + ((BSD_SchaeferDigit3_Q u).val : ℤ)
            * ((BSD_SchaeferDigit2_Q v).val : ℤ)
          + ((BSD_SchaeferDigit4_Q u).val : ℤ)
            * ((BSD_SchaeferDigit1_Q v).val : ℤ)
          : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 5
      + ((((BSD_SchaeferDigit6_Q u).val : ℤ)
          + ((BSD_SchaeferDigit6_Q v).val : ℤ)
          + ((BSD_SchaeferDigit1_Q u).val : ℤ)
            * ((BSD_SchaeferDigit5_Q v).val : ℤ)
          + ((BSD_SchaeferDigit2_Q u).val : ℤ)
            * ((BSD_SchaeferDigit4_Q v).val : ℤ)
          + ((BSD_SchaeferDigit3_Q u).val : ℤ)
            * ((BSD_SchaeferDigit3_Q v).val : ℤ)
          + ((BSD_SchaeferDigit4_Q u).val : ℤ)
            * ((BSD_SchaeferDigit2_Q v).val : ℤ)
          + ((BSD_SchaeferDigit5_Q u).val : ℤ)
            * ((BSD_SchaeferDigit1_Q v).val : ℤ)
          : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 6
      + BSD_SchaeferPi2O_Q ^ 7
        * (BSD_SchaeferTail7_Q u
            * (1 + ((BSD_SchaeferDigit1_Q v).val
                  : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q
              + ((BSD_SchaeferDigit2_Q v).val
                  : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 2
              + ((BSD_SchaeferDigit3_Q v).val
                  : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 3
              + ((BSD_SchaeferDigit4_Q v).val
                  : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 4
              + ((BSD_SchaeferDigit5_Q v).val
                  : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 5
              + ((BSD_SchaeferDigit6_Q v).val
                  : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 6)
          + BSD_SchaeferTail7_Q v
            * (1 + ((BSD_SchaeferDigit1_Q u).val
                  : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q
              + ((BSD_SchaeferDigit2_Q u).val
                  : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 2
              + ((BSD_SchaeferDigit3_Q u).val
                  : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 3
              + ((BSD_SchaeferDigit4_Q u).val
                  : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 4
              + ((BSD_SchaeferDigit5_Q u).val
                  : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 5
              + ((BSD_SchaeferDigit6_Q u).val
                  : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 6)
          + BSD_SchaeferPi2O_Q ^ 7 * BSD_SchaeferTail7_Q u
            * BSD_SchaeferTail7_Q v
          + ((((BSD_SchaeferDigit1_Q u).val : ℤ)
              * ((BSD_SchaeferDigit6_Q v).val : ℤ)
            + ((BSD_SchaeferDigit2_Q u).val : ℤ)
              * ((BSD_SchaeferDigit5_Q v).val : ℤ)
            + ((BSD_SchaeferDigit3_Q u).val : ℤ)
              * ((BSD_SchaeferDigit4_Q v).val : ℤ)
            + ((BSD_SchaeferDigit4_Q u).val : ℤ)
              * ((BSD_SchaeferDigit3_Q v).val : ℤ)
            + ((BSD_SchaeferDigit5_Q u).val : ℤ)
              * ((BSD_SchaeferDigit2_Q v).val : ℤ)
            + ((BSD_SchaeferDigit6_Q u).val : ℤ)
              * ((BSD_SchaeferDigit1_Q v).val : ℤ)
            : BSD_SchaeferOL_Q))
          + ((((BSD_SchaeferDigit2_Q u).val : ℤ)
              * ((BSD_SchaeferDigit6_Q v).val : ℤ)
            + ((BSD_SchaeferDigit3_Q u).val : ℤ)
              * ((BSD_SchaeferDigit5_Q v).val : ℤ)
            + ((BSD_SchaeferDigit4_Q u).val : ℤ)
              * ((BSD_SchaeferDigit4_Q v).val : ℤ)
            + ((BSD_SchaeferDigit5_Q u).val : ℤ)
              * ((BSD_SchaeferDigit3_Q v).val : ℤ)
            + ((BSD_SchaeferDigit6_Q u).val : ℤ)
              * ((BSD_SchaeferDigit2_Q v).val : ℤ)
            : BSD_SchaeferOL_Q)) * BSD_SchaeferPi2O_Q
          + ((((BSD_SchaeferDigit3_Q u).val : ℤ)
              * ((BSD_SchaeferDigit6_Q v).val : ℤ)
            + ((BSD_SchaeferDigit4_Q u).val : ℤ)
              * ((BSD_SchaeferDigit5_Q v).val : ℤ)
            + ((BSD_SchaeferDigit5_Q u).val : ℤ)
              * ((BSD_SchaeferDigit4_Q v).val : ℤ)
            + ((BSD_SchaeferDigit6_Q u).val : ℤ)
              * ((BSD_SchaeferDigit3_Q v).val : ℤ)
            : BSD_SchaeferOL_Q)) * BSD_SchaeferPi2O_Q ^ 2
          + ((((BSD_SchaeferDigit4_Q u).val : ℤ)
              * ((BSD_SchaeferDigit6_Q v).val : ℤ)
            + ((BSD_SchaeferDigit5_Q u).val : ℤ)
              * ((BSD_SchaeferDigit5_Q v).val : ℤ)
            + ((BSD_SchaeferDigit6_Q u).val : ℤ)
              * ((BSD_SchaeferDigit4_Q v).val : ℤ)
            : BSD_SchaeferOL_Q)) * BSD_SchaeferPi2O_Q ^ 3
          + ((((BSD_SchaeferDigit5_Q u).val : ℤ)
              * ((BSD_SchaeferDigit6_Q v).val : ℤ)
            + ((BSD_SchaeferDigit6_Q u).val : ℤ)
              * ((BSD_SchaeferDigit5_Q v).val : ℤ)
            : BSD_SchaeferOL_Q)) * BSD_SchaeferPi2O_Q ^ 4
          + ((((BSD_SchaeferDigit6_Q u).val : ℤ)
              * ((BSD_SchaeferDigit6_Q v).val : ℤ)
            : BSD_SchaeferOL_Q)) * BSD_SchaeferPi2O_Q ^ 5) := by
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    linear_combination v * hu_t
      + (1 + ((BSD_SchaeferDigit1_Q u).val : BSD_SchaeferOL_Q)
            * BSD_SchaeferPi2O_Q
          + ((BSD_SchaeferDigit2_Q u).val : BSD_SchaeferOL_Q)
            * BSD_SchaeferPi2O_Q ^ 2
          + ((BSD_SchaeferDigit3_Q u).val : BSD_SchaeferOL_Q)
            * BSD_SchaeferPi2O_Q ^ 3
          + ((BSD_SchaeferDigit4_Q u).val : BSD_SchaeferOL_Q)
            * BSD_SchaeferPi2O_Q ^ 4
          + ((BSD_SchaeferDigit5_Q u).val : BSD_SchaeferOL_Q)
            * BSD_SchaeferPi2O_Q ^ 5
          + ((BSD_SchaeferDigit6_Q u).val : BSD_SchaeferOL_Q)
            * BSD_SchaeferPi2O_Q ^ 6
          + BSD_SchaeferPi2O_Q ^ 7 * BSD_SchaeferTail7_Q u) * hv_t
  set C1 : ℤ :=
    ((BSD_SchaeferDigit1_Q u).val : ℤ)
              + ((BSD_SchaeferDigit1_Q v).val : ℤ) with hC1
  set C2 : ℤ :=
    ((BSD_SchaeferDigit2_Q u).val : ℤ)
              + ((BSD_SchaeferDigit2_Q v).val : ℤ)
              + ((BSD_SchaeferDigit1_Q u).val : ℤ)
                * ((BSD_SchaeferDigit1_Q v).val : ℤ) with hC2
  set C3 : ℤ :=
    ((BSD_SchaeferDigit3_Q u).val : ℤ)
              + ((BSD_SchaeferDigit3_Q v).val : ℤ)
              + ((BSD_SchaeferDigit1_Q u).val : ℤ)
                * ((BSD_SchaeferDigit2_Q v).val : ℤ)
              + ((BSD_SchaeferDigit2_Q u).val : ℤ)
                * ((BSD_SchaeferDigit1_Q v).val : ℤ) with hC3
  set C4 : ℤ :=
    ((BSD_SchaeferDigit4_Q u).val : ℤ)
              + ((BSD_SchaeferDigit4_Q v).val : ℤ)
              + ((BSD_SchaeferDigit1_Q u).val : ℤ)
                * ((BSD_SchaeferDigit3_Q v).val : ℤ)
              + ((BSD_SchaeferDigit2_Q u).val : ℤ)
                * ((BSD_SchaeferDigit2_Q v).val : ℤ)
              + ((BSD_SchaeferDigit3_Q u).val : ℤ)
                * ((BSD_SchaeferDigit1_Q v).val : ℤ) with hC4
  set C5 : ℤ :=
    ((BSD_SchaeferDigit5_Q u).val : ℤ)
              + ((BSD_SchaeferDigit5_Q v).val : ℤ)
              + ((BSD_SchaeferDigit1_Q u).val : ℤ)
                * ((BSD_SchaeferDigit4_Q v).val : ℤ)
              + ((BSD_SchaeferDigit2_Q u).val : ℤ)
                * ((BSD_SchaeferDigit3_Q v).val : ℤ)
              + ((BSD_SchaeferDigit3_Q u).val : ℤ)
                * ((BSD_SchaeferDigit2_Q v).val : ℤ)
              + ((BSD_SchaeferDigit4_Q u).val : ℤ)
                * ((BSD_SchaeferDigit1_Q v).val : ℤ) with hC5
  set C6 : ℤ :=
    ((BSD_SchaeferDigit6_Q u).val : ℤ)
              + ((BSD_SchaeferDigit6_Q v).val : ℤ)
              + ((BSD_SchaeferDigit1_Q u).val : ℤ)
                * ((BSD_SchaeferDigit5_Q v).val : ℤ)
              + ((BSD_SchaeferDigit2_Q u).val : ℤ)
                * ((BSD_SchaeferDigit4_Q v).val : ℤ)
              + ((BSD_SchaeferDigit3_Q u).val : ℤ)
                * ((BSD_SchaeferDigit3_Q v).val : ℤ)
              + ((BSD_SchaeferDigit4_Q u).val : ℤ)
                * ((BSD_SchaeferDigit2_Q v).val : ℤ)
              + ((BSD_SchaeferDigit5_Q u).val : ℤ)
                * ((BSD_SchaeferDigit1_Q v).val : ℤ) with hC6
  set TUV : BSD_SchaeferOL_Q :=
    (BSD_SchaeferTail7_Q u
                * (1 + ((BSD_SchaeferDigit1_Q v).val
                      : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q
                  + ((BSD_SchaeferDigit2_Q v).val
                      : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 2
                  + ((BSD_SchaeferDigit3_Q v).val
                      : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 3
                  + ((BSD_SchaeferDigit4_Q v).val
                      : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 4
                  + ((BSD_SchaeferDigit5_Q v).val
                      : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 5
                  + ((BSD_SchaeferDigit6_Q v).val
                      : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 6)
              + BSD_SchaeferTail7_Q v
                * (1 + ((BSD_SchaeferDigit1_Q u).val
                      : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q
                  + ((BSD_SchaeferDigit2_Q u).val
                      : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 2
                  + ((BSD_SchaeferDigit3_Q u).val
                      : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 3
                  + ((BSD_SchaeferDigit4_Q u).val
                      : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 4
                  + ((BSD_SchaeferDigit5_Q u).val
                      : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 5
                  + ((BSD_SchaeferDigit6_Q u).val
                      : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 6)
              + BSD_SchaeferPi2O_Q ^ 7 * BSD_SchaeferTail7_Q u
                * BSD_SchaeferTail7_Q v
              + ((((BSD_SchaeferDigit1_Q u).val : ℤ)
                  * ((BSD_SchaeferDigit6_Q v).val : ℤ)
                + ((BSD_SchaeferDigit2_Q u).val : ℤ)
                  * ((BSD_SchaeferDigit5_Q v).val : ℤ)
                + ((BSD_SchaeferDigit3_Q u).val : ℤ)
                  * ((BSD_SchaeferDigit4_Q v).val : ℤ)
                + ((BSD_SchaeferDigit4_Q u).val : ℤ)
                  * ((BSD_SchaeferDigit3_Q v).val : ℤ)
                + ((BSD_SchaeferDigit5_Q u).val : ℤ)
                  * ((BSD_SchaeferDigit2_Q v).val : ℤ)
                + ((BSD_SchaeferDigit6_Q u).val : ℤ)
                  * ((BSD_SchaeferDigit1_Q v).val : ℤ)
                : BSD_SchaeferOL_Q))
              + ((((BSD_SchaeferDigit2_Q u).val : ℤ)
                  * ((BSD_SchaeferDigit6_Q v).val : ℤ)
                + ((BSD_SchaeferDigit3_Q u).val : ℤ)
                  * ((BSD_SchaeferDigit5_Q v).val : ℤ)
                + ((BSD_SchaeferDigit4_Q u).val : ℤ)
                  * ((BSD_SchaeferDigit4_Q v).val : ℤ)
                + ((BSD_SchaeferDigit5_Q u).val : ℤ)
                  * ((BSD_SchaeferDigit3_Q v).val : ℤ)
                + ((BSD_SchaeferDigit6_Q u).val : ℤ)
                  * ((BSD_SchaeferDigit2_Q v).val : ℤ)
                : BSD_SchaeferOL_Q)) * BSD_SchaeferPi2O_Q
              + ((((BSD_SchaeferDigit3_Q u).val : ℤ)
                  * ((BSD_SchaeferDigit6_Q v).val : ℤ)
                + ((BSD_SchaeferDigit4_Q u).val : ℤ)
                  * ((BSD_SchaeferDigit5_Q v).val : ℤ)
                + ((BSD_SchaeferDigit5_Q u).val : ℤ)
                  * ((BSD_SchaeferDigit4_Q v).val : ℤ)
                + ((BSD_SchaeferDigit6_Q u).val : ℤ)
                  * ((BSD_SchaeferDigit3_Q v).val : ℤ)
                : BSD_SchaeferOL_Q)) * BSD_SchaeferPi2O_Q ^ 2
              + ((((BSD_SchaeferDigit4_Q u).val : ℤ)
                  * ((BSD_SchaeferDigit6_Q v).val : ℤ)
                + ((BSD_SchaeferDigit5_Q u).val : ℤ)
                  * ((BSD_SchaeferDigit5_Q v).val : ℤ)
                + ((BSD_SchaeferDigit6_Q u).val : ℤ)
                  * ((BSD_SchaeferDigit4_Q v).val : ℤ)
                : BSD_SchaeferOL_Q)) * BSD_SchaeferPi2O_Q ^ 3
              + ((((BSD_SchaeferDigit5_Q u).val : ℤ)
                  * ((BSD_SchaeferDigit6_Q v).val : ℤ)
                + ((BSD_SchaeferDigit6_Q u).val : ℤ)
                  * ((BSD_SchaeferDigit5_Q v).val : ℤ)
                : BSD_SchaeferOL_Q)) * BSD_SchaeferPi2O_Q ^ 4
              + ((((BSD_SchaeferDigit6_Q u).val : ℤ)
                  * ((BSD_SchaeferDigit6_Q v).val : ℤ)
                : BSD_SchaeferOL_Q)) * BSD_SchaeferPi2O_Q ^ 5) with hTUV
  have h0 : u * v = 1 + BSD_SchaeferPi2O_Q
      * BSD_SchaeferNormZ1_Q C1 C2 C3 C4 C5 C6 TUV := by
    rw [huv]; simp only [BSD_SchaeferNormZ1_Q]; ring
  have h1 : BSD_SchaeferNormZ1_Q C1 C2 C3 C4 C5 C6 TUV
      = ((C1 : ZMod 2).val : BSD_SchaeferOL_Q)
        + BSD_SchaeferPi2O_Q
          * BSD_SchaeferNormZ2_Q C1 C2 C3 C4 C5 C6 TUV := by
    simp only [BSD_SchaeferNormZ1_Q, BSD_SchaeferNormZ2_Q]
    linear_combination BSD_SchaeferVal_add_two_mul_Q C1
      + ((C1 / 2 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferTwo_O_eq_Q
  have h2 : BSD_SchaeferNormZ2_Q C1 C2 C3 C4 C5 C6 TUV
      = ((C2 : ZMod 2).val : BSD_SchaeferOL_Q)
        + BSD_SchaeferPi2O_Q
          * BSD_SchaeferNormZ3_Q C1 C2 C3 C4 C5 C6 TUV := by
    simp only [BSD_SchaeferNormZ2_Q, BSD_SchaeferNormZ3_Q]
    linear_combination BSD_SchaeferVal_add_two_mul_Q C2
      + ((C2 / 2 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferTwo_O_eq_Q
  have h3 : BSD_SchaeferNormZ3_Q C1 C2 C3 C4 C5 C6 TUV
      = ((C3 : ZMod 2).val : BSD_SchaeferOL_Q)
        + BSD_SchaeferPi2O_Q
          * BSD_SchaeferNormZ4_Q C1 C2 C3 C4 C5 C6 TUV := by
    simp only [BSD_SchaeferNormZ3_Q, BSD_SchaeferNormZ4_Q]
    linear_combination BSD_SchaeferVal_add_two_mul_Q C3
      + ((C3 / 2 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferTwo_O_eq_Q
  have h4 : BSD_SchaeferNormZ4_Q C1 C2 C3 C4 C5 C6 TUV
      = (((C4 - C1 / 2 : ℤ) : ZMod 2).val : BSD_SchaeferOL_Q)
        + BSD_SchaeferPi2O_Q
          * BSD_SchaeferNormZ5_Q C1 C2 C3 C4 C5 C6 TUV := by
    simp only [BSD_SchaeferNormZ4_Q, BSD_SchaeferNormZ5_Q]
    linear_combination
      BSD_SchaeferVal_add_two_mul_Q (C4 - C1 / 2)
      + (((C4 - C1 / 2) / 2 : ℤ) : BSD_SchaeferOL_Q)
        * BSD_SchaeferTwo_O_eq_Q
      - ((C1 / 2 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_eq_Q
      - (Int.cast_sub C4 (C1 / 2) :
          ((C4 - C1 / 2 : ℤ) : BSD_SchaeferOL_Q)
            = (C4 : BSD_SchaeferOL_Q)
              - ((C1 / 2 : ℤ) : BSD_SchaeferOL_Q))
  have h5 : BSD_SchaeferNormZ5_Q C1 C2 C3 C4 C5 C6 TUV
      = (((C5 + C1 / 2 - C2 / 2 : ℤ) : ZMod 2).val
          : BSD_SchaeferOL_Q)
        + BSD_SchaeferPi2O_Q
          * BSD_SchaeferNormZ6_Q C1 C2 C3 C4 C5 C6 TUV := by
    simp only [BSD_SchaeferNormZ5_Q, BSD_SchaeferNormZ6_Q]
    linear_combination
      BSD_SchaeferVal_add_two_mul_Q (C5 + C1 / 2 - C2 / 2)
      + (((C5 + C1 / 2 - C2 / 2) / 2 : ℤ) : BSD_SchaeferOL_Q)
        * BSD_SchaeferTwo_O_eq_Q
      - ((C2 / 2 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_eq_Q
      - (Int.cast_sub (C5 + C1 / 2) (C2 / 2) :
          ((C5 + C1 / 2 - C2 / 2 : ℤ) : BSD_SchaeferOL_Q)
            = ((C5 + C1 / 2 : ℤ) : BSD_SchaeferOL_Q)
              - ((C2 / 2 : ℤ) : BSD_SchaeferOL_Q))
      - (Int.cast_add C5 (C1 / 2) :
          ((C5 + C1 / 2 : ℤ) : BSD_SchaeferOL_Q)
            = (C5 : BSD_SchaeferOL_Q)
              + ((C1 / 2 : ℤ) : BSD_SchaeferOL_Q))
  have h6 : BSD_SchaeferNormZ6_Q C1 C2 C3 C4 C5 C6 TUV
      = (((C6 + C2 / 2 - C3 / 2 : ℤ) : ZMod 2).val
          : BSD_SchaeferOL_Q)
        + BSD_SchaeferPi2O_Q
          * BSD_SchaeferNormZ7_Q C1 C2 C3 C4 C5 C6 TUV := by
    simp only [BSD_SchaeferNormZ6_Q, BSD_SchaeferNormZ7_Q]
    linear_combination
      BSD_SchaeferVal_add_two_mul_Q (C6 + C2 / 2 - C3 / 2)
      + (((C6 + C2 / 2 - C3 / 2) / 2 : ℤ) : BSD_SchaeferOL_Q)
        * BSD_SchaeferTwo_O_eq_Q
      - ((C3 / 2 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_eq_Q
      - (Int.cast_sub (C6 + C2 / 2) (C3 / 2) :
          ((C6 + C2 / 2 - C3 / 2 : ℤ) : BSD_SchaeferOL_Q)
            = ((C6 + C2 / 2 : ℤ) : BSD_SchaeferOL_Q)
              - ((C3 / 2 : ℤ) : BSD_SchaeferOL_Q))
      - (Int.cast_add C6 (C2 / 2) :
          ((C6 + C2 / 2 : ℤ) : BSD_SchaeferOL_Q)
            = (C6 : BSD_SchaeferOL_Q)
              + ((C2 / 2 : ℤ) : BSD_SchaeferOL_Q))
  obtain ⟨hd1, -, hd2, -, hd3, -, hd4, -, hd5, -, hd6, -⟩ :=
    BSD_SchaeferDigits_chain_Q (u * v)
      (BSD_SchaeferNormZ1_Q C1 C2 C3 C4 C5 C6 TUV)
      (BSD_SchaeferNormZ2_Q C1 C2 C3 C4 C5 C6 TUV)
      (BSD_SchaeferNormZ3_Q C1 C2 C3 C4 C5 C6 TUV)
      (BSD_SchaeferNormZ4_Q C1 C2 C3 C4 C5 C6 TUV)
      (BSD_SchaeferNormZ5_Q C1 C2 C3 C4 C5 C6 TUV)
      (BSD_SchaeferNormZ6_Q C1 C2 C3 C4 C5 C6 TUV)
      (BSD_SchaeferNormZ7_Q C1 C2 C3 C4 C5 C6 TUV)
      (C1 : ZMod 2) (C2 : ZMod 2) (C3 : ZMod 2)
      ((C4 - C1 / 2 : ℤ) : ZMod 2)
      ((C5 + C1 / 2 - C2 / 2 : ℤ) : ZMod 2)
      ((C6 + C2 / 2 - C3 / 2 : ℤ) : ZMod 2)
      h0 h1 h2 h3 h4 h5 h6
  rw [hC1] at hd1
  rw [hC2] at hd2
  rw [hC3] at hd3
  rw [hC4, hC1] at hd4
  rw [hC5, hC1, hC2] at hd5
  rw [hC6, hC2, hC3] at hd6
  have hcast : ∀ x : ZMod 2, ((x.val : ℤ) : ZMod 2) = x := by
    intro x
    rw [Int.cast_natCast]; exact ZMod.natCast_zmod_val x
  have e1 : ((((BSD_SchaeferDigit1_Q u).val : ℤ)
      + ((BSD_SchaeferDigit1_Q v).val : ℤ) : ℤ) : ZMod 2)
      = BSD_SchaeferDigit1_Q u + BSD_SchaeferDigit1_Q v := by
    rw [Int.cast_add, hcast, hcast]
  have e2 : ((((BSD_SchaeferDigit2_Q u).val : ℤ)
      + ((BSD_SchaeferDigit2_Q v).val : ℤ)
      + ((BSD_SchaeferDigit1_Q u).val : ℤ)
        * ((BSD_SchaeferDigit1_Q v).val : ℤ) : ℤ) : ZMod 2)
      = BSD_SchaeferDigit2_Q u + BSD_SchaeferDigit2_Q v
        + BSD_SchaeferDigit1_Q u * BSD_SchaeferDigit1_Q v := by
    rw [Int.cast_add, Int.cast_add, Int.cast_mul, hcast, hcast,
      hcast, hcast]
  have e3 : ((((BSD_SchaeferDigit3_Q u).val : ℤ)
      + ((BSD_SchaeferDigit3_Q v).val : ℤ)
      + ((BSD_SchaeferDigit1_Q u).val : ℤ)
        * ((BSD_SchaeferDigit2_Q v).val : ℤ)
      + ((BSD_SchaeferDigit2_Q u).val : ℤ)
        * ((BSD_SchaeferDigit1_Q v).val : ℤ) : ℤ) : ZMod 2)
      = BSD_SchaeferDigit3_Q u + BSD_SchaeferDigit3_Q v
        + BSD_SchaeferDigit1_Q u * BSD_SchaeferDigit2_Q v
        + BSD_SchaeferDigit2_Q u * BSD_SchaeferDigit1_Q v := by
    rw [Int.cast_add, Int.cast_add, Int.cast_add, Int.cast_mul,
      Int.cast_mul, hcast, hcast, hcast, hcast, hcast, hcast]
  have e4 : ((((BSD_SchaeferDigit4_Q u).val : ℤ)
      + ((BSD_SchaeferDigit4_Q v).val : ℤ)
      + ((BSD_SchaeferDigit1_Q u).val : ℤ)
        * ((BSD_SchaeferDigit3_Q v).val : ℤ)
      + ((BSD_SchaeferDigit2_Q u).val : ℤ)
        * ((BSD_SchaeferDigit2_Q v).val : ℤ)
      + ((BSD_SchaeferDigit3_Q u).val : ℤ)
        * ((BSD_SchaeferDigit1_Q v).val : ℤ) : ℤ) : ZMod 2)
      = BSD_SchaeferDigit4_Q u + BSD_SchaeferDigit4_Q v
        + BSD_SchaeferDigit1_Q u * BSD_SchaeferDigit3_Q v
        + BSD_SchaeferDigit2_Q u * BSD_SchaeferDigit2_Q v
        + BSD_SchaeferDigit3_Q u * BSD_SchaeferDigit1_Q v := by
    rw [Int.cast_add, Int.cast_add, Int.cast_add, Int.cast_add,
      Int.cast_mul, Int.cast_mul, Int.cast_mul, hcast, hcast,
      hcast, hcast, hcast, hcast, hcast, hcast]
  have e5 : ((((BSD_SchaeferDigit5_Q u).val : ℤ)
      + ((BSD_SchaeferDigit5_Q v).val : ℤ)
      + ((BSD_SchaeferDigit1_Q u).val : ℤ)
        * ((BSD_SchaeferDigit4_Q v).val : ℤ)
      + ((BSD_SchaeferDigit2_Q u).val : ℤ)
        * ((BSD_SchaeferDigit3_Q v).val : ℤ)
      + ((BSD_SchaeferDigit3_Q u).val : ℤ)
        * ((BSD_SchaeferDigit2_Q v).val : ℤ)
      + ((BSD_SchaeferDigit4_Q u).val : ℤ)
        * ((BSD_SchaeferDigit1_Q v).val : ℤ) : ℤ) : ZMod 2)
      = BSD_SchaeferDigit5_Q u + BSD_SchaeferDigit5_Q v
        + BSD_SchaeferDigit1_Q u * BSD_SchaeferDigit4_Q v
        + BSD_SchaeferDigit2_Q u * BSD_SchaeferDigit3_Q v
        + BSD_SchaeferDigit3_Q u * BSD_SchaeferDigit2_Q v
        + BSD_SchaeferDigit4_Q u * BSD_SchaeferDigit1_Q v := by
    rw [Int.cast_add, Int.cast_add, Int.cast_add, Int.cast_add,
      Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_mul,
      Int.cast_mul, hcast, hcast, hcast, hcast, hcast, hcast,
      hcast, hcast, hcast, hcast]
  have e6 : ((((BSD_SchaeferDigit6_Q u).val : ℤ)
      + ((BSD_SchaeferDigit6_Q v).val : ℤ)
      + ((BSD_SchaeferDigit1_Q u).val : ℤ)
        * ((BSD_SchaeferDigit5_Q v).val : ℤ)
      + ((BSD_SchaeferDigit2_Q u).val : ℤ)
        * ((BSD_SchaeferDigit4_Q v).val : ℤ)
      + ((BSD_SchaeferDigit3_Q u).val : ℤ)
        * ((BSD_SchaeferDigit3_Q v).val : ℤ)
      + ((BSD_SchaeferDigit4_Q u).val : ℤ)
        * ((BSD_SchaeferDigit2_Q v).val : ℤ)
      + ((BSD_SchaeferDigit5_Q u).val : ℤ)
        * ((BSD_SchaeferDigit1_Q v).val : ℤ) : ℤ) : ZMod 2)
      = BSD_SchaeferDigit6_Q u + BSD_SchaeferDigit6_Q v
        + BSD_SchaeferDigit1_Q u * BSD_SchaeferDigit5_Q v
        + BSD_SchaeferDigit2_Q u * BSD_SchaeferDigit4_Q v
        + BSD_SchaeferDigit3_Q u * BSD_SchaeferDigit3_Q v
        + BSD_SchaeferDigit4_Q u * BSD_SchaeferDigit2_Q v
        + BSD_SchaeferDigit5_Q u * BSD_SchaeferDigit1_Q v := by
    rw [Int.cast_add, Int.cast_add, Int.cast_add, Int.cast_add,
      Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_mul,
      Int.cast_mul, Int.cast_mul, Int.cast_mul, hcast, hcast,
      hcast, hcast, hcast, hcast, hcast, hcast, hcast, hcast,
      hcast, hcast]
  have e4' : (((((BSD_SchaeferDigit4_Q u).val : ℤ)
      + ((BSD_SchaeferDigit4_Q v).val : ℤ)
      + ((BSD_SchaeferDigit1_Q u).val : ℤ)
        * ((BSD_SchaeferDigit3_Q v).val : ℤ)
      + ((BSD_SchaeferDigit2_Q u).val : ℤ)
        * ((BSD_SchaeferDigit2_Q v).val : ℤ)
      + ((BSD_SchaeferDigit3_Q u).val : ℤ)
        * ((BSD_SchaeferDigit1_Q v).val : ℤ))
      - (((BSD_SchaeferDigit1_Q u).val : ℤ)
        + ((BSD_SchaeferDigit1_Q v).val : ℤ)) / 2 : ℤ) : ZMod 2)
      = BSD_SchaeferDigit4_Q u + BSD_SchaeferDigit4_Q v
        + BSD_SchaeferDigit1_Q u * BSD_SchaeferDigit1_Q v
        + BSD_SchaeferDigit1_Q u * BSD_SchaeferDigit3_Q v
        + BSD_SchaeferDigit2_Q u * BSD_SchaeferDigit2_Q v
        + BSD_SchaeferDigit3_Q u * BSD_SchaeferDigit1_Q v := by
    rw [Int.cast_sub, e4, BSD_SchaeferCarry1_Q]
    exact BSD_SchaeferPhi4_eq_Q _ _ _ _ _ _ _ _
  have e5' : (((((BSD_SchaeferDigit5_Q u).val : ℤ)
      + ((BSD_SchaeferDigit5_Q v).val : ℤ)
      + ((BSD_SchaeferDigit1_Q u).val : ℤ)
        * ((BSD_SchaeferDigit4_Q v).val : ℤ)
      + ((BSD_SchaeferDigit2_Q u).val : ℤ)
        * ((BSD_SchaeferDigit3_Q v).val : ℤ)
      + ((BSD_SchaeferDigit3_Q u).val : ℤ)
        * ((BSD_SchaeferDigit2_Q v).val : ℤ)
      + ((BSD_SchaeferDigit4_Q u).val : ℤ)
        * ((BSD_SchaeferDigit1_Q v).val : ℤ))
      + (((BSD_SchaeferDigit1_Q u).val : ℤ)
        + ((BSD_SchaeferDigit1_Q v).val : ℤ)) / 2
      - (((BSD_SchaeferDigit2_Q u).val : ℤ)
        + ((BSD_SchaeferDigit2_Q v).val : ℤ)
        + ((BSD_SchaeferDigit1_Q u).val : ℤ)
          * ((BSD_SchaeferDigit1_Q v).val : ℤ)) / 2 : ℤ) : ZMod 2)
      = BSD_SchaeferDigit5_Q u + BSD_SchaeferDigit5_Q v
        + BSD_SchaeferDigit1_Q u * BSD_SchaeferDigit1_Q v
        + BSD_SchaeferDigit1_Q u * BSD_SchaeferDigit4_Q v
        + BSD_SchaeferDigit2_Q u * BSD_SchaeferDigit2_Q v
        + BSD_SchaeferDigit2_Q u * BSD_SchaeferDigit3_Q v
        + BSD_SchaeferDigit3_Q u * BSD_SchaeferDigit2_Q v
        + BSD_SchaeferDigit4_Q u * BSD_SchaeferDigit1_Q v
        + BSD_SchaeferDigit1_Q u * BSD_SchaeferDigit2_Q u
          * BSD_SchaeferDigit1_Q v
        + BSD_SchaeferDigit1_Q u * BSD_SchaeferDigit1_Q v
          * BSD_SchaeferDigit2_Q v := by
    rw [Int.cast_sub, Int.cast_add, e5, BSD_SchaeferCarry1_Q,
      BSD_SchaeferCarry2_Q]
    exact BSD_SchaeferPhi5_eq_Q _ _ _ _ _ _ _ _ _ _
  have e6' : (((((BSD_SchaeferDigit6_Q u).val : ℤ)
      + ((BSD_SchaeferDigit6_Q v).val : ℤ)
      + ((BSD_SchaeferDigit1_Q u).val : ℤ)
        * ((BSD_SchaeferDigit5_Q v).val : ℤ)
      + ((BSD_SchaeferDigit2_Q u).val : ℤ)
        * ((BSD_SchaeferDigit4_Q v).val : ℤ)
      + ((BSD_SchaeferDigit3_Q u).val : ℤ)
        * ((BSD_SchaeferDigit3_Q v).val : ℤ)
      + ((BSD_SchaeferDigit4_Q u).val : ℤ)
        * ((BSD_SchaeferDigit2_Q v).val : ℤ)
      + ((BSD_SchaeferDigit5_Q u).val : ℤ)
        * ((BSD_SchaeferDigit1_Q v).val : ℤ))
      + (((BSD_SchaeferDigit2_Q u).val : ℤ)
        + ((BSD_SchaeferDigit2_Q v).val : ℤ)
        + ((BSD_SchaeferDigit1_Q u).val : ℤ)
          * ((BSD_SchaeferDigit1_Q v).val : ℤ)) / 2
      - (((BSD_SchaeferDigit3_Q u).val : ℤ)
        + ((BSD_SchaeferDigit3_Q v).val : ℤ)
        + ((BSD_SchaeferDigit1_Q u).val : ℤ)
          * ((BSD_SchaeferDigit2_Q v).val : ℤ)
        + ((BSD_SchaeferDigit2_Q u).val : ℤ)
          * ((BSD_SchaeferDigit1_Q v).val : ℤ)) / 2 : ℤ)
        : ZMod 2)
      = BSD_SchaeferDigit6_Q u + BSD_SchaeferDigit6_Q v
        + BSD_SchaeferDigit1_Q u * BSD_SchaeferDigit5_Q v
        + BSD_SchaeferDigit2_Q u * BSD_SchaeferDigit2_Q v
        + BSD_SchaeferDigit2_Q u * BSD_SchaeferDigit4_Q v
        + BSD_SchaeferDigit4_Q u * BSD_SchaeferDigit2_Q v
        + BSD_SchaeferDigit5_Q u * BSD_SchaeferDigit1_Q v
        + BSD_SchaeferDigit1_Q u * BSD_SchaeferDigit2_Q u
          * BSD_SchaeferDigit1_Q v
        + BSD_SchaeferDigit1_Q u * BSD_SchaeferDigit3_Q u
          * BSD_SchaeferDigit2_Q v
        + BSD_SchaeferDigit1_Q u * BSD_SchaeferDigit1_Q v
          * BSD_SchaeferDigit2_Q v
        + BSD_SchaeferDigit1_Q u * BSD_SchaeferDigit2_Q v
          * BSD_SchaeferDigit3_Q v
        + BSD_SchaeferDigit2_Q u * BSD_SchaeferDigit3_Q u
          * BSD_SchaeferDigit1_Q v
        + BSD_SchaeferDigit2_Q u * BSD_SchaeferDigit1_Q v
          * BSD_SchaeferDigit3_Q v
        + BSD_SchaeferDigit1_Q u * BSD_SchaeferDigit2_Q u
          * BSD_SchaeferDigit1_Q v * BSD_SchaeferDigit2_Q v := by
    rw [Int.cast_sub, Int.cast_add, e6, BSD_SchaeferCarry2_Q,
      BSD_SchaeferCarry3_Q]
    exact BSD_SchaeferPhi6_eq_Q _ _ _ _ _ _ _ _ _ _ _ _
  rw [e1] at hd1
  rw [e2] at hd2
  rw [e3] at hd3
  rw [e4'] at hd4
  rw [e5'] at hd5
  rw [e6'] at hd6
  exact ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩

/-! ## The three detectors at `𝔭₂` -/

/-- The row-`2` detector: the first digit. -/
noncomputable def BSD_SchaeferDet2_Q (u : BSD_SchaeferOL_Q) : ZMod 2 :=
  BSD_SchaeferDigit1_Q u

/-- The row-`83` detector. -/
noncomputable def BSD_SchaeferDet83_Q (u : BSD_SchaeferOL_Q) : ZMod 2 :=
  BSD_SchaeferDigit1_Q u + BSD_SchaeferDigit3_Q u
    + BSD_SchaeferDigit1_Q u * BSD_SchaeferDigit2_Q u

/-- The row-`56` detector. -/
noncomputable def BSD_SchaeferDet56_Q (u : BSD_SchaeferOL_Q) : ZMod 2 :=
  BSD_SchaeferDigit5_Q u + BSD_SchaeferDigit6_Q u
    + BSD_SchaeferDigit1_Q u * BSD_SchaeferDigit2_Q u
    + BSD_SchaeferDigit1_Q u * BSD_SchaeferDigit5_Q u
    + BSD_SchaeferDigit2_Q u * BSD_SchaeferDigit3_Q u
    + BSD_SchaeferDigit2_Q u * BSD_SchaeferDigit4_Q u

/-- The row-`83` detector is additive on digits. -/
theorem BSD_SchaeferDet83_identity_Q :
    ∀ a1 a2 a3 b1 b2 b3 : ZMod 2,
      (a1 + b1) + (a3 + b3 + a1 * b2 + a2 * b1)
        + (a1 + b1) * (a2 + b2 + a1 * b1)
      = (a1 + a3 + a1 * a2) + (b1 + b3 + b1 * b2) := by decide

/-- The row-`56` detector is additive on digits. -/
theorem BSD_SchaeferDet56_identity_Q :
    ∀ a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ZMod 2,
      (a5 + b5 + a1 * b1 + a1 * b4 + a2 * b2 + a2 * b3
        + a3 * b2 + a4 * b1 + a1 * a2 * b1 + a1 * b1 * b2)
      + (a6 + b6 + a1 * b5 + a2 * b2 + a2 * b4 + a4 * b2
        + a5 * b1 + a1 * a2 * b1 + a1 * a3 * b2 + a1 * b1 * b2
        + a1 * b2 * b3 + a2 * a3 * b1 + a2 * b1 * b3
        + a1 * a2 * b1 * b2)
      + (a1 + b1) * (a2 + b2 + a1 * b1)
      + (a1 + b1) * (a5 + b5 + a1 * b1 + a1 * b4 + a2 * b2
        + a2 * b3 + a3 * b2 + a4 * b1 + a1 * a2 * b1
        + a1 * b1 * b2)
      + (a2 + b2 + a1 * b1) * (a3 + b3 + a1 * b2 + a2 * b1)
      + (a2 + b2 + a1 * b1) * (a4 + b4 + a1 * b1 + a1 * b3
        + a2 * b2 + a3 * b1)
      = (a5 + a6 + a1 * a2 + a1 * a5 + a2 * a3 + a2 * a4)
        + (b5 + b6 + b1 * b2 + b1 * b5 + b2 * b3 + b2 * b4) := by
  decide

theorem BSD_SchaeferDet2_mul_Q (u v : BSD_SchaeferOL_Q)
    (hu : u ∉ Ideal.span {BSD_SchaeferPi2O_Q})
    (hv : v ∉ Ideal.span {BSD_SchaeferPi2O_Q}) :
    BSD_SchaeferDet2_Q (u * v)
      = BSD_SchaeferDet2_Q u + BSD_SchaeferDet2_Q v :=
  (BSD_SchaeferDigits_mul_Q u v hu hv).1

theorem BSD_SchaeferDet83_mul_Q (u v : BSD_SchaeferOL_Q)
    (hu : u ∉ Ideal.span {BSD_SchaeferPi2O_Q})
    (hv : v ∉ Ideal.span {BSD_SchaeferPi2O_Q}) :
    BSD_SchaeferDet83_Q (u * v)
      = BSD_SchaeferDet83_Q u + BSD_SchaeferDet83_Q v := by
  have h := BSD_SchaeferDigits_mul_Q u v hu hv
  show (BSD_SchaeferDigit1_Q (u * v) + BSD_SchaeferDigit3_Q (u * v)
      + BSD_SchaeferDigit1_Q (u * v) * BSD_SchaeferDigit2_Q (u * v))
    = (BSD_SchaeferDigit1_Q u + BSD_SchaeferDigit3_Q u
        + BSD_SchaeferDigit1_Q u * BSD_SchaeferDigit2_Q u)
      + (BSD_SchaeferDigit1_Q v + BSD_SchaeferDigit3_Q v
        + BSD_SchaeferDigit1_Q v * BSD_SchaeferDigit2_Q v)
  rw [h.1, h.2.1, h.2.2.1]
  exact BSD_SchaeferDet83_identity_Q _ _ _ _ _ _

theorem BSD_SchaeferDet56_mul_Q (u v : BSD_SchaeferOL_Q)
    (hu : u ∉ Ideal.span {BSD_SchaeferPi2O_Q})
    (hv : v ∉ Ideal.span {BSD_SchaeferPi2O_Q}) :
    BSD_SchaeferDet56_Q (u * v)
      = BSD_SchaeferDet56_Q u + BSD_SchaeferDet56_Q v := by
  have h := BSD_SchaeferDigits_mul_Q u v hu hv
  show (BSD_SchaeferDigit5_Q (u * v) + BSD_SchaeferDigit6_Q (u * v)
      + BSD_SchaeferDigit1_Q (u * v) * BSD_SchaeferDigit2_Q (u * v)
      + BSD_SchaeferDigit1_Q (u * v) * BSD_SchaeferDigit5_Q (u * v)
      + BSD_SchaeferDigit2_Q (u * v) * BSD_SchaeferDigit3_Q (u * v)
      + BSD_SchaeferDigit2_Q (u * v) * BSD_SchaeferDigit4_Q (u * v))
    = (BSD_SchaeferDigit5_Q u + BSD_SchaeferDigit6_Q u
        + BSD_SchaeferDigit1_Q u * BSD_SchaeferDigit2_Q u
        + BSD_SchaeferDigit1_Q u * BSD_SchaeferDigit5_Q u
        + BSD_SchaeferDigit2_Q u * BSD_SchaeferDigit3_Q u
        + BSD_SchaeferDigit2_Q u * BSD_SchaeferDigit4_Q u)
      + (BSD_SchaeferDigit5_Q v + BSD_SchaeferDigit6_Q v
        + BSD_SchaeferDigit1_Q v * BSD_SchaeferDigit2_Q v
        + BSD_SchaeferDigit1_Q v * BSD_SchaeferDigit5_Q v
        + BSD_SchaeferDigit2_Q v * BSD_SchaeferDigit3_Q v
        + BSD_SchaeferDigit2_Q v * BSD_SchaeferDigit4_Q v)
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2]
  exact BSD_SchaeferDet56_identity_Q _ _ _ _ _ _ _ _ _ _ _ _

/-- The digits of `1` vanish. -/
theorem BSD_SchaeferDigits_one_Q :
    BSD_SchaeferDigit1_Q 1 = 0 ∧ BSD_SchaeferDigit2_Q 1 = 0
    ∧ BSD_SchaeferDigit3_Q 1 = 0 ∧ BSD_SchaeferDigit4_Q 1 = 0
    ∧ BSD_SchaeferDigit5_Q 1 = 0 ∧ BSD_SchaeferDigit6_Q 1 = 0 := by
  have h := BSD_SchaeferDigits_of_presentation_Q 1 0 0 0 0 0 0 0
    (by ring)
  exact ⟨h.1.trans (by decide), h.2.1.trans (by decide),
    h.2.2.1.trans (by decide), h.2.2.2.1.trans (by decide),
    h.2.2.2.2.1.trans (by decide), h.2.2.2.2.2.trans (by decide)⟩

theorem BSD_SchaeferDet2_one_Q :
    BSD_SchaeferDet2_Q 1 = 0 :=
  BSD_SchaeferDigits_one_Q.1

theorem BSD_SchaeferDet56_one_Q :
    BSD_SchaeferDet56_Q 1 = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := BSD_SchaeferDigits_one_Q
  show (BSD_SchaeferDigit5_Q 1 + BSD_SchaeferDigit6_Q 1
      + BSD_SchaeferDigit1_Q 1 * BSD_SchaeferDigit2_Q 1
      + BSD_SchaeferDigit1_Q 1 * BSD_SchaeferDigit5_Q 1
      + BSD_SchaeferDigit2_Q 1 * BSD_SchaeferDigit3_Q 1
      + BSD_SchaeferDigit2_Q 1 * BSD_SchaeferDigit4_Q 1) = 0
  rw [h1, h2, h3, h4, h5, h6]; decide

theorem BSD_SchaeferDet83_one_Q :
    BSD_SchaeferDet83_Q 1 = 0 := by
  obtain ⟨h1, h2, h3, -⟩ := BSD_SchaeferDigits_one_Q
  show (BSD_SchaeferDigit1_Q 1 + BSD_SchaeferDigit3_Q 1
      + BSD_SchaeferDigit1_Q 1 * BSD_SchaeferDigit2_Q 1) = 0
  rw [h1, h2, h3]; decide

/-! ## The basis units: `ε`-forms and presentations -/

/-- `π₁₁ₐ = −1 + 2ε` in `L`. -/
theorem BSD_SchaeferPi11a_eps_form_Q :
    BSD_SchaeferPi11a_Q = -1 + 2 * BSD_SchaeferEps_Q := by
  simp only [BSD_SchaeferPi11a_Q, BSD_SchaeferEps_Q,
    BSD_SchaeferElt_Q, map_div₀, map_neg, map_one, map_ofNat]
  ring

/-- `π₁₁_b = ε² + 2` in `L`. -/
theorem BSD_SchaeferPi11b_eps_form_Q :
    BSD_SchaeferPi11b_Q = BSD_SchaeferEps_Q ^ 2 + 2 := by
  simp only [BSD_SchaeferPi11b_Q, BSD_SchaeferEps_Q,
    BSD_SchaeferElt_Q, map_div₀, map_neg, map_one, map_ofNat]
  linear_combination ((3 / 338 : BSD_SchaeferL_Q)
    - BSD_SchaeferTheta_Q / 2704) * BSD_SchaeferTheta_rel_Q

/-- `π₁₃ₐ = 2ε² − 2ε + 1` in `L`. -/
theorem BSD_SchaeferPi13a_eps_form_Q :
    BSD_SchaeferPi13a_Q
      = 2 * BSD_SchaeferEps_Q ^ 2 - 2 * BSD_SchaeferEps_Q + 1 := by
  simp only [BSD_SchaeferPi13a_Q, BSD_SchaeferEps_Q,
    BSD_SchaeferElt_Q, map_div₀, map_neg, map_one, map_ofNat]
  linear_combination ((3 / 169 : BSD_SchaeferL_Q)
    - BSD_SchaeferTheta_Q / 1352) * BSD_SchaeferTheta_rel_Q

/-- `π₁₃_b = −2ε² + 6ε − 1` in `L`. -/
theorem BSD_SchaeferPi13b_eps_form_Q :
    BSD_SchaeferPi13b_Q
      = -2 * BSD_SchaeferEps_Q ^ 2 + 6 * BSD_SchaeferEps_Q - 1 := by
  simp only [BSD_SchaeferPi13b_Q, BSD_SchaeferEps_Q,
    BSD_SchaeferElt_Q, map_div₀, map_neg, map_one, map_ofNat,
    map_zero, zero_mul, add_zero]
  linear_combination (-((3 / 169 : BSD_SchaeferL_Q)
    - BSD_SchaeferTheta_Q / 1352)) * BSD_SchaeferTheta_rel_Q

theorem BSD_SchaeferEpsO_coe_Q :
    (BSD_SchaeferEpsO_Q : BSD_SchaeferL_Q) = BSD_SchaeferEps_Q :=
  rfl

theorem BSD_SchaeferPi11aO_coe_Q :
    (BSD_SchaeferPi11aO_Q : BSD_SchaeferL_Q)
      = BSD_SchaeferPi11a_Q := rfl

theorem BSD_SchaeferPi11bO_coe_Q :
    (BSD_SchaeferPi11bO_Q : BSD_SchaeferL_Q)
      = BSD_SchaeferPi11b_Q := rfl

theorem BSD_SchaeferPi13aO_coe_Q :
    (BSD_SchaeferPi13aO_Q : BSD_SchaeferL_Q)
      = BSD_SchaeferPi13a_Q := rfl

theorem BSD_SchaeferPi13bO_coe_Q :
    (BSD_SchaeferPi13bO_Q : BSD_SchaeferL_Q)
      = BSD_SchaeferPi13b_Q := rfl

/-- Two elements of `𝓞_L` are equal when their images in `L` agree. -/
theorem BSD_SchaeferOL_ext_Q {x y : BSD_SchaeferOL_Q}
    (h : (x : BSD_SchaeferL_Q) = (y : BSD_SchaeferL_Q)) : x = y :=
  Subtype.ext h

/-- The presentation of `−1`: `−1 = D(1,0,0,1,1,0,0) + π₂⁷ ε`. -/
theorem BSD_SchaeferNegOne_presentation_Q :
    (-1 : BSD_SchaeferOL_Q) = 1
      + ((0 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q
      + ((0 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 2
      + ((1 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 3
      + ((1 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 4
      + ((0 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 5
      + ((0 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 6
      + BSD_SchaeferPi2O_Q ^ 7 * BSD_SchaeferBasisO_Q 0 1 0 := by
  apply BSD_SchaeferOL_ext_Q
  simp only [BSD_SchaeferCoe_add_Q, BSD_SchaeferCoe_mul_Q,
    BSD_SchaeferCoe_pow_Q, BSD_SchaeferCoe_intCast_Q,
    BSD_SchaeferCoe_one_Q, BSD_SchaeferCoe_neg_Q,
    BSD_SchaeferPi2O_coe_Q, BSD_SchaeferBasisO_coe_Q,
    BSD_SchaeferPi2_eq_one_sub_eps_Q]
  linear_combination (BSD_SchaeferEps_Q ^ 5
    - 6 * BSD_SchaeferEps_Q ^ 4 + 14 * BSD_SchaeferEps_Q ^ 3
    - 16 * BSD_SchaeferEps_Q ^ 2 + 10 * BSD_SchaeferEps_Q - 4)
    * BSD_SchaeferEps_minpoly_Q

/-- The presentation of `ε`. -/
theorem BSD_SchaeferEpsO_presentation_Q :
    BSD_SchaeferEpsO_Q = 1
      + ((1 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q
      + ((0 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 2
      + ((0 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 3
      + ((1 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 4
      + ((1 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 5
      + ((0 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 6
      + BSD_SchaeferPi2O_Q ^ 7 * BSD_SchaeferBasisO_Q 1 0 (-1) := by
  apply BSD_SchaeferOL_ext_Q
  simp only [BSD_SchaeferCoe_add_Q, BSD_SchaeferCoe_mul_Q,
    BSD_SchaeferCoe_pow_Q, BSD_SchaeferCoe_intCast_Q,
    BSD_SchaeferCoe_one_Q, BSD_SchaeferPi2O_coe_Q,
    BSD_SchaeferEpsO_coe_Q, BSD_SchaeferBasisO_coe_Q,
    BSD_SchaeferPi2_eq_one_sub_eps_Q]
  linear_combination (-BSD_SchaeferEps_Q ^ 6
    + 7 * BSD_SchaeferEps_Q ^ 5 - 20 * BSD_SchaeferEps_Q ^ 4
    + 30 * BSD_SchaeferEps_Q ^ 3 - 26 * BSD_SchaeferEps_Q ^ 2
    + 14 * BSD_SchaeferEps_Q - 4) * BSD_SchaeferEps_minpoly_Q

/-- The presentation of `π₁₁ₐ`. -/
theorem BSD_SchaeferPi11aO_presentation_Q :
    BSD_SchaeferPi11aO_Q = 1
      + ((0 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q
      + ((0 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 2
      + ((0 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 3
      + ((1 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 4
      + ((1 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 5
      + ((0 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 6
      + BSD_SchaeferPi2O_Q ^ 7 * BSD_SchaeferBasisO_Q 1 0 (-1) := by
  apply BSD_SchaeferOL_ext_Q
  simp only [BSD_SchaeferCoe_add_Q, BSD_SchaeferCoe_mul_Q,
    BSD_SchaeferCoe_pow_Q, BSD_SchaeferCoe_intCast_Q,
    BSD_SchaeferCoe_one_Q, BSD_SchaeferPi2O_coe_Q,
    BSD_SchaeferPi11aO_coe_Q, BSD_SchaeferBasisO_coe_Q,
    BSD_SchaeferPi11a_eps_form_Q,
    BSD_SchaeferPi2_eq_one_sub_eps_Q]
  linear_combination (-BSD_SchaeferEps_Q ^ 6
    + 7 * BSD_SchaeferEps_Q ^ 5 - 20 * BSD_SchaeferEps_Q ^ 4
    + 30 * BSD_SchaeferEps_Q ^ 3 - 26 * BSD_SchaeferEps_Q ^ 2
    + 14 * BSD_SchaeferEps_Q - 4) * BSD_SchaeferEps_minpoly_Q

/-- The presentation of `π₁₁_b`. -/
theorem BSD_SchaeferPi11bO_presentation_Q :
    BSD_SchaeferPi11bO_Q = 1
      + ((0 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q
      + ((1 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 2
      + ((1 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 3
      + ((0 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 4
      + ((1 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 5
      + ((1 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 6
      + BSD_SchaeferPi2O_Q ^ 7 * BSD_SchaeferBasisO_Q 0 (-1) (-1) := by
  apply BSD_SchaeferOL_ext_Q
  simp only [BSD_SchaeferCoe_add_Q, BSD_SchaeferCoe_mul_Q,
    BSD_SchaeferCoe_pow_Q, BSD_SchaeferCoe_intCast_Q,
    BSD_SchaeferCoe_one_Q, BSD_SchaeferPi2O_coe_Q,
    BSD_SchaeferPi11bO_coe_Q, BSD_SchaeferBasisO_coe_Q,
    BSD_SchaeferPi11b_eps_form_Q,
    BSD_SchaeferPi2_eq_one_sub_eps_Q]
  linear_combination (-BSD_SchaeferEps_Q ^ 6
    + 6 * BSD_SchaeferEps_Q ^ 5 - 15 * BSD_SchaeferEps_Q ^ 4
    + 21 * BSD_SchaeferEps_Q ^ 3 - 19 * BSD_SchaeferEps_Q ^ 2
    + 11 * BSD_SchaeferEps_Q - 2) * BSD_SchaeferEps_minpoly_Q

/-- The presentation of `π₁₃ₐ`. -/
theorem BSD_SchaeferPi13aO_presentation_Q :
    BSD_SchaeferPi13aO_Q = 1
      + ((0 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q
      + ((0 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 2
      + ((0 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 3
      + ((1 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 4
      + ((0 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 5
      + ((1 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 6
      + BSD_SchaeferPi2O_Q ^ 7 * BSD_SchaeferBasisO_Q 1 0 (-1) := by
  apply BSD_SchaeferOL_ext_Q
  simp only [BSD_SchaeferCoe_add_Q, BSD_SchaeferCoe_mul_Q,
    BSD_SchaeferCoe_pow_Q, BSD_SchaeferCoe_intCast_Q,
    BSD_SchaeferCoe_one_Q, BSD_SchaeferPi2O_coe_Q,
    BSD_SchaeferPi13aO_coe_Q, BSD_SchaeferBasisO_coe_Q,
    BSD_SchaeferPi13a_eps_form_Q,
    BSD_SchaeferPi2_eq_one_sub_eps_Q]
  linear_combination (-BSD_SchaeferEps_Q ^ 6
    + 7 * BSD_SchaeferEps_Q ^ 5 - 20 * BSD_SchaeferEps_Q ^ 4
    + 29 * BSD_SchaeferEps_Q ^ 3 - 22 * BSD_SchaeferEps_Q ^ 2
    + 9 * BSD_SchaeferEps_Q - 2) * BSD_SchaeferEps_minpoly_Q

/-- The presentation of `π₁₃_b`. -/
theorem BSD_SchaeferPi13bO_presentation_Q :
    BSD_SchaeferPi13bO_Q = 1
      + ((0 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q
      + ((0 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 2
      + ((1 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 3
      + ((0 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 4
      + ((0 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 5
      + ((0 : ℤ) : BSD_SchaeferOL_Q) * BSD_SchaeferPi2O_Q ^ 6
      + BSD_SchaeferPi2O_Q ^ 7 * BSD_SchaeferBasisO_Q (-1) (-1) 0 := by
  apply BSD_SchaeferOL_ext_Q
  simp only [BSD_SchaeferCoe_add_Q, BSD_SchaeferCoe_mul_Q,
    BSD_SchaeferCoe_pow_Q, BSD_SchaeferCoe_intCast_Q,
    BSD_SchaeferCoe_one_Q, BSD_SchaeferPi2O_coe_Q,
    BSD_SchaeferPi13bO_coe_Q, BSD_SchaeferBasisO_coe_Q,
    BSD_SchaeferPi13b_eps_form_Q,
    BSD_SchaeferPi2_eq_one_sub_eps_Q]
  linear_combination (-BSD_SchaeferEps_Q ^ 5
    + 5 * BSD_SchaeferEps_Q ^ 4 - 8 * BSD_SchaeferEps_Q ^ 3
    + 2 * BSD_SchaeferEps_Q ^ 2 + 5 * BSD_SchaeferEps_Q - 2)
    * BSD_SchaeferEps_minpoly_Q

/-! ## Digits and detectors of the basis units -/

theorem BSD_SchaeferDigits_neg_one_Q :
    BSD_SchaeferDigit1_Q (-1) = 0 ∧ BSD_SchaeferDigit2_Q (-1) = 0
    ∧ BSD_SchaeferDigit3_Q (-1) = 1 ∧ BSD_SchaeferDigit4_Q (-1) = 1
    ∧ BSD_SchaeferDigit5_Q (-1) = 0
    ∧ BSD_SchaeferDigit6_Q (-1) = 0 := by
  have h := BSD_SchaeferDigits_of_presentation_Q (-1)
    0 0 1 1 0 0 (BSD_SchaeferBasisO_Q 0 1 0)
    BSD_SchaeferNegOne_presentation_Q
  exact ⟨h.1.trans (by decide), h.2.1.trans (by decide),
    h.2.2.1.trans (by decide), h.2.2.2.1.trans (by decide),
    h.2.2.2.2.1.trans (by decide), h.2.2.2.2.2.trans (by decide)⟩

theorem BSD_SchaeferDigits_epsO_Q :
    BSD_SchaeferDigit1_Q BSD_SchaeferEpsO_Q = 1
    ∧ BSD_SchaeferDigit2_Q BSD_SchaeferEpsO_Q = 0
    ∧ BSD_SchaeferDigit3_Q BSD_SchaeferEpsO_Q = 0
    ∧ BSD_SchaeferDigit4_Q BSD_SchaeferEpsO_Q = 1
    ∧ BSD_SchaeferDigit5_Q BSD_SchaeferEpsO_Q = 1
    ∧ BSD_SchaeferDigit6_Q BSD_SchaeferEpsO_Q = 0 := by
  have h := BSD_SchaeferDigits_of_presentation_Q
    BSD_SchaeferEpsO_Q 1 0 0 1 1 0 (BSD_SchaeferBasisO_Q 1 0 (-1))
    BSD_SchaeferEpsO_presentation_Q
  exact ⟨h.1.trans (by decide), h.2.1.trans (by decide),
    h.2.2.1.trans (by decide), h.2.2.2.1.trans (by decide),
    h.2.2.2.2.1.trans (by decide), h.2.2.2.2.2.trans (by decide)⟩

theorem BSD_SchaeferDigits_pi11aO_Q :
    BSD_SchaeferDigit1_Q BSD_SchaeferPi11aO_Q = 0
    ∧ BSD_SchaeferDigit2_Q BSD_SchaeferPi11aO_Q = 0
    ∧ BSD_SchaeferDigit3_Q BSD_SchaeferPi11aO_Q = 0
    ∧ BSD_SchaeferDigit4_Q BSD_SchaeferPi11aO_Q = 1
    ∧ BSD_SchaeferDigit5_Q BSD_SchaeferPi11aO_Q = 1
    ∧ BSD_SchaeferDigit6_Q BSD_SchaeferPi11aO_Q = 0 := by
  have h := BSD_SchaeferDigits_of_presentation_Q
    BSD_SchaeferPi11aO_Q 0 0 0 1 1 0 (BSD_SchaeferBasisO_Q 1 0 (-1))
    BSD_SchaeferPi11aO_presentation_Q
  exact ⟨h.1.trans (by decide), h.2.1.trans (by decide),
    h.2.2.1.trans (by decide), h.2.2.2.1.trans (by decide),
    h.2.2.2.2.1.trans (by decide), h.2.2.2.2.2.trans (by decide)⟩

theorem BSD_SchaeferDigits_pi11bO_Q :
    BSD_SchaeferDigit1_Q BSD_SchaeferPi11bO_Q = 0
    ∧ BSD_SchaeferDigit2_Q BSD_SchaeferPi11bO_Q = 1
    ∧ BSD_SchaeferDigit3_Q BSD_SchaeferPi11bO_Q = 1
    ∧ BSD_SchaeferDigit4_Q BSD_SchaeferPi11bO_Q = 0
    ∧ BSD_SchaeferDigit5_Q BSD_SchaeferPi11bO_Q = 1
    ∧ BSD_SchaeferDigit6_Q BSD_SchaeferPi11bO_Q = 1 := by
  have h := BSD_SchaeferDigits_of_presentation_Q
    BSD_SchaeferPi11bO_Q 0 1 1 0 1 1
    (BSD_SchaeferBasisO_Q 0 (-1) (-1))
    BSD_SchaeferPi11bO_presentation_Q
  exact ⟨h.1.trans (by decide), h.2.1.trans (by decide),
    h.2.2.1.trans (by decide), h.2.2.2.1.trans (by decide),
    h.2.2.2.2.1.trans (by decide), h.2.2.2.2.2.trans (by decide)⟩

theorem BSD_SchaeferDigits_pi13aO_Q :
    BSD_SchaeferDigit1_Q BSD_SchaeferPi13aO_Q = 0
    ∧ BSD_SchaeferDigit2_Q BSD_SchaeferPi13aO_Q = 0
    ∧ BSD_SchaeferDigit3_Q BSD_SchaeferPi13aO_Q = 0
    ∧ BSD_SchaeferDigit4_Q BSD_SchaeferPi13aO_Q = 1
    ∧ BSD_SchaeferDigit5_Q BSD_SchaeferPi13aO_Q = 0
    ∧ BSD_SchaeferDigit6_Q BSD_SchaeferPi13aO_Q = 1 := by
  have h := BSD_SchaeferDigits_of_presentation_Q
    BSD_SchaeferPi13aO_Q 0 0 0 1 0 1 (BSD_SchaeferBasisO_Q 1 0 (-1))
    BSD_SchaeferPi13aO_presentation_Q
  exact ⟨h.1.trans (by decide), h.2.1.trans (by decide),
    h.2.2.1.trans (by decide), h.2.2.2.1.trans (by decide),
    h.2.2.2.2.1.trans (by decide), h.2.2.2.2.2.trans (by decide)⟩

theorem BSD_SchaeferDigits_pi13bO_Q :
    BSD_SchaeferDigit1_Q BSD_SchaeferPi13bO_Q = 0
    ∧ BSD_SchaeferDigit2_Q BSD_SchaeferPi13bO_Q = 0
    ∧ BSD_SchaeferDigit3_Q BSD_SchaeferPi13bO_Q = 1
    ∧ BSD_SchaeferDigit4_Q BSD_SchaeferPi13bO_Q = 0
    ∧ BSD_SchaeferDigit5_Q BSD_SchaeferPi13bO_Q = 0
    ∧ BSD_SchaeferDigit6_Q BSD_SchaeferPi13bO_Q = 0 := by
  have h := BSD_SchaeferDigits_of_presentation_Q
    BSD_SchaeferPi13bO_Q 0 0 1 0 0 0
    (BSD_SchaeferBasisO_Q (-1) (-1) 0)
    BSD_SchaeferPi13bO_presentation_Q
  exact ⟨h.1.trans (by decide), h.2.1.trans (by decide),
    h.2.2.1.trans (by decide), h.2.2.2.1.trans (by decide),
    h.2.2.2.2.1.trans (by decide), h.2.2.2.2.2.trans (by decide)⟩

theorem BSD_SchaeferDet_neg_one_Q :
    BSD_SchaeferDet2_Q (-1) = 0 ∧ BSD_SchaeferDet56_Q (-1) = 0
    ∧ BSD_SchaeferDet83_Q (-1) = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := BSD_SchaeferDigits_neg_one_Q
  refine ⟨h1, ?_, ?_⟩
  · show (BSD_SchaeferDigit5_Q (-1) + BSD_SchaeferDigit6_Q (-1)
        + BSD_SchaeferDigit1_Q (-1) * BSD_SchaeferDigit2_Q (-1)
        + BSD_SchaeferDigit1_Q (-1) * BSD_SchaeferDigit5_Q (-1)
        + BSD_SchaeferDigit2_Q (-1) * BSD_SchaeferDigit3_Q (-1)
        + BSD_SchaeferDigit2_Q (-1) * BSD_SchaeferDigit4_Q (-1))
      = 0
    rw [h1, h2, h3, h4, h5, h6]; decide
  · show (BSD_SchaeferDigit1_Q (-1) + BSD_SchaeferDigit3_Q (-1)
        + BSD_SchaeferDigit1_Q (-1) * BSD_SchaeferDigit2_Q (-1))
      = 1
    rw [h1, h2, h3]; decide

theorem BSD_SchaeferDet_epsO_Q :
    BSD_SchaeferDet2_Q BSD_SchaeferEpsO_Q = 1
    ∧ BSD_SchaeferDet56_Q BSD_SchaeferEpsO_Q = 0
    ∧ BSD_SchaeferDet83_Q BSD_SchaeferEpsO_Q = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := BSD_SchaeferDigits_epsO_Q
  refine ⟨h1, ?_, ?_⟩
  · show (BSD_SchaeferDigit5_Q BSD_SchaeferEpsO_Q
        + BSD_SchaeferDigit6_Q BSD_SchaeferEpsO_Q
        + BSD_SchaeferDigit1_Q BSD_SchaeferEpsO_Q
          * BSD_SchaeferDigit2_Q BSD_SchaeferEpsO_Q
        + BSD_SchaeferDigit1_Q BSD_SchaeferEpsO_Q
          * BSD_SchaeferDigit5_Q BSD_SchaeferEpsO_Q
        + BSD_SchaeferDigit2_Q BSD_SchaeferEpsO_Q
          * BSD_SchaeferDigit3_Q BSD_SchaeferEpsO_Q
        + BSD_SchaeferDigit2_Q BSD_SchaeferEpsO_Q
          * BSD_SchaeferDigit4_Q BSD_SchaeferEpsO_Q) = 0
    rw [h1, h2, h3, h4, h5, h6]; decide
  · show (BSD_SchaeferDigit1_Q BSD_SchaeferEpsO_Q
        + BSD_SchaeferDigit3_Q BSD_SchaeferEpsO_Q
        + BSD_SchaeferDigit1_Q BSD_SchaeferEpsO_Q
          * BSD_SchaeferDigit2_Q BSD_SchaeferEpsO_Q) = 1
    rw [h1, h2, h3]; decide

theorem BSD_SchaeferDet_pi11aO_Q :
    BSD_SchaeferDet2_Q BSD_SchaeferPi11aO_Q = 0
    ∧ BSD_SchaeferDet56_Q BSD_SchaeferPi11aO_Q = 1
    ∧ BSD_SchaeferDet83_Q BSD_SchaeferPi11aO_Q = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := BSD_SchaeferDigits_pi11aO_Q
  refine ⟨h1, ?_, ?_⟩
  · show (BSD_SchaeferDigit5_Q BSD_SchaeferPi11aO_Q
        + BSD_SchaeferDigit6_Q BSD_SchaeferPi11aO_Q
        + BSD_SchaeferDigit1_Q BSD_SchaeferPi11aO_Q
          * BSD_SchaeferDigit2_Q BSD_SchaeferPi11aO_Q
        + BSD_SchaeferDigit1_Q BSD_SchaeferPi11aO_Q
          * BSD_SchaeferDigit5_Q BSD_SchaeferPi11aO_Q
        + BSD_SchaeferDigit2_Q BSD_SchaeferPi11aO_Q
          * BSD_SchaeferDigit3_Q BSD_SchaeferPi11aO_Q
        + BSD_SchaeferDigit2_Q BSD_SchaeferPi11aO_Q
          * BSD_SchaeferDigit4_Q BSD_SchaeferPi11aO_Q) = 1
    rw [h1, h2, h3, h4, h5, h6]; decide
  · show (BSD_SchaeferDigit1_Q BSD_SchaeferPi11aO_Q
        + BSD_SchaeferDigit3_Q BSD_SchaeferPi11aO_Q
        + BSD_SchaeferDigit1_Q BSD_SchaeferPi11aO_Q
          * BSD_SchaeferDigit2_Q BSD_SchaeferPi11aO_Q) = 0
    rw [h1, h2, h3]; decide

theorem BSD_SchaeferDet_pi11bO_Q :
    BSD_SchaeferDet2_Q BSD_SchaeferPi11bO_Q = 0
    ∧ BSD_SchaeferDet56_Q BSD_SchaeferPi11bO_Q = 1
    ∧ BSD_SchaeferDet83_Q BSD_SchaeferPi11bO_Q = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := BSD_SchaeferDigits_pi11bO_Q
  refine ⟨h1, ?_, ?_⟩
  · show (BSD_SchaeferDigit5_Q BSD_SchaeferPi11bO_Q
        + BSD_SchaeferDigit6_Q BSD_SchaeferPi11bO_Q
        + BSD_SchaeferDigit1_Q BSD_SchaeferPi11bO_Q
          * BSD_SchaeferDigit2_Q BSD_SchaeferPi11bO_Q
        + BSD_SchaeferDigit1_Q BSD_SchaeferPi11bO_Q
          * BSD_SchaeferDigit5_Q BSD_SchaeferPi11bO_Q
        + BSD_SchaeferDigit2_Q BSD_SchaeferPi11bO_Q
          * BSD_SchaeferDigit3_Q BSD_SchaeferPi11bO_Q
        + BSD_SchaeferDigit2_Q BSD_SchaeferPi11bO_Q
          * BSD_SchaeferDigit4_Q BSD_SchaeferPi11bO_Q) = 1
    rw [h1, h2, h3, h4, h5, h6]; decide
  · show (BSD_SchaeferDigit1_Q BSD_SchaeferPi11bO_Q
        + BSD_SchaeferDigit3_Q BSD_SchaeferPi11bO_Q
        + BSD_SchaeferDigit1_Q BSD_SchaeferPi11bO_Q
          * BSD_SchaeferDigit2_Q BSD_SchaeferPi11bO_Q) = 1
    rw [h1, h2, h3]; decide

theorem BSD_SchaeferDet_pi13aO_Q :
    BSD_SchaeferDet2_Q BSD_SchaeferPi13aO_Q = 0
    ∧ BSD_SchaeferDet56_Q BSD_SchaeferPi13aO_Q = 1
    ∧ BSD_SchaeferDet83_Q BSD_SchaeferPi13aO_Q = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := BSD_SchaeferDigits_pi13aO_Q
  refine ⟨h1, ?_, ?_⟩
  · show (BSD_SchaeferDigit5_Q BSD_SchaeferPi13aO_Q
        + BSD_SchaeferDigit6_Q BSD_SchaeferPi13aO_Q
        + BSD_SchaeferDigit1_Q BSD_SchaeferPi13aO_Q
          * BSD_SchaeferDigit2_Q BSD_SchaeferPi13aO_Q
        + BSD_SchaeferDigit1_Q BSD_SchaeferPi13aO_Q
          * BSD_SchaeferDigit5_Q BSD_SchaeferPi13aO_Q
        + BSD_SchaeferDigit2_Q BSD_SchaeferPi13aO_Q
          * BSD_SchaeferDigit3_Q BSD_SchaeferPi13aO_Q
        + BSD_SchaeferDigit2_Q BSD_SchaeferPi13aO_Q
          * BSD_SchaeferDigit4_Q BSD_SchaeferPi13aO_Q) = 1
    rw [h1, h2, h3, h4, h5, h6]; decide
  · show (BSD_SchaeferDigit1_Q BSD_SchaeferPi13aO_Q
        + BSD_SchaeferDigit3_Q BSD_SchaeferPi13aO_Q
        + BSD_SchaeferDigit1_Q BSD_SchaeferPi13aO_Q
          * BSD_SchaeferDigit2_Q BSD_SchaeferPi13aO_Q) = 0
    rw [h1, h2, h3]; decide

theorem BSD_SchaeferDet_pi13bO_Q :
    BSD_SchaeferDet2_Q BSD_SchaeferPi13bO_Q = 0
    ∧ BSD_SchaeferDet56_Q BSD_SchaeferPi13bO_Q = 0
    ∧ BSD_SchaeferDet83_Q BSD_SchaeferPi13bO_Q = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := BSD_SchaeferDigits_pi13bO_Q
  refine ⟨h1, ?_, ?_⟩
  · show (BSD_SchaeferDigit5_Q BSD_SchaeferPi13bO_Q
        + BSD_SchaeferDigit6_Q BSD_SchaeferPi13bO_Q
        + BSD_SchaeferDigit1_Q BSD_SchaeferPi13bO_Q
          * BSD_SchaeferDigit2_Q BSD_SchaeferPi13bO_Q
        + BSD_SchaeferDigit1_Q BSD_SchaeferPi13bO_Q
          * BSD_SchaeferDigit5_Q BSD_SchaeferPi13bO_Q
        + BSD_SchaeferDigit2_Q BSD_SchaeferPi13bO_Q
          * BSD_SchaeferDigit3_Q BSD_SchaeferPi13bO_Q
        + BSD_SchaeferDigit2_Q BSD_SchaeferPi13bO_Q
          * BSD_SchaeferDigit4_Q BSD_SchaeferPi13bO_Q) = 0
    rw [h1, h2, h3, h4, h5, h6]; decide
  · show (BSD_SchaeferDigit1_Q BSD_SchaeferPi13bO_Q
        + BSD_SchaeferDigit3_Q BSD_SchaeferPi13bO_Q
        + BSD_SchaeferDigit1_Q BSD_SchaeferPi13bO_Q
          * BSD_SchaeferDigit2_Q BSD_SchaeferPi13bO_Q) = 1
    rw [h1, h2, h3]; decide

/-! ## The valuation table at `𝔭₂` -/

theorem BSD_SchaeferPi11aO_not_mem_pi2O_Q :
    BSD_SchaeferPi11aO_Q ∉ Ideal.span {BSD_SchaeferPi2O_Q} :=
  BSD_SchaeferNotMem_of_absNorm_Q (by
    rw [BSD_SchaeferPi2O_absNorm_Q, BSD_SchaeferPi11aO_absNorm_Q]
    decide)

theorem BSD_SchaeferPi11bO_not_mem_pi2O_Q :
    BSD_SchaeferPi11bO_Q ∉ Ideal.span {BSD_SchaeferPi2O_Q} :=
  BSD_SchaeferNotMem_of_absNorm_Q (by
    rw [BSD_SchaeferPi2O_absNorm_Q, BSD_SchaeferPi11bO_absNorm_Q]
    decide)

theorem BSD_SchaeferPi13aO_not_mem_pi2O_Q :
    BSD_SchaeferPi13aO_Q ∉ Ideal.span {BSD_SchaeferPi2O_Q} :=
  BSD_SchaeferNotMem_of_absNorm_Q (by
    rw [BSD_SchaeferPi2O_absNorm_Q, BSD_SchaeferPi13aO_absNorm_Q]
    decide)

theorem BSD_SchaeferPi13bO_not_mem_pi2O_Q :
    BSD_SchaeferPi13bO_Q ∉ Ideal.span {BSD_SchaeferPi2O_Q} :=
  BSD_SchaeferNotMem_of_absNorm_Q (by
    rw [BSD_SchaeferPi2O_absNorm_Q, BSD_SchaeferPi13bO_absNorm_Q]
    decide)

theorem BSD_SchaeferOne_not_mem_pi2O_Q :
    (1 : BSD_SchaeferOL_Q) ∉ Ideal.span {BSD_SchaeferPi2O_Q} := by
  intro h
  have htop : Ideal.span {BSD_SchaeferPi2O_Q} = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ h isUnit_one
  have h2 := congrArg Ideal.absNorm htop
  rw [BSD_SchaeferPi2O_absNorm_Q, Ideal.absNorm_top] at h2
  norm_num at h2

/-- No basis element except `π₂` itself lies in `𝔭₂`. -/
theorem BSD_SchaeferUO_not_mem_pi2O_Q (j : Fin 7) (hj : j ≠ 2) :
    BSD_SchaeferUO_Q j ∉ Ideal.span {BSD_SchaeferPi2O_Q} := by
  fin_cases j
  · apply BSD_SchaeferNotMem_of_absNorm_Q
    simp [BSD_SchaeferUO_Q, BSD_SchaeferNegOne_span_top_Q,
      Ideal.absNorm_top, BSD_SchaeferPi2O_absNorm_Q,
      BSD_SchaeferPi2O_norm_Q]
  · apply BSD_SchaeferNotMem_of_absNorm_Q
    simp [BSD_SchaeferUO_Q, BSD_SchaeferEpsO_span_top_Q,
      Ideal.absNorm_top, BSD_SchaeferPi2O_absNorm_Q,
      BSD_SchaeferPi2O_norm_Q]
  · exact (hj rfl).elim
  · exact BSD_SchaeferPi11aO_not_mem_pi2O_Q
  · exact BSD_SchaeferPi11bO_not_mem_pi2O_Q
  · exact BSD_SchaeferPi13aO_not_mem_pi2O_Q
  · exact BSD_SchaeferPi13bO_not_mem_pi2O_Q

/-- The valuation table at `𝔭₂`. -/
theorem BSD_SchaeferFactorization_at_pi2O_Q (j : Fin 7) :
    (factorization (Ideal.span {BSD_SchaeferUO_Q j}))
        (Ideal.span {BSD_SchaeferPi2O_Q})
      = if j = 2 then 1 else 0 := by
  fin_cases j <;>
    simp [BSD_SchaeferUO_Q, BSD_SchaeferFactorization_pi2O_Q,
      BSD_SchaeferFactorization_pi11aO_Q,
      BSD_SchaeferFactorization_pi11bO_Q,
      BSD_SchaeferFactorization_pi13aO_Q,
      BSD_SchaeferFactorization_pi13bO_Q,
      BSD_SchaeferEpsO_span_top_Q,
      BSD_SchaeferNegOne_span_top_Q,
      BSD_SchaeferFactorization_top_Q,
      BSD_SchaeferSpan_singleton_ne_Q
        BSD_SchaeferPi2O_not_mem_pi11aO_Q,
      BSD_SchaeferSpan_singleton_ne_Q
        BSD_SchaeferPi2O_not_mem_pi11bO_Q,
      BSD_SchaeferSpan_singleton_ne_Q
        BSD_SchaeferPi2O_not_mem_pi13aO_Q,
      BSD_SchaeferSpan_singleton_ne_Q
        BSD_SchaeferPi2O_not_mem_pi13bO_Q]

/-! ## Detectors on products and on the unit part -/

/-- A product of `𝔭₂`-units is a `𝔭₂`-unit. -/
theorem BSD_SchaeferProd_not_mem_pi2O_Q (s : Finset (Fin 7))
    (f : Fin 7 → BSD_SchaeferOL_Q)
    (hf : ∀ j ∈ s, f j ∉ Ideal.span {BSD_SchaeferPi2O_Q}) :
    (∏ j ∈ s, f j) ∉ Ideal.span {BSD_SchaeferPi2O_Q} := by
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty]
    exact BSD_SchaeferOne_not_mem_pi2O_Q
  | insert a s has ih =>
    rw [Finset.prod_insert has]
    intro h
    have hprime : (Ideal.span {BSD_SchaeferPi2O_Q}).IsPrime :=
      BSD_SchaeferPi2O_prime_Q
    rcases (hprime.mul_mem_iff_mem_or_mem).mp h with h | h
    · exact hf a (Finset.mem_insert_self a s) h
    · exact ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)) h

/-- The detectors are additive over finite products of
    `𝔭₂`-units. -/
theorem BSD_SchaeferDet_prod_Q (H : BSD_SchaeferOL_Q → ZMod 2)
    (h1 : H 1 = 0)
    (hmul : ∀ u v : BSD_SchaeferOL_Q,
      u ∉ Ideal.span {BSD_SchaeferPi2O_Q} →
      v ∉ Ideal.span {BSD_SchaeferPi2O_Q} → H (u * v) = H u + H v)
    (s : Finset (Fin 7)) (f : Fin 7 → BSD_SchaeferOL_Q)
    (hf : ∀ j ∈ s, f j ∉ Ideal.span {BSD_SchaeferPi2O_Q}) :
    H (∏ j ∈ s, f j) = ∑ j ∈ s, H (f j) := by
  induction s using Finset.induction with
  | empty => simp [h1]
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has,
      hmul _ _ (hf a (Finset.mem_insert_self a s))
        (BSD_SchaeferProd_not_mem_pi2O_Q s f
          (fun j hj => hf j (Finset.mem_insert_of_mem hj))),
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

theorem BSD_SchaeferUPart_factor_not_mem_Q (e : Fin 7 → ZMod 2)
    (j : Fin 7) (hj : j ≠ 2) :
    BSD_SchaeferUO_Q j ^ (e j).val
      ∉ Ideal.span {BSD_SchaeferPi2O_Q} := by
  have hval : (e j).val = 0 ∨ (e j).val = 1 := by
    have h : (e j).val < 2 := ZMod.val_lt _
    omega
  rcases hval with h | h
  · rw [h, pow_zero]; exact BSD_SchaeferOne_not_mem_pi2O_Q
  · rw [h, pow_one]; exact BSD_SchaeferUO_not_mem_pi2O_Q j hj

theorem BSD_SchaeferDet2_UO_Q (j : Fin 7) (hj : j ≠ 2) :
    BSD_SchaeferDet2_Q (BSD_SchaeferUO_Q j)
      = ![0, 1, 0, 0, 0, 0, 0] j := by
  fin_cases j
  · simp [BSD_SchaeferUO_Q, BSD_SchaeferDet_neg_one_Q]
  · simp [BSD_SchaeferUO_Q, BSD_SchaeferDet_epsO_Q]
  · exact (hj rfl).elim
  · simp [BSD_SchaeferUO_Q, BSD_SchaeferDet_pi11aO_Q]
  · simp [BSD_SchaeferUO_Q, BSD_SchaeferDet_pi11bO_Q]
  · simp [BSD_SchaeferUO_Q, BSD_SchaeferDet_pi13aO_Q]
  · simp [BSD_SchaeferUO_Q, BSD_SchaeferDet_pi13bO_Q]

theorem BSD_SchaeferDet56_UO_Q (j : Fin 7) (hj : j ≠ 2) :
    BSD_SchaeferDet56_Q (BSD_SchaeferUO_Q j)
      = ![0, 0, 0, 1, 1, 1, 0] j := by
  fin_cases j
  · simp [BSD_SchaeferUO_Q, (BSD_SchaeferDet_neg_one_Q).2.1]
  · simp [BSD_SchaeferUO_Q, (BSD_SchaeferDet_epsO_Q).2.1]
  · exact (hj rfl).elim
  · simp [BSD_SchaeferUO_Q, (BSD_SchaeferDet_pi11aO_Q).2.1]
  · simp [BSD_SchaeferUO_Q, (BSD_SchaeferDet_pi11bO_Q).2.1]
  · simp [BSD_SchaeferUO_Q, (BSD_SchaeferDet_pi13aO_Q).2.1]
  · simp [BSD_SchaeferUO_Q, (BSD_SchaeferDet_pi13bO_Q).2.1]

theorem BSD_SchaeferDet83_UO_Q (j : Fin 7) (hj : j ≠ 2) :
    BSD_SchaeferDet83_Q (BSD_SchaeferUO_Q j)
      = ![1, 1, 0, 0, 1, 0, 1] j := by
  fin_cases j
  · simp [BSD_SchaeferUO_Q, (BSD_SchaeferDet_neg_one_Q).2.2]
  · simp [BSD_SchaeferUO_Q, (BSD_SchaeferDet_epsO_Q).2.2]
  · exact (hj rfl).elim
  · simp [BSD_SchaeferUO_Q, (BSD_SchaeferDet_pi11aO_Q).2.2]
  · simp [BSD_SchaeferUO_Q, (BSD_SchaeferDet_pi11bO_Q).2.2]
  · simp [BSD_SchaeferUO_Q, (BSD_SchaeferDet_pi13aO_Q).2.2]
  · simp [BSD_SchaeferUO_Q, (BSD_SchaeferDet_pi13bO_Q).2.2]

theorem BSD_SchaeferDet2_factor_Q (e : Fin 7 → ZMod 2) (j : Fin 7)
    (hj : j ≠ 2) :
    BSD_SchaeferDet2_Q (BSD_SchaeferUO_Q j ^ (e j).val)
      = (e j) * ![0, 1, 0, 0, 0, 0, 0] j := by
  have hval : (e j).val = 0 ∨ (e j).val = 1 := by
    have h : (e j).val < 2 := ZMod.val_lt _
    omega
  rcases hval with h | h
  · have hej : e j = 0 := (BSD_zmod2_val_eq_zero_Q _).mp h
    rw [h, pow_zero, BSD_SchaeferDet2_one_Q, hej, zero_mul]
  · have hej : e j = 1 := by
      have h01 : ∀ x : ZMod 2, x.val = 1 → x = 1 := by decide
      exact h01 _ h
    rw [h, pow_one, BSD_SchaeferDet2_UO_Q j hj, hej, one_mul]

theorem BSD_SchaeferDet56_factor_Q (e : Fin 7 → ZMod 2) (j : Fin 7)
    (hj : j ≠ 2) :
    BSD_SchaeferDet56_Q (BSD_SchaeferUO_Q j ^ (e j).val)
      = (e j) * ![0, 0, 0, 1, 1, 1, 0] j := by
  have hval : (e j).val = 0 ∨ (e j).val = 1 := by
    have h : (e j).val < 2 := ZMod.val_lt _
    omega
  rcases hval with h | h
  · have hej : e j = 0 := (BSD_zmod2_val_eq_zero_Q _).mp h
    rw [h, pow_zero, BSD_SchaeferDet56_one_Q, hej, zero_mul]
  · have hej : e j = 1 := by
      have h01 : ∀ x : ZMod 2, x.val = 1 → x = 1 := by decide
      exact h01 _ h
    rw [h, pow_one, BSD_SchaeferDet56_UO_Q j hj, hej, one_mul]

theorem BSD_SchaeferDet83_factor_Q (e : Fin 7 → ZMod 2) (j : Fin 7)
    (hj : j ≠ 2) :
    BSD_SchaeferDet83_Q (BSD_SchaeferUO_Q j ^ (e j).val)
      = (e j) * ![1, 1, 0, 0, 1, 0, 1] j := by
  have hval : (e j).val = 0 ∨ (e j).val = 1 := by
    have h : (e j).val < 2 := ZMod.val_lt _
    omega
  rcases hval with h | h
  · have hej : e j = 0 := (BSD_zmod2_val_eq_zero_Q _).mp h
    rw [h, pow_zero, BSD_SchaeferDet83_one_Q, hej, zero_mul]
  · have hej : e j = 1 := by
      have h01 : ∀ x : ZMod 2, x.val = 1 → x = 1 := by decide
      exact h01 _ h
    rw [h, pow_one, BSD_SchaeferDet83_UO_Q j hj, hej, one_mul]

theorem BSD_SchaeferDet2_UPart_Q (e : Fin 7 → ZMod 2) :
    BSD_SchaeferDet2_Q (BSD_SchaeferUPart_Q 2 e)
      = BSD_SchaeferDot_Q ![0, 1, 0, 0, 0, 0, 0] e := by
  show BSD_SchaeferDet2_Q
      (∏ j ∈ Finset.univ \ {2}, BSD_SchaeferUO_Q j ^ (e j).val) = _
  rw [BSD_SchaeferDet_prod_Q BSD_SchaeferDet2_Q
    BSD_SchaeferDet2_one_Q BSD_SchaeferDet2_mul_Q _ _
    (fun j hj => BSD_SchaeferUPart_factor_not_mem_Q e j
      (Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp hj).2))]
  trans ∑ j ∈ Finset.univ \ {2}, (e j) * ![0, 1, 0, 0, 0, 0, 0] j
  · exact Finset.sum_congr rfl (fun j hj =>
      BSD_SchaeferDet2_factor_Q e j
        (Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp hj).2))
  · trans ∑ j : Fin 7, (e j) * ![0, 1, 0, 0, 0, 0, 0] j
    · exact Finset.sum_subset (Finset.subset_univ _)
        (fun j _ hj2 => by
          have hj : j = 2 := by
            by_contra hne
            exact hj2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j,
              Finset.notMem_singleton.mpr hne⟩)
          rw [hj]; simp)
    · show (∑ j, (e j) * ![0, 1, 0, 0, 0, 0, 0] j)
          = ∑ i, ![0, 1, 0, 0, 0, 0, 0] i * e i
      exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

theorem BSD_SchaeferDet56_UPart_Q (e : Fin 7 → ZMod 2) :
    BSD_SchaeferDet56_Q (BSD_SchaeferUPart_Q 2 e)
      = BSD_SchaeferDot_Q ![0, 0, 0, 1, 1, 1, 0] e := by
  show BSD_SchaeferDet56_Q
      (∏ j ∈ Finset.univ \ {2}, BSD_SchaeferUO_Q j ^ (e j).val) = _
  rw [BSD_SchaeferDet_prod_Q BSD_SchaeferDet56_Q
    BSD_SchaeferDet56_one_Q BSD_SchaeferDet56_mul_Q _ _
    (fun j hj => BSD_SchaeferUPart_factor_not_mem_Q e j
      (Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp hj).2))]
  trans ∑ j ∈ Finset.univ \ {2}, (e j) * ![0, 0, 0, 1, 1, 1, 0] j
  · exact Finset.sum_congr rfl (fun j hj =>
      BSD_SchaeferDet56_factor_Q e j
        (Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp hj).2))
  · trans ∑ j : Fin 7, (e j) * ![0, 0, 0, 1, 1, 1, 0] j
    · exact Finset.sum_subset (Finset.subset_univ _)
        (fun j _ hj2 => by
          have hj : j = 2 := by
            by_contra hne
            exact hj2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j,
              Finset.notMem_singleton.mpr hne⟩)
          rw [hj]; simp)
    · show (∑ j, (e j) * ![0, 0, 0, 1, 1, 1, 0] j)
          = ∑ i, ![0, 0, 0, 1, 1, 1, 0] i * e i
      exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

theorem BSD_SchaeferDet83_UPart_Q (e : Fin 7 → ZMod 2) :
    BSD_SchaeferDet83_Q (BSD_SchaeferUPart_Q 2 e)
      = BSD_SchaeferDot_Q ![1, 1, 0, 0, 1, 0, 1] e := by
  show BSD_SchaeferDet83_Q
      (∏ j ∈ Finset.univ \ {2}, BSD_SchaeferUO_Q j ^ (e j).val) = _
  rw [BSD_SchaeferDet_prod_Q BSD_SchaeferDet83_Q
    BSD_SchaeferDet83_one_Q BSD_SchaeferDet83_mul_Q _ _
    (fun j hj => BSD_SchaeferUPart_factor_not_mem_Q e j
      (Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp hj).2))]
  trans ∑ j ∈ Finset.univ \ {2}, (e j) * ![1, 1, 0, 0, 1, 0, 1] j
  · exact Finset.sum_congr rfl (fun j hj =>
      BSD_SchaeferDet83_factor_Q e j
        (Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp hj).2))
  · trans ∑ j : Fin 7, (e j) * ![1, 1, 0, 0, 1, 0, 1] j
    · exact Finset.sum_subset (Finset.subset_univ _)
        (fun j _ hj2 => by
          have hj : j = 2 := by
            by_contra hne
            exact hj2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j,
              Finset.notMem_singleton.mpr hne⟩)
          rw [hj]; simp)
    · show (∑ j, (e j) * ![1, 1, 0, 0, 1, 0, 1] j)
          = ∑ i, ![1, 1, 0, 0, 1, 0, 1] i * e i
      exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

/-! ## The headline at `2` -/

/-- **The local conditions at `2`** (certificate rows `4`, `2`,
    `56`, `83`): they hold of `e` iff `W0 e` has valuation `0` at
    `𝔭₂` and the three digit detectors vanish on the unit part of
    `W0 e` at `𝔭₂`. -/
theorem BSD_SchaeferLocalCond2_Q (e : Fin 7 → ZMod 2) :
    (BSD_SchaeferDot_Q ![0, 0, 1, 0, 0, 0, 0] e = 0
      ∧ BSD_SchaeferDot_Q ![0, 1, 0, 0, 0, 0, 0] e = 0
      ∧ BSD_SchaeferDot_Q ![0, 0, 0, 1, 1, 1, 0] e = 0
      ∧ BSD_SchaeferDot_Q ![1, 1, 0, 0, 1, 0, 1] e = 0)
    ↔ ((factorization (Ideal.span {BSD_SchaeferW0_Q e}))
          (Ideal.span {BSD_SchaeferPi2O_Q}) = 0
        ∧ BSD_SchaeferDet2_Q (BSD_SchaeferUPart_Q 2 e) = 0
        ∧ BSD_SchaeferDet56_Q (BSD_SchaeferUPart_Q 2 e) = 0
        ∧ BSD_SchaeferDet83_Q (BSD_SchaeferUPart_Q 2 e) = 0) := by
  have hD2 : BSD_SchaeferDot_Q ![0, 0, 1, 0, 0, 0, 0] e = e 2 := by
    simp [BSD_SchaeferDot_Q, Fin.sum_univ_seven]
  have hfact : (factorization (Ideal.span {BSD_SchaeferW0_Q e}))
      (Ideal.span {BSD_SchaeferPi2O_Q}) = (e 2).val :=
    BSD_SchaeferFactorization_W0_Q
      BSD_SchaeferFactorization_at_pi2O_Q e
  rw [hD2, hfact, BSD_SchaeferDet2_UPart_Q,
    BSD_SchaeferDet56_UPart_Q, BSD_SchaeferDet83_UPart_Q]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨(BSD_zmod2_val_eq_zero_Q _).mpr h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨(BSD_zmod2_val_eq_zero_Q _).mp h1, h2, h3, h4⟩

end Towers.BSD
