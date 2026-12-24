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
