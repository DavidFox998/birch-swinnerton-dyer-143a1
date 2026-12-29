import Mathlib
import Towers.BSD.BSD_HMW_BC_C2a
import Towers.BSD.BSD_HMW_BC_C2b

/-!
# BSD_HMW_BC_C2Gen — (c) programme Stage C2, generation brick C2Gen (Stage 1: (GD), (G0), C2gen-1)

PIN: build-head tree, Lean / Mathlib **v4.12.0**. Imports: Mathlib,
`Towers.BSD.BSD_HMW_BC_C2a` (landed) — the restriction package (D1);
`Towers.BSD.BSD_HMW_BC_C2b` (landed) — the decomposition group (D3).
Statements frozen in `C2GEN-SCOPING-2026-12-14.md` §2; this stage
builds (GD), the (G0) ring-of-integers package over the fixed field,
and the ℕ-carry lemma C2gen-1.

This is the generation brick feeding the C2c re-fire: its later
stages prove (L6′)⇐ as (G3), the assembly lemma in `H`-form. This
module makes NO C2-level and NO (c)-level claim.

## Caveats carried forward (printed, not absorbed)

* The instance-binder caveat from L1/T4/B4 stands: L3 still owes
  the A3-basis localised algebra package. This module does not
  consume it.
* Disclosure (B4 precedent, `BSD_HMW_BC_B4.lean:136`): the
  quotient-field structure on `𝓞 L ⧸ 𝔓` is not a global instance
  at this pin, so `Ideal.Quotient.field` is installed below as a
  local instance of this file only.
* Budget: no option-setting lines are used in this module.
PORT NOTE (Route 1 S7, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim
except (11) below. Repairs: (1) `isIntegral_algebraMap_iff` no
longer takes the injectivity argument (FaithfulSMul instance now);
in `BSD_C2Gen_exists_of_fixed` its base/field/ambient arguments
are supplied explicitly, the integrality of `c` is
`NumberField.RingOfIntegers.isIntegral_coe` (at this pin `𝓞 L`
is its own type, not a subtype, so `c.2` is unavailable), the
transfer into the fixed field goes through
`IntermediateField.algebraMap_apply` and
`mem_integralClosure_iff`, and the final identification is
`(BSD_C2Gen_ringOfIntegersMap_spec H _).trans rfl` in place of
the rewrite (the anonymous-constructor witness is only
defeq-typed at default transparency, which `rw` rejects);
(2) the deprecated `pow_padicValNat_dvd` /
`pow_succ_padicValNat_not_dvd` are replaced by
`pow_multiplicity_dvd` / `pow_succ_multiplicity_not_dvd`, with
`Nat.padicValNat_def` converting `padicValNat p n` to
`multiplicity p n` at the seams; (3) Kummer's theorem is now
`multiplicity_choose` (ℕ-valued, no cast): `hp.multiplicity_choose`
-> `multiplicity_choose` and `Nat.cast_eq_zero` dropped from the
rewrite chain; (4) `le_or_lt` -> `le_or_gt` (two sites);
(5) `Nat.dvd_sub` no longer takes the `≤` argument;
(6) `pow_lt_pow_right` -> `pow_lt_pow_right₀`;
(7) `Nat.mul_pred_right` replaced by `rw [Nat.mul_sub, mul_one]`;
(8) `Ideal.isMaximal_comap_of_isIntegral_of_isMaximal` now
takes the hom and an integrality proof explicitly; the
instance-driven form `Ideal.isMaximal_under_of_isIntegral_of_isMaximal`
is used at both sites (and for the `inertiaDeg` proof's comap);
(9) `multiplicity.multiplicity_eq_zero` now takes a
`FiniteMultiplicity` argument: supplied via
`Nat.finiteMultiplicity_iff` (prime `≠ 1`, `Nat.choose_pos`);
(10) `sub_pow_char_pow` no longer takes the ring explicitly:
`sub_pow_char_pow X (C _) s`; `Polynomial.induction_on'` case
names `h_add`/`h_monomial` -> `add`/`monomial`;
(11) STATEMENT FORM (pin's current definition, same content):
`Ideal.inertiaDeg f P Q` no longer exists at this pin; the
bridge theorem is stated with the pin's
`Ideal.inertiaDeg 𝔓 (𝓞 (BSD_C2Gen_fixedField H))`, whose
`under` is the same comap (the proof's `show` already passed
through the `algebraMap` form at the old pin), and proved via
`Ideal.inertiaDeg_eq_of_isMaximal`. No other statement changed.
Original header above carried verbatim.
-/

namespace Towers.BSD

open scoped NumberField nonZeroDivisors Pointwise

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L]

-- Disclosure (B4 precedent): at this pin `Ideal.Quotient.field` is
-- not a global instance; installed here as a local instance only.
attribute [local instance] Ideal.Quotient.field

/-! ### §1. (GD) — the inertia fixed field -/

/-- **C2Gen (GD) — the fixed field of `H`:** the intermediate field
of `L` fixed by the subgroup `H ≤ L ≃ₐ[K] L`. -/
def BSD_C2Gen_fixedField (H : Subgroup (L ≃ₐ[K] L)) : IntermediateField K L :=
  IntermediateField.fixedField H

/-! ### §2. (G0) — the ring-of-integers package over the fixed field -/

/-- **C2Gen (G0) — the ring-of-integers map over the fixed field:**
restriction of the inclusion `F → L` (for `F` the fixed field of
`H`) to rings of integers, the pin's `RingOfIntegers.mapRingHom`
(A2 §0 package pattern). -/
def BSD_C2Gen_ringOfIntegersMap (H : Subgroup (L ≃ₐ[K] L)) :
    𝓞 (BSD_C2Gen_fixedField H) →+* 𝓞 L :=
  NumberField.RingOfIntegers.mapRingHom (algebraMap (BSD_C2Gen_fixedField H) L)

/-- **C2Gen (G0) — spec of the ring-of-integers map:** it coerces
to `L` as the algebra map out of the fixed field. -/
theorem BSD_C2Gen_ringOfIntegersMap_spec (H : Subgroup (L ≃ₐ[K] L))
    (b : 𝓞 (BSD_C2Gen_fixedField H)) :
    ((BSD_C2Gen_ringOfIntegersMap H b : 𝓞 L) : L)
      = algebraMap (BSD_C2Gen_fixedField H) L (b : BSD_C2Gen_fixedField H) :=
  rfl

/-- **C2Gen (G0) — the map's values are `H`-fixed:** restriction of
any `σ ∈ H` fixes the image of `𝓞 F` in `𝓞 L`. -/
theorem BSD_C2Gen_restrict_ringOfIntegersMap (H : Subgroup (L ≃ₐ[K] L))
    {σ : L ≃ₐ[K] L} (hσ : σ ∈ H) (b : 𝓞 (BSD_C2Gen_fixedField H)) :
    BSD_C2_restrictRingEquiv σ (BSD_C2Gen_ringOfIntegersMap H b)
      = BSD_C2Gen_ringOfIntegersMap H b := by
  apply NumberField.RingOfIntegers.ext
  rw [BSD_C2_restrictRingEquiv_coe, BSD_C2Gen_ringOfIntegersMap_spec]
  have hmem : algebraMap (BSD_C2Gen_fixedField H) L (b : BSD_C2Gen_fixedField H)
      ∈ BSD_C2Gen_fixedField H :=
    (b : BSD_C2Gen_fixedField H).2
  have hfix : ∀ τ : ↥H, τ • algebraMap (BSD_C2Gen_fixedField H) L
      (b : BSD_C2Gen_fixedField H)
      = algebraMap (BSD_C2Gen_fixedField H) L (b : BSD_C2Gen_fixedField H) :=
    hmem
  exact hfix ⟨σ, hσ⟩

/-- **C2Gen (G0) — fixed elements of `𝓞 L` come from `𝓞 F`:**
an element of `𝓞 L` fixed by every `σ ∈ H` (under restriction) is
in the image of the ring-of-integers map over the fixed field. -/
theorem BSD_C2Gen_exists_of_fixed (H : Subgroup (L ≃ₐ[K] L)) {c : 𝓞 L}
    (hc : ∀ σ ∈ H, BSD_C2_restrictRingEquiv σ c = c) :
    ∃ b : 𝓞 (BSD_C2Gen_fixedField H), BSD_C2Gen_ringOfIntegersMap H b = c := by
  have hfixed : (c : L) ∈ BSD_C2Gen_fixedField H := by
    show ∀ τ : ↥H, τ • (c : L) = (c : L)
    intro τ
    show (τ : L ≃ₐ[K] L) (c : L) = (c : L)
    rw [← BSD_C2_restrictRingEquiv_coe]
    exact congrArg (fun x : 𝓞 L => (x : L)) (hc τ τ.2)
  refine ⟨(⟨⟨(c : L), hfixed⟩, ?_⟩ : 𝓞 (BSD_C2Gen_fixedField H)), ?_⟩
  · have hc2 : IsIntegral ℤ (c : L) :=
      NumberField.RingOfIntegers.isIntegral_coe c
    have key : IsIntegral ℤ (⟨(c : L), hfixed⟩ : BSD_C2Gen_fixedField H) := by
      rw [← isIntegral_algebraMap_iff (R := ℤ)
        (A := ↥(BSD_C2Gen_fixedField H)) (B := L),
        IntermediateField.algebraMap_apply]
      exact hc2
    exact (mem_integralClosure_iff ℤ ↥(BSD_C2Gen_fixedField H)).mpr key
  · apply NumberField.RingOfIntegers.ext
    exact (BSD_C2Gen_ringOfIntegersMap_spec H _).trans rfl

/-! ### §3. C2gen-1 — the ℕ-carry lemma -/

/-- **C2Gen-1 — the ℕ-carry lemma:** for a prime `p` and `n ≥ 1`,
`p` does not divide `n.choose (p ^ padicValNat p n)`, in the pin's
`multiplicity` (PartENat) form. Proved from the pin's
`Nat.Prime.multiplicity_choose`: the multiplicity counts the
carries when adding `p ^ padicValNat p n` and `n - p ^ padicValNat
p n` in base `p`, and there are none — below the `p`-adic valuation
both residues vanish, and above it a carry would force
`p ∣ n / p ^ padicValNat p n`. -/
theorem BSD_C2Gen_multiplicity_choose_pow_padicValNat_eq_zero {p n : ℕ}
    (hp : p.Prime) (hn : 0 < n) :
    multiplicity p (n.choose (p ^ padicValNat p n)) = 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  set s := padicValNat p n with hs
  set j := p ^ s with hj
  have hjn : j ≤ n := Nat.le_of_dvd hn (by
      rw [hj, hs, Nat.padicValNat_def]; exact pow_multiplicity_dvd p n)
  obtain ⟨m, hm⟩ : ∃ m, n = j * m := (by
      rw [hj, hs, Nat.padicValNat_def]; exact pow_multiplicity_dvd p n)
  have hm0 : m ≠ 0 := fun h => hn.ne' (by rw [hm, h, mul_zero])
  have hnotdvd : ¬ p ∣ m := by
    intro hpm
    obtain ⟨t, ht⟩ := hpm
    apply pow_succ_multiplicity_not_dvd (p := p) hn.ne'
    refine ⟨t, ?_⟩
    calc n = j * m := hm
      _ = j * (p * t) := by rw [ht]
      _ = p ^ (multiplicity p n + 1) * t := by
            rw [pow_succ, hj, hs, Nat.padicValNat_def]; ring
  rw [multiplicity_choose hjn
    (show Nat.log p n < n + 1 from (Nat.log_le_self p n).trans_lt (Nat.lt_succ_self n)),
    Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi hle
  have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
  rcases le_or_gt i s with his | his
  · -- `i ≤ s`: both residues are `0`, since `p ^ i ∣ p ^ s ∣ n` and `p ^ i ∣ p ^ s`.
    have hdvd_i : p ^ i ∣ j := pow_dvd_pow p his
    have h1 : j % p ^ i = 0 := Nat.mod_eq_zero_of_dvd hdvd_i
    have h2 : (n - j) % p ^ i = 0 :=
      Nat.mod_eq_zero_of_dvd (Nat.dvd_sub
        (hdvd_i.trans (by
      rw [hj, hs, Nat.padicValNat_def]; exact pow_multiplicity_dvd p n)) hdvd_i)
    rw [h1, h2, add_zero] at hle
    exact absurd hle (not_le_of_gt (pow_pos hp.pos i))
  · -- `i > s`: write `i = s + t`; a carry here would force `p ∣ m`.
    obtain ⟨t, ht, ht0⟩ : ∃ t, i = s + t ∧ 0 < t := ⟨i - s, by omega, by omega⟩
    have hmodj : j % p ^ i = j := by
      apply Nat.mod_eq_of_lt
      rw [hj, ht]
      exact pow_lt_pow_right₀ hp.one_lt (by omega)
    have hnj : n - j = j * (m - 1) := by
      conv_lhs => rw [hm]
      rw [Nat.mul_sub, mul_one]
    have hmodnj : (n - j) % p ^ i = j * ((m - 1) % p ^ t) := by
      rw [hnj, ht, pow_add, Nat.mul_mod_mul_left]
    rw [hmodj, hmodnj] at hle
    have hle2 : p ^ t ≤ 1 + (m - 1) % p ^ t := by
      have h3 : p ^ i = j * p ^ t := by rw [ht, pow_add, hj]
      rw [h3] at hle
      have h4 : j + j * ((m - 1) % p ^ t) = j * (1 + (m - 1) % p ^ t) := by ring
      rw [h4] at hle
      exact Nat.le_of_mul_le_mul_left hle (pow_pos hp.pos s)
    have hmodlt : (m - 1) % p ^ t < p ^ t := Nat.mod_lt _ (pow_pos hp.pos t)
    have hmodne : (m - 1) % p ^ t ≠ p ^ t - 1 := by
      intro heq
      apply hnotdvd
      apply dvd_trans (dvd_pow_self p ht0.ne')
      have h1 : m - 1 = p ^ t * ((m - 1) / p ^ t) + (m - 1) % p ^ t :=
        (Nat.div_add_mod (m - 1) (p ^ t)).symm
      refine ⟨(m - 1) / p ^ t + 1, ?_⟩
      calc m = (m - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)).symm
        _ = p ^ t * ((m - 1) / p ^ t) + (m - 1) % p ^ t + 1 := by rw [← h1]
        _ = p ^ t * ((m - 1) / p ^ t) + p ^ t := by
            rw [heq, add_assoc, Nat.sub_add_cancel (pow_pos hp.pos t)]
        _ = p ^ t * ((m - 1) / p ^ t + 1) := by rw [mul_add, mul_one]
    have hlt2 : (m - 1) % p ^ t < p ^ t - 1 :=
      lt_of_le_of_ne (Nat.le_pred_of_lt hmodlt) hmodne
    have h4 : (m - 1) % p ^ t + 1 < p ^ t := Nat.lt_sub_iff_add_lt.mp hlt2
    have h5 : 1 + (m - 1) % p ^ t < p ^ t := by rwa [add_comm] at h4
    exact lt_irrefl _ (lt_of_le_of_lt hle2 h5)

/-! ### §4. C2gen-2 — the orbit polynomial -/

/-- **C2gen-2 — Fintype instance for `↥H` (derived, disclosed):**
at this pin a `Fintype (L ≃ₐ[K] L)` instance exists
(`AlgEquiv.fintype`), but no `Fintype ↥H` instance for a subgroup
`H` is found automatically; it is derived here from finiteness of
the subtype. -/
noncomputable instance BSD_C2Gen_fintype_subgroup (H : Subgroup (L ≃ₐ[K] L)) :
    Fintype ↥H :=
  Fintype.ofFinite ↥H

/-- **C2gen-2 — the orbit polynomial:** the product over `σ ∈ H` of
the linear factors `X - C (σ a)`, in `(𝓞 L)[X]`. -/
noncomputable def BSD_C2Gen_orbitPoly (H : Subgroup (L ≃ₐ[K] L)) (a : 𝓞 L) :
    Polynomial (𝓞 L) :=
  ∏ σ : ↥H, (Polynomial.X
    - Polynomial.C (BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) a))

/-- **C2gen-2 — the orbit polynomial is `H`-invariant:** mapping it
by the restriction of any `τ ∈ H` permutes its factors (left
multiplication on `↥H`) and hence fixes it. -/
theorem BSD_C2Gen_map_orbitPoly (H : Subgroup (L ≃ₐ[K] L)) (a : 𝓞 L)
    {τ : L ≃ₐ[K] L} (hτ : τ ∈ H) :
    Polynomial.map (BSD_C2_restrictRingEquiv τ) (BSD_C2Gen_orbitPoly H a)
      = BSD_C2Gen_orbitPoly H a := by
  have hcoe : ∀ σ : ↥H, ((Equiv.mulLeft ⟨τ, hτ⟩ σ : ↥H) : L ≃ₐ[K] L)
      = τ * (σ : L ≃ₐ[K] L) := fun _ => rfl
  have hfactor : ∀ σ : ↥H, Polynomial.map (BSD_C2_restrictRingEquiv τ)
        (Polynomial.X - Polynomial.C (BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) a))
      = Polynomial.X - Polynomial.C
          (BSD_C2_restrictRingEquiv ((Equiv.mulLeft ⟨τ, hτ⟩ σ : ↥H) : L ≃ₐ[K] L) a) := by
    intro σ
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    have harg : (BSD_C2_restrictRingEquiv τ : 𝓞 L →+* 𝓞 L)
          (BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) a)
        = BSD_C2_restrictRingEquiv ((Equiv.mulLeft ⟨τ, hτ⟩ σ : ↥H) : L ≃ₐ[K] L) a := by
      show BSD_C2_restrictRingEquiv τ
          (BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) a) = _
      rw [hcoe σ, map_mul]
      rfl
    rw [harg]
  unfold BSD_C2Gen_orbitPoly
  rw [Polynomial.map_prod,
    ← Equiv.prod_comp (Equiv.mulLeft ⟨τ, hτ⟩)
      (fun σ : ↥H => Polynomial.X
        - Polynomial.C (BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) a))]
  exact Finset.prod_congr rfl fun σ _ => hfactor σ

/-- **C2gen-2 — every coefficient of the orbit polynomial is
`H`-fixed, hence lies in `𝓞 F`:** from `BSD_C2Gen_map_orbitPoly`
via `Polynomial.coeff_map` and (G0)'s `BSD_C2Gen_exists_of_fixed`. -/
theorem BSD_C2Gen_orbitPoly_coeff_fixed (H : Subgroup (L ≃ₐ[K] L)) (a : 𝓞 L)
    (k : ℕ) :
    ∃ b : 𝓞 (BSD_C2Gen_fixedField H), BSD_C2Gen_ringOfIntegersMap H b
      = (BSD_C2Gen_orbitPoly H a).coeff k := by
  apply BSD_C2Gen_exists_of_fixed
  intro σ hσ
  have h := BSD_C2Gen_map_orbitPoly H a hσ
  have h2 : (Polynomial.map (BSD_C2_restrictRingEquiv σ)
        (BSD_C2Gen_orbitPoly H a)).coeff k
      = (BSD_C2_restrictRingEquiv σ : 𝓞 L →+* 𝓞 L)
          ((BSD_C2Gen_orbitPoly H a).coeff k) :=
    Polynomial.coeff_map _ _
  rw [h] at h2
  exact h2.symm

/-- **C2gen-2 — product congruence (helper for the esymm
congruence):** a product of elements each congruent to `a` modulo
`𝔓` is congruent to the corresponding power of `a`. -/
theorem BSD_C2Gen_prod_sub_pow_mem (a : 𝓞 L) (𝔓 : Ideal (𝓞 L)) :
    ∀ t : Multiset (𝓞 L), (∀ y ∈ t, y - a ∈ 𝔓)
      → t.prod - a ^ Multiset.card t ∈ 𝔓 := by
  intro t
  induction t using Multiset.induction with
  | empty =>
    intro _
    rw [Multiset.prod_zero, Multiset.card_zero, pow_zero, sub_self]
    exact Ideal.zero_mem 𝔓
  | cons x t ih =>
    intro h
    have hx : x - a ∈ 𝔓 := h x (Multiset.mem_cons_self x t)
    have hrec : t.prod - a ^ Multiset.card t ∈ 𝔓 :=
      ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ]
    have key : x * t.prod - a ^ Multiset.card t * a
        = x * (t.prod - a ^ Multiset.card t) + (x - a) * a ^ Multiset.card t := by
      ring
    rw [key]
    exact add_mem (Ideal.mul_mem_left 𝔓 x hrec)
      (Ideal.mul_mem_right (a ^ Multiset.card t) 𝔓 hx)

/-- **C2gen-2 — a multiset sum of elements of `𝔓` lies in `𝔓`**
(helper). -/
theorem BSD_C2Gen_multiset_sum_mem (𝔓 : Ideal (𝓞 L)) :
    ∀ u : Multiset (𝓞 L), (∀ y ∈ u, y ∈ 𝔓) → u.sum ∈ 𝔓 := by
  intro u
  induction u using Multiset.induction with
  | empty =>
    intro _
    rw [Multiset.sum_zero]
    exact Ideal.zero_mem 𝔓
  | cons x u ih =>
    intro h
    rw [Multiset.sum_cons]
    exact add_mem (h x (Multiset.mem_cons_self x u))
      (ih fun y hy => h y (Multiset.mem_cons_of_mem hy))

/-- **C2gen-2 — the esymm congruence:** if every element of `s` is
congruent to `a` modulo `𝔓`, then `esymm s j` is congruent to
`(card s).choose j • a ^ j`: `esymm` is the sum over
`powersetCard j s` of products, each product is congruent to
`a ^ j` by `BSD_C2Gen_prod_sub_pow_mem`, and the number of summands
is `Multiset.card_powersetCard`. -/
theorem BSD_C2Gen_esymm_congr (s : Multiset (𝓞 L)) (a : 𝓞 L) (𝔓 : Ideal (𝓞 L))
    (h : ∀ y ∈ s, y - a ∈ 𝔓) (j : ℕ) :
    Multiset.esymm s j - ((Multiset.card s).choose j : 𝓞 L) * a ^ j ∈ 𝔓 := by
  have hterm : ∀ t ∈ s.powersetCard j, t.prod - a ^ j ∈ 𝔓 := by
    intro t ht
    rw [Multiset.mem_powersetCard] at ht
    have hprod := BSD_C2Gen_prod_sub_pow_mem a 𝔓 t
      (fun y hy => h y (Multiset.subset_of_le ht.1 hy))
    rwa [ht.2] at hprod
  have hsum : ((s.powersetCard j).map (fun t => t.prod - a ^ j)).sum ∈ 𝔓 :=
    BSD_C2Gen_multiset_sum_mem 𝔓 _ (fun y hy => by
      rw [Multiset.mem_map] at hy
      obtain ⟨t, ht, rfl⟩ := hy
      exact hterm t ht)
  rw [Multiset.sum_map_sub] at hsum
  have hconst : ((s.powersetCard j).map (fun _ => a ^ j)).sum
      = ((Multiset.card s).choose j : 𝓞 L) * a ^ j := by
    rw [Multiset.map_const', Multiset.sum_replicate, Multiset.card_powersetCard,
      nsmul_eq_mul]
  rw [hconst] at hsum
  exact hsum

/-- **C2gen-2 — the combined deliverable:** some coefficient of the
orbit polynomial of `a` lies in `𝓞 F` (by
`BSD_C2Gen_orbitPoly_coeff_fixed`) and is congruent modulo `𝔓` to
`(-1) ^ j * (Nat.card H).choose j * a ^ j` — the coefficient of
`X ^ (n - j)`, read by Vieta (`Multiset.prod_X_sub_C_coeff`) and
the esymm congruence. For `j > n` both sides degenerate
(`choose = 0`, and the coefficient at `n + 1` vanishes). -/
theorem BSD_C2Gen_coeff_residue (H : Subgroup (L ≃ₐ[K] L)) (𝔓 : Ideal (𝓞 L))
    (hH𝔓 : ∀ σ ∈ H, ∀ x : 𝓞 L, BSD_C2_restrictRingEquiv σ x - x ∈ 𝔓)
    (a : 𝓞 L) (j : ℕ) :
    ∃ b : 𝓞 (BSD_C2Gen_fixedField H),
      BSD_C2Gen_ringOfIntegersMap H b
        - (-1 : 𝓞 L) ^ j * ((Nat.card H).choose j : 𝓞 L) * a ^ j ∈ 𝔓 := by
  set s : Multiset (𝓞 L) := Finset.univ.val.map
    (fun σ : ↥H => BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) a) with hs
  have hcard : Multiset.card s = Nat.card ↥H := by
    have h1 : Multiset.card s = Fintype.card ↥H := by
      rw [hs, Multiset.card_map]
      exact Finset.card_univ
    rw [h1, Nat.card_eq_fintype_card]
  have horbit : (s.map fun r => Polynomial.X - Polynomial.C r).prod
      = BSD_C2Gen_orbitPoly H a := by
    rw [hs, Multiset.map_map]
    rfl
  have hcong : ∀ y ∈ s, y - a ∈ 𝔓 := by
    intro y hy
    rw [hs, Multiset.mem_map] at hy
    obtain ⟨σ, -, rfl⟩ := hy
    exact hH𝔓 (σ : L ≃ₐ[K] L) σ.2 a
  have hdeg : (BSD_C2Gen_orbitPoly H a).natDegree ≤ Nat.card ↥H := by
    have h1 : (BSD_C2Gen_orbitPoly H a).natDegree
        ≤ ∑ σ : ↥H, (Polynomial.X
            - Polynomial.C (BSD_C2_restrictRingEquiv (σ : L ≃ₐ[K] L) a)).natDegree := by
      unfold BSD_C2Gen_orbitPoly
      exact Polynomial.natDegree_prod_le _ _
    refine h1.trans (le_of_eq ?_)
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one, Nat.card_eq_fintype_card]
  rcases le_or_gt j (Nat.card ↥H) with hjn | hjn
  · obtain ⟨b, hb⟩ := BSD_C2Gen_orbitPoly_coeff_fixed H a (Nat.card ↥H - j)
    refine ⟨b, ?_⟩
    have hcoeff : (BSD_C2Gen_orbitPoly H a).coeff (Nat.card ↥H - j)
        = (-1 : 𝓞 L) ^ j * Multiset.esymm s j := by
      have hk : Nat.card ↥H - j ≤ Multiset.card s := by
        rw [hcard]; exact Nat.sub_le _ _
      rw [← horbit, Multiset.prod_X_sub_C_coeff s hk, hcard,
        Nat.sub_sub_self hjn]
    have hesymm : Multiset.esymm s j
        - ((Nat.card ↥H).choose j : 𝓞 L) * a ^ j ∈ 𝔓 := by
      have h2 := BSD_C2Gen_esymm_congr s a 𝔓 hcong j
      rwa [hcard] at h2
    have key : BSD_C2Gen_ringOfIntegersMap H b
          - (-1 : 𝓞 L) ^ j * ((Nat.card ↥H).choose j : 𝓞 L) * a ^ j
        = (-1 : 𝓞 L) ^ j * (Multiset.esymm s j
            - ((Nat.card ↥H).choose j : 𝓞 L) * a ^ j) := by
      rw [hb, hcoeff]; ring
    rw [key]
    exact Ideal.mul_mem_left 𝔓 _ hesymm
  · obtain ⟨b, hb⟩ := BSD_C2Gen_orbitPoly_coeff_fixed H a (Nat.card ↥H + 1)
    refine ⟨b, ?_⟩
    have hcoeff0 : (BSD_C2Gen_orbitPoly H a).coeff (Nat.card ↥H + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (hdeg.trans_lt (Nat.lt_succ_self _))
    rw [hb, hcoeff0, Nat.choose_eq_zero_of_lt hjn]
    simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero]
    exact Ideal.zero_mem 𝔓

/-! ### §5. C2gen-3 — (G1) residue surjectivity, the crux -/

/-- **C2gen-3 helper — the residue map at `𝔓`:** the ring hom
`𝓞 F ⧸ 𝔓_F → 𝓞 L ⧸ 𝔓` induced by the ring-of-integers map over
the fixed field, where `𝔓_F = 𝔓.comap (ι)`. -/
noncomputable def BSD_C2Gen_residueMap (H : Subgroup (L ≃ₐ[K] L)) (𝔓 : Ideal (𝓞 L)) :
    (𝓞 (BSD_C2Gen_fixedField H)
      ⧸ 𝔓.comap (BSD_C2Gen_ringOfIntegersMap H)) →+* (𝓞 L ⧸ 𝔓) :=
  Ideal.Quotient.lift _
    ((Ideal.Quotient.mk 𝔓).comp (BSD_C2Gen_ringOfIntegersMap H))
    (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx)

/-- **C2gen-3 helper — the residue map on representatives.** -/
theorem BSD_C2Gen_residueMap_mk (H : Subgroup (L ≃ₐ[K] L)) (𝔓 : Ideal (𝓞 L))
    (b : 𝓞 (BSD_C2Gen_fixedField H)) :
    BSD_C2Gen_residueMap H 𝔓 (Ideal.Quotient.mk _ b)
      = Ideal.Quotient.mk 𝔓 (BSD_C2Gen_ringOfIntegersMap H b) :=
  Ideal.Quotient.lift_mk _ _ _

/-- **C2gen-3 helper — the base residue map at `𝔓`:** the ring hom
`𝓞 K ⧸ 𝔭₀ → 𝓞 L ⧸ 𝔓` induced by `algebraMap (𝓞 K) (𝓞 L)`, where
`𝔭₀ = 𝔓.comap (algebraMap (𝓞 K) (𝓞 L))`. -/
noncomputable def BSD_C2Gen_baseResidueMap (H : Subgroup (L ≃ₐ[K] L)) (𝔓 : Ideal (𝓞 L)) :
    (𝓞 K ⧸ 𝔓.comap (algebraMap (𝓞 K) (𝓞 L))) →+* (𝓞 L ⧸ 𝔓) :=
  Ideal.Quotient.lift _
    ((Ideal.Quotient.mk 𝔓).comp (algebraMap (𝓞 K) (𝓞 L)))
    (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx)

/-- **C2gen-3 helper — the base residue map on representatives.** -/
theorem BSD_C2Gen_baseResidueMap_mk (H : Subgroup (L ≃ₐ[K] L)) (𝔓 : Ideal (𝓞 L))
    (x : 𝓞 K) :
    BSD_C2Gen_baseResidueMap H 𝔓 (Ideal.Quotient.mk _ x)
      = Ideal.Quotient.mk 𝔓 (algebraMap (𝓞 K) (𝓞 L) x) :=
  Ideal.Quotient.lift_mk _ _ _

-- Budget disclosure (L1 precedent, `BSD_HMW_BC_L1.lean` §3): instance
-- synthesis on the quotient `𝓞 F ⧸ 𝔓.comap (ι)` exceeds the default
-- synthesis budget at this pin (the fixed-field term makes every
-- unification on that quotient expensive); the two options below are
-- scoped to this declaration only.
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **C2Gen (G1) — RESIDUE SURJECTIVITY, THE CRUX:** the residue
class of every `a : 𝓞 L` at `𝔓` is represented by an element of
`𝓞 F`, for `F` the fixed field of `H`, whenever `H` acts trivially
on `𝓞 L ⧸ 𝔓`. Proof (scoping §4 steps 3–4): with
`p = ringChar (𝓞 L ⧸ 𝔓)`, `n = Nat.card H`, `s = padicValNat p n`
and `j = p ^ s`, the coefficient congruence of C2gen-2 at `j` puts
`ā ^ j` in `κ` (the binomial coefficient `n.choose j` is a
`p`-unit by C2gen-1); `ā` is separable over `κ` (separability over
the perfect base residue field `𝓞 K ⧸ 𝔭₀` descends through the
tower), and a separable minpoly over `κ` dividing
`(X - C ā) ^ j` in `(𝓞 L ⧸ 𝔓)[X]` is `X - C ā` itself, so
`ā ∈ κ`. -/
theorem BSD_C2Gen_residue_surjective (H : Subgroup (L ≃ₐ[K] L)) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (h𝔓 : 𝔓 ≠ ⊥)
    (hH𝔓 : ∀ σ ∈ H, ∀ x : 𝓞 L, BSD_C2_restrictRingEquiv σ x - x ∈ 𝔓) :
    Function.Surjective fun b : 𝓞 (BSD_C2Gen_fixedField H) => Ideal.Quotient.mk 𝔓 (BSD_C2Gen_ringOfIntegersMap H b) := by
  haveI : 𝔓.IsMaximal := Ideal.IsPrime.isMaximal inferInstance h𝔓
  -- Integrality of `𝓞 L` over `𝓞 F` and over `𝓞 K` (tower over `ℤ`),
  -- hence maximality of the comaps `𝔓_F` and `𝔭₀` (Over.lean form).
  haveI : Algebra.IsIntegral (𝓞 (BSD_C2Gen_fixedField H)) (𝓞 L) :=
    ⟨fun y => IsIntegral.tower_top (show IsIntegral ℤ y from Algebra.IsIntegral.isIntegral y)⟩
  haveI : (𝔓.comap (BSD_C2Gen_ringOfIntegersMap H)).IsMaximal :=
    Ideal.isMaximal_under_of_isIntegral_of_isMaximal 𝔓
  haveI : Algebra.IsIntegral (𝓞 K) (𝓞 L) :=
    ⟨fun y => IsIntegral.tower_top (show IsIntegral ℤ y from Algebra.IsIntegral.isIntegral y)⟩
  haveI : (𝔓.comap (algebraMap (𝓞 K) (𝓞 L))).IsMaximal :=
    Ideal.isMaximal_under_of_isIntegral_of_isMaximal 𝔓
  -- Finiteness of the two residue fields (probe_c2gen5 pattern).
  haveI : Finite (𝓞 L ⧸ 𝔓) := by
    have h : Ideal.absNorm 𝔓 ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr h𝔓
    exact (Ideal.absNorm_ne_zero_iff 𝔓).mp h
  have h𝔭₀0 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) ≠ ⊥ := by
    obtain ⟨z, hz𝔓, hz0⟩ : ∃ z ∈ 𝔓, z ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact h𝔓 ((Submodule.eq_bot_iff 𝔓).mpr hcon)
    exact Ideal.comap_ne_bot_of_integral_mem hz0 hz𝔓
      (show IsIntegral (𝓞 K) z from
        IsIntegral.tower_top (show IsIntegral ℤ z from Algebra.IsIntegral.isIntegral z))
  haveI : Finite (𝓞 K ⧸ 𝔓.comap (algebraMap (𝓞 K) (𝓞 L))) := by
    have h : Ideal.absNorm _ ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr h𝔭₀0
    exact (Ideal.absNorm_ne_zero_iff _).mp h
  intro y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  -- The characteristic `p`, the group order `n`, the Kummer exponent `p ^ s`.
  set p := ringChar (𝓞 L ⧸ 𝔓) with hpdef
  haveI : CharP (𝓞 L ⧸ 𝔓) p := ringChar.charP _
  have hp : p.Prime := CharP.char_is_prime (R := 𝓞 L ⧸ 𝔓) p
  haveI : Fact p.Prime := ⟨hp⟩
  set n := Nat.card ↥H with hndef
  have hn : 0 < n := Nat.card_pos
  set s := padicValNat p n
  have hchoose : ¬ p ∣ n.choose (p ^ s) :=
    (multiplicity_eq_zero (Nat.finiteMultiplicity_iff.mpr
      ⟨hp.ne_one, Nat.choose_pos (Nat.le_of_dvd hn
        (by
          show p ^ padicValNat p n ∣ n
          rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd p n))⟩)).mp
      (BSD_C2Gen_multiplicity_choose_pow_padicValNat_eq_zero hp hn)
  have hcE : ((n.choose (p ^ s) : ℕ) : 𝓞 L ⧸ 𝔓) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (𝓞 L ⧸ 𝔓) p]
    exact hchoose
  -- Step 3: `ā ^ (p ^ s) ∈ κ`, from the C2gen-2 coefficient at `j = p ^ s`.
  obtain ⟨b₀, hb₀⟩ := BSD_C2Gen_coeff_residue H 𝔓 hH𝔓 a (p ^ s)
  have hb₀' : BSD_C2Gen_ringOfIntegersMap H b₀
      - (-1 : 𝓞 L) ^ (p ^ s) * ((n.choose (p ^ s) : 𝓞 L)) * a ^ (p ^ s) ∈ 𝔓 := hb₀
  have hmk : Ideal.Quotient.mk 𝔓 (BSD_C2Gen_ringOfIntegersMap H b₀)
      = (-1 : 𝓞 L ⧸ 𝔓) ^ (p ^ s) * ((n.choose (p ^ s) : ℕ) : 𝓞 L ⧸ 𝔓)
        * (Ideal.Quotient.mk 𝔓 a) ^ (p ^ s) := by
    have h := (Ideal.Quotient.eq).mpr hb₀'
    rw [h]
    simp only [map_mul, map_pow, map_natCast, map_neg, map_one]
  have hψu : BSD_C2Gen_residueMap H 𝔓
        ((-1 : 𝓞 (BSD_C2Gen_fixedField H)
            ⧸ 𝔓.comap (BSD_C2Gen_ringOfIntegersMap H)) ^ (p ^ s)
          * ((n.choose (p ^ s) : ℕ)
            : 𝓞 (BSD_C2Gen_fixedField H)
              ⧸ 𝔓.comap (BSD_C2Gen_ringOfIntegersMap H)))
      = (-1 : 𝓞 L ⧸ 𝔓) ^ (p ^ s) * ((n.choose (p ^ s) : ℕ) : 𝓞 L ⧸ 𝔓) := by
    simp only [map_mul, map_pow, map_natCast, map_neg, map_one]
  have hψu0 : BSD_C2Gen_residueMap H 𝔓
        ((-1 : 𝓞 (BSD_C2Gen_fixedField H)
            ⧸ 𝔓.comap (BSD_C2Gen_ringOfIntegersMap H)) ^ (p ^ s)
          * ((n.choose (p ^ s) : ℕ)
            : 𝓞 (BSD_C2Gen_fixedField H)
              ⧸ 𝔓.comap (BSD_C2Gen_ringOfIntegersMap H))) ≠ 0 :=
    hψu.symm ▸ mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hcE
  let κ : Subfield (𝓞 L ⧸ 𝔓) := RingHom.fieldRange (BSD_C2Gen_residueMap H 𝔓)
  have hkey : (Ideal.Quotient.mk 𝔓 a) ^ (p ^ s) ∈ κ := by
    refine RingHom.mem_fieldRange.mpr
      ⟨((-1 : 𝓞 (BSD_C2Gen_fixedField H)
            ⧸ 𝔓.comap (BSD_C2Gen_ringOfIntegersMap H)) ^ (p ^ s)
          * ((n.choose (p ^ s) : ℕ)
            : 𝓞 (BSD_C2Gen_fixedField H)
              ⧸ 𝔓.comap (BSD_C2Gen_ringOfIntegersMap H)))⁻¹
        * Ideal.Quotient.mk _ b₀, ?_⟩
    rw [map_mul, map_inv₀, BSD_C2Gen_residueMap_mk, hmk, ← hψu]
    exact inv_mul_cancel_left₀ hψu0 _
  -- Step 4a: the tower `k₀ → κ → (𝓞 L ⧸ 𝔓)` of residue fields.
  have hιιK : (BSD_C2Gen_ringOfIntegersMap H).comp
        (algebraMap (𝓞 K) (𝓞 (BSD_C2Gen_fixedField H)))
      = algebraMap (𝓞 K) (𝓞 L) := by
    refine RingHom.ext fun x => ?_
    apply NumberField.RingOfIntegers.ext
    rw [RingHom.comp_apply, BSD_C2Gen_ringOfIntegersMap_spec]
    exact IsScalarTower.algebraMap_apply K (BSD_C2Gen_fixedField H) L (x : K)
  have hθκ : ∀ x : 𝓞 K ⧸ 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)),
      BSD_C2Gen_baseResidueMap H 𝔓 x ∈ κ := by
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [BSD_C2Gen_baseResidueMap_mk]
    refine RingHom.mem_fieldRange.mpr
      ⟨Ideal.Quotient.mk _ (algebraMap (𝓞 K) (𝓞 (BSD_C2Gen_fixedField H)) y), ?_⟩
    rw [BSD_C2Gen_residueMap_mk]
    have hcomp : ∀ y : 𝓞 K, (BSD_C2Gen_ringOfIntegersMap H)
          (algebraMap (𝓞 K) (𝓞 (BSD_C2Gen_fixedField H)) y)
        = algebraMap (𝓞 K) (𝓞 L) y :=
      fun y => congrArg (fun f : 𝓞 K →+* 𝓞 L => f y) hιιK
    rw [hcomp]
  let φ : (𝓞 K ⧸ 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)))
      →+* κ :=
    (BSD_C2Gen_baseResidueMap H 𝔓).codRestrict (κ) hθκ
  letI : Algebra (𝓞 K ⧸ 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)))
      (κ) := φ.toAlgebra
  letI : Algebra (𝓞 K ⧸ 𝔓.comap (algebraMap (𝓞 K) (𝓞 L))) (𝓞 L ⧸ 𝔓) :=
    (BSD_C2Gen_baseResidueMap H 𝔓).toAlgebra
  haveI : IsScalarTower (𝓞 K ⧸ 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)))
      (κ) (𝓞 L ⧸ 𝔓) :=
    IsScalarTower.of_algebraMap_eq (fun x => rfl)
  -- Step 4b: `ā` is integral, hence separable, over `k₀` (perfect, finite).
  have hIntK : IsIntegral (𝓞 K ⧸ 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)))
      (Ideal.Quotient.mk 𝔓 a) := by
    obtain ⟨P, hPmonic, hPeval⟩ := show IsIntegral (𝓞 K) a from
      IsIntegral.tower_top (show IsIntegral ℤ a from Algebra.IsIntegral.isIntegral a)
    refine ⟨P.map (Ideal.Quotient.mk _), hPmonic.map _, ?_⟩
    have hθcomp : (BSD_C2Gen_baseResidueMap H 𝔓).comp
          (Ideal.Quotient.mk (𝔓.comap (algebraMap (𝓞 K) (𝓞 L))))
        = (Ideal.Quotient.mk 𝔓).comp (algebraMap (𝓞 K) (𝓞 L)) := by
      ext x
      rw [RingHom.comp_apply, RingHom.comp_apply, BSD_C2Gen_baseResidueMap_mk]
    show Polynomial.eval₂ (BSD_C2Gen_baseResidueMap H 𝔓) (Ideal.Quotient.mk 𝔓 a)
        (P.map (Ideal.Quotient.mk _)) = 0
    rw [Polynomial.eval₂_map, hθcomp, ← Polynomial.hom_eval₂, hPeval, map_zero]
  have hsep₀ : (minpoly (𝓞 K ⧸ 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)))
      (Ideal.Quotient.mk 𝔓 a)).Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible hIntK)
  have hsep : (minpoly (κ)
      (Ideal.Quotient.mk 𝔓 a)).Separable :=
    IsSeparable.tower_top _ hsep₀
  have hIntκ : IsIntegral (κ) (Ideal.Quotient.mk 𝔓 a) :=
    IsIntegral.tower_top hIntK
  -- Step 4c: the minpoly over `κ` divides `(X - C ā) ^ (p ^ s)` in `(𝓞 L ⧸ 𝔓)[X]`.
  obtain ⟨c₀, hc₀⟩ : ∃ c : κ,
      (c : 𝓞 L ⧸ 𝔓) = (Ideal.Quotient.mk 𝔓 a) ^ (p ^ s) := ⟨⟨_, hkey⟩, rfl⟩
  have hdvd : minpoly (κ) (Ideal.Quotient.mk 𝔓 a)
      ∣ Polynomial.X ^ (p ^ s) - Polynomial.C c₀ := by
    apply minpoly.dvd
    rw [map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C]
    have hcc : algebraMap (κ) (𝓞 L ⧸ 𝔓) c₀
        = (Ideal.Quotient.mk 𝔓 a) ^ (p ^ s) := hc₀
    rw [hcc, sub_self]
  have hqdvd : (minpoly (κ) (Ideal.Quotient.mk 𝔓 a)).map
        (algebraMap (κ) (𝓞 L ⧸ 𝔓))
      ∣ (Polynomial.X - Polynomial.C (Ideal.Quotient.mk 𝔓 a)) ^ (p ^ s) := by
    have h := Polynomial.map_dvd
      (algebraMap (κ) (𝓞 L ⧸ 𝔓)) hdvd
    have hmap : (Polynomial.X ^ (p ^ s) - Polynomial.C c₀).map
          (algebraMap (κ) (𝓞 L ⧸ 𝔓))
        = (Polynomial.X - Polynomial.C (Ideal.Quotient.mk 𝔓 a)) ^ (p ^ s) := by
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
      have hcc : algebraMap (κ) (𝓞 L ⧸ 𝔓) c₀
          = (Ideal.Quotient.mk 𝔓 a) ^ (p ^ s) := hc₀
      rw [hcc, show Polynomial.C ((Ideal.Quotient.mk 𝔓 a) ^ (p ^ s))
          = (Polynomial.C (Ideal.Quotient.mk 𝔓 a)) ^ (p ^ s) from map_pow _ _ _]
      exact (sub_pow_char_pow Polynomial.X
        (Polynomial.C (Ideal.Quotient.mk 𝔓 a)) s).symm
    rwa [hmap] at h
  -- Step 4d: a separable monic divisor of a prime power is the prime itself.
  obtain ⟨i, -, hassoc⟩ := (dvd_prime_pow
    (Polynomial.prime_X_sub_C (Ideal.Quotient.mk 𝔓 a)) (p ^ s)).mp hqdvd
  have hqeq : (minpoly (κ) (Ideal.Quotient.mk 𝔓 a)).map
        (algebraMap (κ) (𝓞 L ⧸ 𝔓))
      = (Polynomial.X - Polynomial.C (Ideal.Quotient.mk 𝔓 a)) ^ i :=
    Polynomial.eq_of_monic_of_associated ((minpoly.monic hIntκ).map _)
      ((Polynomial.monic_X_sub_C _).pow i) hassoc
  have hqroot : Polynomial.aeval (Ideal.Quotient.mk 𝔓 a)
      ((minpoly (κ) (Ideal.Quotient.mk 𝔓 a)).map
        (algebraMap (κ) (𝓞 L ⧸ 𝔓))) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]
    exact minpoly.aeval _ _
  have hi0 : i ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hqeq
    rw [hqeq] at hqroot
    simpa using hqroot
  have hi1 : i = 1 := (Polynomial.Separable.of_pow (Polynomial.not_isUnit_X_sub_C _) hi0
    (hqeq ▸ hsep.map)).2
  have hdeg : (minpoly (κ)
      (Ideal.Quotient.mk 𝔓 a)).natDegree = 1 := by
    have h1 : ((minpoly (κ) (Ideal.Quotient.mk 𝔓 a)).map
        (algebraMap (κ) (𝓞 L ⧸ 𝔓))).natDegree = 1 := by
      rw [hqeq, hi1, pow_one, Polynomial.natDegree_X_sub_C]
    rwa [(minpoly.monic hIntκ).natDegree_map] at h1
  have hdeg' : (minpoly (κ)
      (Ideal.Quotient.mk 𝔓 a)).degree = 1 := by
    rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hIntκ), hdeg, Nat.cast_one]
  obtain ⟨c₁, hc₁⟩ := RingHom.mem_range.mp
    (minpoly.mem_range_of_degree_eq_one _ _ hdeg')
  obtain ⟨d, hd⟩ := RingHom.mem_fieldRange.mp c₁.2
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective d
  exact ⟨b, (BSD_C2Gen_residueMap_mk H 𝔓 b).symm.trans (hd.trans hc₁)⟩

/-! ### §6. C2gen-4 — (G2) generation, (G3) assembly, inertia degree -/

-- Budget disclosure (L1/G1 precedent): the two options below are
-- scoped to this declaration only; instance synthesis and
-- elaboration over the fixed-field quotient terms exceed the
-- default budgets at this pin.
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
open scoped Classical in
/-- **C2Gen (G2) — GENERATION:** every `x : 𝓞 L` is approximated
modulo `𝔓 ^ (i + 1)`, for every `i`, by a polynomial in the
uniformiser `π` with coefficients in `𝓞 F`. Induction on `i`: the
base is (G1); the step corrects the remainder
`r ∈ 𝔓 ^ (i + 1)` by `b * π ^ (i + 1)` with `b ∈ 𝓞 F`, using
B4 §2.9 (`BSD_B4_span_pow_add_pow_succ` at `i + 1`:
`span {π ^ (i + 1)} + 𝔓 ^ (i + 2) = 𝔓 ^ (i + 1)`) to write
`r = c * π ^ (i + 1)` modulo `𝔓 ^ (i + 2)`, then (G1) to move
`c` into `𝓞 F` modulo `𝔓`. -/
theorem BSD_C2Gen_generation (H : Subgroup (L ≃ₐ[K] L)) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (h𝔓 : 𝔓 ≠ ⊥)
    (hH𝔓 : ∀ σ ∈ H, ∀ x : 𝓞 L, BSD_C2_restrictRingEquiv σ x - x ∈ 𝔓) {π : 𝓞 L}
    (hπ : factorization (Ideal.span {π}) 𝔓 = 1) :
    ∀ (i : ℕ) (x : 𝓞 L), ∃ P : Polynomial (𝓞 (BSD_C2Gen_fixedField H)),
      Polynomial.eval₂ (BSD_C2Gen_ringOfIntegersMap H) π P - x ∈ 𝔓 ^ (i + 1) := by
  have hπmem : π ∈ 𝔓 := BSD_B4_le_of_factorization_ne_zero
    (fun h => (BSD_B4_ne_zero_of_factorization_span_eq_one hπ)
      (Ideal.span_singleton_eq_bot.mp h))
    (show factorization (Ideal.span {π}) 𝔓 ≠ 0 by rw [hπ]; exact one_ne_zero)
    (Ideal.mem_span_singleton_self π)
  intro i
  induction i with
  | zero =>
    intro x
    obtain ⟨b, hb⟩ := BSD_C2Gen_residue_surjective H 𝔓 h𝔓 hH𝔓 (Ideal.Quotient.mk 𝔓 x)
    refine ⟨Polynomial.C b, ?_⟩
    rw [Polynomial.eval₂_C]
    have hmem : BSD_C2Gen_ringOfIntegersMap H b - x ∈ 𝔓 :=
      (Ideal.Quotient.eq).mp hb
    simpa using hmem
  | succ i ih =>
    intro x
    obtain ⟨P, hP⟩ := ih x
    have hgen : Ideal.span {π ^ (i + 1)} + 𝔓 ^ (i + 2) = 𝔓 ^ (i + 1) :=
      BSD_B4_span_pow_add_pow_succ inferInstance h𝔓 hπ (i + 1)
    have hmem : Polynomial.eval₂ (BSD_C2Gen_ringOfIntegersMap H) π P - x
        ∈ Ideal.span {π ^ (i + 1)} + 𝔓 ^ (i + 2) := hgen.symm ▸ hP
    rw [Ideal.add_eq_sup] at hmem
    obtain ⟨a, ha, b₂, hb₂, hab⟩ := Submodule.mem_sup.mp hmem
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨c, hc⟩ := ha
    obtain ⟨b, hb⟩ := BSD_C2Gen_residue_surjective H 𝔓 h𝔓 hH𝔓 (Ideal.Quotient.mk 𝔓 c)
    have hbc : BSD_C2Gen_ringOfIntegersMap H b - c ∈ 𝔓 :=
      (Ideal.Quotient.eq).mp hb
    refine ⟨P - Polynomial.C b * Polynomial.X ^ (i + 1), ?_⟩
    have heval : Polynomial.eval₂ (BSD_C2Gen_ringOfIntegersMap H) π
          (P - Polynomial.C b * Polynomial.X ^ (i + 1))
        = Polynomial.eval₂ (BSD_C2Gen_ringOfIntegersMap H) π P
          - BSD_C2Gen_ringOfIntegersMap H b * π ^ (i + 1) := by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_pow, Polynomial.eval₂_X]
    rw [heval]
    have h1 : (Polynomial.eval₂ (BSD_C2Gen_ringOfIntegersMap H) π P - x)
        - c * π ^ (i + 1) ∈ 𝔓 ^ (i + 2) := by
      have hEq : (Polynomial.eval₂ (BSD_C2Gen_ringOfIntegersMap H) π P - x)
          - c * π ^ (i + 1) = b₂ := by
        rw [← hab, hc]; ring
      rw [hEq]; exact hb₂
    have h2 : (c - BSD_C2Gen_ringOfIntegersMap H b) * π ^ (i + 1)
        ∈ 𝔓 ^ (i + 2) := by
      have hcb : c - BSD_C2Gen_ringOfIntegersMap H b ∈ 𝔓 := by
        have h := 𝔓.neg_mem hbc
        rwa [neg_sub] at h
      rw [pow_succ']
      exact Ideal.mul_mem_mul hcb (Ideal.pow_mem_pow hπmem (i + 1))
    have key : Polynomial.eval₂ (BSD_C2Gen_ringOfIntegersMap H) π P
          - BSD_C2Gen_ringOfIntegersMap H b * π ^ (i + 1) - x
        = ((Polynomial.eval₂ (BSD_C2Gen_ringOfIntegersMap H) π P - x)
            - c * π ^ (i + 1))
          + (c - BSD_C2Gen_ringOfIntegersMap H b) * π ^ (i + 1) := by ring
    rw [key]
    exact add_mem h1 h2

-- Budget disclosure (L1/G1 precedent): the two options below are
-- scoped to this declaration only.
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
open scoped Classical in
/-- **C2Gen (G3) — ASSEMBLY, in `H`-form:** if one element of the
decomposition group in `H` moves the uniformiser `π` only inside
`𝔓 ^ (i + 1)`, it moves every `x : 𝓞 L` only inside
`𝔓 ^ (i + 1)`. Proof: approximate `x` by `E = eval₂ ι π P` from
(G2); `σ E` is `E` with `π` replaced by `σ π` (by (G0) and
`Polynomial.hom_eval₂`), the replacement changes `E` only inside
`𝔓 ^ (i + 1)` (the evaluation congruence, from
`u - v ∣ u ^ n - v ^ n`), and `σ` fixes `𝔓 ^ (i + 1)` (it lies
in the decomposition group), so the remainder `E - x` is
transported inside `𝔓 ^ (i + 1)` as well. -/
theorem BSD_C2Gen_mem_of_uniformizer (H : Subgroup (L ≃ₐ[K] L)) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (h𝔓 : 𝔓 ≠ ⊥)
    (hH𝔓 : ∀ σ ∈ H, ∀ x : 𝓞 L, BSD_C2_restrictRingEquiv σ x - x ∈ 𝔓)
    (hHD : H ≤ BSD_C2_decompositionGroup 𝔓) {σ : L ≃ₐ[K] L} (hσ : σ ∈ H) {π : 𝓞 L}
    (hπ : factorization (Ideal.span {π}) 𝔓 = 1) {i : ℕ}
    (h : BSD_C2_restrictRingEquiv σ π - π ∈ 𝔓 ^ (i + 1)) :
    ∀ x : 𝓞 L, BSD_C2_restrictRingEquiv σ x - x ∈ 𝔓 ^ (i + 1) := by
  intro x
  obtain ⟨P, hP⟩ := BSD_C2Gen_generation H 𝔓 h𝔓 hH𝔓 hπ i x
  have ha : BSD_C2_restrictRingEquiv σ
        (Polynomial.eval₂ (BSD_C2Gen_ringOfIntegersMap H) π P)
      = Polynomial.eval₂ (BSD_C2Gen_ringOfIntegersMap H)
          (BSD_C2_restrictRingEquiv σ π) P := by
    have h1 := Polynomial.hom_eval₂ P (BSD_C2Gen_ringOfIntegersMap H)
      (BSD_C2_restrictRingEquiv σ : 𝓞 L →+* 𝓞 L) π
    rw [show ((BSD_C2_restrictRingEquiv σ : 𝓞 L →+* 𝓞 L).comp
          (BSD_C2Gen_ringOfIntegersMap H)) = BSD_C2Gen_ringOfIntegersMap H from
        RingHom.ext fun b => BSD_C2Gen_restrict_ringOfIntegersMap H hσ b] at h1
    exact h1
  have hb : ∀ (Q : Polynomial (𝓞 (BSD_C2Gen_fixedField H))) (u v : 𝓞 L),
      u - v ∈ 𝔓 ^ (i + 1) →
      Polynomial.eval₂ (BSD_C2Gen_ringOfIntegersMap H) u Q
        - Polynomial.eval₂ (BSD_C2Gen_ringOfIntegersMap H) v Q ∈ 𝔓 ^ (i + 1) := by
    intro Q u v huv
    induction Q using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [Polynomial.eval₂_add, Polynomial.eval₂_add]
      have hEq : (Polynomial.eval₂ (BSD_C2Gen_ringOfIntegersMap H) u p
            + Polynomial.eval₂ (BSD_C2Gen_ringOfIntegersMap H) u q)
          - (Polynomial.eval₂ (BSD_C2Gen_ringOfIntegersMap H) v p
            + Polynomial.eval₂ (BSD_C2Gen_ringOfIntegersMap H) v q)
        = (Polynomial.eval₂ (BSD_C2Gen_ringOfIntegersMap H) u p
            - Polynomial.eval₂ (BSD_C2Gen_ringOfIntegersMap H) v p)
          + (Polynomial.eval₂ (BSD_C2Gen_ringOfIntegersMap H) u q
            - Polynomial.eval₂ (BSD_C2Gen_ringOfIntegersMap H) v q) := by ring
      rw [hEq]
      exact add_mem hp hq
    | monomial n a =>
      rw [Polynomial.eval₂_monomial, Polynomial.eval₂_monomial]
      obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow u v n
      have hEq : BSD_C2Gen_ringOfIntegersMap H a * u ^ n
            - BSD_C2Gen_ringOfIntegersMap H a * v ^ n
          = (u - v) * (BSD_C2Gen_ringOfIntegersMap H a * c) := by
        have h2 : BSD_C2Gen_ringOfIntegersMap H a * u ^ n
              - BSD_C2Gen_ringOfIntegersMap H a * v ^ n
            = BSD_C2Gen_ringOfIntegersMap H a * (u ^ n - v ^ n) := by ring
        rw [h2, hc]; ring
      rw [hEq]
      exact Ideal.mul_mem_right _ _ huv
  have hmap : Ideal.map (BSD_C2_restrictRingEquiv σ : 𝓞 L →+* 𝓞 L) 𝔓 = 𝔓 :=
    (BSD_C2_mem_decompositionGroup σ 𝔓).mp (hHD hσ)
  have hc : BSD_C2_restrictRingEquiv σ
        (Polynomial.eval₂ (BSD_C2Gen_ringOfIntegersMap H) π P - x) ∈ 𝔓 ^ (i + 1) := by
    have h1 : BSD_C2_restrictRingEquiv σ
          (Polynomial.eval₂ (BSD_C2Gen_ringOfIntegersMap H) π P - x)
        ∈ Ideal.map (BSD_C2_restrictRingEquiv σ : 𝓞 L →+* 𝓞 L) (𝔓 ^ (i + 1)) :=
      Ideal.mem_map_of_mem _ hP
    rwa [Ideal.map_pow, hmap] at h1
  have hb2 : BSD_C2_restrictRingEquiv σ
        (Polynomial.eval₂ (BSD_C2Gen_ringOfIntegersMap H) π P)
      - Polynomial.eval₂ (BSD_C2Gen_ringOfIntegersMap H) π P ∈ 𝔓 ^ (i + 1) := by
    rw [ha]
    exact hb P _ _ h
  have key : BSD_C2_restrictRingEquiv σ x - x
      = (BSD_C2_restrictRingEquiv σ
            (Polynomial.eval₂ (BSD_C2Gen_ringOfIntegersMap H) π P)
          - Polynomial.eval₂ (BSD_C2Gen_ringOfIntegersMap H) π P)
        - BSD_C2_restrictRingEquiv σ
            (Polynomial.eval₂ (BSD_C2Gen_ringOfIntegersMap H) π P - x)
        + (Polynomial.eval₂ (BSD_C2Gen_ringOfIntegersMap H) π P - x) := by
    rw [map_sub]; ring
  rw [key]
  exact add_mem (sub_mem hb2 hc) hP

-- Budget disclosure (L1/G1 precedent): the two options below are
-- scoped to this declaration only.
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **C2Gen — the inertia degree at `𝔓` over the fixed field is
`1`.**

Disclosure (pin-forced form; L1 §3 precedent,
`BSD_HMW_BC_L1.lean`): the instance binder
`[(𝔓.comap (BSD_C2Gen_ringOfIntegersMap H)).IsMaximal]` is
pin-forced — at v4.12.0 `Ideal.inertiaDeg` is unstatable without
the maximality of the comap as an instance. The maximality is a
theorem in this context (the comap of the maximal `𝔓` under the
injective integral map `ι`), dischargeable by any consumer via
`haveI` (e.g. `Ideal.isMaximal_comap_of_isIntegral_of_isMaximal`,
as in (G1)).

Proof: the lift algebra of `inertiaDeg`'s own definition is
installed locally as the algebra of Stage 3's residue map
`BSD_C2Gen_residueMap` (L1 §3 style), `inertiaDeg` is read off
as the finrank of `𝓞 L ⧸ 𝔓` over `𝓞 F ⧸ 𝔓_F` via
`Ideal.inertiaDeg_algebraMap`, and that finrank is `1` because
the algebra map is surjective by (G1). -/
theorem BSD_C2Gen_inertiaDeg_eq_one (H : Subgroup (L ≃ₐ[K] L)) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (h𝔓 : 𝔓 ≠ ⊥)
    (hH𝔓 : ∀ σ ∈ H, ∀ x : 𝓞 L, BSD_C2_restrictRingEquiv σ x - x ∈ 𝔓)
    [(𝔓.comap (BSD_C2Gen_ringOfIntegersMap H)).IsMaximal] :
    Ideal.inertiaDeg 𝔓 (𝓞 (BSD_C2Gen_fixedField H)) = 1 := by
  haveI : 𝔓.IsMaximal := Ideal.IsPrime.isMaximal inferInstance h𝔓
  have hsurj := BSD_C2Gen_residue_surjective H 𝔓 h𝔓 hH𝔓
  letI : Algebra (𝓞 (BSD_C2Gen_fixedField H) ⧸ 𝔓.comap (BSD_C2Gen_ringOfIntegersMap H))
      (𝓞 L ⧸ 𝔓) := RingHom.toAlgebra (BSD_C2Gen_residueMap H 𝔓)
  haveI : IsScalarTower (𝓞 (BSD_C2Gen_fixedField H))
      (𝓞 (BSD_C2Gen_fixedField H) ⧸ 𝔓.comap (BSD_C2Gen_ringOfIntegersMap H))
      (𝓞 L ⧸ 𝔓) :=
    IsScalarTower.of_algebraMap_eq (fun b => by
      show algebraMap (𝓞 (BSD_C2Gen_fixedField H)) (𝓞 L ⧸ 𝔓) b
          = BSD_C2Gen_residueMap H 𝔓 (Ideal.Quotient.mk _ b)
      rw [BSD_C2Gen_residueMap_mk]
      rfl)
  haveI : (𝔓.comap (algebraMap (𝓞 (BSD_C2Gen_fixedField H)) (𝓞 L))).IsMaximal :=
    Ideal.isMaximal_under_of_isIntegral_of_isMaximal 𝔓
  rw [Ideal.inertiaDeg_eq_of_isMaximal
    (𝔓.comap (algebraMap (𝓞 (BSD_C2Gen_fixedField H)) (𝓞 L))) 𝔓]
  refine finrank_eq_one (1 : 𝓞 L ⧸ 𝔓) one_ne_zero (fun w => ?_)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective w
  obtain ⟨b, hb⟩ := hsurj (Ideal.Quotient.mk 𝔓 x)
  refine ⟨Ideal.Quotient.mk _ b, ?_⟩
  rw [Algebra.smul_def, mul_one]
  show BSD_C2Gen_residueMap H 𝔓 (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk 𝔓 x
  rw [BSD_C2Gen_residueMap_mk]
  exact hb

end Towers.BSD
