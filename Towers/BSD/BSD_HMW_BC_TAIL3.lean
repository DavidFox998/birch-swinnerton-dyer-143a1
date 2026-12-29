import Mathlib
import Towers.BSD.BSD_HMW_BC_C2Gen
import Towers.BSD.BSD_HMW_BC_C2d
import Towers.BSD.BSD_HMW_BC_TAIL2

/-!
# BSD_HMW_BC_TAIL3 — (TAIL) sub-programme, brick TAIL-3 of 5:
# the jump estimate (the crux)

Fired by David's word 2026-12-16 13:02 PST. Contents are
exactly the frozen TAIL-3 deliverable of
`TAIL-SCOPING-2026-12-16.md` §2: for
`σ ∈ BSD_C2_ramificationGroup 𝔓 1` with
`orderOf σ = p := ringChar (𝓞 L ⧸ 𝔓)`, and a uniformizer
`π` at `𝔓`, writing
`i(σ) := factorization (Ideal.span
{BSD_C2_restrictRingEquiv σ π - π}) 𝔓`,

    `(p - 1) * (i(σ) - 1)
      ≤ factorization (Ideal.span {(p : 𝓞 L)}) 𝔓`.

Decomposition (the scoping's (3a)/(3b)/(3c)):

* (3a) the operator binomial identity in `ℤ[σ]`:
  `σ^p = 1 + (σ - 1)^p + p • (σ - 1) ∘ w(σ - 1)` as
  operators on `𝓞 L`, where
  `w = ∑_{k=1}^{p-1} (Nat.choose p k / p) • (σ - 1)^(k-1)`
  — from `Nat.Prime.dvd_choose_self` at the pin (§2).
* (3b) for `F := BSD_C2Gen_fixedField (Subgroup.zpowers σ)`:
  the ramification index of `𝔓` over its comap in `𝓞 F`
  is exactly `p` (§4) — via (L7) at the pair `(↥F, L)`
  (landed `BSD_C2_card_ramificationGroup_zero`), the
  fixed-field degree `= p`
  (`IntermediateField.finrank_fixedField_eq_card`), and an
  order-`p` element of `G₀` over `F` transported through
  `IntermediateField.fixingSubgroupEquiv`.
* (3c) fixed-field valuation divisibility (§3): for
  `y : 𝓞 ↥F`,
  `factorization (Ideal.span {algebraMap (𝓞 ↥F) (𝓞 L) y}) 𝔓
    = ramificationIdx (algebraMap (𝓞 ↥F) (𝓞 L)) 𝔓₀F 𝔓
      * factorization (Ideal.span {y}) 𝔓₀F`
  — the landed C2d lemma `BSD_C2d_factorization_map` at
  the principal ideal, through the pin's definition of
  `ramificationIdx`; no `factorization_map` lemma exists
  at the pin for elements (census in the scoping, §4).

The headline (§6) then runs Serre's argument (Local
Fields IV.2): with `t = i(σ) ≥ 2`, (3a) at `π` gives the
fixed element `z = (σ - 1)^(p-1) π + p • w π` of `𝓞 F`;
the operator estimate (TAIL-1) puts
`(σ - 1)^(p-1) π ∈ 𝔓^(1 + (p-1)(t-1))` and
`w π ≡ π (mod 𝔓^t)`, so `p • w π` has exact valuation
`v_𝔓(p) + 1`; if `(p-1)(t-1) > v_𝔓(p)` then `z` has
exact valuation `v_𝔓(p) + 1`, but (3c) with (3b) forces
every `𝓞 F`-valuation at `𝔓` to be divisible by `p`,
and `p ∣ v_𝔓(p)` by (3c) again — contradiction.

PIN: build-head tree, Lean / Mathlib **v4.12.0**.

## Caveats carried forward (printed, not absorbed)

* The instance-binder caveat from L1/T4/B4 stands: L3
  still owes the A3-basis localised algebra package.
  The sub-pair packages at `(↥F, L)` are supplied
  locally in the proofs below (the `NumberField ↥F`
  instance is installed by hand, C2d §6's pattern; the
  remaining instances are the pin's own). No statement
  depends on the owed package.
* Budget `set_option` lines: disclosed at their sites if
  any are needed (T2 precedent); they raise only
  elaboration budgets, no statement is altered. None are
  used in this module.

No (TAIL)-level or (c)-level claim is made: this is
brick 3 of 5 of the (TAIL) sub-programme. TAIL-4 waits
for David's separate word.
PORT NOTE (Route 1 S10, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim
except the pin's renamed-definition name form in (1) (same
content, B4/C2d precedent). Repairs: (1)
`Ideal.ramificationIdx (algebraMap R S) p P` ->
`Ideal.ramificationIdx' p P` (4 sites, statements included);
(2) five multiline singleton `Ideal.span {…}` terms are
joined onto one line each (the pin's parser rejects the
multiline form with `unexpected token '}'`, B4's one-line
form is the precedent); (3) `Nat.dvd_sub'` ->
`Nat.dvd_sub` (the pin's form, C2Gen precedent). Original
header above carried verbatim.
-/

open scoped NumberField nonZeroDivisors Pointwise Classical

namespace Towers.BSD

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L] [IsGalois K L]
variable {𝔭 : Ideal (𝓞 K)} [𝔭.IsMaximal] {𝔓 : Ideal (𝓞 L)} [𝔓.IsPrime]

/-! ### §0. The difference operator -/

/-- **TAIL-3 §0 — the difference operator** `σ - 1` on
`𝓞 L`, packaged as an additive monoid hom so that sums
and `ℕ`-scalar multiples pass through it by the generic
`map_sum` / `map_add` lemmas. -/
def BSD_TAIL3_diffHom (σ : L ≃ₐ[K] L) : 𝓞 L →+ 𝓞 L where
  toFun x := BSD_C2_restrictRingEquiv σ x - x
  map_zero' := by simp
  map_add' x y := by
    show BSD_C2_restrictRingEquiv σ (x + y) - (x + y)
      = (BSD_C2_restrictRingEquiv σ x - x)
        + (BSD_C2_restrictRingEquiv σ y - y)
    rw [map_add]
    abel

@[simp]
theorem BSD_TAIL3_diffHom_apply (σ : L ≃ₐ[K] L) (x : 𝓞 L) :
    BSD_TAIL3_diffHom σ x = BSD_C2_restrictRingEquiv σ x - x :=
  rfl

/-- **TAIL-3 §0 — the difference operator commutes with
`ℕ`-scalar multiples** (the scalar is an integer cast,
hence fixed by `σ`). -/
theorem BSD_TAIL3_diffHom_nsmul (σ : L ≃ₐ[K] L) (c : ℕ) (y : 𝓞 L) :
    BSD_TAIL3_diffHom σ (c • y) = c • BSD_TAIL3_diffHom σ y := by
  rw [BSD_TAIL3_diffHom_apply, BSD_TAIL3_diffHom_apply, nsmul_eq_mul,
    nsmul_eq_mul, map_mul, map_natCast]
  ring

/-- **TAIL-3 §0 — iterates of the restriction are the
restriction of the power.** -/
theorem BSD_TAIL3_restrict_iterate (σ : L ≃ₐ[K] L) (n : ℕ) (x : 𝓞 L) :
    (⇑(BSD_C2_restrictRingEquiv σ))^[n] x
      = BSD_C2_restrictRingEquiv (σ ^ n) x := by
  induction n with
  | zero => rw [pow_zero, map_one]; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', map_mul]; rfl

/-! ### §1. The binomial expansion of `σ^n` -/

/-- **TAIL-3 §1 — the binomial expansion of the iterate
`σ^n` in the difference operator:**
`σ^n x = ∑_{k=0}^{n} (n.choose k) • (σ - 1)^k x`,
by induction on `n` (Pascal's rule
`Nat.choose_succ_succ` at the step). This is the
elementwise form of `(1 + (σ - 1))^n` the jump estimate
consumes at `n = p`. -/
theorem BSD_TAIL3_binomial_expand (σ : L ≃ₐ[K] L) (n : ℕ) (x : 𝓞 L) :
    (⇑(BSD_C2_restrictRingEquiv σ))^[n] x
      = ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k) • (⇑(BSD_TAIL3_diffHom σ))^[k] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hS : ∀ y : 𝓞 L, BSD_C2_restrictRingEquiv σ y
        = y + BSD_TAIL3_diffHom σ y := by
      intro y
      rw [BSD_TAIL3_diffHom_apply, add_sub_cancel]
    have hstep : (⇑(BSD_C2_restrictRingEquiv σ))^[n + 1] x
        = (∑ k ∈ Finset.range (n + 1),
            (Nat.choose n k) • (⇑(BSD_TAIL3_diffHom σ))^[k] x)
          + ∑ k ∈ Finset.range (n + 1),
              (Nat.choose n k) • (⇑(BSD_TAIL3_diffHom σ))^[k + 1] x := by
      rw [Function.iterate_succ_apply', ih, hS, map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [BSD_TAIL3_diffHom_nsmul]
      exact congrArg ((Nat.choose n k) • ·)
        (Function.iterate_succ_apply' _ _ _).symm
    rw [hstep]
    have hP : ∀ k : ℕ,
        (Nat.choose (n + 1) (k + 1)) • (⇑(BSD_TAIL3_diffHom σ))^[k + 1] x
          = (Nat.choose n k) • (⇑(BSD_TAIL3_diffHom σ))^[k + 1] x
            + (Nat.choose n (k + 1))
              • (⇑(BSD_TAIL3_diffHom σ))^[k + 1] x := by
      intro k
      rw [Nat.choose_succ_succ, add_smul]
    have hA : (∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k) • (⇑(BSD_TAIL3_diffHom σ))^[k] x)
        = (∑ k ∈ Finset.range n,
            (Nat.choose n (k + 1)) • (⇑(BSD_TAIL3_diffHom σ))^[k + 1] x)
          + x := by
      rw [Finset.sum_range_succ']
      simp
    have hQ : (∑ k ∈ Finset.range (n + 1),
          (Nat.choose n (k + 1)) • (⇑(BSD_TAIL3_diffHom σ))^[k + 1] x)
        = ∑ k ∈ Finset.range n,
            (Nat.choose n (k + 1)) • (⇑(BSD_TAIL3_diffHom σ))^[k + 1] x := by
      rw [Finset.sum_range_succ]
      simp [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
    have hT : (∑ k ∈ Finset.range (n + 1 + 1),
          (Nat.choose (n + 1) k) • (⇑(BSD_TAIL3_diffHom σ))^[k] x)
        = ((∑ k ∈ Finset.range (n + 1),
              (Nat.choose n k) • (⇑(BSD_TAIL3_diffHom σ))^[k + 1] x)
            + (∑ k ∈ Finset.range (n + 1),
                (Nat.choose n (k + 1))
                  • (⇑(BSD_TAIL3_diffHom σ))^[k + 1] x))
          + x := by
      calc (∑ k ∈ Finset.range (n + 1 + 1),
              (Nat.choose (n + 1) k) • (⇑(BSD_TAIL3_diffHom σ))^[k] x)
          = (∑ k ∈ Finset.range (n + 1),
                (Nat.choose (n + 1) (k + 1))
                  • (⇑(BSD_TAIL3_diffHom σ))^[k + 1] x)
              + (Nat.choose (n + 1) 0)
                • (⇑(BSD_TAIL3_diffHom σ))^[0] x :=
            Finset.sum_range_succ' _ _
        _ = (∑ k ∈ Finset.range (n + 1),
                (Nat.choose (n + 1) (k + 1))
                  • (⇑(BSD_TAIL3_diffHom σ))^[k + 1] x)
              + x := by
            rw [Nat.choose_zero_right, Function.iterate_zero_apply,
              one_smul]
        _ = ((∑ k ∈ Finset.range (n + 1),
                (Nat.choose n k) • (⇑(BSD_TAIL3_diffHom σ))^[k + 1] x)
              + (∑ k ∈ Finset.range (n + 1),
                  (Nat.choose n (k + 1))
                    • (⇑(BSD_TAIL3_diffHom σ))^[k + 1] x))
            + x := by
            rw [← Finset.sum_add_distrib]
            congr 1
            exact Finset.sum_congr rfl (fun k _ => hP k)
    rw [hT, hA, hQ]
    abel

/-! ### §2. (3a) — the operator identity at `n = p` -/

/-- **TAIL-3 §2 (3a) — the `w`-operator:** the middle
binomial terms of `(1 + D)^p`, weighted by the reduced
coefficients `(p.choose k) / p` and shifted down one
`D`-power, so that `p • D (w x)` recovers exactly the
middle terms `∑_{0 < k < p} (p.choose k) • D^[k] x`. -/
noncomputable def BSD_TAIL3_wop (σ : L ≃ₐ[K] L) (p : ℕ)
    (x : 𝓞 L) : 𝓞 L :=
  ∑ k ∈ Finset.Ico 1 p,
    (Nat.choose p k / p) • (⇑(BSD_TAIL3_diffHom σ))^[k - 1] x

theorem BSD_TAIL3_wop_def (σ : L ≃ₐ[K] L) (p : ℕ) (x : 𝓞 L) :
    BSD_TAIL3_wop σ p x
      = ∑ k ∈ Finset.Ico 1 p,
          (Nat.choose p k / p)
            • (⇑(BSD_TAIL3_diffHom σ))^[k - 1] x :=
  rfl

/-- **TAIL-3 §2 (3a) — the operator identity.** For `σ` of
prime order `p`, the binomial expansion of `σ^p` splits
as `S^[p] x = x + D^[p] x + p • D (w x)`: the end terms
(`k = 0` and `k = p`, both of coefficient `1`) and the
middle terms, each divisible by `p` through
`Nat.Prime.dvd_choose_self`. -/
theorem BSD_TAIL3_operator_identity {σ : L ≃ₐ[K] L} {p : ℕ}
    (hp : p.Prime) (hσ : orderOf σ = p) (x : 𝓞 L) :
    (⇑(BSD_C2_restrictRingEquiv σ))^[p] x
      = x + (⇑(BSD_TAIL3_diffHom σ))^[p] x
        + p • BSD_TAIL3_diffHom σ (BSD_TAIL3_wop σ p x) := by
  have hp0 : 0 < p := hp.pos
  have hSpow : (⇑(BSD_C2_restrictRingEquiv σ))^[p] x = x := by
    rw [BSD_TAIL3_restrict_iterate, ← hσ, pow_orderOf_eq_one,
      map_one]
    rfl
  have hterm : ∀ k ∈ Finset.Ico 1 p,
      (Nat.choose p k) • (⇑(BSD_TAIL3_diffHom σ))^[k] x
        = p • BSD_TAIL3_diffHom σ
            ((Nat.choose p k / p)
              • (⇑(BSD_TAIL3_diffHom σ))^[k - 1] x) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hkk : (k - 1) + 1 = k := Nat.sub_add_cancel hk.1
    have e1 : (⇑(BSD_TAIL3_diffHom σ))^[k] x
        = BSD_TAIL3_diffHom σ
            ((⇑(BSD_TAIL3_diffHom σ))^[k - 1] x) := by
      conv_lhs => rw [← hkk]
      exact Function.iterate_succ_apply' _ _ _
    rw [e1, BSD_TAIL3_diffHom_nsmul, smul_smul,
      Nat.mul_div_cancel'
        (Nat.Prime.dvd_choose_self hp
          (by omega) (by omega))]
  have e1 : (∑ k ∈ Finset.range (p + 1),
        (Nat.choose p k) • (⇑(BSD_TAIL3_diffHom σ))^[k] x)
      = (∑ k ∈ Finset.Ico 0 1,
          (Nat.choose p k) • (⇑(BSD_TAIL3_diffHom σ))^[k] x)
        + ((∑ k ∈ Finset.Ico 1 p,
            (Nat.choose p k) • (⇑(BSD_TAIL3_diffHom σ))^[k] x)
          + (∑ k ∈ Finset.Ico p (p + 1),
              (Nat.choose p k)
                • (⇑(BSD_TAIL3_diffHom σ))^[k] x)) := by
    rw [Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1)
        (Nat.succ_le_succ (Nat.zero_le p)),
      ← Finset.sum_Ico_consecutive _ (show (1 : ℕ) ≤ p from hp0)
        (Nat.le_succ p)]
  have e0 : (∑ k ∈ Finset.Ico 0 1,
        (Nat.choose p k) • (⇑(BSD_TAIL3_diffHom σ))^[k] x)
      = x := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp
  have ep : (∑ k ∈ Finset.Ico p (p + 1),
        (Nat.choose p k) • (⇑(BSD_TAIL3_diffHom σ))^[k] x)
      = (⇑(BSD_TAIL3_diffHom σ))^[p] x := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp
  have emid : (∑ k ∈ Finset.Ico 1 p,
        (Nat.choose p k) • (⇑(BSD_TAIL3_diffHom σ))^[k] x)
      = p • BSD_TAIL3_diffHom σ (BSD_TAIL3_wop σ p x) := by
    rw [BSD_TAIL3_wop_def, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl hterm
  have hdecomp : (∑ k ∈ Finset.range (p + 1),
        (Nat.choose p k) • (⇑(BSD_TAIL3_diffHom σ))^[k] x)
      = x + (⇑(BSD_TAIL3_diffHom σ))^[p] x
        + p • BSD_TAIL3_diffHom σ (BSD_TAIL3_wop σ p x) := by
    rw [e1, e0, emid, ep]
    abel
  have h2 : (⇑(BSD_C2_restrictRingEquiv σ))^[p] x
      = x + (⇑(BSD_TAIL3_diffHom σ))^[p] x
        + p • BSD_TAIL3_diffHom σ (BSD_TAIL3_wop σ p x) := by
    rw [BSD_TAIL3_binomial_expand]
    exact hdecomp
  exact h2

/-- **TAIL-3 §2 (3a)★ — the fixed corollary.** If `σ^p = 1`
(as operators, i.e. `orderOf σ ∣ p`; consumed at
`orderOf σ = p`), the operator identity collapses to
`D^[p] x + p • D (w x) = 0` for every `x`. -/
theorem BSD_TAIL3_fixed_of_pow_eq_one {σ : L ≃ₐ[K] L} {p : ℕ}
    (hp : p.Prime) (hσ : orderOf σ = p) (x : 𝓞 L) :
    (⇑(BSD_TAIL3_diffHom σ))^[p] x
      + p • BSD_TAIL3_diffHom σ (BSD_TAIL3_wop σ p x) = 0 := by
  have h := BSD_TAIL3_operator_identity hp hσ x
  have hSpow : (⇑(BSD_C2_restrictRingEquiv σ))^[p] x = x := by
    rw [BSD_TAIL3_restrict_iterate, ← hσ, pow_orderOf_eq_one,
      map_one]
    rfl
  rw [hSpow] at h
  have h3 : x + ((⇑(BSD_TAIL3_diffHom σ))^[p] x
      + p • BSD_TAIL3_diffHom σ (BSD_TAIL3_wop σ p x))
      = x + 0 := by
    rw [add_zero]
    have hab : x + ((⇑(BSD_TAIL3_diffHom σ))^[p] x
        + p • BSD_TAIL3_diffHom σ (BSD_TAIL3_wop σ p x))
        = x + (⇑(BSD_TAIL3_diffHom σ))^[p] x
          + p • BSD_TAIL3_diffHom σ (BSD_TAIL3_wop σ p x) := by
      abel
    rw [hab]
    exact h.symm
  exact add_left_cancel h3

/-! ### §3. (3c) — valuation divisibility over the fixed field -/

/-- **TAIL-3 §3 (3c) — factorisation over the fixed field:**
for `F` the fixed field of `zpowers σ` and `𝔓₀F` the prime
of `𝓞 F` below `𝔓` (carried as the nonzero-comap
hypothesis), the factorisation at `𝔓` of a principal ideal
coming from `𝓞 F` is the ramification index over `𝔓₀F`
times the factorisation downstairs. This is C2d §6's
`BSD_C2d_factorization_map` (the general pair form, priced
in the scoping since `factorization_map` is absent
at the pin) specialised to a principal ideal. The
`NumberField ↥F` instance is carried as a binder (C2d
§6's own pattern): without it the `𝓞 F`-side
factorisation does not elaborate at the pin. -/
theorem BSD_TAIL3_factorization_map_fixedField {σ : L ≃ₐ[K] L}
    [NumberField ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))]
    {𝔓 : Ideal (𝓞 L)} [𝔓.IsPrime] (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓₀F : 𝔓.comap (algebraMap
        (𝓞 (BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
        (𝓞 L)) ≠ ⊥)
    (y : 𝓞 (BSD_C2Gen_fixedField (Subgroup.zpowers σ))) :
    factorization
        (Ideal.span {algebraMap (𝓞 (BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L) y}) 𝔓
      = Ideal.ramificationIdx'
          (𝔓.comap (algebraMap
            (𝓞 (BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
            (𝓞 L))) 𝔓
        * factorization (Ideal.span {y})
            (𝔓.comap (algebraMap
              (𝓞 (BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
              (𝓞 L))) := by
  classical
  haveI : NumberField ↥(BSD_C2Gen_fixedField
      (Subgroup.zpowers σ)) :=
    { to_charZero := inferInstance,
      to_finiteDimensional := FiniteDimensional.trans ℚ K _ }
  by_cases hy : y = 0
  · subst hy
    have e1 : Ideal.span {algebraMap (𝓞 (BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L) (0 : 𝓞 (BSD_C2Gen_fixedField (Subgroup.zpowers σ)))}
        = ⊥ := by
      rw [map_zero]
      exact Ideal.span_singleton_eq_bot.mpr rfl
    have e2 : Ideal.span
          {(0 : 𝓞 (BSD_C2Gen_fixedField (Subgroup.zpowers σ)))}
        = ⊥ :=
      Ideal.span_singleton_eq_bot.mpr rfl
    rw [e1, e2,
      show (⊥ : Ideal (𝓞 L)) = (0 : Ideal (𝓞 L)) from
        Ideal.zero_eq_bot.symm,
      show (⊥ : Ideal (𝓞 (BSD_C2Gen_fixedField
          (Subgroup.zpowers σ)))) = 0 from Ideal.zero_eq_bot.symm]
    simp only [factorization_zero, Finsupp.zero_apply, mul_zero]
  · have hI : Ideal.span {y} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact hy
    have key := BSD_C2d_factorization_map
      (K' := ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
      (L' := L) hI inferInstance h𝔓0 h𝔓₀F
    rwa [Ideal.map_span, Set.image_singleton] at key

/-! ### §4. (3b) — the ramification index over the fixed field -/

/-- **TAIL-3 §4 (3b), auxiliary — a subgroup of `G₁` of
cardinal `p` forces `e = p` over its fixed field.** The
element `τ₀ ≠ 1` of `H` transports through
`IntermediateField.fixingSubgroupEquiv` to a nontrivial
element of `G₀` over the fixed field `F` (the restrict
bridge: over `↥F` and over `K` the restrictions of `τF`
and `τ₀` agree on `𝓞 L`, since the two automorphisms agree
on `L`); then `|G₀(↥F)| ∣ [L : ↥F] = |H| = p` by (L7) at
the pair `(↥F, L)` and the Galois cardinal, and `|G₀(↥F)|`
is neither `1` (it contains `τF ≠ 1`) nor anything else,
so it equals `p`. -/
theorem BSD_TAIL3_ramificationIdx_eq_prime_of_subgroup_le
    {H : Subgroup (L ≃ₐ[K] L)} {p : ℕ} (hp : p.Prime)
    {𝔓 : Ideal (𝓞 L)} [𝔓.IsPrime] (h𝔓0 : 𝔓 ≠ ⊥)
    (hH1 : H ≤ BSD_C2_ramificationGroup 𝔓 1)
    (hHcard : Nat.card ↥H = p)
    (h𝔓₀F : 𝔓.comap (algebraMap
        (𝓞 (BSD_C2Gen_fixedField H)) (𝓞 L)) ≠ ⊥) :
    Ideal.ramificationIdx'
        (𝔓.comap (algebraMap (𝓞 (BSD_C2Gen_fixedField H))
          (𝓞 L))) 𝔓
      = p := by
  classical
  haveI : NumberField ↥(BSD_C2Gen_fixedField H) :=
    { to_charZero := inferInstance,
      to_finiteDimensional := FiniteDimensional.trans ℚ K _ }
  haveI : (𝔓.comap (algebraMap (𝓞 (BSD_C2Gen_fixedField H))
      (𝓞 L))).IsMaximal :=
    (inferInstance : (𝔓.comap (algebraMap
      (𝓞 (BSD_C2Gen_fixedField H)) (𝓞 L))).IsPrime).isMaximal
        h𝔓₀F
  have hL7 : Nat.card ↥(BSD_C2_ramificationGroup
        (K := ↥(BSD_C2Gen_fixedField H)) 𝔓 0)
      = Ideal.ramificationIdx'
          (𝔓.comap (algebraMap (𝓞 (BSD_C2Gen_fixedField H))
            (𝓞 L))) 𝔓 :=
    BSD_C2_card_ramificationGroup_zero h𝔓₀F h𝔓0 rfl
  rw [← hL7]
  obtain ⟨τ₀, hτ₀H, hτ₀1⟩ : ∃ τ₀ ∈ H, τ₀ ≠ 1 := by
    by_contra hcon
    push_neg at hcon
    have hHbot : H = ⊥ := (Subgroup.eq_bot_iff_forall H).mpr hcon
    rw [hHbot, Nat.card_eq_fintype_card] at hHcard
    simp at hHcard
    exact hp.ne_one hHcard.symm
  have hfix : τ₀ ∈ IntermediateField.fixingSubgroup
      (BSD_C2Gen_fixedField H) := by
    show τ₀ ∈ IntermediateField.fixingSubgroup
      (IntermediateField.fixedField H)
    rw [IntermediateField.fixingSubgroup_fixedField]
    exact hτ₀H
  set τF : L ≃ₐ[↥(BSD_C2Gen_fixedField H)] L :=
    IntermediateField.fixingSubgroupEquiv
      (BSD_C2Gen_fixedField H) ⟨τ₀, hfix⟩ with hτF
  have hτFne : τF ≠ 1 := by
    intro hτF1
    apply hτ₀1
    ext y
    have h1 : τF y = y := by
      rw [hτF1]
      rfl
    exact h1
  have hbridge : ∀ x : 𝓞 L,
      BSD_C2_restrictRingEquiv (K := ↥(BSD_C2Gen_fixedField H))
          τF x
        = BSD_C2_restrictRingEquiv (K := K) τ₀ x := by
    intro x
    apply NumberField.RingOfIntegers.ext
    rw [BSD_C2_restrictRingEquiv_coe,
      BSD_C2_restrictRingEquiv_coe]
    rfl
  have hτF1mem : τF ∈ BSD_C2_ramificationGroup
      (K := ↥(BSD_C2Gen_fixedField H)) 𝔓 1 := by
    rw [BSD_C2_mem_ramificationGroup]
    intro x
    rw [hbridge]
    exact (BSD_C2_mem_ramificationGroup τ₀ 𝔓 1).mp
      (hH1 hτ₀H) x
  have hτF0mem : τF ∈ BSD_C2_ramificationGroup
      (K := ↥(BSD_C2Gen_fixedField H)) 𝔓 0 :=
    BSD_C2_ramificationGroup_antitone 𝔓 (Nat.zero_le 1)
      hτF1mem
  have hdvd : Nat.card ↥(BSD_C2_ramificationGroup
      (K := ↥(BSD_C2Gen_fixedField H)) 𝔓 0) ∣ p := by
    have h1 : Nat.card ↥(BSD_C2_ramificationGroup
          (K := ↥(BSD_C2Gen_fixedField H)) 𝔓 0)
        ∣ Nat.card (L ≃ₐ[↥(BSD_C2Gen_fixedField H)] L) :=
      Subgroup.card_subgroup_dvd_card _
    have h2 : Nat.card (L ≃ₐ[↥(BSD_C2Gen_fixedField H)] L)
        = p := by
      have e1 : Nat.card ↥(IntermediateField.fixingSubgroup
            (BSD_C2Gen_fixedField H))
          = Nat.card (L ≃ₐ[↥(BSD_C2Gen_fixedField H)] L) :=
        Nat.card_congr (IntermediateField.fixingSubgroupEquiv
          (BSD_C2Gen_fixedField H)).toEquiv
      have e2 : IntermediateField.fixingSubgroup
            (BSD_C2Gen_fixedField H) = H := by
        show IntermediateField.fixingSubgroup
          (IntermediateField.fixedField H) = H
        exact IntermediateField.fixingSubgroup_fixedField H
      rw [← e1, e2]
      exact hHcard
    rwa [h2] at h1
  have hne1 : Nat.card ↥(BSD_C2_ramificationGroup
      (K := ↥(BSD_C2Gen_fixedField H)) 𝔓 0) ≠ 1 := by
    intro hcard1
    have hsub : Subsingleton ↥(BSD_C2_ramificationGroup
        (K := ↥(BSD_C2Gen_fixedField H)) 𝔓 0) :=
      (Nat.card_eq_one_iff_unique.mp hcard1).1
    have hEq : (⟨τF, hτF0mem⟩ :
        ↥(BSD_C2_ramificationGroup
          (K := ↥(BSD_C2Gen_fixedField H)) 𝔓 0))
        = ⟨1, Subgroup.one_mem _⟩ :=
      Subsingleton.elim _ _
    exact hτFne (congrArg
      (fun s : ↥(BSD_C2_ramificationGroup
        (K := ↥(BSD_C2Gen_fixedField H)) 𝔓 0) =>
          (s : L ≃ₐ[↥(BSD_C2Gen_fixedField H)] L)) hEq)
  exact ((Nat.dvd_prime hp).mp hdvd).elim
    (fun h => absurd h hne1) (fun h => h)

/-- **TAIL-3 §4 (3b) — the ramification index over the
order-`p` fixed field is `p`:** for `σ ∈ G₁` of order
`p = ringChar (𝓞 L ⧸ 𝔓)`, the subgroup `zpowers σ ≤ G₁`
has cardinal `p`, so the auxiliary lemma applies with
`F = BSD_C2Gen_fixedField (zpowers σ)`. -/
theorem BSD_TAIL3_ramificationIdx_fixedField_eq
    {σ : L ≃ₐ[K] L}
    {𝔓 : Ideal (𝓞 L)} [𝔓.IsPrime] (h𝔓0 : 𝔓 ≠ ⊥)
    (hσ : σ ∈ BSD_C2_ramificationGroup 𝔓 1)
    (hσord : orderOf σ = ringChar (𝓞 L ⧸ 𝔓))
    (h𝔓₀F : 𝔓.comap (algebraMap
        (𝓞 (BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
        (𝓞 L)) ≠ ⊥) :
    Ideal.ramificationIdx'
        (𝔓.comap (algebraMap
          (𝓞 (BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
          (𝓞 L))) 𝔓
      = ringChar (𝓞 L ⧸ 𝔓) := by
  haveI : NumberField ↥(BSD_C2Gen_fixedField
      (Subgroup.zpowers σ)) :=
    { to_charZero := inferInstance,
      to_finiteDimensional := FiniteDimensional.trans ℚ K _ }
  apply BSD_TAIL3_ramificationIdx_eq_prime_of_subgroup_le
    (BSD_TAIL2_residue_char_prime h𝔓0) h𝔓0
    (Subgroup.zpowers_le.mpr hσ) _ h𝔓₀F
  rw [Nat.card_zpowers]
  exact hσord

/-! ### §5. Valuation helpers at a prime of `𝓞 L` -/

/-- **TAIL-3 §5 — membership in a prime power from a
factorisation bound:** if `n ≤ factorization (span {x}) 𝔓`
then `x ∈ 𝔓 ^ n`. Via B4 §2.0: the pointwise factorisation
bound `factorization (𝔓 ^ n) 𝔔 ≤ factorization (span {x}) 𝔔`
(at `𝔔 = 𝔓` by B4 §2.1/§2.2, elsewhere by B4 §2.3) gives
`𝔓 ^ n ∣ span {x}`. -/
theorem BSD_TAIL3_mem_pow_of_le_factorization {𝔓 : Ideal (𝓞 L)}
    [𝔓.IsPrime] (h𝔓0 : 𝔓 ≠ ⊥) {x : 𝓞 L} (hx : x ≠ 0) {n : ℕ}
    (h : n ≤ factorization (Ideal.span {x}) 𝔓) : x ∈ 𝔓 ^ n := by
  have hspan : Ideal.span {x} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact hx
  have hdvd : 𝔓 ^ n ∣ Ideal.span {x} :=
    BSD_B4_dvd_of_factorization_le (BSD_B4_pow_ne_bot h𝔓0 n)
      hspan (fun 𝔔 => by
        by_cases h𝔔 : 𝔔 = 𝔓
        · subst h𝔔
          rw [BSD_B4_factorization_pow_apply,
            BSD_B4_factorization_self inferInstance h𝔓0, mul_one]
          exact h
        · rw [BSD_B4_factorization_pow_apply,
            BSD_B4_factorization_eq_zero_of_ne inferInstance h𝔓0
              h𝔔, mul_zero]
          exact Nat.zero_le _)
  rw [Ideal.dvd_iff_le] at hdvd
  exact hdvd (Ideal.mem_span_singleton_self x)

/-- **TAIL-3 §5 — a factorisation bound from membership in
a prime power:** if `x ∈ 𝔓 ^ n` then
`n ≤ factorization (span {x}) 𝔓`. Via B4 §2.0:
`x ∈ 𝔓 ^ n` gives `𝔓 ^ n ∣ span {x}`, and evaluating the
factorisation bound at `𝔓` (B4 §2.1/§2.2) gives the claim. -/
theorem BSD_TAIL3_le_factorization_of_mem_pow {𝔓 : Ideal (𝓞 L)}
    [𝔓.IsPrime] (h𝔓0 : 𝔓 ≠ ⊥) {x : 𝓞 L} (hx : x ≠ 0) {n : ℕ}
    (h : x ∈ 𝔓 ^ n) : n ≤ factorization (Ideal.span {x}) 𝔓 := by
  have hspan : Ideal.span {x} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact hx
  have hdvd : 𝔓 ^ n ∣ Ideal.span {x} := by
    rw [Ideal.dvd_iff_le]
    intro y hy
    rw [Ideal.mem_span_singleton] at hy
    obtain ⟨c, rfl⟩ := hy
    exact Ideal.mul_mem_right c (𝔓 ^ n) h
  have hle := BSD_B4_factorization_le_of_dvd
    (BSD_B4_pow_ne_bot h𝔓0 n) hspan hdvd 𝔓
  rwa [BSD_B4_factorization_pow_apply,
    BSD_B4_factorization_self inferInstance h𝔓0, mul_one] at hle

/-! ### §6. The jump estimate (TAIL-3 headline) -/

/-- **TAIL-3 §6 — THE JUMP ESTIMATE (the crux).** For
`σ ∈ G₁` of order `p = ringChar (𝓞 L ⧸ 𝔓)` and a
uniformizer `π` at `𝔓`:
`(p - 1) * (i(σ) - 1) ≤ factorization (span {(p : 𝓞 L)}) 𝔓`,
where `i(σ) = factorization (span {σ π - π}) 𝔓`. The
classical route: if `D π = 0` there is nothing to prove;
else `t := i(σ) ≥ 2`, the iterate bound (TAIL-1 at
`σ ∈ G_{t-1}`, by the Serre uniformizer test (L6′)) gives
`D^[k] π ∈ 𝔓^(1 + k (t-1))`, whence `v(w π) = 1`; the
element `z = D^[p-1] π + p • w π` is `σ`-fixed by (3a)★,
so `z` comes from the fixed field `𝓞 F`, and (3c) with
(3b) force `p ∣ v(z)`; but `v(z) = v(p) + 1` exactly while
`p ∣ v(p)`, so `v(p) < (p-1)(t-1)` would give `p ∣ 1` —
contradiction. -/
theorem BSD_TAIL3_jump_estimate {𝔭 : Ideal (𝓞 K)}
    [𝔭.IsMaximal] {𝔓 : Ideal (𝓞 L)} [𝔓.IsPrime]
    (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    {σ : L ≃ₐ[K] L} (hσ : σ ∈ BSD_C2_ramificationGroup 𝔓 1)
    (hσord : orderOf σ = ringChar (𝓞 L ⧸ 𝔓))
    {π : 𝓞 L} (hπ : factorization (Ideal.span {π}) 𝔓 = 1) :
    (ringChar (𝓞 L ⧸ 𝔓) - 1)
        * (factorization
            (Ideal.span {BSD_C2_restrictRingEquiv σ π - π}) 𝔓
          - 1)
      ≤ factorization
          (Ideal.span {(ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L)}) 𝔓 := by
  classical
  haveI : NumberField ↥(BSD_C2Gen_fixedField
      (Subgroup.zpowers σ)) :=
    { to_charZero := inferInstance,
      to_finiteDimensional := FiniteDimensional.trans ℚ K _ }
  have hp : (ringChar (𝓞 L ⧸ 𝔓)).Prime :=
    BSD_TAIL2_residue_char_prime h𝔓0
  have hp0 : 0 < ringChar (𝓞 L ⧸ 𝔓) := hp.pos
  have hp2 : 2 ≤ ringChar (𝓞 L ⧸ 𝔓) := hp.two_le
  have hπ0 : π ≠ 0 := by
    intro h
    rw [h, Ideal.span_singleton_eq_bot.mpr rfl,
      show (⊥ : Ideal (𝓞 L)) = (0 : Ideal (𝓞 L)) from
        Ideal.zero_eq_bot.symm, factorization_zero,
      Finsupp.zero_apply] at hπ
    exact zero_ne_one hπ
  by_cases hDπ : BSD_C2_restrictRingEquiv σ π - π = 0
  · have ht0 : factorization
        (Ideal.span {BSD_C2_restrictRingEquiv σ π - π}) 𝔓
        = 0 := by
      rw [hDπ, Ideal.span_singleton_eq_bot.mpr rfl,
        show (⊥ : Ideal (𝓞 L)) = (0 : Ideal (𝓞 L)) from
          Ideal.zero_eq_bot.symm, factorization_zero,
        Finsupp.zero_apply]
    rw [ht0]
    simp
  · have ht2 : 2 ≤ factorization
        (Ideal.span {BSD_C2_restrictRingEquiv σ π - π}) 𝔓 := by
      have hmem : BSD_C2_restrictRingEquiv σ π - π ∈ 𝔓 ^ 2 :=
        (BSD_C2_mem_ramificationGroup σ 𝔓 1).mp hσ π
      exact BSD_TAIL3_le_factorization_of_mem_pow h𝔓0 hDπ hmem
    have hσ0 : σ ∈ BSD_C2_ramificationGroup 𝔓 0 :=
      BSD_C2_ramificationGroup_antitone 𝔓 (Nat.zero_le 1) hσ
    have hσt : σ ∈ BSD_C2_ramificationGroup 𝔓
        (factorization
          (Ideal.span {BSD_C2_restrictRingEquiv σ π - π}) 𝔓
          - 1) := by
      apply BSD_C2_mem_ramificationGroup_of_uniformizer_sub_mem
        𝔓 h𝔓0 hπ hσ0
      have hmem : BSD_C2_restrictRingEquiv σ π - π
          ∈ 𝔓 ^ (factorization
              (Ideal.span {BSD_C2_restrictRingEquiv σ π - π})
              𝔓) :=
        BSD_TAIL3_mem_pow_of_le_factorization h𝔓0 hDπ (le_refl _)
      rwa [← Nat.sub_add_cancel (show 1 ≤ factorization
          (Ideal.span {BSD_C2_restrictRingEquiv σ π - π}) 𝔓 by
            omega)] at hmem
    have hiter : ∀ k : ℕ, (⇑(BSD_TAIL3_diffHom σ))^[k] π
        ∈ 𝔓 ^ (1 + k * (factorization
            (Ideal.span {BSD_C2_restrictRingEquiv σ π - π}) 𝔓
            - 1)) := by
      intro k
      induction k with
      | zero =>
        simp only [Function.iterate_zero_apply, zero_mul,
          add_zero]
        exact BSD_TAIL3_mem_pow_of_le_factorization h𝔓0 hπ0
          (le_of_eq hπ.symm)
      | succ k ih =>
        have e1 : (⇑(BSD_TAIL3_diffHom σ))^[k + 1] π
            = BSD_C2_restrictRingEquiv σ
                ((⇑(BSD_TAIL3_diffHom σ))^[k] π)
              - (⇑(BSD_TAIL3_diffHom σ))^[k] π := by
          rw [Function.iterate_succ_apply',
            BSD_TAIL3_diffHom_apply]
        rw [e1]
        have h2 := BSD_TAIL1_operator_estimate h𝔭0 h𝔓0 h𝔓𝔭 σ
          hσt (1 + k * (factorization
            (Ideal.span {BSD_C2_restrictRingEquiv σ π - π}) 𝔓
            - 1)) ((⇑(BSD_TAIL3_diffHom σ))^[k] π) ih
        have e2 : 1 + k * (factorization
              (Ideal.span {BSD_C2_restrictRingEquiv σ π - π})
              𝔓 - 1)
            + (factorization
              (Ideal.span {BSD_C2_restrictRingEquiv σ π - π})
              𝔓 - 1)
            = 1 + (k + 1) * (factorization
              (Ideal.span {BSD_C2_restrictRingEquiv σ π - π})
              𝔓 - 1) := by ring
        rwa [e2] at h2
    have hwπ : BSD_TAIL3_wop σ (ringChar (𝓞 L ⧸ 𝔓)) π - π
        ∈ 𝔓 ^ (factorization
            (Ideal.span {BSD_C2_restrictRingEquiv σ π - π})
            𝔓) := by
      have hsplit : BSD_TAIL3_wop σ (ringChar (𝓞 L ⧸ 𝔓)) π
          = π + ∑ k ∈ Finset.Ico 2 (ringChar (𝓞 L ⧸ 𝔓)),
              (Nat.choose (ringChar (𝓞 L ⧸ 𝔓)) k
                / ringChar (𝓞 L ⧸ 𝔓))
                • (⇑(BSD_TAIL3_diffHom σ))^[k - 1] π := by
        rw [BSD_TAIL3_wop_def,
          ← Finset.sum_Ico_consecutive _ (by omega : (1:ℕ) ≤ 2)
            hp.two_le]
        have e1 : (∑ k ∈ Finset.Ico 1 2,
              (Nat.choose (ringChar (𝓞 L ⧸ 𝔓)) k
                / ringChar (𝓞 L ⧸ 𝔓))
                • (⇑(BSD_TAIL3_diffHom σ))^[k - 1] π) = π := by
          rw [Finset.sum_Ico_eq_sum_range]
          simp [Finset.sum_range_one, Nat.choose_one_right,
            Nat.div_self hp0, Function.iterate_zero_apply]
        rw [e1]
      rw [hsplit, add_sub_cancel_left]
      apply sum_mem
      intro k hk
      rw [Finset.mem_Ico] at hk
      have hmem := hiter (k - 1)
      have hle : 𝔓 ^ (1 + (k - 1) * (factorization
              (Ideal.span {BSD_C2_restrictRingEquiv σ π - π})
              𝔓 - 1))
          ≤ 𝔓 ^ (factorization
              (Ideal.span {BSD_C2_restrictRingEquiv σ π - π})
              𝔓) := by
        apply Ideal.pow_le_pow_right
        have hkk : (factorization
              (Ideal.span {BSD_C2_restrictRingEquiv σ π - π})
              𝔓 - 1)
            ≤ (k - 1) * (factorization
              (Ideal.span {BSD_C2_restrictRingEquiv σ π - π})
              𝔓 - 1) := by
          have hmul : (1:ℕ) * (factorization
                (Ideal.span {BSD_C2_restrictRingEquiv σ π - π})
                𝔓 - 1)
              ≤ (k - 1) * (factorization
                (Ideal.span {BSD_C2_restrictRingEquiv σ π - π})
                𝔓 - 1) :=
            Nat.mul_le_mul (show (1:ℕ) ≤ k - 1 by omega)
              (le_refl _)
          simpa using hmul
        omega
      rw [nsmul_eq_mul]
      exact Ideal.mul_mem_left _ _ (hle hmem)
    have hπmem : π ∈ 𝔓 ^ 1 :=
      BSD_TAIL3_mem_pow_of_le_factorization h𝔓0 hπ0
        (le_of_eq hπ.symm)
    have hw0 : BSD_TAIL3_wop σ (ringChar (𝓞 L ⧸ 𝔓)) π ≠ 0 := by
      intro hw
      have hmem : π ∈ 𝔓 ^ 2 := by
        have h1 : BSD_TAIL3_wop σ (ringChar (𝓞 L ⧸ 𝔓)) π - π
            ∈ 𝔓 ^ 2 :=
          (Ideal.pow_le_pow_right ht2) hwπ
        have h2 : π = -(BSD_TAIL3_wop σ (ringChar (𝓞 L ⧸ 𝔓)) π
            - π) := by
          rw [hw]
          simp
        rw [h2]
        exact neg_mem h1
      have hge := BSD_TAIL3_le_factorization_of_mem_pow h𝔓0
        hπ0 hmem
      rw [hπ] at hge
      omega
    have hvwp : factorization
        (Ideal.span {BSD_TAIL3_wop σ (ringChar (𝓞 L ⧸ 𝔓)) π})
        𝔓 = 1 := by
      apply le_antisymm
      · by_contra hcon
        push_neg at hcon
        have hmem : BSD_TAIL3_wop σ (ringChar (𝓞 L ⧸ 𝔓)) π
            ∈ 𝔓 ^ 2 :=
          BSD_TAIL3_mem_pow_of_le_factorization h𝔓0 hw0
            (by omega)
        have hπmem2 : π ∈ 𝔓 ^ 2 := by
          have h1 : BSD_TAIL3_wop σ (ringChar (𝓞 L ⧸ 𝔓)) π - π
              ∈ 𝔓 ^ 2 :=
            (Ideal.pow_le_pow_right ht2) hwπ
          have h2 : π = BSD_TAIL3_wop σ (ringChar (𝓞 L ⧸ 𝔓)) π
              - (BSD_TAIL3_wop σ (ringChar (𝓞 L ⧸ 𝔓)) π - π) := by
            abel
          rw [h2]
          exact sub_mem hmem h1
        have hge := BSD_TAIL3_le_factorization_of_mem_pow
          h𝔓0 hπ0 hπmem2
        rw [hπ] at hge
        omega
      · have hmem : BSD_TAIL3_wop σ (ringChar (𝓞 L ⧸ 𝔓)) π
            ∈ 𝔓 ^ 1 := by
          have h1 : BSD_TAIL3_wop σ (ringChar (𝓞 L ⧸ 𝔓)) π - π
              ∈ 𝔓 ^ 1 :=
            (Ideal.pow_le_pow_right (show 1 ≤ factorization
              (Ideal.span {BSD_C2_restrictRingEquiv σ π - π})
              𝔓 by omega)) hwπ
          have h2 : BSD_TAIL3_wop σ (ringChar (𝓞 L ⧸ 𝔓)) π
              = π + (BSD_TAIL3_wop σ (ringChar (𝓞 L ⧸ 𝔓)) π
                - π) := by abel
          rw [h2]
          exact add_mem hπmem h1
        exact BSD_TAIL3_le_factorization_of_mem_pow h𝔓0 hw0
          hmem
    by_cases hlt : factorization
          (Ideal.span {(ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L)}) 𝔓
        < (ringChar (𝓞 L ⧸ 𝔓) - 1)
          * (factorization
              (Ideal.span {BSD_C2_restrictRingEquiv σ π - π})
              𝔓 - 1)
    · exfalso
      have h𝔓₀F : 𝔓.comap (algebraMap
          (𝓞 (BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
          (𝓞 L)) ≠ ⊥ := by
        intro hbot
        have hpmem : (ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L) ∈ 𝔓 := by
          have h0 : (Ideal.Quotient.mk 𝔓)
              ((ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L)) = 0 := by
            rw [map_natCast]
            exact CharP.cast_eq_zero (𝓞 L ⧸ 𝔓)
              (ringChar (𝓞 L ⧸ 𝔓))
          exact Ideal.Quotient.eq_zero_iff_mem.mp h0
        have hmem : (ringChar (𝓞 L ⧸ 𝔓) :
            𝓞 (BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
            ∈ 𝔓.comap (algebraMap
              (𝓞 (BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
              (𝓞 L)) := by
          rw [Ideal.mem_comap, map_natCast]
          exact hpmem
        rw [hbot, Ideal.mem_bot] at hmem
        exact (Nat.cast_ne_zero.mpr hp0.ne') hmem
      set z : 𝓞 L := (⇑(BSD_TAIL3_diffHom σ))^[ringChar (𝓞 L ⧸ 𝔓)
          - 1] π
        + (ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L)
          * BSD_TAIL3_wop σ (ringChar (𝓞 L ⧸ 𝔓)) π with hz_def
      have hpfix : BSD_C2_restrictRingEquiv σ
            ((ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L))
          = (ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L) := by
        conv_lhs => rw [← map_natCast (algebraMap (𝓞 K) (𝓞 L))
          (ringChar (𝓞 L ⧸ 𝔓))]
        rw [BSD_C2_restrict_algebraMap, map_natCast]
      have hS : ∀ y : 𝓞 L, BSD_C2_restrictRingEquiv σ y
          = y + BSD_TAIL3_diffHom σ y := by
        intro y
        rw [BSD_TAIL3_diffHom_apply, add_sub_cancel]
      have eD : BSD_C2_restrictRingEquiv σ
            ((⇑(BSD_TAIL3_diffHom σ))^[ringChar (𝓞 L ⧸ 𝔓)
              - 1] π)
          = (⇑(BSD_TAIL3_diffHom σ))^[ringChar (𝓞 L ⧸ 𝔓)
              - 1] π
            + (⇑(BSD_TAIL3_diffHom σ))^[ringChar (𝓞 L ⧸ 𝔓)] π := by
        rw [hS]
        congr 1
        have hpp : (ringChar (𝓞 L ⧸ 𝔓) - 1) + 1
            = ringChar (𝓞 L ⧸ 𝔓) := Nat.sub_add_cancel hp0
        conv_rhs => rw [← hpp]
        exact (Function.iterate_succ_apply' _ _ _).symm
      have hstar := BSD_TAIL3_fixed_of_pow_eq_one hp hσord π
      have hσfix : BSD_C2_restrictRingEquiv σ z = z := by
        have hsum : (⇑(BSD_TAIL3_diffHom σ))^[ringChar
              (𝓞 L ⧸ 𝔓)] π
            + (ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L)
              * BSD_TAIL3_diffHom σ
                (BSD_TAIL3_wop σ (ringChar (𝓞 L ⧸ 𝔓)) π)
            = 0 := by
          rw [← nsmul_eq_mul]
          exact hstar
        rw [hz_def, map_add, map_mul, hpfix, eD, hS, mul_add]
        linear_combination hsum
      have hfixz : ∀ τ ∈ Subgroup.zpowers σ,
          BSD_C2_restrictRingEquiv τ z = z := by
        intro τ hτ
        obtain ⟨k, -, hk⟩ := Finset.mem_image.mp
          ((mem_zpowers_iff_mem_range_orderOf).mp hτ)
        subst hk
        clear hτ
        induction k with
        | zero => rw [pow_zero, map_one]; rfl
        | succ k ih =>
          rw [pow_succ', map_mul]
          show BSD_C2_restrictRingEquiv σ
            (BSD_C2_restrictRingEquiv (σ ^ k) z) = z
          rw [ih]
          exact hσfix
      obtain ⟨b, hb⟩ := BSD_C2Gen_exists_of_fixed
        (Subgroup.zpowers σ) hfixz
      rw [BSD_C2d_ringOfIntegersMap_fixedField] at hb
      have hsp1 : Ideal.span {(ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L)}
          ≠ ⊥ := by
        rw [Ne, Ideal.span_singleton_eq_bot]
        exact Nat.cast_ne_zero.mpr hp0.ne'
      have hsp2 : Ideal.span
            {BSD_TAIL3_wop σ (ringChar (𝓞 L ⧸ 𝔓)) π} ≠ ⊥ := by
        rw [Ne, Ideal.span_singleton_eq_bot]
        exact hw0
      have hvb : factorization
            (Ideal.span {(ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L) * BSD_TAIL3_wop σ (ringChar (𝓞 L ⧸ 𝔓)) π}) 𝔓
          = factorization
              (Ideal.span {(ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L)}) 𝔓
            + 1 := by
        have e1 : Ideal.span {(ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L) * BSD_TAIL3_wop σ (ringChar (𝓞 L ⧸ 𝔓)) π}
            = Ideal.span {(ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L)}
              * Ideal.span
                {BSD_TAIL3_wop σ (ringChar (𝓞 L ⧸ 𝔓)) π} :=
          (Ideal.span_singleton_mul_span_singleton _ _).symm
        rw [e1, factorization_mul
          (by simpa only [Ideal.zero_eq_bot] using hsp1)
          (by simpa only [Ideal.zero_eq_bot] using hsp2),
          Finsupp.add_apply, hvwp]
      have hvz : factorization (Ideal.span {z}) 𝔓
          = factorization
              (Ideal.span {(ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L)}) 𝔓
            + 1 := by
        by_cases hDp : (⇑(BSD_TAIL3_diffHom σ))^[ringChar
              (𝓞 L ⧸ 𝔓) - 1] π = 0
        · have hz2 : z = (ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L)
              * BSD_TAIL3_wop σ (ringChar (𝓞 L ⧸ 𝔓)) π := by
            rw [hz_def, hDp, zero_add]
          rw [hz2]
          exact hvb
        · have hva : (factorization
                (Ideal.span {(ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L)}) 𝔓
              + 2)
              ≤ factorization
            (Ideal.span {(⇑(BSD_TAIL3_diffHom σ))^[ringChar (𝓞 L ⧸ 𝔓) - 1] π}) 𝔓 := by
            apply BSD_TAIL3_le_factorization_of_mem_pow h𝔓0 hDp
            have hmem := hiter (ringChar (𝓞 L ⧸ 𝔓) - 1)
            exact (Ideal.pow_le_pow_right (show factorization
                (Ideal.span {(ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L)}) 𝔓 + 2
                ≤ 1 + (ringChar (𝓞 L ⧸ 𝔓) - 1)
                  * (factorization
                    (Ideal.span
                      {BSD_C2_restrictRingEquiv σ π - π}) 𝔓
                    - 1) by omega)) hmem
          have hmemA : (⇑(BSD_TAIL3_diffHom σ))^[ringChar
                (𝓞 L ⧸ 𝔓) - 1] π
              ∈ 𝔓 ^ (factorization
                (Ideal.span {(ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L)}) 𝔓
                + 2) :=
            BSD_TAIL3_mem_pow_of_le_factorization h𝔓0 hDp hva
          have hneB : (ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L)
                * BSD_TAIL3_wop σ (ringChar (𝓞 L ⧸ 𝔓)) π
              ≠ 0 := by
            intro h0
            rw [h0, Ideal.span_singleton_eq_bot.mpr rfl,
              show (⊥ : Ideal (𝓞 L)) = (0 : Ideal (𝓞 L)) from
                Ideal.zero_eq_bot.symm, factorization_zero,
              Finsupp.zero_apply] at hvb
            exact (Nat.succ_ne_zero _) hvb.symm
          have hmemB : (ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L)
                * BSD_TAIL3_wop σ (ringChar (𝓞 L ⧸ 𝔓)) π
              ∈ 𝔓 ^ (factorization
                (Ideal.span {(ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L)}) 𝔓
                + 1) :=
            BSD_TAIL3_mem_pow_of_le_factorization h𝔓0 hneB
              hvb.ge
          have hz0 : z ≠ 0 := by
            intro hz
            have hmem : (ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L)
                  * BSD_TAIL3_wop σ (ringChar (𝓞 L ⧸ 𝔓)) π
                ∈ 𝔓 ^ (factorization
                  (Ideal.span {(ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L)}) 𝔓
                  + 2) := by
              have e : (ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L)
                    * BSD_TAIL3_wop σ (ringChar (𝓞 L ⧸ 𝔓)) π
                  = z - (⇑(BSD_TAIL3_diffHom σ))^[ringChar
                      (𝓞 L ⧸ 𝔓) - 1] π := by
                rw [hz_def]
                abel
              rw [e, hz, zero_sub]
              exact neg_mem hmemA
            have hge2 :=
              BSD_TAIL3_le_factorization_of_mem_pow h𝔓0 hneB
                hmem
            rw [hvb] at hge2
            omega
          have hge : (factorization
                (Ideal.span {(ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L)}) 𝔓
              + 1)
              ≤ factorization (Ideal.span {z}) 𝔓 := by
            apply BSD_TAIL3_le_factorization_of_mem_pow h𝔓0 hz0
            rw [hz_def]
            exact add_mem
              ((Ideal.pow_le_pow_right (by omega)) hmemA) hmemB
          have hnot : ¬ (factorization
                (Ideal.span {(ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L)}) 𝔓
              + 2)
              ≤ factorization (Ideal.span {z}) 𝔓 := by
            intro hge2
            have hmemz : z ∈ 𝔓 ^ (factorization
                  (Ideal.span {(ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L)}) 𝔓
                  + 2) :=
              BSD_TAIL3_mem_pow_of_le_factorization h𝔓0 hz0
                hge2
            have hmem : (ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L)
                  * BSD_TAIL3_wop σ (ringChar (𝓞 L ⧸ 𝔓)) π
                ∈ 𝔓 ^ (factorization
                  (Ideal.span {(ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L)}) 𝔓
                  + 2) := by
              have e : (ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L)
                    * BSD_TAIL3_wop σ (ringChar (𝓞 L ⧸ 𝔓)) π
                  = z - (⇑(BSD_TAIL3_diffHom σ))^[ringChar
                      (𝓞 L ⧸ 𝔓) - 1] π := by
                rw [hz_def]
                abel
              rw [e]
              exact sub_mem hmemz hmemA
            have hge3 :=
              BSD_TAIL3_le_factorization_of_mem_pow h𝔓0 hneB
                hmem
            rw [hvb] at hge3
            omega
          omega
      have h3b := BSD_TAIL3_factorization_map_fixedField
        h𝔓0 h𝔓₀F b
      rw [hb] at h3b
      have h4b := BSD_TAIL3_ramificationIdx_fixedField_eq
        h𝔓0 hσ hσord h𝔓₀F
      rw [h4b] at h3b
      have hdivz : ringChar (𝓞 L ⧸ 𝔓)
          ∣ factorization (Ideal.span {z}) 𝔓 := ⟨_, h3b⟩
      have h3s := BSD_TAIL3_factorization_map_fixedField
        h𝔓0 h𝔓₀F ((ringChar (𝓞 L ⧸ 𝔓) :
          𝓞 (BSD_C2Gen_fixedField (Subgroup.zpowers σ))))
      rw [map_natCast, h4b] at h3s
      have hdivs : ringChar (𝓞 L ⧸ 𝔓)
          ∣ factorization
            (Ideal.span {(ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L)}) 𝔓 :=
        ⟨_, h3s⟩
      rw [hvz] at hdivz
      have hdiv1 : ringChar (𝓞 L ⧸ 𝔓) ∣ 1 := by
        have hd := Nat.dvd_sub hdivz hdivs
        rwa [Nat.add_sub_cancel_left] at hd
      have hle1 := Nat.le_of_dvd (by omega : 0 < 1) hdiv1
      omega
    · exact le_of_not_gt hlt

end Towers.BSD
