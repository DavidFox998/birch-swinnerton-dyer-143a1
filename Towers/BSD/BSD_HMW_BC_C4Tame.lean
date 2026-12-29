import Mathlib
import Towers.BSD.BSD_HMW_BC_B1
import Towers.BSD.BSD_HMW_BC_B4

/-!
# BC programme, stage C4-tame: the different exponent at a tame prime

The tame part of the frozen (c) bound of the BC programme
scoping (`BC-PROGRAMME-SCOPING-2026-12-11.md`): when the
residue characteristic does not divide the ramification
index, the different exponent is exactly `e - 1` — the
frozen (c) bound with `s = 0`.

**Frozen statement (the headline, §3).** For number fields
`K ⊆ L`, an integral basis package `(c, hc, hspan)` of
`𝓞 L` over `𝓞 K` (the A3 package), a maximal ideal
`𝔭 ≠ ⊥` of `𝓞 K`, and a prime `𝔓 ≠ ⊥` of `𝓞 L` above `𝔭`,
if the residue characteristic does not divide
`e = Ideal.ramificationIdx' 𝔭 𝔓`,
i.e. `¬ ringChar (𝓞 K ⧸ 𝔭) ∣ e`, then

`factorization (differentIdeal (𝓞 K) (𝓞 L)) 𝔓 = e - 1`.

**PARTIAL deliverable.** This is the tame case of (c)
only: it does NOT discharge (c). The wild case (C4-wild,
`s = e * v_𝔭(e)`, consuming C2's ramification filtration
and C3's Hilbert different formula) and the assembly C5
remain open, and no (c)-level claim is made anywhere in
this module.

**Route.** Both bounds are proved from landed content
only. The upper bound (§1) is B4 §8's argument read at a
general tame prime: the CRT element `y` of B4 §8 (residue
trace `1` at `𝔓`, divisible by the ramification powers at
the other primes above `𝔭` and by the `f a₀`-factorisation
at the bad primes) is paired with a `z₀ ∈ 𝔓 ^ e` in place
of `z₀ ∈ 𝔓`; the exponent `e` of the pole is exactly
compensated by `e * factorization (span {a₀}) 𝔭 = e`, and
§5's collapse (B4's trace-mod-`𝔭` decomposition) evaluates
the residue of `traceInt y` to `(e : 𝓞 K ⧸ 𝔭)`, which
tameness keeps nonzero — so `differentIdeal ≤ 𝔓 ^ e` is
impossible. The lower bound (§2) runs
`differentialIdeal_le_iff` at `𝔓 ^ (e - 1)`: for
`x ∈ ((𝔓 ^ (e-1) : FractionalIdeal))⁻¹` the transported
ideal `J_x` (the comap of `x • ↑(𝔓 ^ (e-1))` along
`algebraMap (𝓞 L) L`) satisfies `J_{m₀ • x} = span {m₀} *
J_x`, and the factorisation bookkeeping at `𝔓`, at the
other primes above `𝔭`, and at the bad primes of a
`𝔭`-uniformiser `a₀` shows `trace x ∈ 1` by the
multiplier ideal `{t ∈ 𝓞 K | t • trace x ∈ 1}` being
contained in no maximal ideal of `𝓞 K`.

**Caveats, carried forward and printed (never silently
dropped).**
(i) The instance-binder caveat of A3/B4/B5 stands: the
localised `𝓞 K → 𝓞 L` algebra package is not synthesised
by the pin for this pair and is supplied here by A2's
three landed local instances
(`BSD_A2_isScalarTower_ringOfIntegers`,
`BSD_A2_noZeroSMulDivisors_ringOfIntegers`,
`BSD_A2_isIntegralClosure_ringOfIntegers`), exactly as in
B4/B5. L3 still owes the A3-basis package; this module
does not discharge it.
(ii) Budget-only `set_option` lines: two pairs of
`set_option synthInstance.maxHeartbeats 400000 in` and
`set_option maxHeartbeats 1600000 in`, immediately before
`BSD_C4Tame_not_le_different_pow` (§1) and immediately
before `BSD_C4Tame_le_different_pow_sub_one` (§2.8): at
this pin the quotient-ring instance syntheses in the CRT
step and the defeq checks around the integral-closure
tower exceed the default budgets but terminate at the
canonical instances — the same phenomenon B4's build
recorded (its §8 carries the same pair). No other budget
lines.
PORT NOTE (Route 1 S6, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim
(the `ramificationIdx'` form in statements is the pin's renamed
form of the same definition, matching the landed B4 precedent).
Repairs: (1) `Basis` -> `Module.Basis`; (2) `ramificationIdx`
-> `ramificationIdx'` at all sites, including the general
comap form; (3) `Finset.not_mem_erase` -> `Finset.notMem_erase`;
(4) `Multiset.count_eq_zero_of_not_mem` ->
`Multiset.count_eq_zero_of_notMem`; (5)
`NoZeroSMulDivisors.algebraMap_injective` ->
`FaithfulSMul.algebraMap_injective`; (6) `add_le_add_right` ->
`add_le_add_left` at the h-coprimeness site (the pin swapped
which side is fixed); (7) `Ideal.mul_le_right` / `Ideal.mul_le_left`
swapped at the hyM1/hyM2 sites, matching landed B4; (8)
`zero_le _` -> `Nat.zero_le _` at thirteen sites (`zero_le`
no longer takes an explicit argument at this pin; cf. landed
B4 note (10)); (9) `LinearMap.mul_apply` ->
`LinearMap.mul_apply_apply` in the §2 simp (the pin's name
for `(LinearMap.mul R A m) x = m * x`); (10)
`FractionalIdeal.mul_le_mul_left h F⁻¹` ->
`mul_le_mul_right h F⁻¹` (at this pin FractionalIdeal
monotonicity is the generic ordered-monoid lemma over its
`MulLeftMono` instance); (11) `smul_eq_mul K` ->
`smul_eq_mul _ _` at two sites (the pin's `smul_eq_mul`
takes no explicit type argument). No statement changed.
Original header above carried verbatim.
-/

namespace Towers.BSD

open scoped NumberField Classical nonZeroDivisors

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] BSD_A2_isScalarTower_ringOfIntegers
attribute [local instance] BSD_A2_noZeroSMulDivisors_ringOfIntegers
attribute [local instance] BSD_A2_isIntegralClosure_ringOfIntegers

/-! ### §1. The upper bound: `¬ differentIdeal ≤ 𝔓 ^ e` at a tame prime -/

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **C4-tame §1 — the upper bound, `≤`-form.** At a tame
prime `𝔓` (the residue characteristic does not divide
`e = ramificationIdx 𝔭 𝔓`), the different is not
contained in `𝔓 ^ e`. This is B4 §8.2's argument with
`z₀ ∈ 𝔓 ^ e` in place of `z₀ ∈ 𝔓` and the tame value
`(e : 𝓞 K ⧸ 𝔭) ≠ 0` in place of the value `1`. -/
theorem BSD_C4Tame_not_le_different_pow
    (c : Module.Basis κ K L) (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K))
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal] (h𝔭0 : 𝔭 ≠ ⊥)
    {𝔓 : Ideal (𝓞 L)} (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓c : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    (hTame : ¬ ringChar (𝓞 K ⧸ 𝔭) ∣
      Ideal.ramificationIdx' 𝔭 𝔓) :
    ¬ differentIdeal (𝓞 K) (𝓞 L)
      ≤ 𝔓 ^ Ideal.ramificationIdx' 𝔭 𝔓 := by
  classical
  intro hdle
  have h𝔭max : 𝔭.IsMaximal := inferInstance
  have h𝔭prime : 𝔭.IsPrime := h𝔭max.isPrime
  have h𝔓mem : 𝔓 ∈ BSD_T1_primesAbove 𝔭 :=
    (BSD_T1_mem_primesAbove h𝔭max h𝔭0).mpr ⟨h𝔓, h𝔓0, h𝔓c⟩
  have h01 : (0 : 𝓞 K ⧸ 𝔭) ≠ 1 := by
    intro h01
    have e1 : Ideal.Quotient.mk 𝔭 (0 : 𝓞 K) = Ideal.Quotient.mk 𝔭 (1 : 𝓞 K) := by
      rw [map_zero, map_one]; exact h01
    have h1 : (1 : 𝓞 K) ∈ 𝔭 := by
      have h2 := (Ideal.Quotient.eq).mp e1
      rw [zero_sub] at h2
      have h4 : (- -1 : 𝓞 K) ∈ 𝔭 :=
        (Ideal.neg_mem_iff (I := 𝔭) (a := (-1 : 𝓞 K))).mpr h2
      rwa [neg_neg] at h4
    exact h𝔭max.ne_top ((Ideal.eq_top_iff_one 𝔭).mpr h1)
  -- (1) the uniformiser of `𝔭` and its factorisation data
  obtain ⟨a₀, ha₀mem, ha₀fac⟩ := BSD_B4_exists_uniformiser_K h𝔭prime h𝔭0
  have ha₀0 : a₀ ≠ 0 := by
    intro h
    rw [h] at ha₀fac
    have h1 : Ideal.span {(0 : 𝓞 K)} = ⊥ :=
      (Ideal.span_singleton_eq_bot).mpr rfl
    rw [h1] at ha₀fac
    have h2 : factorization (⊥ : Ideal (𝓞 K)) 𝔭 = 0 := by
      have h3 : (⊥ : Ideal (𝓞 K)) = 0 := Ideal.zero_eq_bot.symm
      rw [h3, factorization_zero, Finsupp.zero_apply]
    rw [h2] at ha₀fac
    exact (by decide : (0 : ℕ) ≠ 1) ha₀fac
  have hfa₀ : algebraMap (𝓞 K) (𝓞 L) a₀ ≠ 0 :=
    fun h => ha₀0 ((FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))
      (h.trans (map_zero _).symm))
  have hspanfa0 : Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact hfa₀
  have hspanfa0' : Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀} ≠ 0 := by
    simpa only [Ideal.zero_eq_bot] using hspanfa0
  -- the ramification index at a prime above `𝔭` is at least 1, and `𝔔 ^ e ≤ 𝔔`
  have he1 : ∀ {𝔔 : Ideal (𝓞 L)}, 𝔔 ∈ BSD_T1_primesAbove 𝔭 →
      1 ≤ Ideal.ramificationIdx' 𝔭 𝔔 := by
    intro 𝔔 h𝔔
    have hd := (BSD_T1_mem_primesAbove h𝔭max h𝔭0).mp h𝔔
    rw [BSD_B4_ramificationIdx_eq_factorization h𝔭0 hd.1 hd.2.1,
      factorization_eq_count]
    refine Multiset.count_pos.mpr ?_
    have hmem : 𝔔 ∈ BSD_T1_primesAbove 𝔭 := h𝔔
    unfold BSD_T1_primesAbove at hmem
    rwa [Multiset.mem_toFinset] at hmem
  have hpowle : ∀ {𝔔 : Ideal (𝓞 L)},
      1 ≤ Ideal.ramificationIdx' 𝔭 𝔔 →
      𝔔 ^ (Ideal.ramificationIdx' 𝔭 𝔔) ≤ 𝔔 := by
    intro 𝔔 he𝔔
    conv_lhs => rw [show Ideal.ramificationIdx' 𝔭 𝔔
        = 1 + (Ideal.ramificationIdx' 𝔭 𝔔 - 1) from
      (Nat.add_sub_cancel' he𝔔).symm, pow_add]
    rw [pow_one]
    calc 𝔔 * 𝔔 ^ (Ideal.ramificationIdx' 𝔭 𝔔 - 1)
        ≤ 𝔔 * ⊤ := Ideal.mul_mono le_rfl le_top
      _ = 𝔔 := Ideal.mul_top (I := 𝔔)
  -- (2) a residue class of trace `1` and a lift
  obtain ⟨w, hw⟩ := BSD_B4_residue_trace_surjective 𝔭 h𝔭0 h𝔓 h𝔓0 h𝔓c 1
  obtain ⟨y₀, hy₀⟩ := Ideal.Quotient.mk_surjective w
  rw [← hy₀] at hw
  -- (3) the bad primes, the two moduli, and the CRT choice of `y`
  set Bad := (UniqueFactorizationMonoid.normalizedFactors
    (Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀})).toFinset.filter
    (fun 𝔔 => 𝔔.comap (algebraMap (𝓞 K) (𝓞 L)) ≠ 𝔭) with hBad
  set M₂ := ∏ 𝔔 ∈ Bad,
    𝔔 ^ (factorization (Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀}) 𝔔) with hM₂
  have hBadprime : ∀ 𝔔 ∈ Bad, 𝔔.IsPrime ∧ 𝔔 ≠ ⊥ ∧
      𝔔.comap (algebraMap (𝓞 K) (𝓞 L)) ≠ 𝔭 := by
    intro 𝔔 h𝔔
    rw [hBad, Finset.mem_filter] at h𝔔
    have hmem : 𝔔 ∈ UniqueFactorizationMonoid.normalizedFactors
        (Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀}) := by
      have h1 := h𝔔.1
      rwa [Multiset.mem_toFinset] at h1
    have hprime : Prime 𝔔 :=
      (UniqueFactorizationMonoid.mem_normalizedFactors_iff hspanfa0').mp hmem |>.1
    exact ⟨Ideal.isPrime_of_prime hprime, fun hbot => by
      rw [hbot] at hprime
      exact hprime.ne_zero rfl, h𝔔.2⟩
  have hcopDistinct : ∀ {𝔔 : Ideal (𝓞 L)}, 𝔔.IsPrime → 𝔔 ≠ ⊥ → 𝔔 ≠ 𝔓 →
      IsCoprime 𝔓 𝔔 := by
    intro 𝔔 h𝔔 h𝔔0 hne
    rw [Ideal.isCoprime_iff_add]
    have h𝔓max : 𝔓.IsMaximal := h𝔓.isMaximal h𝔓0
    have h𝔔max : 𝔔.IsMaximal := h𝔔.isMaximal h𝔔0
    by_contra hne1
    have hne1' : 𝔓 + 𝔔 ≠ ⊤ := by
      rw [← Ideal.one_eq_top]; exact hne1
    have h1 : 𝔓 = 𝔓 + 𝔔 := h𝔓max.eq_of_le hne1' le_sup_left
    have h2 : 𝔔 ≤ 𝔓 := h1 ▸ le_sup_right
    exact hne (h𝔔max.eq_of_le h𝔓.ne_top h2)
  have hcopM₁ : IsCoprime 𝔓 (BSD_B4_modulus 𝔭 ((BSD_T1_primesAbove 𝔭).erase 𝔓)) := by
    have h := BSD_B4_isCoprime_modulus 𝔭 h𝔭0 h𝔓 h𝔓0
      ((BSD_T1_primesAbove 𝔭).erase 𝔓) (Finset.notMem_erase 𝔓 _)
      (fun 𝔔 h𝔔 => (BSD_T1_mem_primesAbove h𝔭max h𝔭0).mp
        (Finset.mem_of_mem_erase h𝔔))
    rw [Ideal.isCoprime_iff_add] at h ⊢
    have hle : 𝔓 ^ (Ideal.ramificationIdx' 𝔭 𝔓) ≤ 𝔓 :=
      hpowle (he1 h𝔓mem)
    have h1le : (1 : Ideal (𝓞 L))
        ≤ 𝔓 + BSD_B4_modulus 𝔭 ((BSD_T1_primesAbove 𝔭).erase 𝔓) :=
      h ▸ add_le_add_left hle _
    apply le_antisymm _ h1le
    rw [Ideal.one_eq_top]
    exact le_top
  have hcopM₂ : IsCoprime 𝔓 M₂ := by
    have key : ∀ s : Finset (Ideal (𝓞 L)), s ⊆ Bad →
        IsCoprime 𝔓 (∏ 𝔔 ∈ s,
          𝔔 ^ (factorization (Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀}) 𝔔)) := by
      intro s
      induction s using Finset.induction with
      | empty =>
          intro _
          rw [Finset.prod_empty]
          exact isCoprime_one_right
      | @insert 𝔔 s h𝔔 ih =>
          intro hs
          have h𝔔Bad : 𝔔 ∈ Bad := hs (Finset.mem_insert_self 𝔔 s)
          have hs' : s ⊆ Bad := fun 𝔓' h𝔓' => hs (Finset.mem_insert_of_mem h𝔓')
          have hdata := hBadprime 𝔔 h𝔔Bad
          have hne : 𝔔 ≠ 𝔓 := by
            intro h
            rw [h, h𝔓c] at hdata
            exact hdata.2.2 rfl
          rw [Finset.prod_insert h𝔔]
          exact IsCoprime.mul_right
            (IsCoprime.pow_right (hcopDistinct hdata.1 hdata.2.1 hne)) (ih hs')
    exact key Bad (fun 𝔔 h𝔔 => h𝔔)
  have hcopN : IsCoprime 𝔓
      (BSD_B4_modulus 𝔭 ((BSD_T1_primesAbove 𝔭).erase 𝔓) * M₂) :=
    IsCoprime.mul_right hcopM₁ hcopM₂
  obtain ⟨z, hz⟩ := (Ideal.quotientMulEquivQuotientProd 𝔓
    (BSD_B4_modulus 𝔭 ((BSD_T1_primesAbove 𝔭).erase 𝔓) * M₂)
    hcopN).surjective (Ideal.Quotient.mk 𝔓 y₀, 0)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hΦmk : (Ideal.quotientMulEquivQuotientProd 𝔓
        (BSD_B4_modulus 𝔭 ((BSD_T1_primesAbove 𝔭).erase 𝔓) * M₂)
        hcopN) (Ideal.Quotient.mk _ y)
      = (Ideal.Quotient.mk _ y, Ideal.Quotient.mk _ y) := by
    apply Prod.ext
    · rw [Ideal.quotientMulEquivQuotientProd_fst, Ideal.Quotient.factor_mk]
    · rw [Ideal.quotientMulEquivQuotientProd_snd, Ideal.Quotient.factor_mk]
  rw [hΦmk] at hz
  have hmk𝔓 : Ideal.Quotient.mk 𝔓 y = Ideal.Quotient.mk 𝔓 y₀ := congrArg Prod.fst hz
  have hyN : y ∈ BSD_B4_modulus 𝔭 ((BSD_T1_primesAbove 𝔭).erase 𝔓) * M₂ := by
    have h2 : Ideal.Quotient.mk (BSD_B4_modulus 𝔭 ((BSD_T1_primesAbove 𝔭).erase 𝔓)
        * M₂) y
        = 0 := congrArg Prod.snd hz
    exact (Ideal.Quotient.eq_zero_iff_mem).mp h2
  have hyM₁ : y ∈ BSD_B4_modulus 𝔭 ((BSD_T1_primesAbove 𝔭).erase 𝔓) :=
    Ideal.mul_le_left hyN
  have hyM₂ : y ∈ M₂ :=
    Ideal.mul_le_right hyN
  have hy𝔓' : ∀ 𝔔 ∈ BSD_T1_primesAbove 𝔭, 𝔔 ≠ 𝔓 →
      y ∈ 𝔔 ^ (Ideal.ramificationIdx' 𝔭 𝔔) := by
    intro 𝔔 h𝔔 hne
    have hmem : 𝔔 ∈ (BSD_T1_primesAbove 𝔭).erase 𝔓 :=
      Finset.mem_erase.mpr ⟨hne, h𝔔⟩
    have hdvd : 𝔔 ^ (Ideal.ramificationIdx' 𝔭 𝔔)
        ∣ BSD_B4_modulus 𝔭 ((BSD_T1_primesAbove 𝔭).erase 𝔓) :=
      Finset.dvd_prod_of_mem _ hmem
    exact (Ideal.dvd_iff_le).mp hdvd hyM₁
  have hyBad : ∀ 𝔔 ∈ Bad,
      y ∈ 𝔔 ^ (factorization (Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀}) 𝔔) := by
    intro 𝔔 h𝔔
    have hdvd : 𝔔 ^ (factorization (Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀}) 𝔔)
        ∣ ∏ 𝔔' ∈ Bad,
          𝔔' ^ (factorization (Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀}) 𝔔') :=
      Finset.dvd_prod_of_mem _ h𝔔
    exact (Ideal.dvd_iff_le).mp hdvd hyM₂
  -- (4) trace facts about `y`, and §5 at `y` collapsed: the tame value
  have htr𝔓y : @Algebra.trace (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) _ _
      (BSD_B4_algebraQuotientOfComapEq h𝔓c) (Ideal.Quotient.mk 𝔓 y) = 1 := by
    rw [hmk𝔓]; exact hw
  have hymk0 : Ideal.Quotient.mk 𝔓 y ≠ 0 := by
    intro h
    have h' := htr𝔓y
    rw [h, map_zero] at h'
    exact h01 h'
  have hyne : y ≠ 0 := fun h => hymk0 (by rw [h]; exact map_zero _)
  have h5y : Ideal.Quotient.mk 𝔭 (BSD_B4_traceInt y)
      = ((Ideal.ramificationIdx' 𝔭 𝔓 : ℕ) : 𝓞 K ⧸ 𝔭) := by
    have h5' := BSD_B4_trace_mod_prime c hc hspan 𝔭 h𝔭0 y
    have hsingle : ∑ 𝔔 ∈ BSD_T1_primesAbove 𝔭, BSD_B4_residueTraceFactor 𝔭 h𝔭0 𝔔 y
        = BSD_B4_residueTraceFactor 𝔭 h𝔭0 𝔓 y := by
      refine Finset.sum_eq_single_of_mem 𝔓 h𝔓mem fun 𝔔 h𝔔 hne => ?_
      have hd𝔔 := (BSD_T1_mem_primesAbove h𝔭max h𝔭0).mp h𝔔
      rw [BSD_B4_residueTraceFactor_of_above 𝔭 h𝔭0 hd𝔔.2.2 y]
      have hmk0 : Ideal.Quotient.mk 𝔔 y = 0 := by
        refine (Ideal.Quotient.eq_zero_iff_mem).mpr ?_
        exact hpowle (he1 h𝔔) (hy𝔓' 𝔔 h𝔔 hne)
      rw [hmk0, map_zero, mul_zero]
    rw [h5', hsingle, BSD_B4_residueTraceFactor_of_above 𝔭 h𝔭0 h𝔓c y, htr𝔓y,
      mul_one]
  -- (5) the divisibility checks: `f a₀ ∣ y * z₀` for `z₀ ∈ 𝔓 ^ e`
  have hfacfa0 : ∀ {𝔔 : Ideal (𝓞 L)}, 𝔔.IsPrime → 𝔔 ≠ ⊥ →
      𝔔.comap (algebraMap (𝓞 K) (𝓞 L)) ≠ ⊥ →
      factorization (Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀}) 𝔔
        = Ideal.ramificationIdx'
            (𝔔.comap (algebraMap (𝓞 K) (𝓞 L))) 𝔔
          * factorization (Ideal.span {a₀}) (𝔔.comap (algebraMap (𝓞 K) (𝓞 L))) :=
    fun h1 h2 h3 => BSD_B4_factorization_map_span_singleton ha₀0 h1 h2 h3
  have hdiv : ∀ z₀ ∈ 𝔓 ^ Ideal.ramificationIdx' 𝔭 𝔓,
      algebraMap (𝓞 K) (𝓞 L) a₀ ∣ y * z₀ := by
    intro z₀ hz₀
    by_cases hz₀0 : z₀ = 0
    · rw [hz₀0, mul_zero]; exact dvd_zero _
    have hspanyz : Ideal.span {y * z₀} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact mul_ne_zero hyne hz₀0
    have hsdvd : Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀} ∣ Ideal.span {y * z₀} := by
      refine BSD_B4_dvd_of_factorization_le hspanfa0 hspanyz fun 𝔔 => ?_
      by_cases h𝔔p : 𝔔.IsPrime ∧ 𝔔 ≠ ⊥
      · obtain ⟨h𝔔, h𝔔0⟩ := h𝔔p
        by_cases h𝔔c : 𝔔.comap (algebraMap (𝓞 K) (𝓞 L)) = ⊥
        · have hzero : factorization (Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀}) 𝔔
              = 0 := by
            rw [factorization_eq_count]
            refine Multiset.count_eq_zero_of_notMem ?_
            intro hmem
            have hprime : Prime 𝔔 :=
              (UniqueFactorizationMonoid.mem_normalizedFactors_iff hspanfa0').mp hmem |>.1
            have hdvd : 𝔔 ∣ Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀} :=
              (UniqueFactorizationMonoid.mem_normalizedFactors_iff hspanfa0').mp hmem |>.2
            have hle : Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀} ≤ 𝔔 :=
              (Ideal.dvd_iff_le).mp hdvd
            have hmem2 : algebraMap (𝓞 K) (𝓞 L) a₀ ∈ 𝔔 :=
              hle (Ideal.mem_span_singleton_self _)
            have hmem3 : a₀ ∈ 𝔔.comap (algebraMap (𝓞 K) (𝓞 L)) := hmem2
            rw [h𝔔c] at hmem3
            exact ha₀0 ((Ideal.mem_bot).mp hmem3)
          rw [hzero]; exact Nat.zero_le _
        · have hval := hfacfa0 h𝔔 h𝔔0 h𝔔c
          have hsplit : factorization (Ideal.span {y * z₀}) 𝔔
              = factorization (Ideal.span {y}) 𝔔
                + factorization (Ideal.span {z₀}) 𝔔 := by
            rw [← Ideal.span_singleton_mul_span_singleton,
              factorization_mul (show Ideal.span {y} ≠ 0 by
                simpa only [Ideal.zero_eq_bot] using
                  (show Ideal.span {y} ≠ ⊥ from by
                    rw [Ne, Ideal.span_singleton_eq_bot]; exact hyne))
              (show Ideal.span {z₀} ≠ 0 by
                simpa only [Ideal.zero_eq_bot] using
                  (show Ideal.span {z₀} ≠ ⊥ from by
                    rw [Ne, Ideal.span_singleton_eq_bot]; exact hz₀0)),
              Finsupp.add_apply]
          rw [hsplit]
          by_cases h𝔔𝔓 : 𝔔 = 𝔓
          · subst h𝔔𝔓
            rw [hval, h𝔓c, ha₀fac, mul_one]
            have hze : Ideal.ramificationIdx' 𝔭 𝔔
                ≤ factorization (Ideal.span {z₀}) 𝔔 := by
              have hdvd : 𝔔 ^ Ideal.ramificationIdx' 𝔭 𝔔
                  ∣ Ideal.span {z₀} := by
                rw [Ideal.dvd_iff_le]
                exact (Ideal.span_singleton_le_iff_mem _).mpr hz₀
              have h := BSD_B4_factorization_le_of_dvd (BSD_B4_pow_ne_bot h𝔓0 _)
                (by rw [Ne, Ideal.span_singleton_eq_bot]; exact hz₀0) hdvd 𝔔
              rwa [BSD_B4_factorization_pow_apply, BSD_B4_factorization_self h𝔓 h𝔓0,
                mul_one] at h
            omega
          · by_cases h𝔔mem : 𝔔 ∈ BSD_T1_primesAbove 𝔭
            · have hd𝔔 := (BSD_T1_mem_primesAbove h𝔭max h𝔭0).mp h𝔔mem
              rw [hval, hd𝔔.2.2, ha₀fac, mul_one]
              have hy1 : Ideal.ramificationIdx' 𝔭 𝔔
                  ≤ factorization (Ideal.span {y}) 𝔔 := by
                have hdvd : 𝔔 ^ (Ideal.ramificationIdx' 𝔭 𝔔)
                    ∣ Ideal.span {y} := by
                  rw [Ideal.dvd_iff_le]
                  exact (Ideal.span_singleton_le_iff_mem _).mpr (hy𝔓' 𝔔 h𝔔mem h𝔔𝔓)
                have h := BSD_B4_factorization_le_of_dvd (BSD_B4_pow_ne_bot h𝔔0 _)
                  (by rw [Ne, Ideal.span_singleton_eq_bot]; exact hyne) hdvd 𝔔
                rwa [BSD_B4_factorization_pow_apply, BSD_B4_factorization_self h𝔔 h𝔔0,
                  mul_one] at h
              omega
            · by_cases h𝔔Bad : 𝔔 ∈ Bad
              · have hy1 : factorization (Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀}) 𝔔
                    ≤ factorization (Ideal.span {y}) 𝔔 := by
                  have hdvd : 𝔔 ^ (factorization
                        (Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀}) 𝔔)
                      ∣ Ideal.span {y} := by
                    rw [Ideal.dvd_iff_le]
                    exact (Ideal.span_singleton_le_iff_mem _).mpr (hyBad 𝔔 h𝔔Bad)
                  have h := BSD_B4_factorization_le_of_dvd (BSD_B4_pow_ne_bot h𝔔0 _)
                    (by rw [Ne, Ideal.span_singleton_eq_bot]; exact hyne) hdvd 𝔔
                  rwa [BSD_B4_factorization_pow_apply, BSD_B4_factorization_self h𝔔 h𝔔0,
                    mul_one] at h
                omega
              · have hzero : factorization (Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀}) 𝔔
                    = 0 := by
                  rw [factorization_eq_count]
                  refine Multiset.count_eq_zero_of_notMem ?_
                  intro hmem
                  have hmem' : 𝔔 ∈ (UniqueFactorizationMonoid.normalizedFactors
                      (Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀})).toFinset := by
                    rwa [Multiset.mem_toFinset]
                  by_cases hcc : 𝔔.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭
                  · exact h𝔔mem ((BSD_T1_mem_primesAbove h𝔭max h𝔭0).mpr
                      ⟨h𝔔, h𝔔0, hcc⟩)
                  · exact h𝔔Bad (Finset.mem_filter.mpr ⟨hmem', hcc⟩)
                rw [hzero]; exact Nat.zero_le _
      · have hzero : factorization (Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀}) 𝔔
            = 0 := by
          rw [factorization_eq_count]
          refine Multiset.count_eq_zero_of_notMem ?_
          intro hmem
          have hprime : Prime 𝔔 :=
            (UniqueFactorizationMonoid.mem_normalizedFactors_iff hspanfa0').mp hmem |>.1
          exact h𝔔p ⟨Ideal.isPrime_of_prime hprime, fun hbot => by
            rw [hbot] at hprime; exact hprime.ne_zero rfl⟩
        rw [hzero]; exact Nat.zero_le _
    have hle : Ideal.span {y * z₀} ≤ Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀} :=
      (Ideal.dvd_iff_le).mp hsdvd
    exact (Ideal.mem_span_singleton).mp (hle (Ideal.mem_span_singleton_self _))
  -- (6) `x ∈ (𝔓 ^ e) ⁻¹`
  set x : L := (algebraMap (𝓞 K) L a₀)⁻¹ * algebraMap (𝓞 L) L y with hx
  have ha₀L : algebraMap (𝓞 K) L a₀ ≠ 0 := by
    intro h
    have h1 : algebraMap K L (algebraMap (𝓞 K) K a₀) = 0 := by
      rw [← IsScalarTower.algebraMap_apply (𝓞 K) K L]; exact h
    have h2 : algebraMap (𝓞 K) K a₀ = 0 :=
      (RingHom.injective (algebraMap K L)) (h1.trans (map_zero _).symm)
    exact ha₀0 ((IsFractionRing.injective (𝓞 K) K) (h2.trans (map_zero _).symm))
  have h𝔓efrac0 : ((𝔓 ^ Ideal.ramificationIdx' 𝔭 𝔓 :
      Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) ≠ 0 :=
    (FractionalIdeal.coeIdeal_ne_zero' le_rfl).mpr (BSD_B4_pow_ne_bot h𝔓0 _)
  have hxmem : x ∈ ((𝔓 ^ Ideal.ramificationIdx' 𝔭 𝔓 :
      Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L)⁻¹ := by
    rw [FractionalIdeal.mem_inv_iff h𝔓efrac0]
    intro z hz
    obtain ⟨z₀, hz₀, rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 L)⁰).mp hz
    by_cases hz₀0 : z₀ = 0
    · rw [hz₀0, map_zero, mul_zero]
      exact (FractionalIdeal.mem_coeIdeal (𝓞 L)⁰).mpr ⟨0, trivial, map_zero _⟩
    obtain ⟨w₀, hw₀⟩ := hdiv z₀ hz₀
    refine (FractionalIdeal.mem_coeIdeal (𝓞 L)⁰).mpr ⟨w₀, trivial, ?_⟩
    have h1 : algebraMap (𝓞 L) L (y * z₀)
        = algebraMap (𝓞 L) L w₀ * algebraMap (𝓞 K) L a₀ := by
      rw [hw₀]
      calc algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) a₀ * w₀)
          = algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) a₀)
              * algebraMap (𝓞 L) L w₀ :=
            map_mul _ _ _
        _ = algebraMap (𝓞 L) L w₀ * algebraMap (𝓞 K) L a₀ := by
            rw [IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L, mul_comm]
    calc algebraMap (𝓞 L) L w₀
        = (algebraMap (𝓞 K) L a₀)⁻¹
            * (algebraMap (𝓞 L) L w₀ * algebraMap (𝓞 K) L a₀) := by
          rw [mul_comm (algebraMap (𝓞 L) L w₀) (algebraMap (𝓞 K) L a₀), ← mul_assoc,
            inv_mul_cancel₀ ha₀L, one_mul]
      _ = x * algebraMap (𝓞 L) L z₀ := by
          rw [hx, ← h1, map_mul, mul_assoc]
  -- (7) the trace of `x` lies in `1`, forcing `traceInt y ∈ 𝔭`;
  -- its residue is the tame value `(e : 𝓞 K ⧸ 𝔭)`, which is `0`
  -- only if `ringChar (𝓞 K ⧸ 𝔭) ∣ e`: contradiction with tameness
  have htrace1 : (Algebra.trace K L) x ∈ (1 : Submodule (𝓞 K) K) := by
    have hmap := (differentialIdeal_le_iff (A := 𝓞 K) (K := K) (L := L)
      (B := 𝓞 L) (I := 𝔓 ^ Ideal.ramificationIdx' 𝔭 𝔓)
      (BSD_B4_pow_ne_bot h𝔓0 _)).mp hdle
    have hxmem' : x ∈ (Submodule.restrictScalars (𝓞 K)
        ((((𝔓 ^ Ideal.ramificationIdx' 𝔭 𝔓 :
          Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L)⁻¹ :
          FractionalIdeal (𝓞 L)⁰ L) :
          Submodule (𝓞 L) L)) := hxmem
    have h2 := hmap (Submodule.mem_map_of_mem hxmem')
    exact h2
  obtain ⟨t, ht⟩ := by
    have h := htrace1
    rw [Submodule.one_eq_range] at h
    exact h
  have htracey : (Algebra.trace K L) (algebraMap (𝓞 L) L y)
      = algebraMap (𝓞 K) K (BSD_B4_traceInt y) := (BSD_B4_traceInt_coe y).symm
  have htracex : (Algebra.trace K L) x
      = (algebraMap (𝓞 K) K a₀)⁻¹ * algebraMap (𝓞 K) K (BSD_B4_traceInt y) := by
    have e1 : x = (algebraMap (𝓞 K) K a₀)⁻¹ • algebraMap (𝓞 L) L y := by
      rw [hx, Algebra.smul_def, map_inv₀,
        ← IsScalarTower.algebraMap_apply (𝓞 K) K L]
    rw [e1, map_smul, smul_eq_mul, htracey]
  have ht' : algebraMap (𝓞 K) K t = (Algebra.trace K L) x := ht
  rw [htracex] at ht'
  have hti : BSD_B4_traceInt y = a₀ * t := by
    apply (IsFractionRing.injective (𝓞 K) K)
    rw [map_mul (algebraMap (𝓞 K) K) a₀ t]
    calc algebraMap (𝓞 K) K (BSD_B4_traceInt y)
        = algebraMap (𝓞 K) K a₀ * ((algebraMap (𝓞 K) K a₀)⁻¹
            * algebraMap (𝓞 K) K (BSD_B4_traceInt y)) := by
          rw [← mul_assoc, mul_inv_cancel₀ (fun hh => ha₀0
            ((IsFractionRing.injective (𝓞 K) K) (hh.trans (map_zero _).symm))), one_mul]
      _ = algebraMap (𝓞 K) K a₀ * algebraMap (𝓞 K) K t := by rw [← ht']
  have hmem𝔭 : BSD_B4_traceInt y ∈ 𝔭 :=
    hti ▸ Ideal.mul_mem_right t 𝔭 ha₀mem
  have hmk0 : Ideal.Quotient.mk 𝔭 (BSD_B4_traceInt y) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).mpr hmem𝔭
  have hcast0 : ((Ideal.ramificationIdx' 𝔭 𝔓 : ℕ) :
      𝓞 K ⧸ 𝔭) = 0 := h5y.symm.trans hmk0
  haveI : CharP (𝓞 K ⧸ 𝔭) (ringChar (𝓞 K ⧸ 𝔭)) := ringChar.charP _
  exact hTame ((CharP.cast_eq_zero_iff (𝓞 K ⧸ 𝔭) (ringChar (𝓞 K ⧸ 𝔭))
    (Ideal.ramificationIdx' 𝔭 𝔓)).mp hcast0)

/-! ### §2. The lower bound: the transported ideal and the multiplier ideal -/

/-- **C4-tame §2.0 — the transported ideal.** For
`ξ ∈ L`, the ideal of `𝓞 L` of elements whose image in
`L` lies in `ξ • ↑(𝔓 ^ n)` (the `ξ`-multiple of the
`𝔓 ^ n`-submodule of `L`): the comap of the
multiplication-by-`ξ` image of `↑(𝔓 ^ n)` along
`algebraMap (𝓞 L) L`. -/
noncomputable def BSD_C4Tame_J (𝔓 : Ideal (𝓞 L)) (n : ℕ) (ξ : L) : Ideal (𝓞 L) :=
  Submodule.comap (Algebra.linearMap (𝓞 L) L)
    (Submodule.map (LinearMap.mul (𝓞 L) L ξ)
      (((𝔓 ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) : Submodule (𝓞 L) L))

/-- **C4-tame §2.0′ — multiplication linear maps compose
by the product.** -/
theorem BSD_C4Tame_mul_comp (a b : L) :
    (LinearMap.mul (𝓞 L) L (a * b))
      = (LinearMap.mul (𝓞 L) L a).comp (LinearMap.mul (𝓞 L) L b) := by
  ext z
  simp [LinearMap.mul_apply_apply, mul_assoc]

/-- **C4-tame §2.1 — the transported ideal, read back in
`L`.** If `ξ • ↑(𝔓 ^ n) ≤ 1` as submodules of `L`, the
coeSubmodule of the transported ideal is `ξ • ↑(𝔓 ^ n)`
itself. -/
theorem BSD_C4Tame_J_coe (𝔓 : Ideal (𝓞 L)) (n : ℕ) (ξ : L)
    (hξ : Submodule.map (LinearMap.mul (𝓞 L) L ξ)
      (((𝔓 ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) : Submodule (𝓞 L) L)
      ≤ (1 : Submodule (𝓞 L) L)) :
    ((BSD_C4Tame_J 𝔓 n ξ : FractionalIdeal (𝓞 L)⁰ L) : Submodule (𝓞 L) L)
      = Submodule.map (LinearMap.mul (𝓞 L) L ξ)
        (((𝔓 ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) :
          Submodule (𝓞 L) L) := by
  have hξ' : Submodule.map (LinearMap.mul (𝓞 L) L ξ)
        (((𝔓 ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) : Submodule (𝓞 L) L)
      ≤ LinearMap.range (Algebra.linearMap (𝓞 L) L) := by
    rw [← Submodule.one_eq_range]
    exact hξ
  rw [BSD_C4Tame_J, FractionalIdeal.coe_coeIdeal, IsLocalization.coeSubmodule,
    Submodule.map_comap_eq]
  exact inf_eq_right.mpr hξ'

/-- **C4-tame §2.2 — elements of the inverse different
submodule multiply `↑(𝔓 ^ n)` into `1`.** -/
theorem BSD_C4Tame_map_le_one_of_forall (𝔓 : Ideal (𝓞 L)) (n : ℕ)
    (ξ : L) (hξ : ∀ z ∈ ((𝔓 ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L),
      ξ * z ∈ (1 : FractionalIdeal (𝓞 L)⁰ L)) :
    Submodule.map (LinearMap.mul (𝓞 L) L ξ)
        (((𝔓 ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) : Submodule (𝓞 L) L)
      ≤ (1 : Submodule (𝓞 L) L) := by
  intro w hw
  obtain ⟨z, hz, hzw⟩ := Submodule.mem_map.mp hw
  have hzF : z ∈ ((𝔓 ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) :=
    FractionalIdeal.mem_coe.mp hz
  have hw1 : ξ * z ∈ ((1 : FractionalIdeal (𝓞 L)⁰ L) : Submodule (𝓞 L) L) :=
    FractionalIdeal.mem_coe.mpr (hξ z hzF)
  rw [← hzw]
  rwa [FractionalIdeal.coe_one] at hw1

/-- **C4-tame §2.2′ — the case `ξ = x ∈ ((𝔓 ^ n))⁻¹`.** -/
theorem BSD_C4Tame_map_le_one (𝔓 : Ideal (𝓞 L)) (h𝔓0 : 𝔓 ≠ ⊥) (n : ℕ)
    (x : L) (hx : x ∈ ((𝔓 ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L)⁻¹) :
    Submodule.map (LinearMap.mul (𝓞 L) L x)
        (((𝔓 ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) : Submodule (𝓞 L) L)
      ≤ (1 : Submodule (𝓞 L) L) := by
  have hF0 : ((𝔓 ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) ≠ 0 :=
    (FractionalIdeal.coeIdeal_ne_zero' le_rfl).mpr (BSD_B4_pow_ne_bot h𝔓0 n)
  refine BSD_C4Tame_map_le_one_of_forall 𝔓 n x fun z hz => ?_
  exact (FractionalIdeal.mem_inv_iff hF0).mp hx z hz

/-- **C4-tame §2.2″ — the case `ξ = (algebraMap m₀) * x`
with `x ∈ ((𝔓 ^ n))⁻¹`.** -/
theorem BSD_C4Tame_map_le_one_mul (𝔓 : Ideal (𝓞 L)) (h𝔓0 : 𝔓 ≠ ⊥) (n : ℕ)
    (x : L) (hx : x ∈ ((𝔓 ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L)⁻¹)
    (m₀ : 𝓞 L) :
    Submodule.map (LinearMap.mul (𝓞 L) L (algebraMap (𝓞 L) L m₀ * x))
        (((𝔓 ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) : Submodule (𝓞 L) L)
      ≤ (1 : Submodule (𝓞 L) L) := by
  have hF0 : ((𝔓 ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) ≠ 0 :=
    (FractionalIdeal.coeIdeal_ne_zero' le_rfl).mpr (BSD_B4_pow_ne_bot h𝔓0 n)
  refine BSD_C4Tame_map_le_one_of_forall 𝔓 n _ fun z hz => ?_
  have hxz : x * z ∈ (1 : FractionalIdeal (𝓞 L)⁰ L) :=
    (FractionalIdeal.mem_inv_iff hF0).mp hx z hz
  have hxz' : x * z ∈ ((1 : FractionalIdeal (𝓞 L)⁰ L) : Submodule (𝓞 L) L) :=
    FractionalIdeal.mem_coe.mpr hxz
  rw [FractionalIdeal.coe_one] at hxz'
  have hsm : m₀ • (x * z) ∈ (1 : Submodule (𝓞 L) L) := Submodule.smul_mem _ m₀ hxz'
  have hfin : (algebraMap (𝓞 L) L m₀ * x) * z
      ∈ ((1 : FractionalIdeal (𝓞 L)⁰ L) : Submodule (𝓞 L) L) := by
    rw [FractionalIdeal.coe_one]
    have heq : (algebraMap (𝓞 L) L m₀ * x) * z = m₀ • (x * z) := by
      rw [Algebra.smul_def, mul_assoc]
    rw [heq]
    exact hsm
  exact FractionalIdeal.mem_coe.mp hfin

/-- **C4-tame §2.3 — the transported ideal of a nonzero
`ξ` (with `ξ • ↑(𝔓 ^ n) ≤ 1`) is nonzero.** -/
theorem BSD_C4Tame_J_ne_bot (𝔓 : Ideal (𝓞 L)) (h𝔓0 : 𝔓 ≠ ⊥) (n : ℕ) (ξ : L)
    (hξ0 : ξ ≠ 0)
    (hξ : Submodule.map (LinearMap.mul (𝓞 L) L ξ)
      (((𝔓 ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) : Submodule (𝓞 L) L)
      ≤ (1 : Submodule (𝓞 L) L)) :
    BSD_C4Tame_J 𝔓 n ξ ≠ ⊥ := by
  intro hJ
  have hcoe : ((BSD_C4Tame_J 𝔓 n ξ : FractionalIdeal (𝓞 L)⁰ L) :
        Submodule (𝓞 L) L)
      = (((⊥ : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) : Submodule (𝓞 L) L) := by
    rw [hJ]
  have hcoe2 : Submodule.map (LinearMap.mul (𝓞 L) L ξ)
        (((𝔓 ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) :
          Submodule (𝓞 L) L) = ⊥ := by
    rw [← BSD_C4Tame_J_coe 𝔓 n ξ hξ]
    simpa [FractionalIdeal.coe_coeIdeal] using hcoe
  obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).mp (BSD_B4_pow_ne_bot h𝔓0 n)
  have haN : algebraMap (𝓞 L) L a
      ∈ (((𝔓 ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) :
        Submodule (𝓞 L) L) :=
    (FractionalIdeal.mem_coeIdeal (𝓞 L)⁰).mpr ⟨a, ha, rfl⟩
  have hmem : ξ * algebraMap (𝓞 L) L a
      ∈ Submodule.map (LinearMap.mul (𝓞 L) L ξ)
        (((𝔓 ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) :
          Submodule (𝓞 L) L) :=
    Submodule.mem_map.mpr ⟨algebraMap (𝓞 L) L a, haN, rfl⟩
  rw [hcoe2] at hmem
  have hne : ξ * algebraMap (𝓞 L) L a ≠ 0 :=
    mul_ne_zero hξ0 (fun h => ha0 ((FaithfulSMul.algebraMap_injective
      (𝓞 L) L) (h.trans (map_zero _).symm)))
  exact hne ((Submodule.mem_bot (𝓞 L)).mp hmem)

/-- **C4-tame §2.4 — the transported ideal of a product.**
For `x ∈ ((𝔓 ^ n))⁻¹` and `m₀ ∈ 𝓞 L`, transporting by
`(algebraMap m₀) * x` is transporting by `x` and then
multiplying by the principal ideal `span {m₀}`. -/
theorem BSD_C4Tame_J_mul (𝔓 : Ideal (𝓞 L)) (h𝔓0 : 𝔓 ≠ ⊥) (n : ℕ) (x : L)
    (hx : x ∈ ((𝔓 ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L)⁻¹) (m₀ : 𝓞 L) :
    BSD_C4Tame_J 𝔓 n (algebraMap (𝓞 L) L m₀ * x)
      = Ideal.span {m₀} * BSD_C4Tame_J 𝔓 n x := by
  have hmap : Submodule.map (LinearMap.mul (𝓞 L) L (algebraMap (𝓞 L) L m₀ * x))
        (((𝔓 ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) : Submodule (𝓞 L) L)
      = Submodule.map (LinearMap.mul (𝓞 L) L (algebraMap (𝓞 L) L m₀))
          (Submodule.map (LinearMap.mul (𝓞 L) L x)
            (((𝔓 ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) :
              Submodule (𝓞 L) L)) := by
    rw [BSD_C4Tame_mul_comp, Submodule.map_comp]
  apply le_antisymm
  · intro y hy
    have hy' : algebraMap (𝓞 L) L y ∈ Submodule.map
        (LinearMap.mul (𝓞 L) L (algebraMap (𝓞 L) L m₀ * x))
        (((𝔓 ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) :
          Submodule (𝓞 L) L) := hy
    rw [hmap] at hy'
    obtain ⟨w, hw, hwy⟩ := Submodule.mem_map.mp hy'
    have hw1 : w ∈ (1 : Submodule (𝓞 L) L) :=
      (BSD_C4Tame_map_le_one 𝔓 h𝔓0 n x hx) hw
    rw [Submodule.one_eq_range] at hw1
    obtain ⟨y', hy'⟩ := hw1
    have hy'J : y' ∈ BSD_C4Tame_J 𝔓 n x := by
      have hmem : (Algebra.linearMap (𝓞 L) L) y' ∈ Submodule.map
          (LinearMap.mul (𝓞 L) L x)
          (((𝔓 ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) :
            Submodule (𝓞 L) L) := by
        rw [hy']; exact hw
      exact hmem
    have hEq : algebraMap (𝓞 L) L y = algebraMap (𝓞 L) L (m₀ * y') := by
      have hwy' : algebraMap (𝓞 L) L m₀ * w = algebraMap (𝓞 L) L y := hwy
      have hy'' : algebraMap (𝓞 L) L y' = w := hy'
      rw [map_mul, hy'']
      exact hwy'.symm
    have hyEq : y = m₀ * y' :=
      (FaithfulSMul.algebraMap_injective (𝓞 L) L) hEq
    rw [hyEq]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self m₀) hy'J
  · rw [Ideal.mul_le]
    intro r hr s hs
    obtain ⟨c, hc⟩ := (Ideal.mem_span_singleton).mp hr
    have hs' : c * s ∈ BSD_C4Tame_J 𝔓 n x := Ideal.mul_mem_left _ c hs
    have hmem : algebraMap (𝓞 L) L (r * s) ∈ Submodule.map
        (LinearMap.mul (𝓞 L) L (algebraMap (𝓞 L) L m₀ * x))
        (((𝔓 ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) :
          Submodule (𝓞 L) L) := by
      rw [hmap]
      refine Submodule.mem_map.mpr ⟨algebraMap (𝓞 L) L (c * s), hs', ?_⟩
      show algebraMap (𝓞 L) L m₀ * algebraMap (𝓞 L) L (c * s)
          = algebraMap (𝓞 L) L (r * s)
      rw [← map_mul, ← mul_assoc, hc]
    exact hmem

/-- **C4-tame §2.5 — the fractional-ideal cancellation.**
A bound after multiplying by a nonzero fractional ideal
is a bound before it. -/
theorem BSD_C4Tame_spanSingleton_le_of_mul_le (ξ : L)
    {B F : FractionalIdeal (𝓞 L)⁰ L} (hF : F ≠ 0)
    (h : FractionalIdeal.spanSingleton (𝓞 L)⁰ ξ * F ≤ B * F) :
    FractionalIdeal.spanSingleton (𝓞 L)⁰ ξ ≤ B := by
  have h2 : F⁻¹ * (FractionalIdeal.spanSingleton (𝓞 L)⁰ ξ * F) ≤ F⁻¹ * (B * F) :=
    mul_le_mul_right h F⁻¹
  have e1 : F⁻¹ * (FractionalIdeal.spanSingleton (𝓞 L)⁰ ξ * F)
      = FractionalIdeal.spanSingleton (𝓞 L)⁰ ξ := by
    rw [mul_comm (FractionalIdeal.spanSingleton (𝓞 L)⁰ ξ) F, ← mul_assoc,
      inv_mul_cancel₀ hF, one_mul]
  have e2 : F⁻¹ * (B * F) = B := by
    rw [mul_comm B F, ← mul_assoc, inv_mul_cancel₀ hF, one_mul]
  rwa [e1, e2] at h2

/-- **C4-tame §2.6 — the coeSubmodule of a principal
multiple.** -/
theorem BSD_C4Tame_coe_spanSingleton_mul (𝔓 : Ideal (𝓞 L)) (n : ℕ) (ξ : L) :
    ((FractionalIdeal.spanSingleton (𝓞 L)⁰ ξ *
      ((𝔓 ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) :
      FractionalIdeal (𝓞 L)⁰ L) : Submodule (𝓞 L) L)
    = Submodule.map (LinearMap.mul (𝓞 L) L ξ)
        (((𝔓 ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) :
          Submodule (𝓞 L) L) := by
  ext w
  constructor
  · intro hw
    rw [FractionalIdeal.coe_mul, FractionalIdeal.coe_spanSingleton] at hw
    obtain ⟨z, hz, hzw⟩ := (Submodule.mem_span_singleton_mul).mp hw
    exact Submodule.mem_map.mpr ⟨z, hz, hzw⟩
  · intro hw
    obtain ⟨z, hz, hzw⟩ := Submodule.mem_map.mp hw
    rw [FractionalIdeal.coe_mul, FractionalIdeal.coe_spanSingleton]
    refine (Submodule.mem_span_singleton_mul).mpr ⟨z, hz, ?_⟩
    exact hzw

/-- **C4-tame §2.7 — the key membership lemma.** If the
factorisation of `B * 𝔓 ^ n` is pointwise bounded by the
factorisation of `span {m₀}` plus the factorisation of
the transported ideal `J x`, then `(algebraMap m₀) * x`
lies in the fractional ideal `↑B`. -/
theorem BSD_C4Tame_mem_coeIdeal_of_factorization_le (𝔓 : Ideal (𝓞 L))
    (h𝔓0 : 𝔓 ≠ ⊥) (n : ℕ) (x : L)
    (hx : x ∈ ((𝔓 ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L)⁻¹)
    (hx0 : x ≠ 0) (m₀ : 𝓞 L) (hm₀ : m₀ ≠ 0)
    (B : Ideal (𝓞 L)) (hB0 : B ≠ ⊥)
    (hfac : ∀ 𝔔 : Ideal (𝓞 L), factorization (B * 𝔓 ^ n) 𝔔
      ≤ factorization (Ideal.span {m₀}) 𝔔
        + factorization (BSD_C4Tame_J 𝔓 n x) 𝔔) :
    algebraMap (𝓞 L) L m₀ * x ∈ ((B : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) := by
  have hF0 : ((𝔓 ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) ≠ 0 :=
    (FractionalIdeal.coeIdeal_ne_zero' le_rfl).mpr (BSD_B4_pow_ne_bot h𝔓0 n)
  have hJx0 : BSD_C4Tame_J 𝔓 n x ≠ ⊥ := BSD_C4Tame_J_ne_bot 𝔓 h𝔓0 n x hx0
    (BSD_C4Tame_map_le_one 𝔓 h𝔓0 n x hx)
  have hJx0' : BSD_C4Tame_J 𝔓 n x ≠ 0 := by
    simpa only [Ideal.zero_eq_bot] using hJx0
  have hspan0 : Ideal.span {m₀} ≠ 0 := by
    have h : Ideal.span {m₀} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact hm₀
    simpa only [Ideal.zero_eq_bot] using h
  have hprod0 : Ideal.span {m₀} * BSD_C4Tame_J 𝔓 n x ≠ ⊥ := by
    obtain ⟨b, hb, hb0⟩ := (Submodule.ne_bot_iff _).mp hJx0
    have hmem : m₀ * b ∈ Ideal.span {m₀} * BSD_C4Tame_J 𝔓 n x :=
      Ideal.mul_mem_mul (Ideal.mem_span_singleton_self m₀) hb
    refine fun h => ?_
    have h2 : m₀ * b ∈ (⊥ : Ideal (𝓞 L)) := h ▸ hmem
    have h3 : m₀ * b = 0 := (Ideal.mem_bot).mp h2
    rcases mul_eq_zero.mp h3 with h1 | h2'
    · exact (hm₀ h1).elim
    · exact hb0 h2'
  have hBprod0 : B * 𝔓 ^ n ≠ ⊥ := by
    obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).mp hB0
    obtain ⟨b, hb, hb0⟩ := (Submodule.ne_bot_iff _).mp (BSD_B4_pow_ne_bot h𝔓0 n)
    refine (Submodule.ne_bot_iff _).mpr ⟨a * b, Ideal.mul_mem_mul ha hb, ?_⟩
    exact mul_ne_zero ha0 hb0
  have hle : BSD_C4Tame_J 𝔓 n (algebraMap (𝓞 L) L m₀ * x) ≤ B * 𝔓 ^ n := by
    rw [BSD_C4Tame_J_mul 𝔓 h𝔓0 n x hx m₀, ← Ideal.dvd_iff_le]
    refine BSD_B4_dvd_of_factorization_le hBprod0 hprod0 fun 𝔔 => ?_
    have h := hfac 𝔔
    refine le_trans h ?_
    rw [factorization_mul hspan0 hJx0', Finsupp.add_apply]
  have hsub : Submodule.map (LinearMap.mul (𝓞 L) L (algebraMap (𝓞 L) L m₀ * x))
        (((𝔓 ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) : Submodule (𝓞 L) L)
      ≤ (((B : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) *
          ((𝔓 ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) :
          FractionalIdeal (𝓞 L)⁰ L) := by
    have h1 : Submodule.map (LinearMap.mul (𝓞 L) L (algebraMap (𝓞 L) L m₀ * x))
          (((𝔓 ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) :
            Submodule (𝓞 L) L)
        = ((BSD_C4Tame_J 𝔓 n (algebraMap (𝓞 L) L m₀ * x) :
            FractionalIdeal (𝓞 L)⁰ L) : Submodule (𝓞 L) L) :=
      (BSD_C4Tame_J_coe 𝔓 n _ (BSD_C4Tame_map_le_one_mul 𝔓 h𝔓0 n x hx m₀)).symm
    rw [h1, ← FractionalIdeal.coeIdeal_mul, FractionalIdeal.coe_coeIdeal,
      FractionalIdeal.coe_coeIdeal]
    exact IsLocalization.coeSubmodule_mono _ hle
  have hfrac : FractionalIdeal.spanSingleton (𝓞 L)⁰ (algebraMap (𝓞 L) L m₀ * x)
        * ((𝔓 ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L)
      ≤ ((B : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L)
        * ((𝔓 ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) :=
    (FractionalIdeal.coe_le_coe).mp (by
      rw [BSD_C4Tame_coe_spanSingleton_mul]
      exact hsub)
  have hfin : FractionalIdeal.spanSingleton (𝓞 L)⁰ (algebraMap (𝓞 L) L m₀ * x)
      ≤ ((B : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) :=
    BSD_C4Tame_spanSingleton_le_of_mul_le _ hF0 hfrac
  exact FractionalIdeal.mem_coe.mpr
    ((FractionalIdeal.spanSingleton_le_iff_mem).mp hfin)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **C4-tame §2.8 — the lower bound.** The different is
contained in `𝔓 ^ (e - 1)`: by
`differentialIdeal_le_iff` at `I = 𝔓 ^ (e - 1)`, an element
`x` of the inverse fractional ideal is transported
(§2.0–§2.7) first to `w₀ ∈ 𝓞 L` with
`algebraMap w₀ = (algebraMap a₀) * x`, which lies in every
prime above `𝔭` and so has integral trace in `𝔭`; the
multiplier ideal of `trace x` is then shown to be `⊤` by
the maximal-ideal (Krull) argument, the prime `𝔭` itself
being handled by a CRT multiplier `s` with
`a₀ ∣ s * traceInt w₀`. -/
theorem BSD_C4Tame_le_different_pow_sub_one
    (c : Module.Basis κ K L) (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K))
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal] (h𝔭0 : 𝔭 ≠ ⊥)
    {𝔓 : Ideal (𝓞 L)} (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓c : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) :
    differentIdeal (𝓞 K) (𝓞 L)
      ≤ 𝔓 ^ (Ideal.ramificationIdx' 𝔭 𝔓 - 1) := by
  classical
  have h𝔭max : 𝔭.IsMaximal := inferInstance
  -- the `𝓞 K`-side factorisation package (B4 §2.0's proofs,
  -- which are stated for `𝓞 L` only, copied for `𝓞 K`)
  have hdvdK : ∀ {I J : Ideal (𝓞 K)}, I ≠ ⊥ → J ≠ ⊥ →
      (∀ 𝔮 : Ideal (𝓞 K), factorization I 𝔮 ≤ factorization J 𝔮) →
      I ∣ J := by
    intro I J hI hJ h
    rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        (show I ≠ 0 by simpa only [Ideal.zero_eq_bot] using hI)
        (show J ≠ 0 by simpa only [Ideal.zero_eq_bot] using hJ),
      Multiset.le_iff_count]
    intro 𝔮
    rw [← factorization_eq_count, ← factorization_eq_count]
    exact h 𝔮
  have hfacK : ∀ {I J : Ideal (𝓞 K)}, I ≠ ⊥ → J ≠ ⊥ → I ∣ J →
      ∀ 𝔮 : Ideal (𝓞 K), factorization I 𝔮 ≤ factorization J 𝔮 := by
    intro I J hI hJ h 𝔮
    have h' := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      (show I ≠ 0 by simpa only [Ideal.zero_eq_bot] using hI)
      (show J ≠ 0 by simpa only [Ideal.zero_eq_bot] using hJ)).mp h
    rw [factorization_eq_count, factorization_eq_count]
    exact Multiset.le_iff_count.mp h' 𝔮
  have hfacpowK : ∀ {𝔓' 𝔮 : Ideal (𝓞 K)} (m : ℕ),
      factorization (𝔓' ^ m) 𝔮 = m * factorization 𝔓' 𝔮 := by
    intro 𝔓' 𝔮 m
    rw [factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hfacselfK : ∀ {𝔮 : Ideal (𝓞 K)}, 𝔮.IsPrime → 𝔮 ≠ ⊥ →
      factorization 𝔮 𝔮 = 1 := by
    intro 𝔮 h𝔮 h𝔮0
    rw [factorization_eq_count,
      UniqueFactorizationMonoid.normalizedFactors_irreducible
        (UniqueFactorizationMonoid.irreducible_iff_prime.mpr
          (Ideal.prime_of_isPrime h𝔮0 h𝔮)),
      normalize_eq, Multiset.count_singleton_self]
  have hfaczeroK : ∀ {𝔓' 𝔮 : Ideal (𝓞 K)}, 𝔓'.IsPrime → 𝔓' ≠ ⊥ →
      𝔮 ≠ 𝔓' → factorization 𝔓' 𝔮 = 0 := by
    intro 𝔓' 𝔮 h𝔓' h𝔓'0 hne
    rw [factorization_eq_count,
      UniqueFactorizationMonoid.normalizedFactors_irreducible
        (UniqueFactorizationMonoid.irreducible_iff_prime.mpr
          (Ideal.prime_of_isPrime h𝔓'0 h𝔓')),
      normalize_eq, Multiset.count_singleton, if_neg hne]
  -- the uniformiser of `𝔭` and its factorisation data (§1 (1))
  obtain ⟨a₀, ha₀mem, ha₀fac⟩ := BSD_B4_exists_uniformiser_K h𝔭max.isPrime h𝔭0
  have ha₀0 : a₀ ≠ 0 := by
    intro h
    rw [h] at ha₀fac
    have h1 : Ideal.span {(0 : 𝓞 K)} = ⊥ :=
      (Ideal.span_singleton_eq_bot).mpr rfl
    rw [h1] at ha₀fac
    have h2 : factorization (⊥ : Ideal (𝓞 K)) 𝔭 = 0 := by
      have h3 : (⊥ : Ideal (𝓞 K)) = 0 := Ideal.zero_eq_bot.symm
      rw [h3, factorization_zero, Finsupp.zero_apply]
    rw [h2] at ha₀fac
    exact (by decide : (0 : ℕ) ≠ 1) ha₀fac
  have hfa₀ : algebraMap (𝓞 K) (𝓞 L) a₀ ≠ 0 :=
    fun h => ha₀0 ((FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))
      (h.trans (map_zero _).symm))
  have ha₀K : algebraMap (𝓞 K) K a₀ ≠ 0 :=
    fun h => ha₀0 ((IsFractionRing.injective (𝓞 K) K)
      (h.trans (map_zero _).symm))
  have hspanfa0 : Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact hfa₀
  have hspanfa0' : Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀} ≠ 0 := by
    simpa only [Ideal.zero_eq_bot] using hspanfa0
  have h𝔓mem : 𝔓 ∈ BSD_T1_primesAbove 𝔭 :=
    (BSD_T1_mem_primesAbove h𝔭max h𝔭0).mpr ⟨h𝔓, h𝔓0, h𝔓c⟩
  have he1 : ∀ {𝔔 : Ideal (𝓞 L)}, 𝔔 ∈ BSD_T1_primesAbove 𝔭 →
      1 ≤ Ideal.ramificationIdx' 𝔭 𝔔 := by
    intro 𝔔 h𝔔
    have hd := (BSD_T1_mem_primesAbove h𝔭max h𝔭0).mp h𝔔
    rw [BSD_B4_ramificationIdx_eq_factorization h𝔭0 hd.1 hd.2.1,
      factorization_eq_count]
    refine Multiset.count_pos.mpr ?_
    have hmem : 𝔔 ∈ BSD_T1_primesAbove 𝔭 := h𝔔
    unfold BSD_T1_primesAbove at hmem
    rwa [Multiset.mem_toFinset] at hmem
  have he1P : 1 ≤ Ideal.ramificationIdx' 𝔭 𝔓 :=
    he1 h𝔓mem
  set e := Ideal.ramificationIdx' 𝔭 𝔓 with he
  set n := e - 1 with hn
  have hfacfa0P : factorization (Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀}) 𝔓
      = e := by
    have h := BSD_B4_factorization_map_span_singleton ha₀0 h𝔓 h𝔓0
      (by rw [h𝔓c]; exact h𝔭0)
    rw [h𝔓c, ha₀fac, mul_one] at h
    exact h
  have htop0 : (⊤ : Ideal (𝓞 L)) ≠ ⊥ := by
    intro h
    have h1 : (1 : 𝓞 L) ∈ (⊥ : Ideal (𝓞 L)) := by
      rw [← h]; trivial
    exact one_ne_zero ((Ideal.mem_bot).mp h1)
  -- the main argument: apply `differentialIdeal_le_iff` at `𝔓 ^ n`
  rw [differentialIdeal_le_iff (A := 𝓞 K) (K := K) (L := L) (B := 𝓞 L)
    (I := 𝔓 ^ n) (BSD_B4_pow_ne_bot h𝔓0 n)]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
  have hxF : x ∈ ((𝔓 ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L)⁻¹ :=
    FractionalIdeal.mem_coe.mp hx
  -- the factorisation check for Lemma A at `B = ⊤`, `m₀ = f a₀`
  have hfacT : ∀ 𝔔 : Ideal (𝓞 L), factorization (⊤ * 𝔓 ^ n) 𝔔
      ≤ factorization (Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀}) 𝔔
        + factorization (BSD_C4Tame_J 𝔓 n x) 𝔔 := by
    intro 𝔔
    rw [Ideal.top_mul]
    by_cases h𝔔p : 𝔔.IsPrime ∧ 𝔔 ≠ ⊥
    · obtain ⟨h𝔔, h𝔔0⟩ := h𝔔p
      by_cases h𝔔𝔓 : 𝔔 = 𝔓
      · rw [h𝔔𝔓, hfacfa0P]
        have h1 : factorization (𝔓 ^ n) 𝔓 = n := by
          rw [BSD_B4_factorization_pow_apply,
            BSD_B4_factorization_self h𝔓 h𝔓0, mul_one]
        rw [h1]; omega
      · have h1 : factorization (𝔓 ^ n) 𝔔 = 0 := by
          rw [BSD_B4_factorization_pow_apply,
            BSD_B4_factorization_eq_zero_of_ne h𝔓 h𝔓0 h𝔔𝔓, mul_zero]
        rw [h1]; exact Nat.zero_le _
    · have hzero : factorization (𝔓 ^ n) 𝔔 = 0 := by
        rw [factorization_eq_count]
        refine Multiset.count_eq_zero_of_notMem ?_
        intro hmem
        have hprime : Prime 𝔔 :=
          (UniqueFactorizationMonoid.mem_normalizedFactors_iff
            (show (𝔓 ^ n : Ideal (𝓞 L)) ≠ 0 by
              simpa only [Ideal.zero_eq_bot] using
                BSD_B4_pow_ne_bot h𝔓0 n)).mp hmem |>.1
        exact h𝔔p ⟨Ideal.isPrime_of_prime hprime, fun hbot => by
          rw [hbot] at hprime; exact hprime.ne_zero rfl⟩
      rw [hzero]; exact Nat.zero_le _
  -- the factorisation check for Lemma A at `B = ⊤`, general `t ∈ 𝔭 ^ n`
  have hfacT' : ∀ (t : 𝓞 K), t ≠ 0 → t ∈ 𝔭 ^ n →
      ∀ 𝔔 : Ideal (𝓞 L), factorization (⊤ * 𝔓 ^ n) 𝔔
        ≤ factorization (Ideal.span {algebraMap (𝓞 K) (𝓞 L) t}) 𝔔
          + factorization (BSD_C4Tame_J 𝔓 n x) 𝔔 := by
    intro t ht0 htn 𝔔
    rw [Ideal.top_mul]
    have hft0 : algebraMap (𝓞 K) (𝓞 L) t ≠ 0 :=
      fun h => ht0 ((FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))
        (h.trans (map_zero _).symm))
    have hfac𝔭t : n ≤ factorization (Ideal.span {t}) 𝔭 := by
      have hdvd : 𝔭 ^ n ∣ Ideal.span {t} :=
        (Ideal.dvd_iff_le).mpr ((Ideal.span_singleton_le_iff_mem _).mpr htn)
      have h := hfacK (BSD_B4_pow_ne_bot h𝔭0 n)
        (by rw [Ne, Ideal.span_singleton_eq_bot]; exact ht0) hdvd 𝔭
      rwa [hfacpowK, hfacselfK h𝔭max.isPrime h𝔭0, mul_one] at h
    by_cases h𝔔p : 𝔔.IsPrime ∧ 𝔔 ≠ ⊥
    · obtain ⟨h𝔔, h𝔔0⟩ := h𝔔p
      by_cases h𝔔𝔓 : 𝔔 = 𝔓
      · rw [h𝔔𝔓]
        have h1 : factorization (𝔓 ^ n) 𝔓 = n := by
          rw [BSD_B4_factorization_pow_apply,
            BSD_B4_factorization_self h𝔓 h𝔓0, mul_one]
        rw [h1]
        have hspan𝔓 : factorization (Ideal.span {algebraMap (𝓞 K) (𝓞 L) t}) 𝔓
            = Ideal.ramificationIdx' 𝔭 𝔓
              * factorization (Ideal.span {t}) 𝔭 := by
          have h := BSD_B4_factorization_map_span_singleton ht0 h𝔓 h𝔓0
            (by rw [h𝔓c]; exact h𝔭0)
          rwa [h𝔓c] at h
        rw [hspan𝔓]
        have h2 : n ≤ Ideal.ramificationIdx' 𝔭 𝔓
            * factorization (Ideal.span {t}) 𝔭 :=
          calc n = 1 * n := (one_mul n).symm
            _ ≤ _ := Nat.mul_le_mul he1P hfac𝔭t
        exact le_trans h2 (Nat.le_add_right _ _)
      · have h1 : factorization (𝔓 ^ n) 𝔔 = 0 := by
          rw [BSD_B4_factorization_pow_apply,
            BSD_B4_factorization_eq_zero_of_ne h𝔓 h𝔓0 h𝔔𝔓, mul_zero]
        rw [h1]; exact Nat.zero_le _
    · have hzero : factorization (𝔓 ^ n) 𝔔 = 0 := by
        rw [factorization_eq_count]
        refine Multiset.count_eq_zero_of_notMem ?_
        intro hmem
        have hprime : Prime 𝔔 :=
          (UniqueFactorizationMonoid.mem_normalizedFactors_iff
            (show (𝔓 ^ n : Ideal (𝓞 L)) ≠ 0 by
              simpa only [Ideal.zero_eq_bot] using
                BSD_B4_pow_ne_bot h𝔓0 n)).mp hmem |>.1
        exact h𝔔p ⟨Ideal.isPrime_of_prime hprime, fun hbot => by
          rw [hbot] at hprime; exact hprime.ne_zero rfl⟩
      rw [hzero]; exact Nat.zero_le _
  -- the factorisation check for Lemma A at `B = 𝔓'`, `m₀ = f a₀`
  have hfac𝔓' : ∀ (𝔓' : Ideal (𝓞 L)), 𝔓' ∈ BSD_T1_primesAbove 𝔭 →
      ∀ 𝔔 : Ideal (𝓞 L), factorization (𝔓' * 𝔓 ^ n) 𝔔
        ≤ factorization (Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀}) 𝔔
          + factorization (BSD_C4Tame_J 𝔓 n x) 𝔔 := by
    intro 𝔓' h𝔓'mem 𝔔
    have hdata := (BSD_T1_mem_primesAbove h𝔭max h𝔭0).mp h𝔓'mem
    by_cases h𝔔p : 𝔔.IsPrime ∧ 𝔔 ≠ ⊥
    · obtain ⟨h𝔔, h𝔔0⟩ := h𝔔p
      have h𝔓'0' : 𝔓' ≠ 0 := by
        simpa only [Ideal.zero_eq_bot] using hdata.2.1
      have h𝔓n0' : (𝔓 ^ n : Ideal (𝓞 L)) ≠ 0 := by
        simpa only [Ideal.zero_eq_bot] using BSD_B4_pow_ne_bot h𝔓0 n
      have hmul : factorization (𝔓' * 𝔓 ^ n) 𝔔
          = factorization 𝔓' 𝔔 + n * factorization 𝔓 𝔔 := by
        rw [factorization_mul h𝔓'0' h𝔓n0', Finsupp.add_apply,
          BSD_B4_factorization_pow_apply]
      rw [hmul]
      by_cases h𝔔𝔓' : 𝔔 = 𝔓'
      · rw [h𝔔𝔓', BSD_B4_factorization_self hdata.1 hdata.2.1]
        by_cases h𝔓'𝔓 : 𝔓' = 𝔓
        · rw [h𝔓'𝔓, BSD_B4_factorization_self h𝔓 h𝔓0, mul_one, hfacfa0P]
          omega
        · rw [BSD_B4_factorization_eq_zero_of_ne h𝔓 h𝔓0 h𝔓'𝔓, mul_zero,
            add_zero]
          have hspan𝔓' : factorization
              (Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀}) 𝔓'
              = Ideal.ramificationIdx' 𝔭 𝔓' := by
            have h := BSD_B4_factorization_map_span_singleton ha₀0 hdata.1
              hdata.2.1 (by rw [hdata.2.2]; exact h𝔭0)
            rwa [hdata.2.2, ha₀fac, mul_one] at h
          rw [hspan𝔓']
          have h1 := he1 h𝔓'mem
          omega
      · by_cases h𝔔𝔓 : 𝔔 = 𝔓
        · have hne : 𝔓 ≠ 𝔓' := by
            rw [← h𝔔𝔓]; exact h𝔔𝔓'
          rw [h𝔔𝔓, BSD_B4_factorization_eq_zero_of_ne hdata.1 hdata.2.1 hne,
            BSD_B4_factorization_self h𝔓 h𝔓0, mul_one, hfacfa0P]; omega
        · rw [BSD_B4_factorization_eq_zero_of_ne hdata.1 hdata.2.1 h𝔔𝔓',
            BSD_B4_factorization_eq_zero_of_ne h𝔓 h𝔓0 h𝔔𝔓, mul_zero, add_zero]
          exact Nat.zero_le _
    · have hprod0' : (𝔓' * 𝔓 ^ n : Ideal (𝓞 L)) ≠ 0 := by
        have hne : 𝔓' * 𝔓 ^ n ≠ ⊥ := by
          obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).mp hdata.2.1
          obtain ⟨b, hb, hb0⟩ :=
            (Submodule.ne_bot_iff _).mp (BSD_B4_pow_ne_bot h𝔓0 n)
          exact (Submodule.ne_bot_iff _).mpr
            ⟨a * b, Ideal.mul_mem_mul ha hb, mul_ne_zero ha0 hb0⟩
        simpa only [Ideal.zero_eq_bot] using hne
      have hzero : factorization (𝔓' * 𝔓 ^ n) 𝔔 = 0 := by
        rw [factorization_eq_count]
        refine Multiset.count_eq_zero_of_notMem ?_
        intro hmem
        have hprime : Prime 𝔔 :=
          (UniqueFactorizationMonoid.mem_normalizedFactors_iff hprod0').mp
            hmem |>.1
        exact h𝔔p ⟨Ideal.isPrime_of_prime hprime, fun hbot => by
          rw [hbot] at hprime; exact hprime.ne_zero rfl⟩
      rw [hzero]; exact Nat.zero_le _
  by_cases hx0 : x = 0
  · rw [hx0, map_zero]
    exact Submodule.zero_mem _
  -- (i) the transport `w₀` of `(f a₀) * x`
  have hAi := BSD_C4Tame_mem_coeIdeal_of_factorization_le 𝔓 h𝔓0 n x hxF hx0
    (algebraMap (𝓞 K) (𝓞 L) a₀) hfa₀ ⊤ htop0 hfacT
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : 𝓞 L, algebraMap (𝓞 L) L w₀
      = algebraMap (𝓞 K) L a₀ * x := by
    have h1 : algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) a₀) * x
        ∈ ((⊤ : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) :=
      FractionalIdeal.mem_coe.mp hAi
    rw [FractionalIdeal.coeIdeal_top] at h1
    have h2 := (FractionalIdeal.mem_one_iff (𝓞 L)⁰).mp h1
    rwa [← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L] at h2
  -- (ii) `w₀` lies in every prime above `𝔭`
  have hw₀mem : ∀ 𝔓' ∈ BSD_T1_primesAbove 𝔭, w₀ ∈ 𝔓' := by
    intro 𝔓' h𝔓'mem
    have hdata := (BSD_T1_mem_primesAbove h𝔭max h𝔭0).mp h𝔓'mem
    have hA𝔓' := BSD_C4Tame_mem_coeIdeal_of_factorization_le 𝔓 h𝔓0 n x hxF
      hx0 (algebraMap (𝓞 K) (𝓞 L) a₀) hfa₀ 𝔓' hdata.2.1
      (hfac𝔓' 𝔓' h𝔓'mem)
    obtain ⟨w₀', hw₀'mem, hw₀'eq⟩ :=
      (FractionalIdeal.mem_coeIdeal (𝓞 L)⁰).mp hA𝔓'
    rw [← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L] at hw₀'eq
    have hww : w₀' = w₀ :=
      (FaithfulSMul.algebraMap_injective (𝓞 L) L)
        (hw₀'eq.trans hw₀.symm)
    rwa [hww] at hw₀'mem
  -- (iii) the integral trace of `w₀` lies in `𝔭`
  have htr𝔭 : BSD_B4_traceInt w₀ ∈ 𝔭 := by
    have hsum : ∑ 𝔓' ∈ BSD_T1_primesAbove 𝔭,
        BSD_B4_residueTraceFactor 𝔭 h𝔭0 𝔓' w₀ = 0 := by
      refine Finset.sum_eq_zero fun 𝔓' h𝔓'mem => ?_
      have hdata := (BSD_T1_mem_primesAbove h𝔭max h𝔭0).mp h𝔓'mem
      rw [BSD_B4_residueTraceFactor_of_above 𝔭 h𝔭0 hdata.2.2 w₀]
      have hmk0 : Ideal.Quotient.mk 𝔓' w₀ = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr (hw₀mem 𝔓' h𝔓'mem)
      rw [hmk0, map_zero, mul_zero]
    have h5 := BSD_B4_trace_mod_prime c hc hspan 𝔭 h𝔭0 w₀
    rw [hsum] at h5
    exact (Ideal.Quotient.eq_zero_iff_mem).mp h5
  -- the trace identity for `w₀`
  have htr_w₀ : algebraMap (𝓞 K) K (BSD_B4_traceInt w₀)
      = algebraMap (𝓞 K) K a₀ * (Algebra.trace K L) x := by
    have e1 : algebraMap (𝓞 K) K a₀ • x = algebraMap (𝓞 K) L a₀ * x := by
      rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply (𝓞 K) K L]
    calc algebraMap (𝓞 K) K (BSD_B4_traceInt w₀)
        = (Algebra.trace K L) (algebraMap (𝓞 L) L w₀) :=
          BSD_B4_traceInt_coe w₀
      _ = (Algebra.trace K L) (algebraMap (𝓞 K) L a₀ * x) := by rw [hw₀]
      _ = (Algebra.trace K L) (algebraMap (𝓞 K) K a₀ • x) := by rw [e1]
      _ = algebraMap (𝓞 K) K a₀ • (Algebra.trace K L) x := map_smul _ _ _
      _ = algebraMap (𝓞 K) K a₀ * (Algebra.trace K L) x := smul_eq_mul _ _
  -- the multiplier ideal of `trace x`
  set φ : 𝓞 K →ₗ[𝓞 K] K :=
    (LinearMap.mul (𝓞 K) K ((Algebra.trace K L) x)).comp
      (Algebra.linearMap (𝓞 K) K) with hφ
  set 𝔞 : Ideal (𝓞 K) := Submodule.comap φ (1 : Submodule (𝓞 K) K) with h𝔞
  have hφ_apply : ∀ t : 𝓞 K, φ t
      = (Algebra.trace K L) x * algebraMap (𝓞 K) K t := fun t => rfl
  have hmem𝔞 : ∀ {t : 𝓞 K}, (Algebra.trace K L) x * algebraMap (𝓞 K) K t
      ∈ (1 : Submodule (𝓞 K) K) → t ∈ 𝔞 := fun ht => ht
  have htr_mem : ∀ (w : 𝓞 L) (t : 𝓞 K),
      algebraMap (𝓞 L) L w = algebraMap (𝓞 K) L t * x →
      (Algebra.trace K L) x * algebraMap (𝓞 K) K t
        ∈ (1 : Submodule (𝓞 K) K) := by
    intro w t hwt
    have htr : algebraMap (𝓞 K) K (BSD_B4_traceInt w)
        = algebraMap (𝓞 K) K t * (Algebra.trace K L) x := by
      have e1 : algebraMap (𝓞 K) K t • x = algebraMap (𝓞 K) L t * x := by
        rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply (𝓞 K) K L]
      calc algebraMap (𝓞 K) K (BSD_B4_traceInt w)
          = (Algebra.trace K L) (algebraMap (𝓞 L) L w) :=
            BSD_B4_traceInt_coe w
        _ = (Algebra.trace K L) (algebraMap (𝓞 K) L t * x) := by rw [hwt]
        _ = (Algebra.trace K L) (algebraMap (𝓞 K) K t • x) := by rw [e1]
        _ = algebraMap (𝓞 K) K t • (Algebra.trace K L) x := map_smul _ _ _
        _ = algebraMap (𝓞 K) K t * (Algebra.trace K L) x := smul_eq_mul _ _
    have h3 : (Algebra.trace K L) x * algebraMap (𝓞 K) K t
        = algebraMap (𝓞 K) K (BSD_B4_traceInt w) := by
      rw [mul_comm]; exact htr.symm
    rw [h3, Submodule.one_eq_range]
    exact ⟨BSD_B4_traceInt w, rfl⟩
  -- every maximal ideal misses a multiplier
  have hAllq : ∀ 𝔮 : Ideal (𝓞 K), 𝔮.IsMaximal → ∃ t ∈ 𝔞, t ∉ 𝔮 := by
    intro 𝔮 h𝔮max
    by_cases h𝔮𝔭 : 𝔮 = 𝔭
    · -- the CRT multiplier `s` at the prime `𝔭` itself
      rw [h𝔮𝔭]
      set BadK := (UniqueFactorizationMonoid.normalizedFactors
        (Ideal.span {a₀})).toFinset.filter (fun 𝔮 => 𝔮 ≠ 𝔭) with hBadK
      set 𝔟 := ∏ 𝔮 ∈ BadK, 𝔮 ^ (factorization (Ideal.span {a₀}) 𝔮) with h𝔟
      have hspana0' : Ideal.span {a₀} ≠ 0 := by
        simpa only [Ideal.zero_eq_bot] using
          (show Ideal.span {a₀} ≠ ⊥ from by
            rw [Ne, Ideal.span_singleton_eq_bot]; exact ha₀0)
      have hBadKprime : ∀ 𝔮 ∈ BadK, 𝔮.IsPrime ∧ 𝔮 ≠ ⊥ ∧ 𝔮 ≠ 𝔭 := by
        intro 𝔮 h𝔮
        rw [hBadK, Finset.mem_filter] at h𝔮
        have hmem : 𝔮 ∈ UniqueFactorizationMonoid.normalizedFactors
            (Ideal.span {a₀}) := by
          have h1 := h𝔮.1
          rwa [Multiset.mem_toFinset] at h1
        have hprime : Prime 𝔮 :=
          (UniqueFactorizationMonoid.mem_normalizedFactors_iff
            hspana0').mp hmem |>.1
        exact ⟨Ideal.isPrime_of_prime hprime, fun hbot => by
          rw [hbot] at hprime
          exact hprime.ne_zero rfl, h𝔮.2⟩
      have hcopDistinctK : ∀ {𝔮 : Ideal (𝓞 K)}, 𝔮.IsPrime → 𝔮 ≠ ⊥ →
          𝔮 ≠ 𝔭 → IsCoprime 𝔭 𝔮 := by
        intro 𝔮 h𝔮 h𝔮0 hne
        rw [Ideal.isCoprime_iff_add]
        have h𝔮max : 𝔮.IsMaximal := h𝔮.isMaximal h𝔮0
        by_contra hne1
        have hne1' : 𝔭 + 𝔮 ≠ ⊤ := by
          rw [← Ideal.one_eq_top]; exact hne1
        have h1 : 𝔭 = 𝔭 + 𝔮 := h𝔭max.eq_of_le hne1' le_sup_left
        have h2 : 𝔮 ≤ 𝔭 := h1 ▸ le_sup_right
        exact hne (h𝔮max.eq_of_le h𝔭max.ne_top h2)
      have hcop𝔟 : IsCoprime 𝔭 𝔟 := by
        have key : ∀ s : Finset (Ideal (𝓞 K)), s ⊆ BadK →
            IsCoprime 𝔭 (∏ 𝔮 ∈ s,
              𝔮 ^ (factorization (Ideal.span {a₀}) 𝔮)) := by
          intro s
          induction s using Finset.induction with
          | empty =>
              intro _
              rw [Finset.prod_empty]
              exact isCoprime_one_right
          | @insert 𝔮 s h𝔔 ih =>
              intro hs
              have h𝔮Bad : 𝔮 ∈ BadK := hs (Finset.mem_insert_self 𝔮 s)
              have hs' : s ⊆ BadK :=
                fun 𝔮' h𝔮' => hs (Finset.mem_insert_of_mem h𝔮')
              have hdata := hBadKprime 𝔮 h𝔮Bad
              rw [Finset.prod_insert h𝔔]
              exact IsCoprime.mul_right
                (IsCoprime.pow_right
                  (hcopDistinctK hdata.1 hdata.2.1 hdata.2.2)) (ih hs')
        exact key BadK (fun 𝔮 h𝔮 => h𝔮)
      have h1mem : (1 : 𝓞 K) ∈ 𝔭 + 𝔟 := by
        have h := (Ideal.isCoprime_iff_add).mp hcop𝔟
        rw [h, Ideal.one_eq_top]; trivial
      obtain ⟨p, hp𝔭, s, hs𝔟, hps⟩ := Submodule.mem_sup.mp h1mem
      have hs𝔭 : s ∉ 𝔭 := by
        intro hs
        have h1 : (1 : 𝓞 K) ∈ 𝔭 := by
          rw [← hps]; exact add_mem hp𝔭 hs
        exact h𝔭max.ne_top ((Ideal.eq_top_iff_one 𝔭).mpr h1)
      have hs0 : s ≠ 0 := fun h => hs𝔭 (by
        rw [h]; exact Ideal.zero_mem 𝔭)
      have h𝔟0 : 𝔟 ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨s, hs𝔟, hs0⟩
      by_cases htr0 : BSD_B4_traceInt (K := K) (L := L) w₀ = 0
      · -- then `trace x = 0`, and `s` itself is a multiplier
        have htx0 : (Algebra.trace K L) x = 0 := by
          have h1 : algebraMap (𝓞 K) K a₀ * (Algebra.trace K L) x = 0 := by
            rw [← htr_w₀, htr0, map_zero]
          exact (mul_eq_zero.mp h1).elim (fun h => (ha₀K h).elim) id
        refine ⟨s, ?_, hs𝔭⟩
        apply hmem𝔞
        rw [htx0, zero_mul]
        exact Submodule.zero_mem _
      · -- the divisibility `a₀ ∣ s * traceInt w₀` in `𝓞 K`
        have hsp0 : s * BSD_B4_traceInt w₀ ≠ 0 := mul_ne_zero hs0 htr0
        have hdvd : a₀ ∣ s * BSD_B4_traceInt w₀ := by
          have hdvdI : Ideal.span {a₀} ∣
              Ideal.span {s * BSD_B4_traceInt w₀} := by
            refine hdvdK (by rw [Ne, Ideal.span_singleton_eq_bot]; exact ha₀0)
              (by rw [Ne, Ideal.span_singleton_eq_bot]; exact hsp0) fun 𝔮 => ?_
            by_cases h𝔮p : 𝔮.IsPrime ∧ 𝔮 ≠ ⊥
            · obtain ⟨h𝔮, h𝔮0⟩ := h𝔮p
              by_cases h𝔮𝔭' : 𝔮 = 𝔭
              · rw [h𝔮𝔭', ha₀fac]
                have hsplit : factorization
                    (Ideal.span {s * BSD_B4_traceInt w₀}) 𝔭
                    = factorization (Ideal.span {s}) 𝔭
                      + factorization (Ideal.span {BSD_B4_traceInt w₀}) 𝔭 := by
                  rw [← Ideal.span_singleton_mul_span_singleton,
                    factorization_mul
                      (show Ideal.span {s} ≠ 0 by
                        simpa only [Ideal.zero_eq_bot] using
                          (show Ideal.span {s} ≠ ⊥ from by
                            rw [Ne, Ideal.span_singleton_eq_bot]; exact hs0))
                      (show Ideal.span {BSD_B4_traceInt w₀} ≠ 0 by
                        simpa only [Ideal.zero_eq_bot] using
                          (show Ideal.span {BSD_B4_traceInt w₀} ≠ ⊥ from by
                            rw [Ne, Ideal.span_singleton_eq_bot]; exact htr0)),
                    Finsupp.add_apply]
                rw [hsplit]
                have hge1 : 1 ≤ factorization
                    (Ideal.span {BSD_B4_traceInt w₀}) 𝔭 := by
                  have hdvd' : 𝔭 ∣ Ideal.span {BSD_B4_traceInt w₀} :=
                    (Ideal.dvd_iff_le).mpr
                      ((Ideal.span_singleton_le_iff_mem _).mpr htr𝔭)
                  have h := hfacK h𝔭0
                    (by rw [Ne, Ideal.span_singleton_eq_bot]; exact htr0)
                    hdvd' 𝔭
                  rwa [hfacselfK h𝔭max.isPrime h𝔭0] at h
                omega
              · by_cases h𝔮Bad : 𝔮 ∈ BadK
                · have hge : factorization (Ideal.span {a₀}) 𝔮
                      ≤ factorization (Ideal.span {s}) 𝔮 := by
                    have hdvd1 : 𝔮 ^ (factorization (Ideal.span {a₀}) 𝔮) ∣ 𝔟 :=
                      Finset.dvd_prod_of_mem _ h𝔮Bad
                    have hle1 : 𝔟 ≤ 𝔮 ^ (factorization (Ideal.span {a₀}) 𝔮) :=
                      (Ideal.dvd_iff_le).mp hdvd1
                    have hle2 : Ideal.span {s} ≤ 𝔟 :=
                      (Ideal.span_singleton_le_iff_mem _).mpr hs𝔟
                    have h1 := hfacK (BSD_B4_pow_ne_bot h𝔮0 _) h𝔟0
                      ((Ideal.dvd_iff_le).mpr hle1) 𝔮
                    rw [hfacpowK, hfacselfK h𝔮 h𝔮0, mul_one] at h1
                    have h2 := hfacK h𝔟0
                      (by rw [Ne, Ideal.span_singleton_eq_bot]; exact hs0)
                      ((Ideal.dvd_iff_le).mpr hle2) 𝔮
                    exact le_trans h1 h2
                  have hsplit : factorization
                      (Ideal.span {s * BSD_B4_traceInt w₀}) 𝔮
                      = factorization (Ideal.span {s}) 𝔮
                        + factorization (Ideal.span {BSD_B4_traceInt w₀}) 𝔮 := by
                    rw [← Ideal.span_singleton_mul_span_singleton,
                      factorization_mul
                        (show Ideal.span {s} ≠ 0 by
                          simpa only [Ideal.zero_eq_bot] using
                            (show Ideal.span {s} ≠ ⊥ from by
                              rw [Ne, Ideal.span_singleton_eq_bot]; exact hs0))
                        (show Ideal.span {BSD_B4_traceInt w₀} ≠ 0 by
                          simpa only [Ideal.zero_eq_bot] using
                            (show Ideal.span {BSD_B4_traceInt w₀} ≠ ⊥ from by
                              rw [Ne, Ideal.span_singleton_eq_bot];
                              exact htr0)),
                      Finsupp.add_apply]
                  rw [hsplit]
                  exact le_trans hge (Nat.le_add_right _ _)
                · have hzero : factorization (Ideal.span {a₀}) 𝔮 = 0 := by
                    rw [factorization_eq_count]
                    refine Multiset.count_eq_zero_of_notMem ?_
                    intro hmem
                    have hmem' : 𝔮 ∈ (UniqueFactorizationMonoid.normalizedFactors
                        (Ideal.span {a₀})).toFinset := by
                      rwa [Multiset.mem_toFinset]
                    exact h𝔮Bad (Finset.mem_filter.mpr ⟨hmem', h𝔮𝔭'⟩)
                  rw [hzero]; exact Nat.zero_le _
            · have hzero : factorization (Ideal.span {a₀}) 𝔮 = 0 := by
                rw [factorization_eq_count]
                refine Multiset.count_eq_zero_of_notMem ?_
                intro hmem
                have hprime : Prime 𝔮 :=
                  (UniqueFactorizationMonoid.mem_normalizedFactors_iff
                    hspana0').mp hmem |>.1
                exact h𝔮p ⟨Ideal.isPrime_of_prime hprime, fun hbot => by
                  rw [hbot] at hprime; exact hprime.ne_zero rfl⟩
              rw [hzero]; exact Nat.zero_le _
          exact (Ideal.mem_span_singleton).mp
            ((Ideal.dvd_iff_le).mp hdvdI (Ideal.mem_span_singleton_self _))
        obtain ⟨t₀, ht₀⟩ := hdvd
        refine ⟨s, ?_, hs𝔭⟩
        apply hmem𝔞
        have e2 : algebraMap (𝓞 K) K (s * BSD_B4_traceInt w₀)
            = algebraMap (𝓞 K) K (a₀ * t₀) := by rw [ht₀]
        rw [map_mul, map_mul] at e2
        rw [htr_w₀] at e2
        have hfin : (Algebra.trace K L) x * algebraMap (𝓞 K) K s
            = algebraMap (𝓞 K) K t₀ := by
          apply mul_left_cancel₀ ha₀K
          calc algebraMap (𝓞 K) K a₀ * ((Algebra.trace K L) x
                * algebraMap (𝓞 K) K s)
              = algebraMap (𝓞 K) K s * (algebraMap (𝓞 K) K a₀
                * (Algebra.trace K L) x) := by ring
            _ = algebraMap (𝓞 K) K a₀ * algebraMap (𝓞 K) K t₀ := e2
        rw [hfin, Submodule.one_eq_range]
        exact ⟨t₀, rfl⟩
    · -- a multiplier in `𝔭 ^ n \ 𝔮` for `𝔮 ≠ 𝔭`
      have hnotle : ¬ 𝔭 ^ n ≤ 𝔮 := by
        intro hle
        by_cases hn0 : n = 0
        · rw [hn0, pow_zero, Ideal.one_eq_top] at hle
          exact h𝔮max.ne_top (le_antisymm le_top hle)
        · have h𝔭n0 : 𝔭 ^ n ≠ ⊥ := BSD_B4_pow_ne_bot h𝔭0 n
          have h𝔮0 : 𝔮 ≠ ⊥ := fun h => h𝔭n0 (by
            rw [h] at hle; exact le_antisymm hle bot_le)
          have h1 := hfacK h𝔮0 h𝔭n0 ((Ideal.dvd_iff_le).mpr hle) 𝔮
          rw [hfacselfK h𝔮max.isPrime h𝔮0, hfacpowK,
            hfaczeroK h𝔭max.isPrime h𝔭0 h𝔮𝔭, mul_zero] at h1
          exact absurd h1 (by decide)
      obtain ⟨t, htn, ht𝔮⟩ : ∃ t ∈ 𝔭 ^ n, t ∉ 𝔮 := by
        by_contra hcon
        push_neg at hcon
        exact hnotle hcon
      have ht0 : t ≠ 0 := fun h => ht𝔮 (by
        rw [h]; exact Ideal.zero_mem 𝔮)
      refine ⟨t, ?_, ht𝔮⟩
      apply hmem𝔞
      have hAt := BSD_C4Tame_mem_coeIdeal_of_factorization_le 𝔓 h𝔓0 n x hxF
        hx0 (algebraMap (𝓞 K) (𝓞 L) t)
        (fun h => ht0 ((FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))
          (h.trans (map_zero _).symm)))
        ⊤ htop0 (hfacT' t ht0 htn)
      obtain ⟨w₁, hw₁⟩ : ∃ w₁ : 𝓞 L, algebraMap (𝓞 L) L w₁
          = algebraMap (𝓞 K) L t * x := by
        have h1 : algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) t) * x
            ∈ ((⊤ : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) :=
          FractionalIdeal.mem_coe.mp hAt
        rw [FractionalIdeal.coeIdeal_top] at h1
        have h2 := (FractionalIdeal.mem_one_iff (𝓞 L)⁰).mp h1
        rwa [← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L] at h2
      exact htr_mem w₁ t hw₁
  -- the multiplier ideal is `⊤` (Krull), so `1` is a multiplier
  have h𝔞top : 𝔞 = ⊤ := by
    by_contra hne
    obtain ⟨𝔮, h𝔮max, h𝔞𝔮⟩ := Ideal.exists_le_maximal 𝔞 hne
    obtain ⟨t, ht𝔞, ht𝔮⟩ := hAllq 𝔮 h𝔮max
    exact ht𝔮 (h𝔞𝔮 ht𝔞)
  have h1𝔞 : (1 : 𝓞 K) ∈ 𝔞 := by
    rw [h𝔞top]; trivial
  have h2 : φ (1 : 𝓞 K) ∈ (1 : Submodule (𝓞 K) K) := h1𝔞
  have hφ1 : φ (1 : 𝓞 K) = (Algebra.trace K L) x := by
    have h : (Algebra.trace K L) x * algebraMap (𝓞 K) K (1 : 𝓞 K)
        = (Algebra.trace K L) x := by
      rw [map_one, mul_one]
    exact (hφ_apply 1).trans h
  rw [hφ1] at h2
  exact h2

/-! ### §3. The headline: the tame different exponent is `e - 1` -/

/-- **C4-tame §3 — the tame different exponent.** At a
tame prime `𝔓` above `𝔭` (the residue characteristic
`ringChar (𝓞 K ⧸ 𝔭)` does not divide
`e = ramificationIdx 𝔭 𝔓`), the exponent of `𝔓` in the
different is exactly `e - 1`: the frozen (c) bound with
`s = 0`. This is a PARTIAL deliverable: it does not
discharge (c) (the wild case and the assembly C5 remain),
and no (c)-level claim rides this module. -/
theorem BSD_C4Tame_factorization_differentIdeal
    (c : Module.Basis κ K L) (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K))
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal] (h𝔭0 : 𝔭 ≠ ⊥)
    {𝔓 : Ideal (𝓞 L)} (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓c : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    (hTame : ¬ ringChar (𝓞 K ⧸ 𝔭) ∣
      Ideal.ramificationIdx' 𝔭 𝔓) :
    factorization (differentIdeal (𝓞 K) (𝓞 L)) 𝔓
      = Ideal.ramificationIdx' 𝔭 𝔓 - 1 := by
  classical
  have h𝔭max : 𝔭.IsMaximal := inferInstance
  have h𝔓mem : 𝔓 ∈ BSD_T1_primesAbove 𝔭 :=
    (BSD_T1_mem_primesAbove h𝔭max h𝔭0).mpr ⟨h𝔓, h𝔓0, h𝔓c⟩
  have he1P : 1 ≤ Ideal.ramificationIdx' 𝔭 𝔓 := by
    have hd := (BSD_T1_mem_primesAbove h𝔭max h𝔭0).mp h𝔓mem
    rw [BSD_B4_ramificationIdx_eq_factorization h𝔭0 hd.1 hd.2.1,
      factorization_eq_count]
    refine Multiset.count_pos.mpr ?_
    have hmem : 𝔓 ∈ BSD_T1_primesAbove 𝔭 := h𝔓mem
    unfold BSD_T1_primesAbove at hmem
    rwa [Multiset.mem_toFinset] at hmem
  have hD0 : differentIdeal (𝓞 K) (𝓞 L) ≠ ⊥ :=
    BSD_B1_differentIdeal_ne_bot c hc hspan
  apply le_antisymm
  · by_contra hcon
    push_neg at hcon
    have hge : Ideal.ramificationIdx' 𝔭 𝔓
        ≤ factorization (differentIdeal (𝓞 K) (𝓞 L)) 𝔓 := by omega
    have hdvd : 𝔓 ^ Ideal.ramificationIdx' 𝔭 𝔓
        ∣ differentIdeal (𝓞 K) (𝓞 L) := by
      refine BSD_B4_dvd_of_factorization_le (BSD_B4_pow_ne_bot h𝔓0 _)
        hD0 fun 𝔔 => ?_
      by_cases h𝔔p : 𝔔.IsPrime ∧ 𝔔 ≠ ⊥
      · obtain ⟨h𝔔, h𝔔0⟩ := h𝔔p
        by_cases h𝔔𝔓 : 𝔔 = 𝔓
        · rw [h𝔔𝔓, BSD_B4_factorization_pow_apply,
            BSD_B4_factorization_self h𝔓 h𝔓0, mul_one]
          exact hge
        · rw [BSD_B4_factorization_pow_apply,
            BSD_B4_factorization_eq_zero_of_ne h𝔓 h𝔓0 h𝔔𝔓, mul_zero]
          exact Nat.zero_le _
      · have hzero : factorization
            (𝔓 ^ Ideal.ramificationIdx' 𝔭 𝔓) 𝔔
            = 0 := by
          rw [factorization_eq_count]
          refine Multiset.count_eq_zero_of_notMem ?_
          intro hmem
          have hprime : Prime 𝔔 :=
            (UniqueFactorizationMonoid.mem_normalizedFactors_iff
              (show (𝔓 ^ Ideal.ramificationIdx' 𝔭 𝔓 :
                  Ideal (𝓞 L)) ≠ 0 by
                simpa only [Ideal.zero_eq_bot] using
                  BSD_B4_pow_ne_bot h𝔓0 _)).mp hmem |>.1
          exact h𝔔p ⟨Ideal.isPrime_of_prime hprime, fun hbot => by
            rw [hbot] at hprime; exact hprime.ne_zero rfl⟩
        rw [hzero]; exact Nat.zero_le _
    have hle : differentIdeal (𝓞 K) (𝓞 L)
        ≤ 𝔓 ^ Ideal.ramificationIdx' 𝔭 𝔓 :=
      (Ideal.dvd_iff_le).mp hdvd
    exact BSD_C4Tame_not_le_different_pow c hc hspan 𝔭 h𝔭0 h𝔓 h𝔓0 h𝔓c
      hTame hle
  · have hle := BSD_C4Tame_le_different_pow_sub_one c hc hspan 𝔭 h𝔭0 h𝔓
      h𝔓0 h𝔓c
    have h := BSD_B4_factorization_le_of_dvd (BSD_B4_pow_ne_bot h𝔓0 _) hD0
      ((Ideal.dvd_iff_le).mpr hle) 𝔓
    rwa [BSD_B4_factorization_pow_apply, BSD_B4_factorization_self h𝔓 h𝔓0,
      mul_one] at h

end Towers.BSD
