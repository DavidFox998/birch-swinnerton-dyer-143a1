/-
Copyright (c) 2026 David Fox / Entangled Technologies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

**BSD hMW programme, (b) local-norm programme, brick L1 — the
DVR valuation-of-norm API (ASSEMBLED 2026-12-12, on David's
reorder ruling of 2026-12-12 12:38 PST: L2 first, then L1
assembly).**

Contents. (a) factorisation at a prime read in the DVR
localisation (§1); (b) relNorm commuting with localisation
at `𝔭₀` (§(b)); (c2) the prime case
`BSD_L1_factorization_relNorm_comap` and its capstone form
`BSD_L1_prime_case`, in the exact shape the T4 draft §2d
consumes as its hypothesis `H`; (c1) the element form
`BSD_L1_factorization_span_norm`; and the full
factorisation identity `BSD_L1_factorization_relNorm_apply`
(T4's frozen identity, proved from (c2) + confinement).

Provenance and fences. Sections §0, §1, (a), (b) are the
gated L1 draft (banked b5d9a80c…) VERBATIM — statements and
proofs unaltered; they were gated on the close-out box at
base 76a1ffe8… (build exit 0, census zero, trio-only) and
are consumed here as they stand. The assembly adds exactly
one import, `Towers.BSD.BSD_HMW_BC_L2` (landed
476bc442…), whose comparison
`absNorm (relNorm (𝓞 K) I) = absNorm I` is the input the
draft's STOPPED record named as the blocker for (c); (c2)
is assembled from that comparison plus the draft's (a)
(the localisation factorisation formula's support
machinery is reproved in the form §2b/§4 need) — the
draft's (b) is not consumed by the (c) assembly and stands
as its own deliverable for L3. The instance-binder caveat
of (b) is RETAINED verbatim in its docstring: the localised
A→B algebra package is carried as instance binders because
the pin does not synthesise it (`localizationAlgebra` is a
definition, not an instance); L3 supplies it from the A3
basis. It has not been silently synthesised away.

BUDGET DISCLOSURE (T2 precedent): §3
(BSD_L1_card_residue) carries two budget-only
`set_option` lines (synthInstance.maxHeartbeats 400000,
maxHeartbeats 1600000) — the residue-field syntheses
around the quotient rings exceed the default budgets.
They change no statement.

The maximality of a comap prime is a theorem at this pin,
not an instance: (c2) and the residue card formula carry it
as an instance binder, discharged by the capstone.

B1's prime-local identity is NOT claimed by this module:
it stands only when the prime case (this brick), T4, B4
and B5 all stand, on David's fires. T4 does NOT re-fire on
this landing; its re-fire is David's separate word. Route
3 (re-scoping H3) remains held. No `axiom`, no `opaque`,
no `sorry`, no `native_decide` in this file.
PORT NOTE (Route 1 S4, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim
(the `inertiaDeg` API form in statements is the pin's renamed
form of the same definition, see (4)). Repairs: (1)
`UniqueFactorizationMonoid.normalizedFactors_prod` ->
`UniqueFactorizationMonoid.prod_normalizedFactors`; (2)
`LocalRing.maximalIdeal` -> `IsLocalRing.maximalIdeal` (two
statement sites); (3) `Ideal.spanNorm_localization` ->
`Ideal.spanIntNorm_localization`, with the pin's new explicit
`Ideal.primeCompl_le_nonZeroDivisors` argument; (4)
`Ideal.inertiaDeg (algebraMap (𝓞 K) (𝓞 L)) 𝔭 𝔓` ->
`Ideal.inertiaDeg' 𝔭 𝔓` throughout: the pin renamed the old
definition to `inertiaDeg'` and dropped its explicit
`algebraMap` argument (the map is the ambient `algebraMap`);
`Ideal.inertiaDeg_algebraMap` ->
`Ideal.inertiaDeg'_algebraMap`; (5)
`Finsupp.not_mem_support_iff` -> `Finsupp.notMem_support_iff`;
(6) the `Finset.induction` insert case at this pin binds the
element and finset before the non-membership proof — pattern
`insert ha ih` + `rename_i a s` replaced by
`insert a s ha ih`; (7)
`FiniteDimensional.finrank_eq_card_chooseBasisIndex` ->
`Module.finrank_eq_card_chooseBasisIndex`; (8) in
`BSD_L1_factorization_span_norm`, `← Algebra.intNorm_eq_norm`
is inserted before `← Ideal.relNorm_singleton`
(`relNorm_singleton` is stated with `Algebra.intNorm` at this
pin); (9) in `BSD_L1_card_residue`, the locally installed
quotient algebra package (the `RingHom.toAlgebra` lift `letI`,
its `IsScalarTower.of_algebraMap_eq` `letI` and the
`Algebra.toModule` `letI`) is removed: at this pin
`Ideal.Quotient.algebraOfLiesOver` and
`Ideal.Quotient.isScalarTower_of_liesOver` are instances, and
the local package's algebra was not the instance in
`inertiaDeg'_algebraMap`'s `finrank`, leaving the final card
equality non-`rfl`. Original header above carried verbatim.
-/

import Mathlib
import Towers.BSD.BSD_HMW_BC_T1
import Towers.BSD.BSD_HMW_BC_T2
import Towers.BSD.BSD_HMW_BC_T3
import Towers.BSD.BSD_HMW_BC_L2

open scoped NumberField Classical

namespace Towers.BSD

variable {K L : Type*} [Field K] [Field L] [NumberField K]
  [NumberField L] [Algebra K L] [IsScalarTower ℚ K L]
  [FiniteDimensional K L] {κ : Type*} [Fintype κ]

attribute [local instance] BSD_A2_isScalarTower_ringOfIntegers
attribute [local instance] BSD_A2_noZeroSMulDivisors_ringOfIntegers
attribute [local instance] BSD_A2_isIntegralClosure_ringOfIntegers

/-- **L1 §0 — the factorisation product identity over `𝓞 K`**
(T3 §1's proof with the base ring `𝓞 K`; the draft T4 §0 form,
reproved here since the draft is banked, not landed). -/
theorem BSD_L1_factorization_prod_K (I : Ideal (𝓞 K))
    (hI : I ≠ ⊥) :
    (factorization I).prod (fun 𝔭 n => 𝔭 ^ n) = I := by
  have hI0 : I ≠ 0 := by
    simpa only [Ideal.zero_eq_bot] using hI
  have h1 : (factorization I).prod (fun 𝔭 n => 𝔭 ^ n)
      = (UniqueFactorizationMonoid.normalizedFactors I).prod := by
    show ∏ 𝔓 ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset,
          𝔓 ^ (UniqueFactorizationMonoid.normalizedFactors I).count 𝔓
        = (UniqueFactorizationMonoid.normalizedFactors I).prod
    have h2 := Finset.prod_multiset_map_count
      (UniqueFactorizationMonoid.normalizedFactors I)
      (fun 𝔓 : Ideal (𝓞 K) => 𝔓)
    rw [Multiset.map_id'] at h2
    exact h2.symm
  rw [h1]
  have hassoc : Associated
      (UniqueFactorizationMonoid.normalizedFactors I).prod I :=
    UniqueFactorizationMonoid.prod_normalizedFactors hI0
  apply le_antisymm
  · exact Ideal.dvd_iff_le.mp hassoc.symm.dvd
  · exact Ideal.dvd_iff_le.mp hassoc.dvd

/-- **L1 §1 — a different prime of `𝓞 K` extends to the top
ideal at `𝔭₀`** (T3 §3's proof with the base ring `𝓞 K`). -/
theorem BSD_L1_map_eq_top_of_ne {𝔭₀ 𝔮 : Ideal (𝓞 K)}
    (h𝔭₀ : 𝔭₀.IsPrime) (h𝔮 : 𝔮.IsPrime) (h𝔮0 : 𝔮 ≠ ⊥)
    (hne : 𝔮 ≠ 𝔭₀) :
    𝔮.map (algebraMap (𝓞 K) (Localization.AtPrime 𝔭₀)) = ⊤ := by
  have hmax : 𝔮.IsMaximal := h𝔮.isMaximal h𝔮0
  have hnotle : ¬ 𝔮 ≤ 𝔭₀ := fun hle =>
    hne (hmax.eq_of_le h𝔭₀.ne_top hle)
  obtain ⟨x, hx𝔮, hx𝔭₀⟩ : ∃ x ∈ 𝔮, x ∉ 𝔭₀ := by
    by_contra hcon
    push_neg at hcon
    exact hnotle hcon
  have hunit : IsUnit
      (algebraMap (𝓞 K) (Localization.AtPrime 𝔭₀) x) :=
    IsLocalization.map_units (Localization.AtPrime 𝔭₀)
      (⟨x, hx𝔭₀⟩ : 𝔭₀.primeCompl)
  rw [Ideal.eq_top_iff_one _]
  obtain ⟨y, hy⟩ := hunit.exists_right_inv
  rw [← hy]
  exact (𝔮.map (algebraMap (𝓞 K)
    (Localization.AtPrime 𝔭₀))).mul_mem_right y
    (Ideal.mem_map_of_mem _ hx𝔮)

/-- **L1 (a) — factorisation at a prime via the DVR.** For a
nonzero ideal `I` of `𝓞 K` and a maximal prime `𝔭₀`, the
extension of `I` to the DVR `Localization.AtPrime 𝔭₀` is the
maximal ideal of the DVR raised to `factorization I 𝔭₀`.
Chosen form: `IsLocalRing.maximalIdeal` power (the task's
primary form), proved through the `𝔭₀.map` power by T3 §4's
argument and `Localization.AtPrime.map_eq_maximalIdeal`. -/
theorem BSD_L1_map_eq_maximalIdeal_pow {I : Ideal (𝓞 K)}
    (hI : I ≠ ⊥) {𝔭₀ : Ideal (𝓞 K)} [𝔭₀.IsMaximal] :
    I.map (algebraMap (𝓞 K) (Localization.AtPrime 𝔭₀))
      = (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭₀))
          ^ (factorization I 𝔭₀) := by
  classical
  have h𝔭₀ : 𝔭₀.IsPrime := (inferInstance : 𝔭₀.IsMaximal).isPrime
  have key : I.map (algebraMap (𝓞 K) (Localization.AtPrime 𝔭₀))
      = (factorization I).prod
          (fun 𝔔 n => (𝔔.map
            (algebraMap (𝓞 K) (Localization.AtPrime 𝔭₀))) ^ n) := by
    conv_lhs => rw [← BSD_L1_factorization_prod_K I hI]
    show (∏ 𝔔 ∈ (factorization I).support,
          (𝔔 ^ (factorization I 𝔔))).map
          (algebraMap (𝓞 K) (Localization.AtPrime 𝔭₀))
        = ∏ 𝔔 ∈ (factorization I).support,
          (𝔔.map (algebraMap (𝓞 K) (Localization.AtPrime 𝔭₀)))
            ^ (factorization I 𝔔)
    rw [BSD_T3_ideal_map_prod]
    exact Finset.prod_congr rfl
      (fun 𝔔 _ => by rw [Ideal.map_pow])
  rw [key]
  show ∏ 𝔔 ∈ (factorization I).support,
        (𝔔.map (algebraMap (𝓞 K) (Localization.AtPrime 𝔭₀)))
          ^ (factorization I 𝔔)
      = (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭₀))
          ^ (factorization I 𝔭₀)
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  refine Finset.prod_eq_single 𝔭₀ ?_ ?_
  · intro 𝔔 h𝔔supp h𝔔ne
    have hmem : 𝔔 ∈ UniqueFactorizationMonoid.normalizedFactors I := by
      have hpos : 0 < factorization I 𝔔 := by
        rw [Finsupp.mem_support_iff] at h𝔔supp
        exact Nat.pos_of_ne_zero h𝔔supp
      rw [factorization_eq_count] at hpos
      exact Multiset.count_pos.mp hpos
    have hirr : Irreducible 𝔔 :=
      UniqueFactorizationMonoid.irreducible_of_normalized_factor 𝔔 hmem
    have hprime : Prime 𝔔 :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
    have h𝔔prime : 𝔔.IsPrime := Ideal.isPrime_of_prime hprime
    have h𝔔0 : 𝔔 ≠ ⊥ := by
      have h0 : 𝔔 ≠ 0 := hprime.ne_zero
      rwa [Ideal.zero_eq_bot] at h0
    rw [BSD_L1_map_eq_top_of_ne h𝔭₀ h𝔔prime h𝔔0 h𝔔ne,
      ← Ideal.one_eq_top, one_pow]
  · intro h𝔭₀supp
    rw [Finsupp.notMem_support_iff.mp h𝔭₀supp, pow_zero]

/-- **L1 (b) — relNorm commutes with localisation at `𝔭₀`.**
The extension of `relNorm (𝓞 K) J` to the DVR
`Localization.AtPrime 𝔭₀` is the relNorm over the localised
base of the extension of `J` to the semilocal ring of `𝓞 L`
at `𝔭₀`. The localised ring's algebra/domain/Dedekind/free/
finite package over the DVR is carried as instance binders
(the pin does not synthesise it: `Algebra (Localization.
AtPrime 𝔭₀) (Localization …)` is `localizationAlgebra`, a
definition, not an instance); L3 supplies it from the A3
integral basis. Proof: `Ideal.spanNorm_eq` on both sides,
then the pin's `Ideal.spanNorm_localization`. -/
theorem BSD_L1_map_relNorm_localization
    [Module.Free (𝓞 K) (𝓞 L)] [Module.Finite (𝓞 K) (𝓞 L)]
    {𝔭₀ : Ideal (𝓞 K)} [𝔭₀.IsMaximal]
    [Algebra (Localization.AtPrime 𝔭₀)
      (Localization (Algebra.algebraMapSubmonoid (𝓞 L) 𝔭₀.primeCompl))]
    [IsScalarTower (𝓞 K) (Localization.AtPrime 𝔭₀)
      (Localization (Algebra.algebraMapSubmonoid (𝓞 L) 𝔭₀.primeCompl))]
    [IsScalarTower (𝓞 K) (𝓞 L)
      (Localization (Algebra.algebraMapSubmonoid (𝓞 L) 𝔭₀.primeCompl))]
    [IsDomain (Localization
      (Algebra.algebraMapSubmonoid (𝓞 L) 𝔭₀.primeCompl))]
    [IsDedekindDomain (Localization
      (Algebra.algebraMapSubmonoid (𝓞 L) 𝔭₀.primeCompl))]
    [Module.Free (Localization.AtPrime 𝔭₀)
      (Localization (Algebra.algebraMapSubmonoid (𝓞 L) 𝔭₀.primeCompl))]
    [Module.Finite (Localization.AtPrime 𝔭₀)
      (Localization (Algebra.algebraMapSubmonoid (𝓞 L) 𝔭₀.primeCompl))]
    (J : Ideal (𝓞 L)) :
    (Ideal.relNorm (𝓞 K) J).map
        (algebraMap (𝓞 K) (Localization.AtPrime 𝔭₀))
      = Ideal.relNorm (Localization.AtPrime 𝔭₀)
          (J.map (algebraMap (𝓞 L)
            (Localization
              (Algebra.algebraMapSubmonoid (𝓞 L) 𝔭₀.primeCompl)))) := by
  rw [← Ideal.spanNorm_eq, ← Ideal.spanNorm_eq]
  exact (Ideal.spanIntNorm_localization (𝓞 K) J 𝔭₀.primeCompl
    (Ideal.primeCompl_le_nonZeroDivisors 𝔭₀)
    (Localization
      (Algebra.algebraMapSubmonoid (𝓞 L) 𝔭₀.primeCompl))).symm

/-- **L1 §2a — the comap of a nonzero prime is nonzero.**
`(absNorm 𝔓₀ : 𝓞 K)` lies in the comap and is nonzero
(the T4 draft §1 argument, factored out). -/
theorem BSD_L1_comap_ne_bot {𝔓₀ : Ideal (𝓞 L)}
    (h𝔓₀0 : 𝔓₀ ≠ ⊥) :
    𝔓₀.comap (algebraMap (𝓞 K) (𝓞 L)) ≠ ⊥ := by
  intro hbot
  have hn0 : Ideal.absNorm 𝔓₀ ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact h𝔓₀0
  have hmem2 : ((Ideal.absNorm 𝔓₀ : ℕ) : 𝓞 L) ∈ 𝔓₀ :=
    Ideal.absNorm_mem 𝔓₀
  have hmem3 : ((Ideal.absNorm 𝔓₀ : ℕ) : 𝓞 K) ∈
      𝔓₀.comap (algebraMap (𝓞 K) (𝓞 L)) := by
    show algebraMap (𝓞 K) (𝓞 L)
        ((Ideal.absNorm 𝔓₀ : ℕ) : 𝓞 K) ∈ 𝔓₀
    rw [map_natCast]
    exact hmem2
  rw [hbot, Ideal.mem_bot] at hmem3
  exact hn0 (Nat.cast_eq_zero.mp hmem3)

/-- **L1 §2b — confinement.** The support of `relNorm 𝔓₀`
is confined to the comap prime: at any prime `𝔮` of `𝓞 K`
other than `𝔓₀.comap (algebraMap (𝓞 K) (𝓞 L))`, the
factorisation exponent of `relNorm 𝔓₀` vanishes. The proof
is the T4 draft §1 argument with the integral basis
replaced by `Module.Free.chooseBasis (𝓞 K) (𝓞 L)`: a
member `a` of the comap outside `𝔮` has
`Algebra.norm (algebraMap a) = a ^ (card of the basis
index)` in `relNorm 𝔓₀`, and a prime containing a power
contains the base (the exponent-zero case puts `1` in
`𝔮` instead). -/
theorem BSD_L1_factorization_relNorm_eq_zero_of_ne
    [Module.Free (𝓞 K) (𝓞 L)] [Module.Finite (𝓞 K) (𝓞 L)]
    {𝔓₀ : Ideal (𝓞 L)} (h𝔓₀ : 𝔓₀.IsPrime) (h𝔓₀0 : 𝔓₀ ≠ ⊥)
    {𝔮 : Ideal (𝓞 K)} (h𝔮 : 𝔮.IsPrime) (h𝔮0 : 𝔮 ≠ ⊥)
    (hne : 𝔮 ≠ 𝔓₀.comap (algebraMap (𝓞 K) (𝓞 L))) :
    factorization (Ideal.relNorm (𝓞 K) 𝔓₀) 𝔮 = 0 := by
  classical
  by_contra hne0
  have hmem : 𝔮 ∈ UniqueFactorizationMonoid.normalizedFactors
      (Ideal.relNorm (𝓞 K) 𝔓₀) := by
    have hpos : 0 < factorization (Ideal.relNorm (𝓞 K) 𝔓₀) 𝔮 :=
      Nat.pos_of_ne_zero hne0
    rw [factorization_eq_count] at hpos
    exact Multiset.count_pos.mp hpos
  have hne_bot : Ideal.relNorm (𝓞 K) 𝔓₀ ≠ ⊥ :=
    fun h => h𝔓₀0 (Ideal.relNorm_eq_bot_iff.mp h)
  have hdvd : 𝔮 ∣ Ideal.relNorm (𝓞 K) 𝔓₀ := by
    have h0 : Ideal.relNorm (𝓞 K) 𝔓₀ ≠ 0 := by
      simpa only [Ideal.zero_eq_bot] using hne_bot
    exact ((UniqueFactorizationMonoid.mem_normalizedFactors_iff
      h0).mp hmem).2
  have hle : Ideal.relNorm (𝓞 K) 𝔓₀ ≤ 𝔮 :=
    Ideal.dvd_iff_le.mp hdvd
  have h𝔭₀0 : 𝔓₀.comap (algebraMap (𝓞 K) (𝓞 L)) ≠ ⊥ :=
    BSD_L1_comap_ne_bot h𝔓₀0
  have h𝔭₀prime : (𝔓₀.comap (algebraMap (𝓞 K) (𝓞 L))).IsPrime :=
    h𝔓₀.comap (algebraMap (𝓞 K) (𝓞 L))
  have h𝔭₀max : (𝔓₀.comap (algebraMap (𝓞 K) (𝓞 L))).IsMaximal :=
    h𝔭₀prime.isMaximal h𝔭₀0
  have hnotle : ¬ 𝔓₀.comap (algebraMap (𝓞 K) (𝓞 L)) ≤ 𝔮 :=
    fun h => hne (h𝔭₀max.eq_of_le h𝔮.ne_top h).symm
  obtain ⟨a, ha𝔭₀, ha𝔮⟩ : ∃ a ∈ 𝔓₀.comap
      (algebraMap (𝓞 K) (𝓞 L)), a ∉ 𝔮 := by
    by_contra hcon
    push_neg at hcon
    exact hnotle hcon
  have ha𝔓₀ : algebraMap (𝓞 K) (𝓞 L) a ∈ 𝔓₀ := ha𝔭₀
  have hnorm : Algebra.norm (𝓞 K) (algebraMap (𝓞 K) (𝓞 L) a)
      ∈ 𝔮 :=
    hle (Ideal.norm_mem_relNorm (𝓞 K) 𝔓₀ ha𝔓₀)
  have hnorm2 : a ^ Fintype.card
      (Module.Free.ChooseBasisIndex (𝓞 K) (𝓞 L)) ∈ 𝔮 := by
    have heq := Algebra.norm_algebraMap_of_basis
      (Module.Free.chooseBasis (𝓞 K) (𝓞 L)) a
    rwa [heq] at hnorm
  by_cases hc0 : Fintype.card
      (Module.Free.ChooseBasisIndex (𝓞 K) (𝓞 L)) = 0
  · rw [hc0, pow_zero] at hnorm2
    exact h𝔮.ne_top (Ideal.eq_top_of_isUnit_mem 𝔮 hnorm2
      isUnit_one)
  · exact ha𝔮 ((h𝔮.pow_mem_iff_mem _
      (Nat.pos_of_ne_zero hc0)).mp hnorm2)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **L1 §3 — the residue card formula.** For a prime
`𝔓₀ ≠ ⊥` of `𝓞 L` over `𝔭₀ = 𝔓₀.comap (algebraMap
(𝓞 K) (𝓞 L))`, the residue field at `𝔓₀` has cardinality
the residue cardinality at `𝔭₀` raised to the inertia
degree. The maximality of the comap is carried as an
instance binder (it is a theorem, not an instance, at
this pin; §4 discharges it). Proof: finiteness of both
residue quotients by the L2 §2a.6 pattern, the lift
algebra of `inertiaDeg`'s own definition installed
locally, `inertiaDeg` unfolded at the comap, and the
cardinality of a finite vector space read off a basis. -/
theorem BSD_L1_card_residue {𝔓₀ : Ideal (𝓞 L)}
    (h𝔓₀ : 𝔓₀.IsPrime) (h𝔓₀0 : 𝔓₀ ≠ ⊥)
    [(𝔓₀.comap (algebraMap (𝓞 K) (𝓞 L))).IsMaximal] :
    Nat.card (𝓞 L ⧸ 𝔓₀)
      = (Nat.card (𝓞 K ⧸ (𝔓₀.comap (algebraMap (𝓞 K) (𝓞 L)))))
        ^ (Ideal.inertiaDeg'
            (𝔓₀.comap (algebraMap (𝓞 K) (𝓞 L))) 𝔓₀) := by
  classical
  have h𝔭₀0 : 𝔓₀.comap (algebraMap (𝓞 K) (𝓞 L)) ≠ ⊥ :=
    BSD_L1_comap_ne_bot h𝔓₀0
  have hfinL : Finite (𝓞 L ⧸ 𝔓₀) := by
    have hnorm0 : Ideal.absNorm 𝔓₀ ≠ 0 :=
      fun hh => h𝔓₀0 (Ideal.absNorm_eq_zero_iff.1 hh)
    have hmem : ((Ideal.absNorm 𝔓₀ : ℕ) : 𝓞 L) ∈ 𝔓₀ :=
      Ideal.absNorm_mem 𝔓₀
    have hcard : Nat.card
        (𝓞 L ⧸ Ideal.span {((Ideal.absNorm 𝔓₀ : ℕ) : 𝓞 L)})
        ≠ 0 := by
      rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
        Ideal.absNorm_span_singleton]
      exact Int.natAbs_ne_zero.2 (Algebra.norm_ne_zero_iff.2
        (Nat.cast_ne_zero.2 hnorm0))
    have hfin1 : Finite
        (𝓞 L ⧸ Ideal.span {((Ideal.absNorm 𝔓₀ : ℕ) : 𝓞 L)}) :=
      Nat.finite_of_card_ne_zero hcard
    let f : (𝓞 L ⧸ Ideal.span {((Ideal.absNorm 𝔓₀ : ℕ) : 𝓞 L)})
        → (𝓞 L ⧸ 𝔓₀) :=
      Ideal.Quotient.lift _ (Ideal.Quotient.mk 𝔓₀) (by
        intro a ha
        rw [Ideal.mem_span_singleton] at ha
        obtain ⟨c, rfl⟩ := ha
        rw [Ideal.Quotient.eq_zero_iff_mem, mul_comm]
        show c • ((Ideal.absNorm 𝔓₀ : ℕ) : 𝓞 L) ∈ 𝔓₀
        exact 𝔓₀.smul_mem _ hmem)
    refine Finite.of_surjective f fun y => ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk _ r, Ideal.Quotient.lift_mk _ _ _⟩
  have hfinK : Finite
      (𝓞 K ⧸ 𝔓₀.comap (algebraMap (𝓞 K) (𝓞 L))) := by
    have hnorm0 : Ideal.absNorm
        (𝔓₀.comap (algebraMap (𝓞 K) (𝓞 L))) ≠ 0 :=
      fun hh => h𝔭₀0 (Ideal.absNorm_eq_zero_iff.1 hh)
    have hmem : ((Ideal.absNorm
        (𝔓₀.comap (algebraMap (𝓞 K) (𝓞 L))) : ℕ) : 𝓞 K)
        ∈ 𝔓₀.comap (algebraMap (𝓞 K) (𝓞 L)) :=
      Ideal.absNorm_mem _
    have hcard : Nat.card
        (𝓞 K ⧸ Ideal.span {((Ideal.absNorm
          (𝔓₀.comap (algebraMap (𝓞 K) (𝓞 L))) : ℕ) : 𝓞 K)})
        ≠ 0 := by
      rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
        Ideal.absNorm_span_singleton]
      exact Int.natAbs_ne_zero.2 (Algebra.norm_ne_zero_iff.2
        (Nat.cast_ne_zero.2 hnorm0))
    have hfin1 : Finite
        (𝓞 K ⧸ Ideal.span {((Ideal.absNorm
          (𝔓₀.comap (algebraMap (𝓞 K) (𝓞 L))) : ℕ) : 𝓞 K)}) :=
      Nat.finite_of_card_ne_zero hcard
    let f : (𝓞 K ⧸ Ideal.span {((Ideal.absNorm
          (𝔓₀.comap (algebraMap (𝓞 K) (𝓞 L))) : ℕ) : 𝓞 K)})
        → (𝓞 K ⧸ 𝔓₀.comap (algebraMap (𝓞 K) (𝓞 L))) :=
      Ideal.Quotient.lift _ (Ideal.Quotient.mk
        (𝔓₀.comap (algebraMap (𝓞 K) (𝓞 L)))) (by
        intro a ha
        rw [Ideal.mem_span_singleton] at ha
        obtain ⟨c, rfl⟩ := ha
        rw [Ideal.Quotient.eq_zero_iff_mem, mul_comm]
        show c • ((Ideal.absNorm
          (𝔓₀.comap (algebraMap (𝓞 K) (𝓞 L))) : ℕ) : 𝓞 K)
          ∈ 𝔓₀.comap (algebraMap (𝓞 K) (𝓞 L))
        exact (𝔓₀.comap (algebraMap (𝓞 K) (𝓞 L))).smul_mem _
          hmem)
    refine Finite.of_surjective f fun y => ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk _ r, Ideal.Quotient.lift_mk _ _ _⟩
  haveI := hfinL
  haveI := hfinK
  haveI := Fintype.ofFinite (𝓞 L ⧸ 𝔓₀)
  haveI := Fintype.ofFinite
    (𝓞 K ⧸ 𝔓₀.comap (algebraMap (𝓞 K) (𝓞 L)))
  letI : Field (𝓞 K ⧸ 𝔓₀.comap (algebraMap (𝓞 K) (𝓞 L))) :=
    Ideal.Quotient.field _
  have hb := Module.Free.chooseBasis
    (𝓞 K ⧸ 𝔓₀.comap (algebraMap (𝓞 K) (𝓞 L))) (𝓞 L ⧸ 𝔓₀)
  rw [Ideal.inertiaDeg'_algebraMap,
    Module.finrank_eq_card_chooseBasisIndex,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_congr hb.equivFun.toEquiv, Fintype.card_fun]

/-- **L1 (c2) — the prime case at the comap.** For a prime
`𝔓₀ ≠ ⊥` of `𝓞 L`, the factorisation exponent of
`relNorm 𝔓₀` at its comap prime is the inertia degree.
The maximality of the comap is carried as an instance
binder (§6 discharges it). Proof: L2's comparison
`absNorm (relNorm 𝔓₀) = absNorm 𝔓₀`, the factorisation
formula for `absNorm` (L2 §0), confinement of the support
to the comap (§2b), and the residue card formula (§3);
the empty-support case would force `absNorm 𝔓₀ = 1`
against `(absNorm 𝔭₀)^(inertiaDeg) ≥ 2`, and the
singleton case concludes by injectivity of powers at a
base `≥ 2`. -/
theorem BSD_L1_factorization_relNorm_comap
    [Module.Free (𝓞 K) (𝓞 L)] [Module.Finite (𝓞 K) (𝓞 L)]
    {𝔓₀ : Ideal (𝓞 L)} (h𝔓₀ : 𝔓₀.IsPrime) (h𝔓₀0 : 𝔓₀ ≠ ⊥)
    [(𝔓₀.comap (algebraMap (𝓞 K) (𝓞 L))).IsMaximal] :
    factorization (Ideal.relNorm (𝓞 K) 𝔓₀)
        (𝔓₀.comap (algebraMap (𝓞 K) (𝓞 L)))
      = Ideal.inertiaDeg'
          (𝔓₀.comap (algebraMap (𝓞 K) (𝓞 L))) 𝔓₀ := by
  classical
  set 𝔭₀ := 𝔓₀.comap (algebraMap (𝓞 K) (𝓞 L)) with h𝔭₀def
  have h𝔭₀0 : 𝔭₀ ≠ ⊥ := BSD_L1_comap_ne_bot h𝔓₀0
  have h𝔭₀prime : 𝔭₀.IsPrime := h𝔓₀.comap _
  have h𝔭₀max : 𝔭₀.IsMaximal := h𝔭₀prime.isMaximal h𝔭₀0
  have hrel0 : Ideal.relNorm (𝓞 K) 𝔓₀ ≠ ⊥ :=
    fun h => h𝔓₀0 (Ideal.relNorm_eq_bot_iff.mp h)
  have hL2 : Ideal.absNorm (Ideal.relNorm (𝓞 K) 𝔓₀)
      = Ideal.absNorm 𝔓₀ :=
    BSD_L2_absNorm_relNorm 𝔓₀
  have hform : Ideal.absNorm (Ideal.relNorm (𝓞 K) 𝔓₀)
      = ∏ 𝔮 ∈ (factorization (Ideal.relNorm (𝓞 K) 𝔓₀)).support,
          (Ideal.absNorm 𝔮)
            ^ (factorization (Ideal.relNorm (𝓞 K) 𝔓₀) 𝔮) :=
    BSD_L2_absNorm_factorization _ hrel0
  have hcard : Ideal.absNorm 𝔓₀
      = (Ideal.absNorm 𝔭₀) ^ (Ideal.inertiaDeg' 𝔭₀ 𝔓₀) := by
    have h1 : Ideal.absNorm 𝔓₀ = Nat.card (𝓞 L ⧸ 𝔓₀) := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    have h2 : Ideal.absNorm 𝔭₀ = Nat.card (𝓞 K ⧸ 𝔭₀) := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    rw [h1, h2]
    exact BSD_L1_card_residue h𝔓₀ h𝔓₀0
  have hprime_of_mem : ∀ 𝔮 ∈ (factorization
      (Ideal.relNorm (𝓞 K) 𝔓₀)).support,
      𝔮.IsPrime ∧ 𝔮 ≠ ⊥ := by
    intro 𝔮 h𝔮
    have hmem : 𝔮 ∈ UniqueFactorizationMonoid.normalizedFactors
        (Ideal.relNorm (𝓞 K) 𝔓₀) := by
      have hpos : 0 < factorization (Ideal.relNorm (𝓞 K) 𝔓₀) 𝔮 :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h𝔮)
      rw [factorization_eq_count] at hpos
      exact Multiset.count_pos.mp hpos
    have hirr : Irreducible 𝔮 :=
      UniqueFactorizationMonoid.irreducible_of_normalized_factor
        𝔮 hmem
    have hprime : Prime 𝔮 :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
    refine ⟨Ideal.isPrime_of_prime hprime, ?_⟩
    have h0 : 𝔮 ≠ 0 := hprime.ne_zero
    rwa [Ideal.zero_eq_bot] at h0
  have hsupp : (factorization (Ideal.relNorm (𝓞 K) 𝔓₀)).support
      ⊆ {𝔭₀} := by
    intro 𝔮 h𝔮
    rw [Finset.mem_singleton]
    by_contra hne
    obtain ⟨h𝔮prime, h𝔮0⟩ := hprime_of_mem 𝔮 h𝔮
    have h𝔮0' : factorization (Ideal.relNorm (𝓞 K) 𝔓₀) 𝔮 ≠ 0 :=
      Finsupp.mem_support_iff.mp h𝔮
    exact h𝔮0' (BSD_L1_factorization_relNorm_eq_zero_of_ne
      h𝔓₀ h𝔓₀0 h𝔮prime h𝔮0 hne)
  have hbase : 2 ≤ Ideal.absNorm 𝔭₀ := by
    have hne0 : Ideal.absNorm 𝔭₀ ≠ 0 :=
      fun hh => h𝔭₀0 (Ideal.absNorm_eq_zero_iff.1 hh)
    have hne1 : Ideal.absNorm 𝔭₀ ≠ 1 :=
      fun hh => h𝔭₀max.ne_top (Ideal.absNorm_eq_one_iff.1 hh)
    omega
  have hf : 1 ≤ Ideal.inertiaDeg'
      𝔭₀ 𝔓₀ := by
    by_contra hlt
    push_neg at hlt
    have hf0 : Ideal.inertiaDeg'
        𝔭₀ 𝔓₀ = 0 := Nat.lt_one_iff.mp hlt
    rw [hf0, pow_zero] at hcard
    have hne1 : Ideal.absNorm 𝔓₀ ≠ 1 :=
      fun hh => h𝔓₀.ne_top (Ideal.absNorm_eq_one_iff.1 hh)
    exact hne1 hcard
  by_cases hsuppE : (factorization
      (Ideal.relNorm (𝓞 K) 𝔓₀)).support = ∅
  · exfalso
    have hfac0 : factorization (Ideal.relNorm (𝓞 K) 𝔓₀) = 0 :=
      Finsupp.support_eq_empty.mp hsuppE
    rw [hfac0] at hform
    simp only [Finsupp.support_zero, Finset.prod_empty] at hform
    have hone : Ideal.absNorm 𝔓₀ = 1 := hL2 ▸ hform
    have hge : (Ideal.absNorm 𝔭₀) ^ 1
        ≤ (Ideal.absNorm 𝔭₀) ^ (Ideal.inertiaDeg' 𝔭₀ 𝔓₀) :=
      Nat.pow_le_pow_right (by omega) hf
    rw [pow_one] at hge
    omega
  · have hsuppEq : (factorization
        (Ideal.relNorm (𝓞 K) 𝔓₀)).support = {𝔭₀} :=
      (Finset.subset_singleton_iff.mp hsupp).resolve_left
        hsuppE
    rw [hsuppEq, Finset.prod_singleton] at hform
    have hchain : (Ideal.absNorm 𝔭₀)
          ^ (factorization (Ideal.relNorm (𝓞 K) 𝔓₀) 𝔭₀)
        = (Ideal.absNorm 𝔭₀) ^ (Ideal.inertiaDeg' 𝔭₀ 𝔓₀) := by
      rw [← hform, hL2]
      exact hcard
    exact Nat.pow_right_injective hbase hchain

/-- **L1 §5a — factorisation of a finite product of nonzero
ideals of `𝓞 K`, applied at a prime** (the T4 draft §2b
argument). -/
theorem BSD_L1_factorization_prod_apply {ι : Type*}
    (s : Finset ι) (g : ι → Ideal (𝓞 K)) (𝔭 : Ideal (𝓞 K)) :
    (∀ i ∈ s, g i ≠ ⊥) →
    factorization (∏ i ∈ s, g i) 𝔭
      = ∑ i ∈ s, factorization (g i) 𝔭 := by
  classical
  induction s using Finset.induction with
  | empty =>
      intro _
      simp [← Ideal.one_eq_top, factorization_one]
  | insert a s ha ih =>
      intro hg
      have hg_a : g a ≠ ⊥ := hg a (Finset.mem_insert_self a s)
      have hg_s : ∀ i ∈ s, g i ≠ ⊥ :=
        fun i hi => hg i (Finset.mem_insert_of_mem hi)
      have hprod_s : (∏ i ∈ s, g i) ≠ ⊥ := by
        have h0 : (∏ i ∈ s, g i) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr (fun i hi => by
            simpa only [Ideal.zero_eq_bot] using hg_s i hi)
        simpa only [Ideal.zero_eq_bot] using h0
      rw [Finset.prod_insert ha,
        factorization_mul (a := g a) (b := ∏ i ∈ s, g i)
          (by simpa only [Ideal.zero_eq_bot] using hg_a)
          (by simpa only [Ideal.zero_eq_bot] using hprod_s),
        Finsupp.add_apply, ih hg_s, Finset.sum_insert ha]

/-- **L1 §5b — the factorisation identity for `relNorm`.**
For every nonzero ideal `J` of `𝓞 L` and every maximal
prime `𝔭₀ ≠ ⊥` of `𝓞 K`, the exponent of `relNorm J` at
`𝔭₀` is the sum over the primes above `𝔭₀` of the inertia
degree times the exponent of `J`. This is T4's frozen
identity, proved here from (c2) (§4) and confinement
(§2b) by the T4 draft §2d argument. -/
theorem BSD_L1_factorization_relNorm_apply
    [Module.Free (𝓞 K) (𝓞 L)] [Module.Finite (𝓞 K) (𝓞 L)]
    (J : Ideal (𝓞 L)) (hJ0 : J ≠ ⊥) (𝔭₀ : Ideal (𝓞 K))
    [𝔭₀.IsMaximal] (h𝔭₀0 : 𝔭₀ ≠ ⊥) :
    factorization (Ideal.relNorm (𝓞 K) J) 𝔭₀
      = ∑ 𝔓 ∈ BSD_T1_primesAbove 𝔭₀,
          Ideal.inertiaDeg' 𝔭₀ 𝔓
            * factorization J 𝔓 := by
  classical
  have hprime_of_mem : ∀ 𝔓 ∈ (factorization J).support,
      𝔓.IsPrime ∧ 𝔓 ≠ ⊥ := by
    intro 𝔓 h𝔓
    have hmem : 𝔓 ∈ UniqueFactorizationMonoid.normalizedFactors
        J := by
      have hpos : 0 < factorization J 𝔓 :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h𝔓)
      rw [factorization_eq_count] at hpos
      exact Multiset.count_pos.mp hpos
    have hirr : Irreducible 𝔓 :=
      UniqueFactorizationMonoid.irreducible_of_normalized_factor
        𝔓 hmem
    have hprime : Prime 𝔓 :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
    refine ⟨Ideal.isPrime_of_prime hprime, ?_⟩
    have h0 : 𝔓 ≠ 0 := hprime.ne_zero
    rwa [Ideal.zero_eq_bot] at h0
  have step1 : Ideal.relNorm (𝓞 K) J
      = ∏ 𝔓 ∈ (factorization J).support,
          Ideal.relNorm (𝓞 K) (𝔓 ^ (factorization J 𝔓)) := by
    conv_lhs => rw [← BSD_T3_factorization_prod J hJ0]
    show Ideal.relNorm (𝓞 K)
          (∏ 𝔓 ∈ (factorization J).support,
            𝔓 ^ (factorization J 𝔓))
        = ∏ 𝔓 ∈ (factorization J).support,
            Ideal.relNorm (𝓞 K) (𝔓 ^ (factorization J 𝔓))
    exact map_prod (Ideal.relNorm (𝓞 K))
      (fun 𝔓 => 𝔓 ^ (factorization J 𝔓)) (factorization J).support
  have step2 : factorization (Ideal.relNorm (𝓞 K) J) 𝔭₀
      = ∑ 𝔓 ∈ (factorization J).support,
          factorization (Ideal.relNorm (𝓞 K)
            (𝔓 ^ (factorization J 𝔓))) 𝔭₀ := by
    rw [step1]
    apply BSD_L1_factorization_prod_apply
    intro 𝔓 h𝔓supp
    have h𝔓0 : 𝔓 ≠ ⊥ := (hprime_of_mem 𝔓 h𝔓supp).2
    have hpow : 𝔓 ^ (factorization J 𝔓) ≠ ⊥ := by
      have h0 : 𝔓 ^ (factorization J 𝔓) ≠ 0 :=
        pow_ne_zero _ (by
          simpa only [Ideal.zero_eq_bot] using h𝔓0)
      simpa only [Ideal.zero_eq_bot] using h0
    rw [Ne, Ideal.relNorm_eq_bot_iff]
    exact hpow
  have step3 : ∀ 𝔓 ∈ (factorization J).support,
      factorization (Ideal.relNorm (𝓞 K)
          (𝔓 ^ (factorization J 𝔓))) 𝔭₀
        = if 𝔭₀ = 𝔓.comap (algebraMap (𝓞 K) (𝓞 L))
          then Ideal.inertiaDeg' 𝔭₀ 𝔓
            * factorization J 𝔓
          else 0 := by
    intro 𝔓 h𝔓supp
    have h𝔓prime : 𝔓.IsPrime := (hprime_of_mem 𝔓 h𝔓supp).1
    have h𝔓0 : 𝔓 ≠ ⊥ := (hprime_of_mem 𝔓 h𝔓supp).2
    have hpowfac : factorization (Ideal.relNorm (𝓞 K)
        (𝔓 ^ (factorization J 𝔓))) 𝔭₀
        = (factorization J 𝔓)
          * factorization (Ideal.relNorm (𝓞 K) 𝔓) 𝔭₀ := by
      rw [map_pow, factorization_pow, Finsupp.smul_apply,
        smul_eq_mul]
    by_cases hcomap : 𝔭₀ = 𝔓.comap (algebraMap (𝓞 K) (𝓞 L))
    · subst hcomap
      rw [hpowfac,
        BSD_L1_factorization_relNorm_comap h𝔓prime h𝔓0,
        if_pos rfl]
      exact mul_comm _ _
    · rw [hpowfac,
        BSD_L1_factorization_relNorm_eq_zero_of_ne h𝔓prime h𝔓0
          (inferInstance : 𝔭₀.IsMaximal).isPrime h𝔭₀0 hcomap,
        mul_zero, if_neg hcomap]
  rw [step2, Finset.sum_congr rfl step3]
  have hsum1 : (∑ 𝔓 ∈ BSD_T1_primesAbove 𝔭₀,
        Ideal.inertiaDeg' 𝔭₀ 𝔓
          * factorization J 𝔓)
      = ∑ 𝔓 ∈ BSD_T1_primesAbove 𝔭₀ ∩ (factorization J).support,
          Ideal.inertiaDeg' 𝔭₀ 𝔓
            * factorization J 𝔓 :=
    (Finset.sum_subset Finset.inter_subset_left
      (fun 𝔓 h𝔓pa h𝔓ninter => by
        have hfact : factorization J 𝔓 = 0 := by
          by_contra hne
          exact h𝔓ninter (Finset.mem_inter.mpr
            ⟨h𝔓pa, Finsupp.mem_support_iff.mpr hne⟩)
        rw [hfact, mul_zero])).symm
  have hsum2 : (∑ 𝔓 ∈ (factorization J).support,
        if 𝔭₀ = 𝔓.comap (algebraMap (𝓞 K) (𝓞 L))
        then Ideal.inertiaDeg' 𝔭₀ 𝔓
          * factorization J 𝔓
        else 0)
      = ∑ 𝔓 ∈ (factorization J).support ∩ BSD_T1_primesAbove 𝔭₀,
          Ideal.inertiaDeg' 𝔭₀ 𝔓
            * factorization J 𝔓 := by
    have h1 : (∑ 𝔓 ∈ (factorization J).support,
          if 𝔭₀ = 𝔓.comap (algebraMap (𝓞 K) (𝓞 L))
          then Ideal.inertiaDeg' 𝔭₀ 𝔓
            * factorization J 𝔓
          else 0)
        = ∑ 𝔓 ∈ (factorization J).support
            ∩ BSD_T1_primesAbove 𝔭₀,
            if 𝔭₀ = 𝔓.comap (algebraMap (𝓞 K) (𝓞 L))
            then Ideal.inertiaDeg' 𝔭₀ 𝔓
              * factorization J 𝔓
            else 0 :=
      (Finset.sum_subset Finset.inter_subset_left
        (fun 𝔓 h𝔓supp h𝔓ninter => by
          have h𝔓prime : 𝔓.IsPrime :=
            (hprime_of_mem 𝔓 h𝔓supp).1
          have h𝔓0 : 𝔓 ≠ ⊥ := (hprime_of_mem 𝔓 h𝔓supp).2
          have hcomap : 𝔭₀ ≠ 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) := by
            intro h
            exact h𝔓ninter (Finset.mem_inter.mpr ⟨h𝔓supp,
              (BSD_T1_mem_primesAbove
                (inferInstance : 𝔭₀.IsMaximal) h𝔭₀0).mpr
                ⟨h𝔓prime, h𝔓0, h.symm⟩⟩)
          rw [if_neg hcomap])).symm
    rw [h1]
    apply Finset.sum_congr rfl
    intro 𝔓 h𝔓mem
    have h𝔓pa : 𝔓 ∈ BSD_T1_primesAbove 𝔭₀ :=
      (Finset.mem_inter.mp h𝔓mem).2
    have hcomap : 𝔭₀ = 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) :=
      ((BSD_T1_mem_primesAbove (inferInstance : 𝔭₀.IsMaximal)
        h𝔭₀0).mp h𝔓pa).2.2.symm
    rw [if_pos hcomap]
  rw [hsum1, hsum2, Finset.inter_comm]

/-- **L1 (c1) — the element form of the valuation of a
norm.** For `0 ≠ x ∈ 𝓞 L` and a maximal prime `𝔭₀ ≠ ⊥` of
`𝓞 K`, the factorisation of the principal ideal generated
by `Algebra.norm (𝓞 K) x` at `𝔭₀` is the sum over the
primes above `𝔭₀` of the inertia degree times the
factorisation of `(x)` — via `Ideal.relNorm_singleton`
and §5b. -/
theorem BSD_L1_factorization_span_norm
    [Module.Free (𝓞 K) (𝓞 L)] [Module.Finite (𝓞 K) (𝓞 L)]
    {x : 𝓞 L} (hx : x ≠ 0) (𝔭₀ : Ideal (𝓞 K))
    [𝔭₀.IsMaximal] (h𝔭₀0 : 𝔭₀ ≠ ⊥) :
    factorization (Ideal.span {Algebra.norm (𝓞 K) x}) 𝔭₀
      = ∑ 𝔓 ∈ BSD_T1_primesAbove 𝔭₀,
          Ideal.inertiaDeg' 𝔭₀ 𝔓
            * factorization (Ideal.span {x}) 𝔓 := by
  have hspan : Ideal.span {x} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact hx
  rw [← Algebra.intNorm_eq_norm, ← Ideal.relNorm_singleton]
  exact BSD_L1_factorization_relNorm_apply (Ideal.span {x})
    hspan 𝔭₀ h𝔭₀0

/-- **L1 capstone — the prime case, in the exact form the
T4 draft §2d consumes as its hypothesis `H`.** For every
prime `𝔓₀ ≠ ⊥` of `𝓞 L` and every maximal prime `𝔮` of
`𝓞 K`, the factorisation exponent of `relNorm 𝔓₀` at `𝔮`
is the inertia degree if `𝔮` is the comap of `𝔓₀`, and
`0` otherwise (the case `𝔮 = ⊥` is inside the `0` branch:
factorisation at `⊥` vanishes and the comap is nonzero).
Assembled from (c2) (§4) at the comap and confinement
(§2b) off it. -/
theorem BSD_L1_prime_case
    [Module.Free (𝓞 K) (𝓞 L)] [Module.Finite (𝓞 K) (𝓞 L)] :
    ∀ 𝔓₀ : Ideal (𝓞 L), 𝔓₀.IsPrime → 𝔓₀ ≠ ⊥ →
      ∀ 𝔮 : Ideal (𝓞 K), ∀ [𝔮.IsMaximal],
        factorization (Ideal.relNorm (𝓞 K) 𝔓₀) 𝔮
          = if 𝔮 = 𝔓₀.comap (algebraMap (𝓞 K) (𝓞 L))
            then Ideal.inertiaDeg' 𝔮 𝔓₀
            else 0 := by
  intro 𝔓₀ h𝔓₀ h𝔓₀0 𝔮 _
  by_cases h : 𝔮 = 𝔓₀.comap (algebraMap (𝓞 K) (𝓞 L))
  · subst h
    rw [if_pos rfl]
    exact BSD_L1_factorization_relNorm_comap h𝔓₀ h𝔓₀0
  · rw [if_neg h]
    by_cases h𝔮0 : 𝔮 = ⊥
    · rw [h𝔮0]
      exact BSD_L2_factorization_apply_bot _
    · exact BSD_L1_factorization_relNorm_eq_zero_of_ne
        h𝔓₀ h𝔓₀0 (inferInstance : 𝔮.IsMaximal).isPrime h𝔮0 h

end Towers.BSD
