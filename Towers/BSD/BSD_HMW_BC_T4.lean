/-
Copyright (c) 2026 David Fox / Entangled Technologies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

**BSD hMW programme, (b) theory build, brick T4 — relNorm
prime factorisation (COMPLETED 2026-12-12, on David's fire
of 2026-12-12 14:57 PST: completion by draft §2d).**

Contents. §§0–2d are the gated T4 reduction draft (banked
1241bc4d…) VERBATIM — statements and proofs unaltered; the
draft was gated at base 76a1ffe8… (build exit 0, census
zero, 6/6 trio-only) and its STOPPED record
(theory/t4/STOPPED-T4-RECORD-2026-12-12.md) stands as
history. The draft reduced T4's frozen identity to the
single prime case `H`; this module adds exactly one
import, `Towers.BSD.BSD_HMW_BC_L1` (landed 9ca89bf7…),
and one theorem, the capstone
`BSD_T4_relNorm_factorization`, which discharges `H` by
the landed `BSD_L1_prime_case`, consumed verbatim. No
rework, no re-scope: the frozen identity stands as frozen
in the STOPPED record.

CAVEATS CARRIED FORWARD, PRINTED, NOT ABSORBED.
(i) INSTANCE-BINDER CAVEAT (inherited through the L1
dependency): the localised A→B algebra package in L1's
§(b) is carried as instance binders, because the pin does
not synthesise `Algebra A B` for those localisations
(`localizationAlgebra` is a definition, not an instance);
L3 supplies the package from the A3 basis. It has not
been silently synthesised away — it stands on L1's record
and is restated here because this module consumes L1.
(ii) BUDGET DISCLOSURE (T2 precedent): this module
carries no budget-only `set_option` lines of its own —
none were needed and none were silently dropped; T2's
budget disclosure stands on T2's own record (T2 is
imported transitively through T3 and L1).

B1's prime-local identity is NOT claimed by this module:
it stands only when T1–T4 all stand AND B4 + B5 assemble,
on David's later fires. B4 does not start on this
landing. Route 3 (re-scoping H3) remains held. No
`axiom`, no `opaque`, no `sorry`, no `native_decide` in
this file.
PORT NOTE (Route 1 S4, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim
(the `inertiaDeg` API form in statements is the pin's renamed
form of the same definition, see (3), matching the landed L1
form consumed at the capstone). Repairs: (1)
`UniqueFactorizationMonoid.normalizedFactors_prod` ->
`UniqueFactorizationMonoid.prod_normalizedFactors`; (2)
`Basis` -> `Module.Basis` in the three `(c : Basis κ K L)`
binder types (Basis moved into the Module namespace at this
pin); (3) `Ideal.inertiaDeg (algebraMap (𝓞 K) (𝓞 L)) 𝔭 𝔓`
-> `Ideal.inertiaDeg' 𝔭 𝔓` throughout (ten sites, including
the hypothesis `H` of `BSD_T4_main_of_prime_case` and the
capstone statement): the pin renamed the old definition to
`inertiaDeg'` and dropped its explicit `algebraMap` argument,
exactly as in the landed L1 port; (4)
`FiniteDimensional.finrank_eq_card_basis` ->
`Module.finrank_eq_card_basis` and
`FiniteDimensional.finrank_pos` -> `Module.finrank_pos`;
(5) the `Finset.induction` insert case at this pin binds the
element and finset before the non-membership proof — pattern
`insert ha ih` + `rename_i a s` replaced by
`insert a s ha ih`. Original header above carried verbatim.
-/

import Mathlib
import Towers.BSD.BSD_HMW_BC_T2
import Towers.BSD.BSD_HMW_BC_T3
import Towers.BSD.BSD_HMW_BC_L1

open scoped NumberField Classical

namespace Towers.BSD

variable {K L : Type*} [Field K] [Field L] [NumberField K]
  [NumberField L] [Algebra K L] [IsScalarTower ℚ K L]
  [FiniteDimensional K L] {κ : Type*} [Fintype κ]

attribute [local instance] BSD_A2_isScalarTower_ringOfIntegers
attribute [local instance] BSD_A2_noZeroSMulDivisors_ringOfIntegers
attribute [local instance] BSD_A2_isIntegralClosure_ringOfIntegers

/-- DRAFT §0 — the factorisation product identity over
`𝓞 K` (T3 §1's proof with the base ring `𝓞 K`). -/
theorem BSD_T4_factorization_prod_K (I : Ideal (𝓞 K))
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

/-- DRAFT §1 — the support of `relNorm` of a prime is
confined to the prime's comap: at any prime `𝔮` of `𝓞 K`
other than `𝔓₀.comap (algebraMap (𝓞 K) (𝓞 L))`, the
factorisation exponent of `relNorm 𝔓₀` vanishes. The proof
is elementary: a member `a` of the comap outside `𝔮` has
`Algebra.norm (algebraMap a) = a ^ finrank` in `relNorm 𝔓₀`,
and a prime containing a power contains the base. The comap
is nonzero because `(absNorm 𝔓₀ : 𝓞 K)` lies in it. -/
theorem BSD_T4_factorization_relNorm_eq_zero_of_ne
    (c : Module.Basis κ K L) (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K))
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
  have h𝔭₀0 : 𝔓₀.comap (algebraMap (𝓞 K) (𝓞 L)) ≠ ⊥ := by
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
  have hnorm : Algebra.norm (𝓞 K) (algebraMap (𝓞 K) (𝓞 L) a) ∈ 𝔮 :=
    hle (Ideal.norm_mem_relNorm (𝓞 K) 𝔓₀ ha𝔓₀)
  have hnorm2 : a ^ Fintype.card κ ∈ 𝔮 := by
    have heq := Algebra.norm_algebraMap_of_basis
      (BSD_A3_intBasis c hc hspan) a
    rw [heq] at hnorm
    exact hnorm
  have hcard : 0 < Fintype.card κ := by
    rw [← Module.finrank_eq_card_basis
      (BSD_A3_intBasis c hc hspan)]
    exact Module.finrank_pos
  exact ha𝔮 ((h𝔮.pow_mem_iff_mem _ hcard).mp hnorm2)

/-- DRAFT §2a — a member of the factorisation support is
prime and nonzero (the T3 §4 idiom, as a standalone fact). -/
theorem BSD_T4_isPrime_of_mem_support {J : Ideal (𝓞 L)}
    {𝔓 : Ideal (𝓞 L)} (h : 𝔓 ∈ (factorization J).support) :
    𝔓.IsPrime ∧ 𝔓 ≠ ⊥ := by
  have hmem : 𝔓 ∈ UniqueFactorizationMonoid.normalizedFactors J := by
    have hpos : 0 < factorization J 𝔓 := by
      rw [Finsupp.mem_support_iff] at h
      exact Nat.pos_of_ne_zero h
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

/-- DRAFT §2b — factorisation of a finite product of nonzero
ideals of `𝓞 K`, applied at a prime. -/
theorem BSD_T4_factorization_prod_apply {ι : Type*}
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

/-- DRAFT §2c — factorisation of `relNorm` of a prime power. -/
theorem BSD_T4_factorization_relNorm_prime_pow
    [Module.Free (𝓞 K) (𝓞 L)] [Module.Finite (𝓞 K) (𝓞 L)]
    {𝔓₀ : Ideal (𝓞 L)} (n : ℕ) (𝔭 : Ideal (𝓞 K)) :
    factorization (Ideal.relNorm (𝓞 K) (𝔓₀ ^ n)) 𝔭
      = n * factorization (Ideal.relNorm (𝓞 K) 𝔓₀) 𝔭 := by
  rw [map_pow, factorization_pow, Finsupp.smul_apply, smul_eq_mul]

/-- DRAFT §2d — the reduction: T4's identity for every `J`
follows from the prime case `H`. The prime case is the
blocker named in the STOPPED record; everything else in the
identity is assembled here from landed bricks. -/
theorem BSD_T4_main_of_prime_case
    (c : Module.Basis κ K L) (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K))
    [Module.Free (𝓞 K) (𝓞 L)] [Module.Finite (𝓞 K) (𝓞 L)]
    (H : ∀ 𝔓₀ : Ideal (𝓞 L), 𝔓₀.IsPrime → 𝔓₀ ≠ ⊥ →
      ∀ 𝔮 : Ideal (𝓞 K), ∀ [𝔮.IsMaximal],
        factorization (Ideal.relNorm (𝓞 K) 𝔓₀) 𝔮
        = if 𝔮 = 𝔓₀.comap (algebraMap (𝓞 K) (𝓞 L))
          then Ideal.inertiaDeg' 𝔮 𝔓₀
          else 0)
    (J : Ideal (𝓞 L)) (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal]
    (h𝔭0 : 𝔭 ≠ ⊥) :
    factorization (Ideal.relNorm (𝓞 K) J) 𝔭
      = ∑ 𝔓 ∈ BSD_T1_primesAbove 𝔭,
          Ideal.inertiaDeg' 𝔭 𝔓
            * factorization J 𝔓 := by
  classical
  rcases eq_or_ne J ⊥ with rfl | hJ0
  · simp only [Ideal.relNorm_bot, map_zero, ← Ideal.zero_eq_bot,
      factorization_zero, Finsupp.zero_apply, mul_zero,
      Finset.sum_const_zero]
  rcases eq_or_ne J ⊤ with rfl | hJ1
  · have hL : factorization (Ideal.relNorm (𝓞 K) (⊤ : Ideal (𝓞 L))) 𝔭
        = 0 := by
      rw [Ideal.relNorm_top, ← Ideal.one_eq_top, factorization_one]
      rfl
    rw [hL]
    symm
    apply Finset.sum_eq_zero
    intro 𝔓 _
    rw [← Ideal.one_eq_top, factorization_one, Finsupp.zero_apply,
      mul_zero]
  have step1 : Ideal.relNorm (𝓞 K) J
      = ∏ 𝔓 ∈ (factorization J).support,
          Ideal.relNorm (𝓞 K) (𝔓 ^ (factorization J 𝔓)) := by
    conv_lhs => rw [← BSD_T3_factorization_prod J hJ0]
    show Ideal.relNorm (𝓞 K)
          (∏ 𝔓 ∈ (factorization J).support, 𝔓 ^ (factorization J 𝔓))
        = ∏ 𝔓 ∈ (factorization J).support,
            Ideal.relNorm (𝓞 K) (𝔓 ^ (factorization J 𝔓))
    exact map_prod (Ideal.relNorm (𝓞 K))
      (fun 𝔓 => 𝔓 ^ (factorization J 𝔓)) (factorization J).support
  have step2 : factorization (Ideal.relNorm (𝓞 K) J) 𝔭
      = ∑ 𝔓 ∈ (factorization J).support,
          factorization (Ideal.relNorm (𝓞 K)
            (𝔓 ^ (factorization J 𝔓))) 𝔭 := by
    rw [step1]
    apply BSD_T4_factorization_prod_apply
    intro 𝔓 h𝔓supp
    have h𝔓0 : 𝔓 ≠ ⊥ := (BSD_T4_isPrime_of_mem_support h𝔓supp).2
    have hpow : 𝔓 ^ (factorization J 𝔓) ≠ ⊥ := by
      have h0 : 𝔓 ^ (factorization J 𝔓) ≠ 0 :=
        pow_ne_zero _ (by
          simpa only [Ideal.zero_eq_bot] using h𝔓0)
      simpa only [Ideal.zero_eq_bot] using h0
    rw [Ne, Ideal.relNorm_eq_bot_iff]
    exact hpow
  have step3 : ∀ 𝔓 ∈ (factorization J).support,
      factorization (Ideal.relNorm (𝓞 K)
          (𝔓 ^ (factorization J 𝔓))) 𝔭
        = if 𝔭 = 𝔓.comap (algebraMap (𝓞 K) (𝓞 L))
          then Ideal.inertiaDeg' 𝔭 𝔓
            * factorization J 𝔓
          else 0 := by
    intro 𝔓 h𝔓supp
    have h𝔓prime : 𝔓.IsPrime :=
      (BSD_T4_isPrime_of_mem_support h𝔓supp).1
    have h𝔓0 : 𝔓 ≠ ⊥ := (BSD_T4_isPrime_of_mem_support h𝔓supp).2
    by_cases hcomap : 𝔭 = 𝔓.comap (algebraMap (𝓞 K) (𝓞 L))
    · rw [BSD_T4_factorization_relNorm_prime_pow,
        H 𝔓 h𝔓prime h𝔓0 𝔭, if_pos hcomap, if_pos hcomap]
      exact mul_comm _ _
    · rw [BSD_T4_factorization_relNorm_prime_pow,
        BSD_T4_factorization_relNorm_eq_zero_of_ne c hc hspan
          h𝔓prime h𝔓0 (inferInstance : 𝔭.IsMaximal).isPrime h𝔭0 hcomap, mul_zero, if_neg hcomap]
  rw [step2, Finset.sum_congr rfl step3]
  -- Both sides now sum the same terms: on `primesAbove 𝔭`
  -- the terms off the support vanish (`factorization J 𝔓 =
  -- 0`); on the support the terms off `primesAbove 𝔭`
  -- vanish (the `if` is false there, by T1's membership
  -- form). Conclude by `Finset.sum_subset` on both sides
  -- onto the intersection.
  have hsum1 : (∑ 𝔓 ∈ BSD_T1_primesAbove 𝔭,
        Ideal.inertiaDeg' 𝔭 𝔓
          * factorization J 𝔓)
      = ∑ 𝔓 ∈ BSD_T1_primesAbove 𝔭 ∩ (factorization J).support,
          Ideal.inertiaDeg' 𝔭 𝔓
            * factorization J 𝔓 :=
    (Finset.sum_subset Finset.inter_subset_left
      (fun 𝔓 h𝔓pa h𝔓ninter => by
        have hfact : factorization J 𝔓 = 0 := by
          by_contra hne
          exact h𝔓ninter (Finset.mem_inter.mpr
            ⟨h𝔓pa, Finsupp.mem_support_iff.mpr hne⟩)
        rw [hfact, mul_zero])).symm
  have hsum2 : (∑ 𝔓 ∈ (factorization J).support,
        if 𝔭 = 𝔓.comap (algebraMap (𝓞 K) (𝓞 L))
        then Ideal.inertiaDeg' 𝔭 𝔓
          * factorization J 𝔓
        else 0)
      = ∑ 𝔓 ∈ (factorization J).support ∩ BSD_T1_primesAbove 𝔭,
          Ideal.inertiaDeg' 𝔭 𝔓
            * factorization J 𝔓 := by
    have h1 : (∑ 𝔓 ∈ (factorization J).support,
          if 𝔭 = 𝔓.comap (algebraMap (𝓞 K) (𝓞 L))
          then Ideal.inertiaDeg' 𝔭 𝔓
            * factorization J 𝔓
          else 0)
        = ∑ 𝔓 ∈ (factorization J).support ∩ BSD_T1_primesAbove 𝔭,
            if 𝔭 = 𝔓.comap (algebraMap (𝓞 K) (𝓞 L))
            then Ideal.inertiaDeg' 𝔭 𝔓
              * factorization J 𝔓
            else 0 :=
      (Finset.sum_subset Finset.inter_subset_left
        (fun 𝔓 h𝔓supp h𝔓ninter => by
          have h𝔓prime : 𝔓.IsPrime :=
            (BSD_T4_isPrime_of_mem_support h𝔓supp).1
          have h𝔓0 : 𝔓 ≠ ⊥ :=
            (BSD_T4_isPrime_of_mem_support h𝔓supp).2
          have hcomap : 𝔭 ≠ 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) := by
            intro h
            exact h𝔓ninter (Finset.mem_inter.mpr ⟨h𝔓supp,
              (BSD_T1_mem_primesAbove (inferInstance : 𝔭.IsMaximal) h𝔭0).mpr
                ⟨h𝔓prime, h𝔓0, h.symm⟩⟩)
          rw [if_neg hcomap])).symm
    rw [h1]
    apply Finset.sum_congr rfl
    intro 𝔓 h𝔓mem
    have h𝔓pa : 𝔓 ∈ BSD_T1_primesAbove 𝔭 :=
      (Finset.mem_inter.mp h𝔓mem).2
    have hcomap : 𝔭 = 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) :=
      ((BSD_T1_mem_primesAbove (inferInstance : 𝔭.IsMaximal) h𝔭0).mp h𝔓pa).2.2.symm
    rw [if_pos hcomap]
  rw [hsum1, hsum2, Finset.inter_comm]


/-- **T4 capstone — the frozen identity, discharged by
§2d.** The prime case `H` of `BSD_T4_main_of_prime_case`
is the landed `BSD_L1_prime_case` (local-norm programme,
L1 assembly, landed 9ca89bf7…), consumed verbatim; no
statement in §§0–2d is altered. For every ideal `J` of
`𝓞 L` and every maximal prime `𝔭 ≠ ⊥` of `𝓞 K`, the
factorisation exponent of `relNorm J` at `𝔭` is the sum
over the primes above `𝔭` of the inertia degree times the
factorisation exponent of `J` at that prime. -/
theorem BSD_T4_relNorm_factorization
    (c : Module.Basis κ K L) (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K))
    [Module.Free (𝓞 K) (𝓞 L)] [Module.Finite (𝓞 K) (𝓞 L)]
    (J : Ideal (𝓞 L)) (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal]
    (h𝔭0 : 𝔭 ≠ ⊥) :
    factorization (Ideal.relNorm (𝓞 K) J) 𝔭
      = ∑ 𝔓 ∈ BSD_T1_primesAbove 𝔭,
          Ideal.inertiaDeg' 𝔭 𝔓
            * factorization J 𝔓 :=
  BSD_T4_main_of_prime_case c hc hspan BSD_L1_prime_case J 𝔭 h𝔭0

end Towers.BSD
