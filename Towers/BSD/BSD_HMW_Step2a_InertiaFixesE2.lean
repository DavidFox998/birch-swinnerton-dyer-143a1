import Towers.BSD.BSD_HMW_Step2a_TorsionReduction

/-!
# BSD_HMW_Step2a_InertiaFixesE2 — L4-B4: local fact (i), inertia acts
trivially on E[2] (David's fire 2026-12-30; INVENTORY-4B §(c) brick B4)

**What B3 already carried.** `BSD_inertia_fixes_E2`
(`BSD_HMW_Step2a_TorsionReduction.lean`, b8efbc5) is the point-level
fact itself, quantified over the derived hypothesis
`(3718 : BSD_IntClosureK) ∉ 𝔓`: inertia at `𝔓` fixes every `BSD_E2`
point. What B3 does *not* state is local fact (i) in the prime form
B5/B6 consume — `𝔓̃` a prime of `BSD_IntClosureK` lying over
`𝔭 ∉ S`, `S` = primes of `𝓞 BSD_K43` above `{2, 11, 13}` — nor the
element-of-`G_K` form of the inertia hypothesis. This brick is
exactly that assembly/glue, and nothing else:

* `BSD_inertia_fixes_E2_of_not_mem_S`: the B5-facing statement.
  `𝔭 := BSD_contractedPrimeK43 𝔓̃` is prime and avoids `S` in the
  form B3 banked (`𝔭 ∉ Ideal.primesOver (span {(p : ℤ)})` for
  `p ∈ {2, 11, 13}`); then `3718 ∉ 𝔓̃` by `BSD_3718_not_mem`, and
  B3's theorem closes. No landed proof is duplicated.
* `BSD_S43`: `S` as a `Finset` of primes of `𝓞 BSD_K43`, in the
  `IsDedekindDomain.primesOverFinset` form, with
  `BSD_mem_S43_iff` and the Finset-form corollary
  `BSD_inertia_fixes_E2_of_contracted_not_mem_S43`.
* `BSD_inertia_fixes_E2_GK_of_not_mem_S`: the same statement with
  the inertia hypothesis on an element of `BSD_GK` itself
  (`σ ∈ 𝔓̃.inertia BSD_GK`, the form B2's bridge quantifies over),
  transported through `BSD_inertia_le_decompGroup`.
-/

namespace Towers.BSD

/-- **Local fact (i), B5-facing form.** Let `𝔓̃` be a prime of
    `BSD_IntClosureK` whose contraction `𝔭 = BSD_contractedPrimeK43 𝔓̃`
    to `𝓞 BSD_K43` is prime and lies over none of `2, 11, 13`
    (`𝔭 ∉ S`). Then every `σ ∈ BSD_inertiaGroup 𝔓̃` fixes every
    `E[2]` point: `BSD_galoisActionE2 σ P = P`. Assembly of B3's
    `BSD_3718_not_mem` (which turns `𝔭 ∉ S` into `3718 ∉ 𝔓̃`) with
    B3's `BSD_inertia_fixes_E2`. -/
theorem BSD_inertia_fixes_E2_of_not_mem_S {𝔓 : Ideal BSD_IntClosureK}
    (h𝔭 : (BSD_contractedPrimeK43 𝔓).IsPrime)
    (hS : ∀ p ∈ ({2, 11, 13} : Finset ℕ),
      BSD_contractedPrimeK43 𝔓 ∉ Ideal.primesOver (Ideal.span {((p : ℤ))})
        (NumberField.RingOfIntegers BSD_K43))
    {σ : BSD_decompGroup 𝔓} (hσ : σ ∈ BSD_inertiaGroup 𝔓) (P : BSD_E2) :
    BSD_galoisActionE2 (σ : BSD_GK) P = P :=
  BSD_inertia_fixes_E2 (BSD_3718_not_mem h𝔭 hS) hσ P

/-- **Local fact (i), `G_K`-element form.** The same statement with
    `σ` an element of `BSD_GK` lying in Mathlib's inertia subgroup
    `𝔓.inertia BSD_GK` (the form B1 defines `BSD_inertiaGroup` from
    and B2's finite-level bridge transports). -/
theorem BSD_inertia_fixes_E2_GK_of_not_mem_S {𝔓 : Ideal BSD_IntClosureK}
    (h𝔭 : (BSD_contractedPrimeK43 𝔓).IsPrime)
    (hS : ∀ p ∈ ({2, 11, 13} : Finset ℕ),
      BSD_contractedPrimeK43 𝔓 ∉ Ideal.primesOver (Ideal.span {((p : ℤ))})
        (NumberField.RingOfIntegers BSD_K43))
    {σ : BSD_GK} (hσ : σ ∈ 𝔓.inertia BSD_GK) (P : BSD_E2) :
    BSD_galoisActionE2 σ P = P := by
  have hσ' : (⟨σ, BSD_inertia_le_decompGroup 𝔓 hσ⟩ : BSD_decompGroup 𝔓)
      ∈ BSD_inertiaGroup 𝔓 := hσ
  exact BSD_inertia_fixes_E2_of_not_mem_S h𝔭 hS hσ' P

/-- `S`: the primes of `𝓞 BSD_K43` above `{2, 11, 13}`, as a
    `Finset`, in the `IsDedekindDomain.primesOverFinset` form the
    Hermite consumption uses. -/
noncomputable def BSD_S43 : Finset (Ideal (NumberField.RingOfIntegers BSD_K43)) :=
  letI : Fact (Nat.Prime 11) := ⟨by decide⟩
  letI : Fact (Nat.Prime 13) := ⟨by decide⟩
  letI : (Ideal.span {((2 : ℤ))}).IsMaximal :=
    Int.ideal_span_isMaximal_of_prime 2
  letI : (Ideal.span {((11 : ℤ))}).IsMaximal :=
    Int.ideal_span_isMaximal_of_prime 11
  letI : (Ideal.span {((13 : ℤ))}).IsMaximal :=
    Int.ideal_span_isMaximal_of_prime 13
  IsDedekindDomain.primesOverFinset (Ideal.span {((2 : ℤ))})
      (NumberField.RingOfIntegers BSD_K43)
    ∪ IsDedekindDomain.primesOverFinset (Ideal.span {((11 : ℤ))})
      (NumberField.RingOfIntegers BSD_K43)
    ∪ IsDedekindDomain.primesOverFinset (Ideal.span {((13 : ℤ))})
      (NumberField.RingOfIntegers BSD_K43)

/-- Membership in `BSD_S43` is lying over one of `2, 11, 13`. -/
theorem BSD_mem_S43_iff {𝔭 : Ideal (NumberField.RingOfIntegers BSD_K43)} :
    𝔭 ∈ BSD_S43 ↔
      ∃ p ∈ ({2, 11, 13} : Finset ℕ),
        𝔭 ∈ Ideal.primesOver (Ideal.span {((p : ℤ))})
          (NumberField.RingOfIntegers BSD_K43) := by
  have h2 : (Ideal.span {((2 : ℤ))} : Ideal ℤ) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; norm_num
  have h11 : (Ideal.span {((11 : ℤ))} : Ideal ℤ) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; norm_num
  have h13 : (Ideal.span {((13 : ℤ))} : Ideal ℤ) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; norm_num
  haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 13) := ⟨by decide⟩
  haveI : (Ideal.span {((2 : ℤ))}).IsMaximal :=
    Int.ideal_span_isMaximal_of_prime 2
  haveI : (Ideal.span {((11 : ℤ))}).IsMaximal :=
    Int.ideal_span_isMaximal_of_prime 11
  haveI : (Ideal.span {((13 : ℤ))}).IsMaximal :=
    Int.ideal_span_isMaximal_of_prime 13
  simp only [BSD_S43, Finset.mem_union,
    IsDedekindDomain.mem_primesOverFinset_iff h2,
    IsDedekindDomain.mem_primesOverFinset_iff h11,
    IsDedekindDomain.mem_primesOverFinset_iff h13]
  constructor
  · rintro ((h | h) | h)
    · exact ⟨2, by simp, h⟩
    · exact ⟨11, by simp, h⟩
    · exact ⟨13, by simp, h⟩
  · rintro ⟨p, hp, h⟩
    have hp2 : p = 2 ∨ p = 11 ∨ p = 13 := by simpa using hp
    rcases hp2 with rfl | rfl | rfl
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

/-- **Local fact (i), Finset-`S` form.** If the contraction of `𝔓̃`
    is prime and not in `BSD_S43`, inertia at `𝔓̃` fixes every
    `E[2]` point. -/
theorem BSD_inertia_fixes_E2_of_contracted_not_mem_S43
    {𝔓 : Ideal BSD_IntClosureK}
    (h𝔭 : (BSD_contractedPrimeK43 𝔓).IsPrime)
    (hS : BSD_contractedPrimeK43 𝔓 ∉ BSD_S43)
    {σ : BSD_decompGroup 𝔓} (hσ : σ ∈ BSD_inertiaGroup 𝔓) (P : BSD_E2) :
    BSD_galoisActionE2 (σ : BSD_GK) P = P := by
  refine BSD_inertia_fixes_E2_of_not_mem_S h𝔭 ?_ hσ P
  intro p hp hmem
  exact hS (BSD_mem_S43_iff.mpr ⟨p, hp, hmem⟩)

end Towers.BSD
