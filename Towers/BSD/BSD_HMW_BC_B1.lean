import Mathlib
import Towers.BSD.BSD_HMW_BC_A1
import Towers.BSD.BSD_HMW_BC_A2
import Towers.BSD.BSD_HMW_BC_A3

/-!
# BSD_HMW_BC_B1 — (b) programme Stage 1 (B1): the prime-local reformulation

PIN: build-head tree, Lean / Mathlib **v4.12.0**. Imports: Mathlib,
`Towers.BSD.BSD_HMW_BC_A1` (landed, `dbd9d714…`),
`Towers.BSD.BSD_HMW_BC_A2` (landed, `791ec8d4…`),
`Towers.BSD.BSD_HMW_BC_A3` (landed OPEN, `748c4ea5…`). One module of
the BC programme (Route 1 of David's 2026-12-11 ruling) inside the
hMW programme on build-head.

## Verdict: B1 is CLOSED — the reformulation and its equivalence are proved

A3 landed OPEN on exactly one missing piece: the reverse inclusion
`BSD_A1_discrIdeal c hc ≤
Ideal.relNorm (𝓞 K) (differentIdeal (𝓞 K) (𝓞 L))`.
This module restates that inclusion prime-locally and proves the
reformulation equivalence. At a maximal ideal `𝔭` of `𝓞 K`, the
**prime-local norm identity** (`BSD_B1_primeLocalNormId`) is the
equality of factorisation exponents

`factorization (relNorm (𝓞 K) (differentIdeal (𝓞 K) (𝓞 L))) 𝔭
= factorization (BSD_A1_discrIdeal c hc) 𝔭`,

where `factorization` is the pin's exponent language for ideals
in a Dedekind domain (the root-level `factorization` of the
Finsupp section of `RingTheory/UniqueFactorizationDomain.lean` —
the count of `𝔭` in the ideal's normalised factors, under a
`DecidableEq (Ideal (𝓞 K))` instance carried explicitly; the pin
has no `Ideal.factorization` Finsupp). Proved in this module:

* (§0) the three nonvanishing facts the factorisation language
  needs: `discrIdeal ≠ ⊥` (§0.2, from §0.1),
  `differentIdeal ≠ ⊥` (§0.3), `relNorm (different) ≠ ⊥` (§0.4);
* (§1) a nonzero factorisation exponent at `𝔭` forces `𝔭`
  maximal;
* (§2) the reverse inclusion holds iff the exponent inequality
  `factorization (relNorm (different)) 𝔭
  ≤ factorization (discrIdeal) 𝔭` holds at every ideal `𝔭` —
  equivalently (§3) at every maximal `𝔭`;
* (§4) with A3's proved inclusion, the full (a) equality
  `discrIdeal = relNorm (different)` holds iff the prime-local
  norm identity holds at every maximal `𝔭`.

NOT proved here, and not claimed: the prime-local norm identity
itself. Establishing it at a single `𝔭` is the B2/B3 bridge
content (trace-mod-`𝔓` decomposition, or the completions route) —
the local different theory absent at v4.12.0, exactly as A3's
header names it. B1 is the hinge: it fixes, prime by prime, the
exact statement B2/B3 must prove, and proves that nothing else
stands between that statement and A4's assembly of (a).

The `Module.Free` / `Module.Finite` instance arguments on the
statements mentioning `Ideal.relNorm` are A3's package convention:
the classes are derived from the integral-basis package
(`BSD_A3_free`, `BSD_A3_finite`) and are `Prop`-valued, so the
statements are independent of the instances chosen.

PORT NOTE (Route 1 S3, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim.
Repairs: (1) `Basis` -> `Module.Basis` in the eight `(c : Basis
κ K L)` binder types (Basis moved into the Module namespace at
this pin). No other change. Original header above carried verbatim.
-/

namespace Towers.BSD

open scoped NumberField

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] BSD_A2_isScalarTower_ringOfIntegers
attribute [local instance] BSD_A2_noZeroSMulDivisors_ringOfIntegers
attribute [local instance] BSD_A2_isIntegralClosure_ringOfIntegers

/-- **B1 §0.1 — the transported discriminant element is nonzero.**
Its image in `K` is `Algebra.discr K ⇑c` (A1), and the
discriminant of a basis of a separable extension is nonzero. -/
theorem BSD_B1_discrElem_ne_zero (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i)) :
    BSD_A1_discrElem c hc ≠ 0 := by
  intro h
  have hmap := BSD_A1_algebraMap_discrElem c hc
  simp only [h, map_zero] at hmap
  exact Algebra.discr_not_zero_of_basis K c hmap.symm

/-- **B1 §0.2 — the discriminant ideal is nonzero.** -/
theorem BSD_B1_discrIdeal_ne_bot (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i)) :
    BSD_A1_discrIdeal c hc ≠ ⊥ := by
  intro h
  have h' : Ideal.span {BSD_A1_discrElem c hc} = ⊥ := h
  rw [Ideal.span_singleton_eq_bot] at h'
  exact BSD_B1_discrElem_ne_zero c hc h'

/-- **B1 §0.3 — the different is nonzero.** The transported
discriminant element lies in the different (A3 §3c.7), and it is
nonzero in `𝓞 L`: its image in `L` is the discriminant transported
along the injective field map `K → L`. -/
theorem BSD_B1_differentIdeal_ne_bot (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K)) :
    differentIdeal (𝓞 K) (𝓞 L) ≠ ⊥ := by
  intro h
  have hmem := BSD_A3_discrElem_mem_different c hc hspan
  rw [h, Ideal.mem_bot] at hmem
  have hval : algebraMap (𝓞 L) L
        (algebraMap (𝓞 K) (𝓞 L) (BSD_A1_discrElem c hc)) =
      algebraMap K L (Algebra.discr K ⇑c) := by
    rw [← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
      IsScalarTower.algebraMap_apply (𝓞 K) K L,
      BSD_A1_algebraMap_discrElem]
  rw [hmem, map_zero] at hval
  have hdiscr : Algebra.discr K ⇑c = 0 :=
    (algebraMap K L).injective (by rw [map_zero]; exact hval.symm)
  exact Algebra.discr_not_zero_of_basis K c hdiscr

/-- **B1 §0.4 — the relative norm of the different is nonzero.**
`Ideal.relNorm` of an ideal is `⊥` iff the ideal is (the pin's
`Ideal.relNorm_eq_bot_iff`), and the different is nonzero by
§0.3. -/
theorem BSD_B1_relNorm_different_ne_bot (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K))
    [Module.Free (𝓞 K) (𝓞 L)] [Module.Finite (𝓞 K) (𝓞 L)] :
    Ideal.relNorm (𝓞 K) (differentIdeal (𝓞 K) (𝓞 L)) ≠ ⊥ :=
  fun h => BSD_B1_differentIdeal_ne_bot c hc hspan
    (Ideal.relNorm_eq_bot_iff.mp h)

/-- **B1 §1 — a nonzero factorisation exponent forces
maximality.** If `𝔭` occurs in the normalised factors of an ideal
of `𝓞 K`, then `𝔭` is irreducible as an ideal, hence prime
(unique factorisation), hence maximal (Dedekind: a nonzero prime
ideal is maximal). This is what lets §3 quantify over maximal
ideals only. -/
theorem BSD_B1_isMaximal_of_factorization_ne_zero {I : Ideal (𝓞 K)}
    {𝔭 : Ideal (𝓞 K)} [DecidableEq (Ideal (𝓞 K))]
    (h : factorization I 𝔭 ≠ 0) :
    𝔭.IsMaximal := by
  have hmem : 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors I := by
    have hpos : 0 < factorization I 𝔭 :=
      Nat.pos_of_ne_zero h
    rw [factorization_eq_count] at hpos
    exact Multiset.count_pos.mp hpos
  have hirr : Irreducible 𝔭 :=
    UniqueFactorizationMonoid.irreducible_of_normalized_factor 𝔭 hmem
  have hprime : Prime 𝔭 :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  have hne : 𝔭 ≠ ⊥ := by
    have h0 : 𝔭 ≠ 0 := hprime.ne_zero
    rwa [Ideal.zero_eq_bot] at h0
  exact (Ideal.isPrime_of_prime hprime).isMaximal hne

/-- **B1 §2 — the reverse inclusion, pointwise exponent form.**
For nonzero ideals in a Dedekind domain, containment is
divisibility (`Ideal.dvd_iff_le`), divisibility is containment
of normalised-factor multisets, and multiset containment is the
pointwise count inequality. -/
theorem BSD_B1_le_iff_factorization_le (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K))
    [Module.Free (𝓞 K) (𝓞 L)] [Module.Finite (𝓞 K) (𝓞 L)]
    [DecidableEq (Ideal (𝓞 K))] :
    BSD_A1_discrIdeal c hc ≤
        Ideal.relNorm (𝓞 K) (differentIdeal (𝓞 K) (𝓞 L)) ↔
      ∀ 𝔭 : Ideal (𝓞 K),
        factorization
            (Ideal.relNorm (𝓞 K) (differentIdeal (𝓞 K) (𝓞 L))) 𝔭 ≤
          factorization
            (BSD_A1_discrIdeal c hc) 𝔭 := by
  have hdiscr0 : BSD_A1_discrIdeal c hc ≠ 0 := by
    simpa only [Ideal.zero_eq_bot] using BSD_B1_discrIdeal_ne_bot c hc
  have hrel0 : Ideal.relNorm (𝓞 K) (differentIdeal (𝓞 K) (𝓞 L)) ≠ 0 := by
    simpa only [Ideal.zero_eq_bot] using
      BSD_B1_relNorm_different_ne_bot c hc hspan
  rw [← Ideal.dvd_iff_le,
    UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      hrel0 hdiscr0,
    Multiset.le_iff_count]
  refine forall_congr' fun 𝔭 => ?_
  simp only [factorization_eq_count]

/-- **B1 §3 — the reverse inclusion, prime-local form
(headline).** A3's missing inclusion holds iff the exponent
inequality holds at every maximal ideal of `𝓞 K`: at any other
ideal the relative norm's exponent is already `0` unless the
ideal is maximal (§1). -/
theorem BSD_B1_reverse_inclusion_iff (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K))
    [Module.Free (𝓞 K) (𝓞 L)] [Module.Finite (𝓞 K) (𝓞 L)]
    [DecidableEq (Ideal (𝓞 K))] :
    BSD_A1_discrIdeal c hc ≤
        Ideal.relNorm (𝓞 K) (differentIdeal (𝓞 K) (𝓞 L)) ↔
      ∀ 𝔭 : Ideal (𝓞 K), 𝔭.IsMaximal →
        factorization
            (Ideal.relNorm (𝓞 K) (differentIdeal (𝓞 K) (𝓞 L))) 𝔭 ≤
          factorization
            (BSD_A1_discrIdeal c hc) 𝔭 := by
  rw [BSD_B1_le_iff_factorization_le c hc hspan]
  constructor
  · intro h 𝔭 _
    exact h 𝔭
  · intro h 𝔭
    by_cases h0 : factorization
        (Ideal.relNorm (𝓞 K) (differentIdeal (𝓞 K) (𝓞 L))) 𝔭 = 0
    · rw [h0]
      exact Nat.zero_le _
    · exact h 𝔭 (BSD_B1_isMaximal_of_factorization_ne_zero h0)

/-- **B1 §4 — the prime-local norm identity at `𝔭`.** This is
the exact statement the B2/B3 bridges must establish, one maximal
ideal at a time: the exponent of `𝔭` in the relative norm of the
different equals the exponent of `𝔭` in the discriminant ideal.
B1 states it and proves the equivalence (§4 below); B1 does not
prove the identity itself. -/
def BSD_B1_primeLocalNormId (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    [Module.Free (𝓞 K) (𝓞 L)] [Module.Finite (𝓞 K) (𝓞 L)]
    [DecidableEq (Ideal (𝓞 K))]
    (𝔭 : Ideal (𝓞 K)) : Prop :=
  factorization
      (Ideal.relNorm (𝓞 K) (differentIdeal (𝓞 K) (𝓞 L))) 𝔭 =
    factorization (BSD_A1_discrIdeal c hc) 𝔭

/-- **B1 §4 — the (a) equality, prime-local form.** With A3's
proved inclusion `relNorm (different) ≤ discrIdeal`, the full
(a) equality holds iff the prime-local norm identity holds at
every maximal ideal of `𝓞 K`. This is the form A4's assembly
consumes: A4 is reduced, exactly, to the prime-local identity. -/
theorem BSD_B1_eq_iff_primeLocalNormId (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K))
    [Module.Free (𝓞 K) (𝓞 L)] [Module.Finite (𝓞 K) (𝓞 L)]
    [DecidableEq (Ideal (𝓞 K))] :
    BSD_A1_discrIdeal c hc =
        Ideal.relNorm (𝓞 K) (differentIdeal (𝓞 K) (𝓞 L)) ↔
      ∀ 𝔭 : Ideal (𝓞 K), 𝔭.IsMaximal →
        BSD_B1_primeLocalNormId c hc 𝔭 := by
  constructor
  · intro h 𝔭 _
    show factorization
        (Ideal.relNorm (𝓞 K) (differentIdeal (𝓞 K) (𝓞 L))) 𝔭 =
      factorization (BSD_A1_discrIdeal c hc) 𝔭
    rw [h]
  · intro h
    have hle : BSD_A1_discrIdeal c hc ≤
        Ideal.relNorm (𝓞 K) (differentIdeal (𝓞 K) (𝓞 L)) := by
      rw [BSD_B1_reverse_inclusion_iff c hc hspan]
      intro 𝔭 h𝔭
      exact le_of_eq (show factorization
          (Ideal.relNorm (𝓞 K) (differentIdeal (𝓞 K) (𝓞 L))) 𝔭 =
        factorization (BSD_A1_discrIdeal c hc) 𝔭
        from h 𝔭 h𝔭)
    exact le_antisymm hle (BSD_A3_relNorm_different_le c hc hspan)

end Towers.BSD
