import Mathlib.FieldTheory.KummerExtension

/-!
# BSD_CHEB_KummerChar — CHEB-3a-1: the Kummer character package, consumer form

Programme: CHEB (David's T-MEP FIRE CHEB PROGRAMME, 2026-12-31) —
S-CYC, Frobenius realisation in finite Galois extensions of K43
(SCOPE-CHEBOTAREV-RECORD-2026-12-31.md). Brick CHEB-3a is the
Kummer assembly on the critical path CHEB-0 → 3a → 3b → 3c → 3d;
this module is its first brick, 3a-1.

Content: the field-level Kummer theory of
`Mathlib/FieldTheory/KummerExtension.lean` (landed at the pin,
declarations at root namespace) assembled into the consumer forms
the crossing cites:

* (i) an abstract cyclic Galois extension `L/K` whose base
  contains the `n`-th roots of unity (`n = finrank K L`) is a
  splitting field of an irreducible `X^n − C a`;
* (ii) the Kummer character `Gal(L/K) ≃* rootsOfUnity n K` in
  that presentation;
* (iii) its action formula `χ(σ) • α = σ α` for EVERY root `α`
  of `X^n − C a` in `L`;
* (iv) the `ZMod n` index form, with the generator action;
* (v) the end-to-end form: the character lives on the Galois
  group of the abstract cyclic extension itself. This is the
  interface CHEB-3c's Kummer step consumes (cyclic extensions
  presented abstractly; Frobenius read off the character in
  3a-2/3c).

The prime-power form priced in the scope is (v) at
`n = finrank K L = p^k`; no separate statement is needed.
-/

namespace Towers.BSD

open Polynomial

/-- **CHEB-3a-1 (i).** A cyclic Galois extension `L/K` whose base
contains the `n`-th roots of unity, `n = finrank K L`, is a
splitting field of some irreducible `X^n − C a`. -/
theorem BSD_CHEB_cyclic_isSplittingField {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)]
    (hK : (primitiveRoots (Module.finrank K L) K).Nonempty) :
    ∃ a : K, Irreducible (X ^ (Module.finrank K L) - C a) ∧
      IsSplittingField K L (X ^ (Module.finrank K L) - C a) := by
  obtain ⟨α, ⟨a, ha⟩, hα⟩ := exists_root_adjoin_eq_top_of_isCyclic K L hK
  exact ⟨a, irreducible_X_pow_sub_C_of_root_adjoin_eq_top ha.symm hα,
    isSplittingField_X_pow_sub_C_of_root_adjoin_eq_top hK ha.symm hα⟩

/-- **CHEB-3a-1 (ii).** The Kummer character: for `L` a splitting
field of the irreducible `X^n − C a` over a base `K` containing
the `n`-th roots of unity, `Gal(L/K)` is isomorphic to the group
of `n`-th roots of unity in `K`. -/
noncomputable def BSD_CHEB_kummerEquiv {K : Type*} [Field K] {n : ℕ} {a : K}
    (hζ : (primitiveRoots n K).Nonempty) (H : Irreducible (X ^ n - C a))
    (L : Type*) [Field L] [Algebra K L] [IsSplittingField K L (X ^ n - C a)]
    [NeZero n] :
    Gal(L/K) ≃* rootsOfUnity n K :=
  autEquivRootsOfUnity hζ H L

/-- **CHEB-3a-1 (iii).** The Kummer character's action formula,
for every root `α` of `X^n − C a` in `L` (not only a chosen one):
`χ(σ) • α = σ α`. -/
theorem BSD_CHEB_kummerEquiv_smul {K : Type*} [Field K] {n : ℕ} {a : K}
    (hζ : (primitiveRoots n K).Nonempty) (H : Irreducible (X ^ n - C a))
    (L : Type*) [Field L] [Algebra K L] [IsSplittingField K L (X ^ n - C a)]
    [NeZero n] {α : L} (hα : α ^ n = algebraMap K L a) (σ : Gal(L/K)) :
    BSD_CHEB_kummerEquiv hζ H L σ • α = σ α :=
  autEquivRootsOfUnity_smul hζ H L hα σ

/-- **CHEB-3a-1 (iv).** The `ZMod n` index form of the Kummer
character, against a chosen primitive root `ζ`. -/
noncomputable def BSD_CHEB_kummerIndex {K : Type*} [Field K] {n : ℕ} {a : K}
    (H : Irreducible (X ^ n - C a))
    (L : Type*) [Field L] [Algebra K L] [IsSplittingField K L (X ^ n - C a)]
    [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    Gal(L/K) ≃* Multiplicative (ZMod n) :=
  autEquivZmod H L hζ

/-- **CHEB-3a-1 (iv′).** The generator action in index form: the
element of `Gal(L/K)` with index `m` sends every root `α` of
`X^n − C a` to `ζ^m • α`. -/
theorem BSD_CHEB_kummerIndex_symm_apply {K : Type*} [Field K] {n : ℕ} {a : K}
    (H : Irreducible (X ^ n - C a))
    (L : Type*) [Field L] [Algebra K L] [IsSplittingField K L (X ^ n - C a)]
    [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) {α : L}
    (hα : α ^ n = algebraMap K L a) (m : ℕ) :
    (BSD_CHEB_kummerIndex H L hζ).symm (Multiplicative.ofAdd (m : ZMod n)) α
      = ζ ^ m • α :=
  autEquivZmod_symm_apply_natCast H L hα hζ m

/-- **CHEB-3a-1 (v).** End-to-end: an abstract cyclic Galois
extension `L/K` whose base contains the `n`-th roots of unity
(`n = finrank K L`) carries, on its own Galois group, a Kummer
character `χ : Gal(L/K) ≃* rootsOfUnity n K` and a Kummer
generator value `a ∈ K` such that `χ(σ) • α = σ α` for every
root `α` of `X^n − C a` in `L`. The interface CHEB-3c cites. -/
theorem BSD_CHEB_kummer_of_cyclic {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)]
    (hK : (primitiveRoots (Module.finrank K L) K).Nonempty) :
    ∃ a : K, ∃ _ : Irreducible (X ^ (Module.finrank K L) - C a),
      ∃ _ : IsSplittingField K L (X ^ (Module.finrank K L) - C a),
      ∃ χ : Gal(L/K) ≃* rootsOfUnity (Module.finrank K L) K,
        ∀ (α : L), α ^ (Module.finrank K L) = algebraMap K L a →
          ∀ σ : Gal(L/K), χ σ • α = σ α := by
  obtain ⟨a, H, hsplit⟩ := BSD_CHEB_cyclic_isSplittingField hK
  have : NeZero (Module.finrank K L) := NeZero.of_pos Module.finrank_pos
  exact ⟨a, H, hsplit, BSD_CHEB_kummerEquiv hK H L,
    fun α hα σ => BSD_CHEB_kummerEquiv_smul hK H L hα σ⟩

end Towers.BSD
