/-
CHEB-3d — the crossing assembly: the frozen Frobenius-realisation
statement `BSD_Cheb_SCYC` (CHEB programme; scope:
SCOPE-CHEB3D-RECORD-2026-12-31 §1, §3; total band 250–600).

The crossing's output, frozen: S-CYC over an intermediate field
`N` of `BSD_Kbar43`, universal `τ`, unramified stabilizer
conclusion, with the finite-avoidance clause `𝔭 ∉ T` folded in.
Once `BSD_Cheb_SCYC` lands with this exact signature the form is
FROZEN: β1 fires, β2 cites it; any later change is a
programme-level re-scope (scope §1, freeze semantics).

Inputs, both landed and verified first-hand at build time:
* (I2) brick 3c-0, `BSD_CHEB_s_cyc`
  (`Towers/BSD/BSD_CHEB_SCyc.lean`, commit 3030d5c): S-CYC over an
  abstract finite Galois `N / BSD_K43`, derived from the vendored
  TauCeti Chebotarev density theorem
  (`NumberField.Chebotarev.infinite_frobeniusPrimeSet`,
  TauCetiVendored, Apache 2.0, Tau Ceti contributors; vendored
  in-tree 2026-12-24, admitted as a citable input by David's
  ruling 2026-12-31). The vendored tree is read-only.
* (I1) CHEB-0 (Lane 2, commits dd42d4d, 71dac13): the
  decomposition-group package and the model identification. The
  model's finite-level Galois action on `𝓞 ↥N` is
  `BSD_galActionIntegers` (B2, `IsIntegralClosure.MulSemiringAction`
  via `galRestrict`); brick 3d-1 below is the transport between
  that action and Mathlib's generic action on `𝓞 ↥N`, in which
  (I2)'s conclusion is stated.

Bricks: 3d-2 avoidance upgrade (§1 below, abstract form);
3d-1 presentation transport (§2); 3d-3 freeze + assembly (§3).
-/

import Towers.BSD.BSD_CHEB_SCyc
import Towers.BSD.BSD_ChebModelIdent

open scoped NumberField Pointwise

namespace Towers.BSD

/-- **Brick 3d-2 — the avoidance upgrade, abstract form.**
3c-0's S-CYC (`BSD_CHEB_s_cyc`) with the Frobenius prime chosen
outside any prescribed finite set `T` of primes of `𝓞 BSD_K43`,
and the odd power recorded with its bound `1 ≤ s` (witness
`s = 1`). The avoidance is free from the vendored infinitude:
the Frobenius prime set at the class `mk τ` is infinite, its
image under `HeightOneSpectrum.asIdeal` is infinite
(`asIdeal_injective`), and an infinite set of ideals is not
covered by a finite `T`. The rest is 3c-0's derivation verbatim
at the chosen prime. -/
theorem BSD_Cheb_s_cyc_avoid {N : Type*} [Field N] [NumberField N] [Algebra BSD_K43 N]
    [IsGalois BSD_K43 N] (τ : N ≃ₐ[BSD_K43] N)
    (T : Finset (Ideal (𝓞 BSD_K43))) :
    ∃ 𝔭 : Ideal (𝓞 BSD_K43), 𝔭.IsPrime ∧ 𝔭 ∉ T ∧
      ∃ 𝔓 : Ideal (𝓞 N), 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧
        𝔓.ramificationIdx (𝓞 BSD_K43) = 1 ∧
        ∃ s : ℕ, Odd s ∧ 1 ≤ s ∧
          τ ^ s ∈ MulAction.stabilizer (N ≃ₐ[BSD_K43] N) 𝔓 := by
  have hinf := NumberField.Chebotarev.infinite_frobeniusPrimeSet BSD_K43 N
    (ConjClasses.mk τ)
  have himg : (IsDedekindDomain.HeightOneSpectrum.asIdeal ''
      NumberField.Chebotarev.frobeniusPrimeSet BSD_K43 N
        (ConjClasses.mk τ)).Infinite :=
    hinf.image IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.injOn
  obtain ⟨𝔭, ⟨x, hx, rfl⟩, h𝔭T⟩ := himg.exists_notMem_finset T
  obtain ⟨Q, hQ⟩ :=
    NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hx
  have hprime : Q.1.IsPrime := Q.2.1
  have hlies : Q.1.LiesOver x.asIdeal := Q.2.2
  haveI : Q.1.IsPrime := hprime
  haveI : Q.1.LiesOver x.asIdeal := hlies
  have hun : Algebra.IsUnramifiedAt (𝓞 BSD_K43) Q.1 :=
    NumberField.Chebotarev.isUnramifiedAt_of_mem_frobeniusPrimeSet hx Q.1
  refine ⟨x.asIdeal, x.isPrime, h𝔭T, Q.1, hprime, hlies, ?_, 1, odd_one, le_refl 1, ?_⟩
  · haveI : Algebra.IsUnramifiedAt (𝓞 BSD_K43) Q.1 := hun
    exact Ideal.ramificationIdx_eq_one Q.1 (𝓞 BSD_K43)
  · rw [pow_one]
    exact hQ.mem_stabilizer

/-- **Brick 3d-1 — presentation transport.** Stabilizer membership
for `Gal(↥N/BSD_K43)` on `𝓞 ↥N` transports from Mathlib's generic
action to the model's action.

The two actions are genuinely different instances. Mathlib's
generic action on `𝓞 ↥N` (`NumberField.RingOfIntegers.
instMulSemiringAction`, the `integralClosure ℤ ↥N` subtype action)
is the one in which (I2)'s conclusion — and hence
`BSD_Cheb_s_cyc_avoid`'s — is stated; the model's action is
`BSD_galActionIntegers` (B2: `IsIntegralClosure.MulSemiringAction`
along `galRestrict`), the one the model's finite-level language
(and so the frozen statement of §3) is stated in. The hypothesis
`h` is therefore written with the generic instance named
explicitly; the conclusion takes the ambient (model) instance.

Proof: both pointwise ideal actions are `Ideal.map` of the
respective `MulSemiringAction.toRingHom` (`Ideal.pointwise_smul_def`,
an `rfl`-lemma, so `h` is accepted in map form by defeq, and the
goal changes to map form by `show`). The two ring homs agree:
on elements of `𝓞 ↥N` both coerce to the automorphism itself on
`↥N` — the model side by `BSD_gal_smul_coe`, the generic side by
definition of the subtype action (the final `rfl`). -/
theorem BSD_Cheb_stabilizer_transport
    (N : IntermediateField BSD_K43 BSD_Kbar43)
    [FiniteDimensional BSD_K43 N] [IsGalois BSD_K43 N]
    (σ : Gal(↥N/BSD_K43)) (𝔓 : Ideal (𝓞 ↥N))
    (h : σ ∈ @MulAction.stabilizer Gal(↥N/BSD_K43) (Ideal (𝓞 ↥N)) _
      (@DistribMulAction.toMulAction Gal(↥N/BSD_K43) (Ideal (𝓞 ↥N)) _ _
        (@Ideal.pointwiseDistribMulAction Gal(↥N/BSD_K43) (𝓞 ↥N) _ _
          (@NumberField.RingOfIntegers.instMulSemiringAction ↥N _
            Gal(↥N/BSD_K43) _ _))) 𝔓) :
    σ ∈ MulAction.stabilizer Gal(↥N/BSD_K43) 𝔓 := by
  have hmap : 𝔓.map (@MulSemiringAction.toRingHom Gal(↥N/BSD_K43) _ (𝓞 ↥N) _
      (@NumberField.RingOfIntegers.instMulSemiringAction ↥N _
        Gal(↥N/BSD_K43) _ _) σ) = 𝔓 := h
  show 𝔓.map (MulSemiringAction.toRingHom _ _ σ) = 𝔓
  rw [← hmap]
  congr 1
  ext y
  rw [MulSemiringAction.toRingHom_apply, BSD_gal_smul_coe,
    MulSemiringAction.toRingHom_apply]
  rfl

/-- **Brick 3d-3 — the frozen assembly: `BSD_Cheb_SCYC`.**

S-CYC over an intermediate field `N` of `BSD_Kbar43`, universal
`τ`, unramified stabilizer conclusion, finite-avoidance clause
`𝔭 ∉ T` folded in — the exact statement of
SCOPE-CHEB3D-RECORD-2026-12-31 §1. Assembled from brick 3d-2 at
`↥N` (avoidance form of 3c-0) with the stabilizer membership
transported to the model's action by brick 3d-1.

**Freeze.** With this signature landed, the form is frozen:
β1 fires on it, β2 cites it; any later change to the statement
is a programme-level re-scope, not an edit. -/
theorem BSD_Cheb_SCYC
    (N : IntermediateField BSD_K43 BSD_Kbar43)
    [FiniteDimensional BSD_K43 N] [IsGalois BSD_K43 N]
    (τ : Gal(N/BSD_K43))
    (T : Finset (Ideal (NumberField.RingOfIntegers BSD_K43))) :
    ∃ (𝔭 : Ideal (NumberField.RingOfIntegers BSD_K43))
      (𝔓 : Ideal (NumberField.RingOfIntegers N)),
      𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧ 𝔭 ∉ T ∧
      Ideal.ramificationIdx 𝔓
        (NumberField.RingOfIntegers BSD_K43) = 1 ∧
      ∃ s : ℕ, Odd s ∧ 1 ≤ s ∧
        τ ^ s ∈ MulAction.stabilizer Gal(N/BSD_K43) 𝔓 := by
  obtain ⟨𝔭, -, h𝔭T, 𝔓, h𝔓, hlies, hram, s, hs, hs1, hstab⟩ :=
    BSD_Cheb_s_cyc_avoid (N := ↥N) τ T
  exact ⟨𝔭, 𝔓, h𝔓, hlies, h𝔭T, hram, s, hs, hs1,
    BSD_Cheb_stabilizer_transport N (τ ^ s) 𝔓 hstab⟩

/-- **Brick 3d-3, second half — the plain S-CYC corollary.**
`BSD_Cheb_SCYC` at `T = ∅`: the scope-§1 S-CYC shape over an
intermediate field of `BSD_Kbar43`, with no avoidance clause.
(The plain form over an abstract field is 3c-0's landed
`BSD_CHEB_s_cyc` itself; no duplicate is made.) -/
theorem BSD_Cheb_SCYC_plain
    (N : IntermediateField BSD_K43 BSD_Kbar43)
    [FiniteDimensional BSD_K43 N] [IsGalois BSD_K43 N]
    (τ : Gal(N/BSD_K43)) :
    ∃ (𝔭 : Ideal (NumberField.RingOfIntegers BSD_K43))
      (𝔓 : Ideal (NumberField.RingOfIntegers N)),
      𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧
      Ideal.ramificationIdx 𝔓
        (NumberField.RingOfIntegers BSD_K43) = 1 ∧
      ∃ s : ℕ, Odd s ∧ 1 ≤ s ∧
        τ ^ s ∈ MulAction.stabilizer Gal(N/BSD_K43) 𝔓 := by
  obtain ⟨𝔭, 𝔓, h𝔓, hlies, -, hram, s, hs, hs1, hstab⟩ := BSD_Cheb_SCYC N τ ∅
  exact ⟨𝔭, 𝔓, h𝔓, hlies, hram, s, hs, hs1, hstab⟩

end Towers.BSD
