import Towers.BSD.BSD_KolyvaginGrounding
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev

namespace Towers.BSD

open scoped NumberField Pointwise

/-- **CHEB brick 3c-0 — S-CYC: cyclic Frobenius realisation over `K43`.**

For every finite Galois extension `N / BSD_K43` and every
`τ ∈ Gal(N / BSD_K43)`, there exist a prime `𝔭` of `𝓞 BSD_K43` and a
prime `𝔓` of `𝓞 N` above it, unramified in `N`
(`𝔓.ramificationIdx (𝓞 BSD_K43) = 1`), and an odd `s ≥ 1` (here
`s = 1`) with `τ ^ s` in the decomposition group
`MulAction.stabilizer Gal(N / BSD_K43) 𝔓` of `𝔓`.

Derived from the vendored TauCeti Chebotarev density theorem
(`NumberField.Chebotarev.infinite_frobeniusPrimeSet`,
`TauCetiVendored/TauCeti/NumberTheory/Chebotarev/Density/Chebotarev.lean`,
Apache 2.0, Tau Ceti contributors; vendored in-tree 2026-12-24,
admitted as a citable input by David's ruling 2026-12-31). The
vendored tree is read-only; this wrapper is the only new code. -/
theorem BSD_CHEB_s_cyc {N : Type*} [Field N] [NumberField N] [Algebra BSD_K43 N]
    [IsGalois BSD_K43 N] (τ : N ≃ₐ[BSD_K43] N) :
    ∃ 𝔭 : Ideal (𝓞 BSD_K43), 𝔭.IsPrime ∧
      ∃ 𝔓 : Ideal (𝓞 N), 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧
        𝔓.ramificationIdx (𝓞 BSD_K43) = 1 ∧
        ∃ s : ℕ, Odd s ∧ τ ^ s ∈ MulAction.stabilizer (N ≃ₐ[BSD_K43] N) 𝔓 := by
  obtain ⟨𝔭, h𝔭⟩ := (NumberField.Chebotarev.infinite_frobeniusPrimeSet BSD_K43 N
    (ConjClasses.mk τ)).nonempty
  obtain ⟨Q, hQ⟩ :=
    NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk h𝔭
  have hprime : Q.1.IsPrime := Q.2.1
  have hlies : Q.1.LiesOver 𝔭.asIdeal := Q.2.2
  haveI : Q.1.IsPrime := hprime
  haveI : Q.1.LiesOver 𝔭.asIdeal := hlies
  have hun : Algebra.IsUnramifiedAt (𝓞 BSD_K43) Q.1 :=
    NumberField.Chebotarev.isUnramifiedAt_of_mem_frobeniusPrimeSet h𝔭 Q.1
  refine ⟨𝔭.asIdeal, 𝔭.isPrime, Q.1, hprime, hlies, ?_, 1, odd_one, ?_⟩
  · haveI : Algebra.IsUnramifiedAt (𝓞 BSD_K43) Q.1 := hun
    exact Ideal.ramificationIdx_eq_one Q.1 (𝓞 BSD_K43)
  · rw [pow_one]
    exact hQ.mem_stabilizer

end Towers.BSD
