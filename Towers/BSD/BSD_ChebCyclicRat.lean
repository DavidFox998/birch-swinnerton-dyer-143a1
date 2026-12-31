/-
CHEB-2 (ℚ-side bricks, Lane 2 of the CHEB programme): cyclic
realisation over ℚ. Every element `τ` of the Galois group of a
Galois intermediate field `C` of a cyclotomic extension `K/ℚ` is
the Frobenius at some prime of `C` unramified over ℚ: there is a
prime ideal `𝔓` of `𝓞 C` over a rational prime `p ∤ n` with
`𝔓.ramificationIdx ℤ = 1` and `τ ∈ stabilizer Gal(C/ℚ) 𝔓`.

Proof: lift `τ` to `σ₀ ∈ Gal(K/ℚ)`; Dirichlet
(`DirichletsTheorem.Nat.forall_exists_prime_gt_and_eq_mod`) gives a
prime `p > n` in the residue class of `galEquivZMod σ₀` mod `n`;
CHEB-1 at any prime `P` of `𝓞 K` over `p` then forces
`σ₀ ∈ stabilizer Gal(K/ℚ) P`; CHEB-0 §B transports the
membership to the contraction `𝔓 = P.comap (roiMap C)`, and the
unramifiedness descends from `P` by
`IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd` and
`Ideal.ramificationIdx_below_dvd`.

Stated for every Galois intermediate field `C` (the proof gives
this; the priced cyclic case is the special case where `C/ℚ` is
cyclic). This is the ℚ-side model of the crossing's Frobenius
realisation over `K43`.
-/
import Towers.BSD.BSD_ChebCyclotomicFrob
import Towers.BSD.BSD_ChebDecompGroup
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

open NumberField IntermediateField
open scoped Pointwise

namespace Towers.BSD

/-- CHEB-2: Frobenius realisation over ℚ at a Galois intermediate
field of a cyclotomic extension. -/
theorem BSD_Cheb_cyclic_frobenius_realisation
    (n : ℕ) [NeZero n] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {n} ℚ K]
    (C : IntermediateField ℚ K) [IsGalois ℚ ↥C]
    (τ : Gal(↥C/ℚ)) :
    ∃ (p : ℕ) (𝔓 : Ideal (𝓞 ↥C)), p.Prime ∧
      𝔓.LiesOver (Ideal.span {(p : ℤ)}) ∧ 𝔓.ramificationIdx ℤ = 1 ∧
      τ ∈ MulAction.stabilizer Gal(↥C/ℚ) 𝔓 := by
  classical
  haveI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
  obtain ⟨σ₀, hσ₀⟩ := AlgEquiv.restrictNormalHom_surjective K τ
  obtain ⟨p, hpn, hpprime, hpeq⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod
      (a := ((IsCyclotomicExtension.Rat.galEquivZMod n K σ₀ :
        (ZMod n)ˣ) : ZMod n)) (Units.isUnit _) n
  haveI : Fact p.Prime := ⟨hpprime⟩
  have hndvd : ¬ p ∣ n := by
    intro h
    have hle := Nat.le_of_dvd (NeZero.pos n) h
    omega
  have hn : p.Coprime n := (Nat.Prime.coprime_iff_not_dvd hpprime).mpr hndvd
  have hspanprime : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsPrime := by
    rw [Ideal.span_singleton_prime (by exact_mod_cast hpprime.ne_zero),
      Int.prime_iff_natAbs_prime]
    simpa using hpprime
  obtain ⟨P, hPprime, hPunder⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
      (R := ℤ) (S := 𝓞 K) (Ideal.span {(p : ℤ)}) (by
        intro x hx
        rw [RingHom.mem_ker] at hx
        have hx0 : x = 0 := FaithfulSMul.algebraMap_injective ℤ (𝓞 K)
          (by simpa using hx)
        rw [hx0]
        exact Ideal.zero_mem _)
  haveI : P.LiesOver (Ideal.span {(p : ℤ)}) := ⟨hPunder.symm⟩
  haveI : P.IsMaximal := hPprime.isMaximal
    (Ideal.ne_bot_of_liesOver_of_ne_bot
      (show (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ from
        Ideal.span_singleton_eq_bot.not.mpr
          (show (p : ℤ) ≠ 0 by exact_mod_cast hpprime.ne_zero)) P)
  obtain ⟨σ, hσstab, hσeq⟩ := BSD_Cheb_cyclotomic_frobenius_mem n K p P hn
  have hσσ : σ = σ₀ := by
    apply MulEquiv.injective (IsCyclotomicExtension.Rat.galEquivZMod n K)
    rw [hσeq]
    apply Units.ext
    rw [ZMod.coe_unitOfCoprime]
    exact hpeq
  subst hσσ
  refine ⟨p, P.comap (BSD_Cheb_roiMap ℚ K C), hpprime, ?_, ?_, ?_⟩
  · constructor
    show (Ideal.span {(p : ℤ)}) =
      (P.comap (BSD_Cheb_roiMap ℚ K C)).under ℤ
    rw [Ideal.under_def, Ideal.comap_comap]
    have hcomp : (BSD_Cheb_roiMap ℚ K C).comp (algebraMap ℤ (𝓞 ↥C)) =
        algebraMap ℤ (𝓞 K) :=
      Subsingleton.elim _ _
    rw [hcomp]
    exact hPunder.symm
  · have hP1 : P.ramificationIdx ℤ = 1 :=
      IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p K P hndvd
    letI : Algebra (𝓞 ↥C) (𝓞 K) := (BSD_Cheb_roiMap ℚ K C).toAlgebra
    have hroi_inj : Function.Injective (BSD_Cheb_roiMap ℚ K C) := by
      intro x y h
      have h2 : ((x : ↥C) : K) = ((y : ↥C) : K) := by
        have h3 := congrArg (fun z : 𝓞 K => (z : K)) h
        rwa [BSD_Cheb_roiMap_apply_coe, BSD_Cheb_roiMap_apply_coe] at h3
      exact Subtype.ext (FaithfulSMul.algebraMap_injective ↥C K h2)
    haveI : FaithfulSMul (𝓞 ↥C) (𝓞 K) := by
      refine ⟨fun {x y} h => ?_⟩
      have h1 := h (1 : 𝓞 K)
      rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_one] at h1
      exact hroi_inj h1
    haveI : P.LiesOver (P.comap (BSD_Cheb_roiMap ℚ K C)) := ⟨by
      rw [Ideal.under_def, RingHom.algebraMap_toAlgebra]⟩
    have hdvd : (P.comap (BSD_Cheb_roiMap ℚ K C)).ramificationIdx ℤ ∣
        P.ramificationIdx ℤ :=
      Ideal.ramificationIdx_below_dvd (R := ℤ) (S := 𝓞 ↥C) (T := 𝓞 K)
        (q := P.comap (BSD_Cheb_roiMap ℚ K C)) (r := P)
    rw [hP1] at hdvd
    exact Nat.dvd_one.mp hdvd
  · have hmap := BSD_Cheb_decompGroup_map_restrictNormal ℚ K C P
    rw [← hmap]
    exact Subgroup.mem_map.mpr ⟨σ, hσstab, hσ₀⟩

end Towers.BSD
