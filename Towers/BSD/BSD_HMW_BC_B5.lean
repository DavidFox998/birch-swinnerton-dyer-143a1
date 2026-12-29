import Mathlib
import Towers.BSD.BSD_HMW_BC_B1
import Towers.BSD.BSD_HMW_BC_B4
import Towers.BSD.BSD_HMW_BC_L2
import Towers.BSD.BSD_HMW_BC_LocalIndex

/-!
# BSD_HMW_BC_B5 — (b) programme Stage B5: assembly of (b)

Programme fire: David's word 2026-12-13 18:38 PST (RE-FIRE — B5:
ASSEMBLY OF (b); the first B5 fire of 2026-12-13 05:08 PST stopped
on the one numeric input stated by no landed brick, banked as
`b5/STOPPED-B5-RECORD-2026-12-13.md`, f8a88ca3…). Pin v4.12.0,
build-head tree. This module is banked in the programme's bank
first and landed byte-identical; no landed file is edited by it.

## What B5 is

The assembly brick staged in `BC-PROGRAMME-SCOPING-2026-12-11.md`
(16df2993…), §(b) stage B5: "The frozen local statement, plus the
consumed corollary through (a). Depends on B1, B4, and (a) for
the corollary only." Its first fire stopped because the assembly
reduced — mechanically, via B1 §4 and A3's proved inclusion — to
one numeric input stated by no landed brick: the trace-dual
lattice index identity
`Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L)) =
Ideal.absNorm (BSD_A1_discrIdeal c hc)`. That input has since
landed as the local-index brick
(`BSD_LI_absNorm_differentIdeal`, module
`Towers.BSD.BSD_HMW_BC_LocalIndex`, 607fe67a…), so the assembly
is now mechanical, and this module performs it, consuming only
landed content:

* (§1) the `absNorm` equality for the pair: L2's comparison
  (`BSD_L2_absNorm_relNorm`) rewrites
  `absNorm (relNorm (different))` to `absNorm (different)`, and
  the local-index identity closes it against
  `absNorm (discrIdeal)`.
* (§2) the (a) equality itself, by the `absNorm`-equality
  divisibility argument the stopped record names: A3's inclusion
  `relNorm (different) ≤ discrIdeal` gives
  `discrIdeal ∣ relNorm (different)`, say
  `relNorm (different) = discrIdeal * C`; multiplicativity of
  `absNorm` and §1 force `absNorm C = 1`, hence `C = ⊤`
  (`Ideal.absNorm_eq_one_iff`), hence equality. This is the
  equality A4's assembly consumes (through B1 §4's form, §3).
* (§3) the headline: B1's prime-local norm identity
  `BSD_B1_primeLocalNormId c hc 𝔭` at every maximal `𝔭`, via
  B1 §4 (`BSD_B1_eq_iff_primeLocalNormId`) applied to §2. The
  identity is proved by the assembly; no contraposition is used
  anywhere in §§1–3.
* (§4) (b)'s frozen statement, in the scoping's form: for a
  prime `𝔓 ≠ ⊥` of `𝓞 L` above `𝔭`, if
  `differentIdeal (𝓞 K) (𝓞 L) ≤ 𝔓` then
  `Ideal.ramificationIdx' 𝔭 𝔓 ≥ 2`.
  Proof: the index is nonzero at a prime above `𝔭`
  (`IsDedekindDomain.ramificationIdx_ne_zero`, via T1's
  `BSD_T1_map_ne_bot`), and it is not `1`, by B4 §8.2
  (`BSD_B4_not_le_different_of_ramificationIdx_eq_one`)
  against the hypothesis. Like every brick it consumes, §4 is
  stated under the integral-basis package `(c, hc, hspan)`.
* (§5) the consumed corollary through (a), in the H3-facing
  exponent form the scoping names: if the ramification index at
  every `𝔓` above a maximal `𝔭 ≠ ⊥` is `1`, then
  `factorization (relNorm (different)) 𝔭 = 0` (§5a: T4's
  expansion `BSD_T4_relNorm_factorization`, every summand
  killed by B4's factorisation corollary), and therefore, by
  the §3 identity, `factorization (discrIdeal) 𝔭 = 0` (§5b) —
  `𝔭 ∤` discriminant ideal.

## Caveats (printed, not absorbed)

(i) INSTANCE-BINDER CAVEAT (standing since L1): the localised
`𝓞 K → 𝓞 L` package is supplied in this file by the same three
local instances A3 carries (`BSD_A2_isScalarTower_ringOfIntegers`,
`BSD_A2_noZeroSMulDivisors_ringOfIntegers`,
`BSD_A2_isIntegralClosure_ringOfIntegers`, registered as local
instances below, copied from A3/B1); L3's A3-basis package still
owes the corresponding discharge at the assembly level. This
module does not discharge it and does not claim to.
(ii) BUDGET: this module carries exactly one budget-only
`set_option` line, disclosed here and in the landing record
under the T2 precedent: `set_option
synthInstance.maxHeartbeats 400000 in` immediately before the
§2.0 lemma `BSD_B5_absNorm_mul`. The generic `map_mul` for the
bundled `Ideal.absNorm` hom does not terminate at the default
20000-heartbeat typeclass-synthesis budget in this context
(measured: the search through the ring-of-integers instance
graph times out at the default and completes at 400000); the
line raises only that synthesis budget for that one lemma and
changes no statement and no tactic. The budget disclosures of
the bricks this module consumes (T2, L1, L2, LocalIndex) stand
on their own records and are not dropped by being consumed
here.

With §3 landed, (b) is CLOSED: the prime-local identity stands
proved, and with it (b)'s frozen statement (§4) and its consumed
corollary (§5). A4 — the assembly of (a) — does not start here;
it is a separate fire.
PORT NOTE (Route 1 S6, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim
(the `ramificationIdx'` form in statements is the pin's renamed
form of the same definition, matching the landed B4/L1/T4
precedent). Repairs: (1) `Basis` -> `Module.Basis` (6 sites,
binder types and lemma names; Basis moved into the Module
namespace at this pin); (2) `ramificationIdx` ->
`ramificationIdx'` throughout, including
`IsDedekindDomain.ramificationIdx_ne_zero` ->
`IsDedekindDomain.ramificationIdx'_ne_zero`; (3)
`BSD_T1_primesAbove 𝔭` -> `BSD_T1_primesAbove (K := K)
(L := L) 𝔭` at the two §5 hypothesis sites (the pin's
elaboration leaves `L` undetermined from `𝔭` alone there;
the ascription is the landed B4 §4 form, same finset, same
statement). No statement changed. Original header above
carried verbatim.
-/

namespace Towers.BSD

open scoped NumberField Classical

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] BSD_A2_isScalarTower_ringOfIntegers
attribute [local instance] BSD_A2_noZeroSMulDivisors_ringOfIntegers
attribute [local instance] BSD_A2_isIntegralClosure_ringOfIntegers

/-- **B5 §1 — the `absNorm` equality for the pair.** L2's
comparison rewrites the `absNorm` of the relative norm of the
different to the `absNorm` of the different itself; the
local-index identity (the input B5's first fire stopped on,
since landed) closes it against the `absNorm` of the
discriminant ideal. -/
theorem BSD_B5_absNorm_relNorm_different (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K))
    [Module.Free (𝓞 K) (𝓞 L)] [Module.Finite (𝓞 K) (𝓞 L)] :
    Ideal.absNorm
        (Ideal.relNorm (𝓞 K) (differentIdeal (𝓞 K) (𝓞 L))) =
      Ideal.absNorm (BSD_A1_discrIdeal c hc) := by
  rw [BSD_L2_absNorm_relNorm]
  exact BSD_LI_absNorm_differentIdeal c hc hspan

set_option synthInstance.maxHeartbeats 400000 in
/-- **B5 §2.0 — multiplicativity of `absNorm`, in term form.**
The bundled hom `Ideal.absNorm` applied through the generic
`map_mul`; the scoped budget line is budget-only (see the
header's caveat (ii)). -/
theorem BSD_B5_absNorm_mul (I J : Ideal (𝓞 K)) :
    Ideal.absNorm (I * J) = Ideal.absNorm I * Ideal.absNorm J :=
  map_mul Ideal.absNorm _ _

/-- **B5 §2 — the (a) equality, by the `absNorm`-equality
divisibility argument.** A3's inclusion gives
`discrIdeal ∣ relNorm (different)`; the complementary factor
has `absNorm 1` by §1 and multiplicativity, hence is `⊤`. -/
theorem BSD_B5_eq (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K))
    [Module.Free (𝓞 K) (𝓞 L)] [Module.Finite (𝓞 K) (𝓞 L)] :
    BSD_A1_discrIdeal c hc =
      Ideal.relNorm (𝓞 K) (differentIdeal (𝓞 K) (𝓞 L)) := by
  have hle : Ideal.relNorm (𝓞 K) (differentIdeal (𝓞 K) (𝓞 L)) ≤
      BSD_A1_discrIdeal c hc :=
    BSD_A3_relNorm_different_le c hc hspan
  have hJ0 : BSD_A1_discrIdeal c hc ≠ ⊥ :=
    BSD_B1_discrIdeal_ne_bot c hc
  obtain ⟨C, hC⟩ := Ideal.dvd_iff_le.mpr hle
  have habs : Ideal.absNorm
        (Ideal.relNorm (𝓞 K) (differentIdeal (𝓞 K) (𝓞 L))) =
      Ideal.absNorm (BSD_A1_discrIdeal c hc) :=
    BSD_B5_absNorm_relNorm_different c hc hspan
  have hmul : Ideal.absNorm (BSD_A1_discrIdeal c hc * C) =
      Ideal.absNorm (BSD_A1_discrIdeal c hc) * Ideal.absNorm C :=
    BSD_B5_absNorm_mul _ _
  rw [hC, hmul] at habs
  have hJ0' : Ideal.absNorm (BSD_A1_discrIdeal c hc) ≠ 0 :=
    fun h => hJ0 (Ideal.absNorm_eq_zero_iff.mp h)
  have hC1 : Ideal.absNorm C = 1 := by
    have h2 : Ideal.absNorm (BSD_A1_discrIdeal c hc) * Ideal.absNorm C =
        Ideal.absNorm (BSD_A1_discrIdeal c hc) * 1 := by
      rw [mul_one]; exact habs
    exact Nat.mul_left_cancel (Nat.pos_of_ne_zero hJ0') h2
  have hCtop : C = ⊤ := Ideal.absNorm_eq_one_iff.mp hC1
  rw [hCtop, Ideal.mul_top] at hC
  exact hC.symm

/-- **B5 §3 — the prime-local norm identity (headline).** At
every maximal ideal `𝔭` of `𝓞 K`, the exponent of `𝔭` in the
relative norm of the different equals the exponent of `𝔭` in
the discriminant ideal — B1's `BSD_B1_primeLocalNormId`,
proved here by the assembly through B1 §4 from §2. -/
theorem BSD_B5_primeLocalNormId (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K))
    [Module.Free (𝓞 K) (𝓞 L)] [Module.Finite (𝓞 K) (𝓞 L)]
    (𝔭 : Ideal (𝓞 K)) (h𝔭 : 𝔭.IsMaximal) :
    BSD_B1_primeLocalNormId c hc 𝔭 :=
  (BSD_B1_eq_iff_primeLocalNormId c hc hspan).mp
    (BSD_B5_eq c hc hspan) 𝔭 h𝔭

/-- **B5 §4 — (b)'s frozen statement.** For a prime `𝔓 ≠ ⊥` of
`𝓞 L` above `𝔭`, if `𝔓` divides the different then the
ramification index of `𝔓` over `𝔭` is at least `2`: the index
is nonzero at a prime above `𝔭`, and B4 §8.2 excludes `1`
under the hypothesis. -/
theorem BSD_B5_b_statement (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K))
    [Module.Free (𝓞 K) (𝓞 L)] [Module.Finite (𝓞 K) (𝓞 L)]
    {𝔭 : Ideal (𝓞 K)} {𝔓 : Ideal (𝓞 L)}
    (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓c : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    (h : differentIdeal (𝓞 K) (𝓞 L) ≤ 𝔓) :
    2 ≤ Ideal.ramificationIdx' 𝔭 𝔓 := by
  have h𝔭0 : 𝔭 ≠ ⊥ := by
    rw [← h𝔓c]; exact BSD_L1_comap_ne_bot h𝔓0
  have h𝔭prime : 𝔭.IsPrime := by
    rw [← h𝔓c]; exact h𝔓.comap _
  have h𝔭max : 𝔭.IsMaximal := h𝔭prime.isMaximal h𝔭0
  haveI : 𝔭.IsMaximal := h𝔭max
  have hmap : 𝔭.map (algebraMap (𝓞 K) (𝓞 L)) ≠ ⊥ :=
    BSD_T1_map_ne_bot h𝔭0
  have hle : 𝔭.map (algebraMap (𝓞 K) (𝓞 L)) ≤ 𝔓 := by
    rw [← h𝔓c]; exact Ideal.map_comap_le
  have he0 : Ideal.ramificationIdx' 𝔭 𝔓 ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero hmap h𝔓 hle
  have he1 : Ideal.ramificationIdx' 𝔭 𝔓 ≠ 1 := by
    intro he
    exact BSD_B4_not_le_different_of_ramificationIdx_eq_one
      c hc hspan 𝔭 h𝔭0 h𝔓 h𝔓0 h𝔓c he h
  omega

/-- **B5 §5a — the consumed corollary, relative-norm side.**
If the ramification index at every prime above the maximal
`𝔭 ≠ ⊥` is `1`, then `𝔭` does not divide the relative norm of
the different: T4's expansion of the exponent is a sum over the
primes above `𝔭`, and B4's factorisation corollary kills every
summand. -/
theorem BSD_B5_factorization_relNorm_different_eq_zero (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K))
    [Module.Free (𝓞 K) (𝓞 L)] [Module.Finite (𝓞 K) (𝓞 L)]
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal] (h𝔭0 : 𝔭 ≠ ⊥)
    (h : ∀ 𝔓 ∈ BSD_T1_primesAbove (K := K) (L := L) 𝔭,
      Ideal.ramificationIdx' 𝔭 𝔓 = 1) :
    factorization
        (Ideal.relNorm (𝓞 K) (differentIdeal (𝓞 K) (𝓞 L))) 𝔭 = 0 := by
  rw [BSD_T4_relNorm_factorization c hc hspan
    (differentIdeal (𝓞 K) (𝓞 L)) 𝔭 h𝔭0]
  apply Finset.sum_eq_zero
  intro 𝔓 h𝔓mem
  obtain ⟨h𝔓, h𝔓0, h𝔓c⟩ :=
    (BSD_T1_mem_primesAbove inferInstance h𝔭0).mp h𝔓mem
  rw [BSD_B4_factorization_different_eq_zero_of_ramificationIdx_eq_one
    c hc hspan 𝔭 h𝔭0 h𝔓 h𝔓0 h𝔓c (h 𝔓 h𝔓mem), mul_zero]

/-- **B5 §5b — the consumed corollary through (a), H3-facing
form.** Under the same hypothesis, `𝔭` does not divide the
discriminant ideal either: its exponent at `𝔭` equals the
relative norm's exponent (§3), which is `0` (§5a). -/
theorem BSD_B5_factorization_discrIdeal_eq_zero (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K))
    [Module.Free (𝓞 K) (𝓞 L)] [Module.Finite (𝓞 K) (𝓞 L)]
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal] (h𝔭0 : 𝔭 ≠ ⊥)
    (h : ∀ 𝔓 ∈ BSD_T1_primesAbove (K := K) (L := L) 𝔭,
      Ideal.ramificationIdx' 𝔭 𝔓 = 1) :
    factorization (BSD_A1_discrIdeal c hc) 𝔭 = 0 := by
  have hid := BSD_B5_primeLocalNormId c hc hspan 𝔭 inferInstance
  have h1 := BSD_B5_factorization_relNorm_different_eq_zero
    c hc hspan 𝔭 h𝔭0 h
  exact hid.symm.trans h1

end Towers.BSD
