import Mathlib
import Towers.BSD.BSD_HMW_BC_A4
import Towers.BSD.BSD_HMW_BC_T4
import Towers.BSD.BSD_HMW_BC_C4Tame
import Towers.BSD.BSD_HMW_BC_C4Wild

/-!
# BSD_HMW_BC_C5 — C5: assembly of (c) — (c) CLOSED (2026-12-17)

**Status: LANDED at the C5 fire (David's word 2026-12-17 01:12
PST).** C5 is the assembly brick of the BC programme's (c)
(BC-PROGRAMME-SCOPING-2026-12-11.md): the frozen statement
exactly, tame and wild cases joined, plus the summed corollary
via (a) that H3 consumes. With this landing **(c) is CLOSED**,
and all four Hermite inputs (a), (b), (c), (d) stand. The H3
re-fire waits for David's separate word; the Route 3 re-scope
of H3 stays HELD (David's ruling 2026-12-11).

## The frozen target (AD scoping, verbatim form)

For `𝔓 | 𝔭` as in (b), with
`e = Ideal.ramificationIdx' 𝔭 𝔓` and
`s` the exponent of `𝔓` in the factorisation of the ideal
`(e : 𝓞 L)` (classically `s = e · v_𝔭(e)`): the exponent of
`𝔓` in `differentIdeal (𝓞 K) (𝓞 L)` is at most `(e − 1) + s`.

## Contents

§1 `BSD_C5_different_exponent_bound` — the frozen (c) itself,
in the form H3 consumes: C4-wild's landed bound
(`BSD_C4W_bound`, via C3's Hilbert formula, (L7), and the
(TAIL) sub-programme TAIL-1..5 + Route 4 R4-1..R4-5),
restated as the programme's (c).

§2 `BSD_C5_tame_factorization_differentIdeal` — the tame join:
under the residue-characteristic hypothesis, C4-tame's landed
equality (`BSD_C4Tame_factorization_differentIdeal`): the
exponent is exactly `e − 1`, the frozen bound with `s = 0`.

§3 `BSD_C5_factorization_discrIdeal_le` — the summed
corollary via (a): the `𝔭`-exponent of the relative
discriminant ideal `BSD_A1_discrIdeal c hc` is at most the
sum over `𝔓 | 𝔭` of `f(𝔓|𝔭) · ((e_𝔓 − 1) + s_𝔓)`.
Assembly: (a) (`BSD_A4_a_statement`) rewrites the
discriminant ideal as `relNorm` of the different; T4's prime
factorisation of `relNorm`
(`BSD_T4_relNorm_factorization`) splits the exponent over
the primes above `𝔭`; §1 bounds each prime's different
exponent, with the filtration-termination input supplied
per prime by C2c's (L5)
(`BSD_C2_exists_ramificationGroup_eq_bot`).

## Caveats carried forward (printed, not absorbed)

* The instance-binder caveat from L1/T4/B4 stands: L3 still
  owes the A3-basis localised algebra package. This module
  does not consume it.
* Budget: no `set_option` lines are used in this module.
* `attribute [local instance] Ideal.Quotient.field` is
  installed below (B4/C2d/C3 precedent, disclosed here), as
  are A2's three ring-of-integers plumbing instances
  (A2/B4/C1 precedent).
PORT NOTE (Route 1 S14, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim
except the pin's renamed-definition name forms in (1)–(3)
(same content, C4Tame/T4 precedent). Repairs: (1) `Basis κ K L`
-> `Module.Basis κ K L` (2 sites, statements included); (2)
`Ideal.ramificationIdx (algebraMap (𝓞 K) (𝓞 L)) 𝔭 𝔓` ->
`Ideal.ramificationIdx' 𝔭 𝔓` (7 sites: 6 in code, statements
included, and the frozen-target summary in this header); (3)
`Ideal.inertiaDeg (algebraMap (𝓞 K) (𝓞 L)) 𝔭 𝔓` ->
`Ideal.inertiaDeg' 𝔭 𝔓` (1 site, statement of §3 included).
No other repairs were needed.
-/

namespace Towers.BSD

open scoped NumberField nonZeroDivisors Pointwise Classical

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L] [IsGalois K L]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {𝔭 : Ideal (𝓞 K)} [𝔭.IsMaximal] {𝔓 : Ideal (𝓞 L)} [𝔓.IsPrime]

-- Disclosure (B4/C2d/C3 precedent): at this pin
-- `Ideal.Quotient.field` is not a global instance; installed
-- here as a local instance only.
attribute [local instance] Ideal.Quotient.field

-- Disclosure (A2/B4/C1 precedent): A2's ring-of-integers
-- plumbing theorems, installed as local instances of this
-- file only, so that the AKLB packages over intermediate
-- fields synthesise (same three lines as C3/C4Wild).
attribute [local instance] BSD_A2_isScalarTower_ringOfIntegers
attribute [local instance] BSD_A2_noZeroSMulDivisors_ringOfIntegers
attribute [local instance] BSD_A2_isIntegralClosure_ringOfIntegers

/-- **C5 §1 — (c), the frozen statement (headline).** The
different-exponent bound in the form H3 consumes, tame and
wild joined in a single statement: for `𝔓 | 𝔭`, the exponent
of `𝔓` in `differentIdeal (𝓞 K) (𝓞 L)` is at most
`(e − 1) + s`, where `e` is the ramification index and `s`
the exponent of `𝔓` in `(e : 𝓞 L)`. This is C4-wild's landed
`BSD_C4W_bound`, consumed verbatim: the Hilbert sum of C3
splits at `i = 0` into `e − 1` (C2d's (L7)) and the wild
tail, and the tail is bounded by `s` by the (TAIL)
sub-programme. No hypothesis remains beyond the
filtration-termination index `N`. -/
theorem BSD_C5_different_exponent_bound (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    {N : ℕ} (hN : BSD_C2_ramificationGroup (K := K) 𝔓 N = ⊥) :
    factorization (differentIdeal (𝓞 K) (𝓞 L)) 𝔓
      ≤ (Ideal.ramificationIdx' 𝔭 𝔓 - 1)
        + factorization (Ideal.span
            {(Ideal.ramificationIdx' 𝔭 𝔓 : 𝓞 L)}) 𝔓 :=
  BSD_C4W_bound h𝔭0 h𝔓0 h𝔓𝔭 hN

/-- **C5 §2 — the tame join.** At a tame prime `𝔓` above `𝔭`
(the residue characteristic `ringChar (𝓞 K ⧸ 𝔭)` does not
divide `e`), the exponent of `𝔓` in the different is exactly
`e − 1`: the frozen bound of §1 with `s = 0`, in its sharp
equality form. This is C4-tame's landed headline
(`BSD_C4Tame_factorization_differentIdeal`), consumed
verbatim under its integral-basis package. -/
theorem BSD_C5_tame_factorization_differentIdeal
    (c : Module.Basis κ K L) (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K))
    (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    (hTame : ¬ ringChar (𝓞 K ⧸ 𝔭) ∣
      Ideal.ramificationIdx' 𝔭 𝔓) :
    factorization (differentIdeal (𝓞 K) (𝓞 L)) 𝔓
      = Ideal.ramificationIdx' 𝔭 𝔓 - 1 :=
  BSD_C4Tame_factorization_differentIdeal c hc hspan 𝔭 h𝔭0
    inferInstance h𝔓0 h𝔓𝔭 hTame

/-- **C5 §3 — the summed corollary via (a).** The
`𝔭`-exponent of the relative discriminant ideal is at most
the sum, over the primes `𝔓` above `𝔭`, of the inertia
degree times the per-prime bound `(e_𝔓 − 1) + s_𝔓` of §1 —
the summed form in which H3's assembly consumes (c) (via
H2's factorisation, the exponent of `𝔭` in the relative
discriminant is bounded by data of `[L:K]` and `𝔭` alone).
Assembly: (a) rewrites the discriminant ideal as the
relative norm of the different; T4 splits the norm's
factorisation over the primes above `𝔭`; §1 bounds each
factor, the termination index at each prime supplied by
C2c's (L5). -/
theorem BSD_C5_factorization_discrIdeal_le
    (c : Module.Basis κ K L) (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K))
    [Module.Free (𝓞 K) (𝓞 L)] [Module.Finite (𝓞 K) (𝓞 L)]
    (h𝔭0 : 𝔭 ≠ ⊥) :
    factorization (BSD_A1_discrIdeal c hc) 𝔭
      ≤ ∑ 𝔓 ∈ BSD_T1_primesAbove 𝔭,
          Ideal.inertiaDeg' 𝔭 𝔓
            * ((Ideal.ramificationIdx' 𝔭 𝔓 - 1)
              + factorization (Ideal.span
                  {(Ideal.ramificationIdx' 𝔭 𝔓
                    : 𝓞 L)}) 𝔓) := by
  classical
  rw [BSD_A4_a_statement c hc hspan,
    BSD_T4_relNorm_factorization c hc hspan (differentIdeal (𝓞 K) (𝓞 L)) 𝔭 h𝔭0]
  apply Finset.sum_le_sum
  intro 𝔓 h𝔓mem
  have h𝔭max : 𝔭.IsMaximal := inferInstance
  obtain ⟨h𝔓prime, h𝔓0, h𝔓𝔭⟩ :=
    (BSD_T1_mem_primesAbove h𝔭max h𝔭0).mp h𝔓mem
  haveI := h𝔓prime
  obtain ⟨N, hN⟩ := BSD_C2_exists_ramificationGroup_eq_bot (K := K) 𝔓 h𝔓0
  exact Nat.mul_le_mul (le_refl _) (BSD_C4W_bound h𝔭0 h𝔓0 h𝔓𝔭 hN)

end Towers.BSD
