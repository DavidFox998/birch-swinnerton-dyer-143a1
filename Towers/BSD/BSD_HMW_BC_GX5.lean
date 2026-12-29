import Mathlib
import Towers.BSD.BSD_HMW_BC_GX4

/-!
# BSD_HMW_BC_GX5 — good-x construction, brick GX-5 of 5:
# the (α) assembly

Fired by David's word 2026-12-15 21:06 PST. Contents are
exactly the frozen GX-5 deliverable of
`GOODX-SCOPING-2026-12-15.md` §4: (α) itself,

    `factorization (differentIdeal (𝓞 K) (𝓞 ↥F₀)) 𝔓₀F = 0`,

over the inertia fixed field
`F₀ := BSD_C2Gen_fixedField (BSD_C2_ramificationGroup 𝔓 0)`
and the prime
`𝔓₀F := 𝔓.comap (algebraMap (𝓞 ↥F₀) (𝓞 L))` below `𝔓`.

Assembly: the (α-split) — the pin's
`conductor_mul_differentIdeal` (Different.lean:524,
basis-free) — writes, for any `x : 𝓞 ↥F₀` carrying
clause (1) of GX-3's existential,

    `conductor (𝓞 K) x * differentIdeal (𝓞 K) (𝓞 ↥F₀)
      = Ideal.span {f′(x)}`.

Factorising at `𝔓₀F`, B4 §2.4
(`BSD_B4_factorization_span_singleton_eq_zero`) kills
the right side by clause (3) of the good `x`; a sum of
two naturals is zero only if both summands vanish.
GX-4 §1.3 read this computation for the conductor
summand (C3α-2's (a)); §1 here reads the same split for
the different summand. §2 feeds GX-3's constructed good
`x` (`BSD_GX3_good_x`, clauses (1) and (3)) to §1, so
(α) stands with no element hypotheses.

(α) STANDS with this landing; the good-x construction
(GX-1 … GX-5) is COMPLETE. No (b-weak) is carried here
(it rides the C3α-2 re-fire). No C3-level claim is
made: C3 re-fires on David's separate word.

PIN: build-head tree, Lean / Mathlib **v4.12.0**.

## Caveats carried forward (printed, not absorbed)

* The instance-binder caveat from L1/T4/B4 stands: L3
  still owes the A3-basis localised algebra package.
  This module does not consume it; the localised algebra
  packages it needs over the intermediate field are
  supplied locally from A2's landed plumbing (the local
  instance lines after the namespace opening), as in
  GX-1/GX-2/GX-3/GX-4.
* Budget `set_option` lines: disclosed at their sites if
  any are needed (T2 precedent); they raise only
  elaboration budgets, no statement is altered.

PORT NOTE (Route 1 S11, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim.
Repairs: NONE — the file compiles at the new pin as extracted.
Original header above carried verbatim.
-/

set_option linter.style.longLine false

open scoped NumberField nonZeroDivisors Pointwise Classical

namespace Towers.BSD

-- Disclosure (B4/C2d precedent): at this pin
-- `Ideal.Quotient.field` is not a global instance; installed
-- here as a local instance only.
attribute [local instance] Ideal.Quotient.field

-- Disclosure (A2/B4/C1 precedent): A2's ring-of-integers
-- plumbing theorems, installed as local instances of this
-- file only, so that the AKLB packages over intermediate
-- fields synthesise.
attribute [local instance] BSD_A2_isScalarTower_ringOfIntegers
attribute [local instance] BSD_A2_noZeroSMulDivisors_ringOfIntegers
attribute [local instance] BSD_A2_isIntegralClosure_ringOfIntegers

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L] [IsGalois K L]
variable {𝔭 : Ideal (𝓞 K)} [𝔭.IsMaximal] {𝔓 : Ideal (𝓞 L)} [𝔓.IsPrime]

/-! ### §1. The different exponent at `𝔓₀F` vanishes -/

/-- **GX-5 §1 — the different summand of the (α-split).**
For `x : 𝓞 ↥F₀` carrying clauses (1) and (3) of GX-3's
existential, `factorization (differentIdeal (𝓞 K)
(𝓞 ↥F₀)) 𝔓₀F = 0`: the (α-split) at `𝔓₀F` reads
`factorization (span {f′(x)}) 𝔓₀F = factorization
(conductor) 𝔓₀F + factorization (different) 𝔓₀F`;
B4 §2.4 kills the left side by clause (3), and a sum of
naturals is zero only if both summands are. This is
GX-4 §1.3's computation read for the other summand. -/
theorem BSD_GX5_different_factorization_eq_zero
    [NumberField ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))]
    (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    {x : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))}
    (hx1 : Algebra.adjoin K
      {algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
        ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) x} = ⊤)
    (hx3 : Polynomial.aeval x (Polynomial.derivative (minpoly (𝓞 K) x)) ∉
      𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
        (𝓞 L))) :
    factorization (differentIdeal (𝓞 K)
        (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))))
      (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
        (𝓞 L))) = 0 := by
  have hprime : (𝔓.comap
      (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
        (𝓞 L))).IsPrime :=
    Ideal.IsPrime.comap _
  have hP0 : 𝔓.comap
      (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
        (𝓞 L)) ≠ ⊥ :=
    BSD_C3Alpha1_inertiaPrime_ne_bot h𝔭0 h𝔓𝔭
  have hsplit := conductor_mul_differentIdeal (𝓞 K) K
    ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) x hx1
  have hcond : conductor (𝓞 K) x ≠ ⊥ := BSD_GX4_conductor_ne_bot hx1
  have hdiff : differentIdeal (𝓞 K)
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) ≠ ⊥ := by
    intro h
    rw [h, Ideal.mul_bot] at hsplit
    exact BSD_GX4_aeval_derivative_ne_zero (Ideal.span_singleton_eq_bot.mp hsplit.symm)
  have hmul : factorization (conductor (𝓞 K) x * differentIdeal (𝓞 K)
        (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))))
      (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
        (𝓞 L)))
      = factorization (conductor (𝓞 K) x)
          (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
            (𝓞 L)))
        + factorization (differentIdeal (𝓞 K)
            (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))))
          (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
            (𝓞 L))) := by
    rw [factorization_mul
      (show conductor (𝓞 K) x ≠ 0 by
        simpa only [Ideal.zero_eq_bot] using hcond)
      (show differentIdeal (𝓞 K)
          (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) ≠ 0 by
        simpa only [Ideal.zero_eq_bot] using hdiff),
      Finsupp.add_apply]
  rw [hsplit, BSD_B4_factorization_span_singleton_eq_zero hprime hP0 hx3] at hmul
  omega

/-! ### §2. (α) -/

/-- **GX-5 §2 — (α).** `factorization (differentIdeal
(𝓞 K) (𝓞 ↥F₀)) 𝔓₀F = 0`, with no element hypotheses:
GX-3's constructed good `x` carries clauses (1) and (3)
of the existential, and §1 applies to it. The unramified
half of C3's Hilbert formula: the different of the
inertia-fixed subextension has exponent zero at the
prime below `𝔓`. -/
theorem BSD_GX5_alpha
    [NumberField ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))]
    (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) :
    factorization (differentIdeal (𝓞 K)
        (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))))
      (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
        (𝓞 L))) = 0 := by
  obtain ⟨x, hx1, -, hx3⟩ := BSD_GX3_good_x h𝔭0 h𝔓0 h𝔓𝔭
  exact BSD_GX5_different_factorization_eq_zero h𝔭0 h𝔓0 h𝔓𝔭 hx1 hx3

end Towers.BSD
