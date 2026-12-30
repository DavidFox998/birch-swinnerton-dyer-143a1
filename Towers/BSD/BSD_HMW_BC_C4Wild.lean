import Mathlib
import Towers.BSD.BSD_HMW_BC_C3
import Towers.BSD.BSD_HMW_BC_TAIL5

/-!
# BSD_HMW_BC_C4Wild — C4-wild: the wild case of (c) (LANDED, 2026-12-17)

**Status: LANDED at the C4-wild re-fire (David's word 2026-12-17
00:38 PST).** This module is the gated draft
(c4wild/BSD_HMW_BC_C4Wild_DRAFT.lean, 21706bb3…, a bank artifact,
byte-untouched) with its single hypothesis (TAIL) DISCHARGED by
the landed `BSD_TAIL_inequality` (TAIL-5, module
BSD_HMW_BC_TAIL5.lean 0f54163c…, landed at 22f7fd8d…). The claim
on landing is exactly: **the wild case of (c) stands.** (c) as a
programme item completes at C5's assembly (tame + wild), which
waits for David's separate word.

## The frozen target (AD scoping, verbatim form)

For `𝔓 | 𝔭` as in (b), with
`e = Ideal.ramificationIdx' 𝔭 𝔓` and
`s` the exponent of `𝔓` in the factorisation of the ideal
`(e : 𝓞 L)` (classically `s = e · v_𝔭(e)`): the exponent of `𝔓`
in `differentIdeal (𝓞 K) (𝓞 L)` is at most `(e − 1) + s`.
C4-tame landed the tame case (the equality `= e − 1` when the
residue characteristic does not divide `e`); this module lands
the wild case; C5 joins them.

## Contents

§1 `BSD_C4W_bound_of_tail` — the draft's reduction, verbatim:
the frozen bound follows from C3's landed Hilbert formula plus
C2d's (L7) cardinal `|G₀| = e`, splitting the Hilbert sum at
`i = 0`, GIVEN the wild-tail inequality (TAIL)
`∑ i ∈ Finset.Ico 1 N, (Nat.card ↥(Gᵢ) − 1) ≤ s`.

§2 `BSD_C4W_bound` — the headline: the same statement with the
hypothesis removed, (TAIL) supplied by `BSD_TAIL_inequality`.
(TAIL) itself was NOT derivable from (L7)/(L8) alone (the stop
record's abstract-filtration argument stands); it was proved by
the (TAIL) sub-programme (TAIL-1..TAIL-5 + the Route 4 repair
R4-1..R4-5): the p-power jump estimate (TAIL-3) and the
central-σ inertia-chain induction (Route 4), split back out of
`BSD_TAIL_bound` via C3 + (L7).

## Caveats carried forward (printed, not absorbed)

* The instance-binder caveat from L1/T4/B4 stands: L3 still
  owes the A3-basis localised algebra package. This module does
  not consume it.
* Budget: no `set_option` lines are used in this module.
* `attribute [local instance] Ideal.Quotient.field` is
  installed below (B4/C2d/C3 precedent, disclosed here), as are
  A2's three ring-of-integers plumbing instances (A2/B4/C1
  precedent).
PORT NOTE (Route 1 S14, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim
except the pin's renamed-definition name form (same content,
C4Tame/R45 precedent). Repair: `Ideal.ramificationIdx
(algebraMap (𝓞 K) (𝓞 L)) 𝔭 𝔓` -> `Ideal.ramificationIdx' 𝔭 𝔓`
(7 sites: 6 in code, statements included, and the
frozen-target summary in this header). No other repairs
were needed.
-/

namespace Towers.BSD

open scoped NumberField nonZeroDivisors Pointwise Classical

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L] [IsGalois K L]
variable {𝔭 : Ideal (𝓞 K)} [𝔭.IsMaximal] {𝔓 : Ideal (𝓞 L)} [𝔓.IsPrime]

-- Disclosure (B4/C2d/C3 precedent): at this pin
-- `Ideal.Quotient.field` is not a global instance; installed
-- here as a local instance only.
attribute [local instance] Ideal.Quotient.field

-- Disclosure (A2/B4/C1 precedent): A2's ring-of-integers
-- plumbing theorems, installed as local instances of this
-- file only, so that the AKLB packages over intermediate
-- fields synthesise (same three lines as C3).
attribute [local instance] BSD_A2_isScalarTower_ringOfIntegers
attribute [local instance] BSD_A2_noZeroSMulDivisors_ringOfIntegers
attribute [local instance] BSD_A2_isIntegralClosure_ringOfIntegers

/-- **C4-wild §1 — the reduction (the draft's §1, verbatim).**
The frozen (c) bound in the form H3 consumes, GIVEN the
wild-tail inequality (TAIL) as a hypothesis: the Hilbert sum
of C3 splits at `i = 0` into `|G₀| − 1 = e − 1` (C2d's (L7))
and the tail, and (TAIL) bounds the tail by `s`, the exponent
of `𝔓` in `(e : 𝓞 L)`. -/
theorem BSD_C4W_bound_of_tail (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    {N : ℕ} (hN : BSD_C2_ramificationGroup (K := K) 𝔓 N = ⊥)
    (hTAIL : ∑ i ∈ Finset.Ico 1 N,
        (Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 i) - 1)
      ≤ factorization (Ideal.span
          {(Ideal.ramificationIdx' 𝔭 𝔓 : 𝓞 L)}) 𝔓) :
    factorization (differentIdeal (𝓞 K) (𝓞 L)) 𝔓
      ≤ (Ideal.ramificationIdx' 𝔭 𝔓 - 1)
        + factorization (Ideal.span
            {(Ideal.ramificationIdx' 𝔭 𝔓 : 𝓞 L)}) 𝔓 := by
  classical
  rw [BSD_C3_hilbert_different_formula h𝔭0 h𝔓0 h𝔓𝔭 hN]
  rcases Nat.eq_zero_or_pos N with hN0 | hN0
  · subst hN0; simp
  · have hsplit := Finset.sum_range_add_sum_Ico
      (fun i => Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 i) - 1) hN0
    rw [← hsplit, Finset.sum_range_one]
    have h0 : Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0)
        = Ideal.ramificationIdx' 𝔭 𝔓 :=
      BSD_C2_card_ramificationGroup_zero h𝔭0 h𝔓0 h𝔓𝔭
    rw [h0]
    exact Nat.add_le_add_left hTAIL _

/-- **C4-wild §2 — the wild case of (c), headline.** The frozen
bound with (TAIL) discharged: `BSD_TAIL_inequality` (TAIL-5)
supplies exactly the hypothesis §1 names, in the draft's own
form. No hypothesis remains. -/
theorem BSD_C4W_bound (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    {N : ℕ} (hN : BSD_C2_ramificationGroup (K := K) 𝔓 N = ⊥) :
    factorization (differentIdeal (𝓞 K) (𝓞 L)) 𝔓
      ≤ (Ideal.ramificationIdx' 𝔭 𝔓 - 1)
        + factorization (Ideal.span
            {(Ideal.ramificationIdx' 𝔭 𝔓 : 𝓞 L)}) 𝔓 :=
  BSD_C4W_bound_of_tail h𝔭0 h𝔓0 h𝔓𝔭 hN
    (BSD_TAIL_inequality h𝔭0 h𝔓0 h𝔓𝔭 hN)

end Towers.BSD
