import Mathlib
import Towers.BSD.BSD_HMW_BC_A1
import Towers.BSD.BSD_HMW_BC_A3
import Towers.BSD.BSD_HMW_BC_B5

/-!
# BSD_HMW_BC_A4 — (a) programme Stage A4: assembly of (a)

Programme fire: David's word 2026-12-13 21:50 PST (FIRE — A4:
ASSEMBLY OF (a)). Pin v4.12.0, build-head tree. This module is
banked in the programme's bank first and landed byte-identical;
no landed file is edited by it.

## What A4 is

The assembly brick staged in `BC-PROGRAMME-SCOPING-2026-12-11.md`
(16df2993…), §(a) stage A4: "The frozen statement of (a) exactly
as above, plus the numeric corollary. Depends on A1–A3.
Statement drift is a STOP, not an edit."

(a)'s frozen statement (scoping §(a), line 54):

`Ideal.span {discrElem c} = Ideal.relNorm (𝓞 K) (differentIdeal (𝓞 K) (𝓞 L))`

— in the landed package: `BSD_A1_discrIdeal c hc =
Ideal.relNorm (𝓞 K) (differentIdeal (𝓞 K) (𝓞 L))`, where
`BSD_A1_discrIdeal c hc` is A1's definition
`Ideal.span {BSD_A1_discrElem c hc}`.

## The road the assembly consumes

A3 (§3, `BSD_A3_relNorm_different_le`) proves one inclusion,
`relNorm (different) ≤ discrIdeal`. The reverse inclusion is
not A3 content: it is the content of the (b) programme — B1's
prime-local reformulation, the trace-dual lattice index
identity (the local-index brick,
`BSD_LI_absNorm_differentIdeal`), and B5 §2 (`BSD_B5_eq`),
where the equality itself is proved by the absNorm-equality
divisibility argument: A3's inclusion gives
`discrIdeal ∣ relNorm (different)`; multiplicativity of
`absNorm` and the index identity force the complementary
factor's `absNorm` to be `1`, hence the factor is `⊤`. This
module performs no proof of its own: §1 states (a)'s frozen
statement in the landed package form and discharges it by
consuming `BSD_B5_eq` verbatim; §2 states it in the scoping's
literal span form; §3 names the reverse inclusion; §4 is the
numeric corollary — the `absNorm` of the relative norm of the
different, evaluated on the discriminant side by B5 §1
(`BSD_B5_absNorm_relNorm_different`) and A3 §3b
(`BSD_A3_absNorm_discrIdeal`).

## Caveats (printed, not absorbed)

(i) INSTANCE-BINDER CAVEAT (standing since L1): the localised
`𝓞 K → 𝓞 L` package is supplied in this file by the same three
local instances A3 carries
(`BSD_A2_isScalarTower_ringOfIntegers`,
`BSD_A2_noZeroSMulDivisors_ringOfIntegers`,
`BSD_A2_isIntegralClosure_ringOfIntegers`, registered as local
instances below, copied from A3/B1/B5); L3's A3-basis package
still owes the corresponding discharge at the assembly level.
This module does not discharge it and does not claim to.
(ii) BUDGET: this module carries no budget-only `set_option`
lines: every proof below is a single landed term consumed
verbatim, and all elaborate inside the default budgets at the
pin. The budget disclosures of the bricks this module consumes
(T2, L1, L2, LocalIndex, B5) stand on their own records and are
not dropped by being consumed here.

With §1 landed, (a) is CLOSED: the discriminant ideal of an
integral basis is the relative norm of the different. (c), (d)
and H3 do not start here; each is a separate fire.
PORT NOTE (Route 1 S6, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim.
Repairs: (1) `Basis` -> `Module.Basis` in binder types and
lemma names (Basis moved into the Module namespace at this
pin). No statement changed. Original header above carried
verbatim.
-/

namespace Towers.BSD

open scoped NumberField Classical

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] BSD_A2_isScalarTower_ringOfIntegers
attribute [local instance] BSD_A2_noZeroSMulDivisors_ringOfIntegers
attribute [local instance] BSD_A2_isIntegralClosure_ringOfIntegers

/-- **A4 §1 — (a)'s frozen statement, landed package form
(headline).** The discriminant ideal of the integral basis `c`
is the relative norm of the different. Assembly: B5 §2
(`BSD_B5_eq`), consumed verbatim — the equality proved there
by the absNorm-equality divisibility argument from A3's
inclusion and the local-index identity. -/
theorem BSD_A4_a_statement (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K))
    [Module.Free (𝓞 K) (𝓞 L)] [Module.Finite (𝓞 K) (𝓞 L)] :
    BSD_A1_discrIdeal c hc =
      Ideal.relNorm (𝓞 K) (differentIdeal (𝓞 K) (𝓞 L)) :=
  BSD_B5_eq c hc hspan

/-- **A4 §2 — (a)'s frozen statement, the scoping's literal
span form.** `BSD_A1_discrIdeal c hc` is by A1's definition
`Ideal.span {BSD_A1_discrElem c hc}`; the same landed term
discharges this form. -/
theorem BSD_A4_span_discrElem (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K))
    [Module.Free (𝓞 K) (𝓞 L)] [Module.Finite (𝓞 K) (𝓞 L)] :
    Ideal.span {BSD_A1_discrElem c hc} =
      Ideal.relNorm (𝓞 K) (differentIdeal (𝓞 K) (𝓞 L)) :=
  BSD_B5_eq c hc hspan

/-- **A4 §3 — the reverse inclusion, named.** The half of (a)
that is not A3's: `discrIdeal ≤ relNorm (different)`, read off
the §1 equality. (A3's §3 is the other half,
`BSD_A3_relNorm_different_le`.) -/
theorem BSD_A4_discrIdeal_le_relNorm_different (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K))
    [Module.Free (𝓞 K) (𝓞 L)] [Module.Finite (𝓞 K) (𝓞 L)] :
    BSD_A1_discrIdeal c hc ≤
      Ideal.relNorm (𝓞 K) (differentIdeal (𝓞 K) (𝓞 L)) :=
  le_of_eq (BSD_B5_eq c hc hspan)

/-- **A4 §4 — the numeric corollary.** The absolute norm of
the relative norm of the different, evaluated on the
discriminant side: B5 §1 rewrites it to the `absNorm` of the
discriminant ideal, and A3 §3b evaluates that as the absolute
value of the norm of the discriminant. -/
theorem BSD_A4_absNorm_relNorm_different (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K))
    [Module.Free (𝓞 K) (𝓞 L)] [Module.Finite (𝓞 K) (𝓞 L)] :
    (Ideal.absNorm
        (Ideal.relNorm (𝓞 K) (differentIdeal (𝓞 K) (𝓞 L))) : ℚ) =
      |Algebra.norm ℚ (Algebra.discr K ⇑c)| := by
  rw [BSD_B5_absNorm_relNorm_different c hc hspan]
  exact BSD_A3_absNorm_discrIdeal c hc

end Towers.BSD
