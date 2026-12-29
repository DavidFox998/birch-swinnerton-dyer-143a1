import Mathlib
import Towers.BSD.BSD_KolyvaginGrounding
import Towers.BSD.BSD_HMW_CN43
import Towers.BSD.BSD_HMW_BC_A2

/-!
# BSD_HMW_BC_D — (d): relative integral basis of `𝓞 L` over `𝓞 BSD_K43`

Programme fire: David's word 2026-12-13 22:57 PST (FIRE — (d):
RELATIVE INTEGRAL BASIS, on the staged brief
`FIRE-D-RELATIVE-INTEGRAL-BASIS-STAGED-2026-12-13.md`). Pin
v4.12.0, build-head tree. This module is banked in the
programme's bank first and landed byte-identical; no landed file
is edited by it.

## What (d) is

Brick (d) of the (a)–(d) scoping
(`AD-SCOPING-2026-12-11.md`, brick (d)), whose frozen statement
is: for the house base `K = BSD_K43` and every intermediate
field `L` of `BSD_KbarQ` with `K ⊆ L`, `FiniteDimensional K L`:
there exists a finite index type `κ` and a
`Basis κ (𝓞 K) (𝓞 L)`.

The statement is carried in the programme's house tower form —
the `Algebra` / `IsScalarTower` / `FiniteDimensional` instance
arguments every landed brick of this programme uses (the
scoping's own house-objects paragraph states the towers this
way, specialised to the house base where a brick forces it;
only (d) forces it) — with `K` specialised to `BSD_K43`. §3 is
the headline in that form; §4 states it for an actual
`IntermediateField ℚ BSD_KbarQ` carrying that tower structure.

## The road

(d)'s only named blocker in the scoping was
`IsPrincipalIdealRing (𝓞 BSD_K43)` — class number 1 of
ℚ(√−43). That input is landed in-tree: CN43's
`BSD_CN43_isPrincipalIdealRing` and its instance registration
(`BSD_HMW_CN43.lean`) are consumed here, not re-proved. (The
tree's ℚ(√−143) class-number results are a different field and
are nowhere cited in this file.)

On that input the route is the scoping's: `𝓞 L` is finite over
`𝓞 BSD_K43` (§1: the pin's Dedekind integral-closure theorem
`IsIntegralClosure.isNoetherian`, converted by
`isNoetherian_def`), torsion-free over it (A2's landed
`BSD_A2_noZeroSMulDivisors_ringOfIntegers`, instantiated at the
house base), hence free over the PID, and the basis is
extracted by the pin's `Module.basisOfFiniteTypeTorsionFree'`
(§2–§3). Measured at the pin: the companion instance
`Module.free_of_finite_type_torsion_free'` does not fire by
typeclass search for this pair (its def does), so §2 extracts
the basis and reads freeness off it via `Module.Free.of_basis`
— same pin content, no new theory. Separability of the field
tower, which the Noetherian theorem consumes, is the pin's
`Algebra.IsSeparable.of_integral` over `IsIntegral.of_finite`
— characteristic zero, no choice.

## Caveats (printed, not absorbed)

(i) INSTANCE-BINDER CAVEAT (standing since L1): the three AKLB
instances for the pair `𝓞 BSD_K43 ⊆ 𝓞 L ⊆ L` —
`IsScalarTower (𝓞 BSD_K43) (𝓞 L) L`,
`NoZeroSMulDivisors (𝓞 BSD_K43) (𝓞 L)`,
`IsIntegralClosure (𝓞 L) (𝓞 BSD_K43) L` — are not global
instances at the pin. This file supplies them LOCALLY, for its
own consumption only, by instantiating A2's landed theorems at
the house base — the same discipline A2/A3/B5 used, no wider.
L3's A3-basis package is NOT supplied by this file and is still
owed; the caveat stands.

(ii) BUDGET: one budget-only `set_option` line —
`set_option synthInstance.maxHeartbeats 400000 in` before §4 —
disclosed here and in the landing record under the T2
precedent. At the default budget the typeclass synthesis for
the intermediate field's `NumberField` structure (the
finite-dimensionality tower through `BSD_K43`) times out;
measured on a probe at the pin. No other `set_option` occurs.

## What (d) is not

It is not H3: (c) (the different-exponent bound) is still open,
and H3 re-fires only when (a)–(d) all stand, on David's
separate word. No finiteness of any Selmer group or of any H¹
is claimed anywhere in this programme until Hermite + class
group + units + the engine have all gated. Route 3 (re-scoping
H3) is held by David's ruling and is not used here. No `axiom`,
no `opaque`, no `sorry`, no `native_decide` in this file.

BSD: OPEN (Clay). Classical trio. No Clay claim.

PORT NOTE (Route 1 S1, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim.
Repairs: (1) `Basis` -> `Module.Basis` in the two headline
statements (`BSD_D_exists_basis`,
`BSD_D_exists_basis_intermediateField`) — Basis moved into the
Module namespace at this pin. No other change. Original header
above carried verbatim.
-/

namespace Towers.BSD

open scoped NumberField

variable {L : Type*} [Field L] [NumberField L] [Algebra BSD_K43 L]
  [IsScalarTower ℚ BSD_K43 L] [FiniteDimensional BSD_K43 L]

/-! ### §1. Finiteness of `𝓞 L` over `𝓞 BSD_K43` -/

/-- **(d), step 1 — finiteness.** `𝓞 L` is a finite
`𝓞 BSD_K43`-module: the integral closure of the integrally
closed Noetherian ring `𝓞 BSD_K43` in the finite separable
extension `L` is Noetherian over it (the pin's
`IsIntegralClosure.isNoetherian`), and Noetherian is finite.
The three AKLB instances the pin does not carry for
`𝓞 BSD_K43 ⊆ 𝓞 L ⊆ L` are supplied locally from A2's landed
theorems; separability is the pin's char-zero
`Algebra.IsSeparable.of_integral`. -/
theorem BSD_D_moduleFinite : Module.Finite (𝓞 BSD_K43) (𝓞 L) := by
  haveI : Algebra.IsIntegral BSD_K43 L :=
    ⟨fun x => IsIntegral.of_finite BSD_K43 x⟩
  haveI : Algebra.IsSeparable BSD_K43 L :=
    Algebra.IsSeparable.of_integral (F := BSD_K43) (K := L)
  haveI : IsScalarTower (𝓞 BSD_K43) (𝓞 L) L :=
    BSD_A2_isScalarTower_ringOfIntegers
  haveI : IsIntegralClosure (𝓞 L) (𝓞 BSD_K43) L :=
    BSD_A2_isIntegralClosure_ringOfIntegers
  haveI : IsNoetherian (𝓞 BSD_K43) (𝓞 L) :=
    IsIntegralClosure.isNoetherian (𝓞 BSD_K43) BSD_K43 L (𝓞 L)
  exact ⟨isNoetherian_def.mp inferInstance ⊤⟩

/-! ### §2. Freeness over the PID `𝓞 BSD_K43` -/

/-- **(d), step 2 — freeness.** `𝓞 L` is a free
`𝓞 BSD_K43`-module: finite (§1) and torsion-free (A2's landed
`BSD_A2_noZeroSMulDivisors_ringOfIntegers` at the house base)
over the principal ideal ring `𝓞 BSD_K43` (CN43's landed
instance), via the pin's `Module.basisOfFiniteTypeTorsionFree'`
— the basis extracted first, freeness read off it by
`Module.Free.of_basis`. -/
theorem BSD_D_moduleFree : Module.Free (𝓞 BSD_K43) (𝓞 L) := by
  haveI : Module.Finite (𝓞 BSD_K43) (𝓞 L) := BSD_D_moduleFinite
  haveI : NoZeroSMulDivisors (𝓞 BSD_K43) (𝓞 L) :=
    BSD_A2_noZeroSMulDivisors_ringOfIntegers
  obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := 𝓞 BSD_K43) (M := 𝓞 L)
  exact Module.Free.of_basis b

/-! ### §3. The headline: (d)'s frozen statement -/

/-- **(d) — RELATIVE INTEGRAL BASIS (frozen statement).** For
the house base `K = BSD_K43` and every `L` above it with
`FiniteDimensional BSD_K43 L`: there exists a finite index
type `κ` and a `Basis κ (𝓞 BSD_K43) (𝓞 L)`. The basis is the
pin's `Module.basisOfFiniteTypeTorsionFree'` on `Fin n`,
standing on §1's finiteness and A2's torsion-freeness over
CN43's principal ideal ring. -/
theorem BSD_D_exists_basis :
    ∃ (κ : Type) (_ : Fintype κ), Nonempty (Module.Basis κ (𝓞 BSD_K43) (𝓞 L)) := by
  haveI : Module.Finite (𝓞 BSD_K43) (𝓞 L) := BSD_D_moduleFinite
  haveI : NoZeroSMulDivisors (𝓞 BSD_K43) (𝓞 L) :=
    BSD_A2_noZeroSMulDivisors_ringOfIntegers
  obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := 𝓞 BSD_K43) (M := 𝓞 L)
  exact ⟨Fin n, inferInstance, ⟨b⟩⟩

/-! ### §4. The intermediate-field form -/

set_option synthInstance.maxHeartbeats 400000 in
/-- **(d), intermediate-field form.** The frozen statement for
an actual intermediate field `F` of the house ambient
`BSD_KbarQ = AlgebraicClosure ℚ` carrying the tower structure
over `BSD_K43` (the formal content of `BSD_K43 ⊆ F`), with
`FiniteDimensional BSD_K43 F`: a finite integral basis of
`𝓞 F` over `𝓞 BSD_K43` exists. The `NumberField F` structure
is H1's extraction pattern (`NumberField.mk` on the
finite-dimensionality tower through `BSD_K43`). The
`set_option` above this declaration is budget-only and is
disclosed in the header (caveat (ii)). -/
theorem BSD_D_exists_basis_intermediateField (F : IntermediateField ℚ BSD_KbarQ)
    [Algebra BSD_K43 F] [IsScalarTower ℚ BSD_K43 F] [FiniteDimensional BSD_K43 F] :
    ∃ (κ : Type) (_ : Fintype κ), Nonempty (Module.Basis κ (𝓞 BSD_K43) (𝓞 F)) := by
  haveI : NumberField F :=
    @NumberField.mk _ _ inferInstance (FiniteDimensional.trans ℚ BSD_K43 F)
  exact BSD_D_exists_basis (L := F)

end Towers.BSD
