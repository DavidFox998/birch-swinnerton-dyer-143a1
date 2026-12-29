import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Towers.BSD.BSD_KolyvaginGrounding

/-!
# BSD_HMW_Hermite_H1 — hMW programme, Hermite stage, piece H1:
pin-form extraction of Hermite's theorem

Programme fire: David's word 2026-12-11 15:41 PST (Fire H1 of the
Hermite build-out H1 → H2 → H3), under the Hermite stage scoping
`HERMITE-SCOPING-2026-12-11.md` (§3, piece H1). Pin v4.12.0,
build-head tree. This module is banked in the programme's bank
first and landed byte-identical; no landed file is edited by it.

## What H1 is

EXTRACTION ONLY. No new theory, no tower formula, no assembly.

The pin's Mathlib carries Hermite's theorem in ℚ-form:

**Source (pin v4.12.0).** `NumberField.finite_of_discr_bdd`,
Mathlib `NumberTheory/NumberField/Discriminant.lean`, line 415:

    theorem NumberField.finite_of_discr_bdd (A : Type*) [Field A]
        [CharZero A] (N : ℕ) :
        {K : { F : IntermediateField ℚ A // FiniteDimensional ℚ F} |
          haveI : NumberField K := @NumberField.mk _ _ inferInstance K.prop
          |discr K| ≤ N }.Finite

H1 instantiates `A` at the house's fixed ambient closure over ℚ,
`BSD_KbarQ = AlgebraicClosure ℚ` (landed grounding module, §10),
and restates the theorem in that form — the statement below matches
Mathlib's verbatim, with `A := BSD_KbarQ`; no silent statement
change. The second theorem is the same finite set with the degree
filter `finrank ≤ D` added — a subset, hence finite — which is the
exact form H3 consumes (H3's fields have `[L : ℚ] ≤ d · [K : ℚ]`
and, by H2, `|discr L| ≤ C`).

## What H1 is not

It is not the K-relative consumption form HERMITÉ-K(d, S): the
bridge (relative discriminant bound, H2) and the assembly (H3)
are separate fires. No finiteness of any Selmer group or of any
H¹ is claimed anywhere in this stage until Hermite + class
group + units + the engine have all gated. Fixed-field
identification stays with item 3b; nothing here asserts it.
No bundled Kummer `AddMonoidHom` term is assumed (carry-forward
rule). No `axiom`, no `opaque`, no `sorry`, no `native_decide`
in this file.

BSD: OPEN (Clay). Classical trio. No Clay claim.

PORT NOTE (Route 1 S2, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim.
Repairs: (1) import `Mathlib.NumberTheory.NumberField.Discriminant`
→ `Mathlib.NumberTheory.NumberField.Discriminant.Basic` (module
split at this pin; `NumberField.finite_of_discr_bdd` lives there,
statement unchanged); (2) rename `FiniteDimensional.finrank` →
`Module.finrank` (the pin's name; same function). No other change.
Original header above carried verbatim.
-/

namespace Towers.BSD

/-- **H1 — Hermite's theorem, extracted at the house ambient.**
Mathlib's `NumberField.finite_of_discr_bdd` (pin v4.12.0,
`NumberTheory/NumberField/Discriminant.lean:415`) instantiated at
`A := BSD_KbarQ`: the ℚ-intermediate fields of the ambient closure
with finite dimension over ℚ and `|discr| ≤ N` form a finite set.
The set-builder matches Mathlib's statement verbatim. -/
theorem BSD_H1_hermite_discr_bdd (N : ℕ) :
    {F : { F : IntermediateField ℚ BSD_KbarQ // FiniteDimensional ℚ F} |
      haveI : NumberField F := @NumberField.mk _ _ inferInstance F.prop
      |NumberField.discr F| ≤ N}.Finite :=
  NumberField.finite_of_discr_bdd BSD_KbarQ N

/-- **H1, filtered form — the exact set H3 consumes.** The same
finite set with the degree bound `finrank ℚ F ≤ D` imposed; a
subset of `BSD_H1_hermite_discr_bdd`'s set, hence finite. -/
theorem BSD_H1_hermite_discr_bdd_finrank (N D : ℕ) :
    {F : { F : IntermediateField ℚ BSD_KbarQ // FiniteDimensional ℚ F} |
      haveI : NumberField F := @NumberField.mk _ _ inferInstance F.prop
      |NumberField.discr F| ≤ N ∧ Module.finrank ℚ F ≤ D}.Finite := by
  refine Set.Finite.subset (BSD_H1_hermite_discr_bdd N) ?_
  rintro ⟨F, hF⟩ ⟨hN, -⟩
  exact hN

end Towers.BSD
