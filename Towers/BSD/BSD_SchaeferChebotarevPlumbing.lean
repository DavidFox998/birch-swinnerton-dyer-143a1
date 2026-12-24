import Towers.BSD.BSD_SchaeferBetaFh
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev

/-!
# Bridge S3 plumbing, Chebotarev side: instances and the
# packaged detecting form (S1)

S3 of the corrected bridge route (BRIDGE-STATEMENT-2026-12-24,
§5 (S1)–(S3)). The vendored TauCeti Chebotarev theorem is
stated for standalone number-field types; the bridge consumes
it at `K := ↥BSD_K0_Q` and at intermediate fields `↥M` of
`ℚ̄` over `K0`. This file discharges the typeclass plumbing
once, so the bridge assembly supplies only `M` and a
conjugacy class:

* `BSD_K0_Q` is finite-dimensional over ℚ — it is
  `BSD_Fh_Q 1`, so β-2's Fh-finiteness transports — hence
  a number field, as are finite intermediate fields over
  it (tower).
* (S1) packaged: `BSD_infinite_frobeniusPrimeSet_Q` is
  TauCeti's `NumberField.Chebotarev.infinite_frobeniusPrimeSet`
  with the number-field instances discharged inside.
* The restriction-kernel characterization
  `BSD_restrictNormalHom_eq_one_iff_Q`, the
  `BSD_closed_of_cont_Q` pattern banked as a named lemma.

Honesty: model-internal plumbing only. No detecting prime
is produced here; (S2)'s exact-element form, (S4), (S5)
are other tracks. The restriction identification
Gal(M/K0) in the form (S3-R) of the S3 record is a named
pending socket, not built here. (LIFT) is not consumed
in any form. No fenced content.
-/

namespace Towers.BSD

/-- **`K0` is finite-dimensional over ℚ**: `K0` is the
    fixed field of `Fix`, and `BSD_Fh_Q 1` is the fixed
    field of `(ker 1).map (subtype Fix) = Fix`, so β-2's
    Fh-finiteness at `h = 1` transports. -/
theorem BSD_K0_finiteDimensional_Q :
    FiniteDimensional ℚ ↥BSD_K0_Q := by
  have h := BSD_Fh_finiteDimensional_of_hom_Q
    (1 : BSD_FixSubgroup_Q →* Multiplicative BSD_E2_Q)
  have heq : BSD_Fh_Q
        (1 : BSD_FixSubgroup_Q →* Multiplicative BSD_E2_Q)
      = BSD_K0_Q := by
    rw [BSD_Fh_Q, BSD_K0_Q]
    congr 1
    ext σ
    simp
  rwa [heq] at h

/-- `K0` is finite-dimensional over ℚ, as an instance
    for tower arguments. -/
instance BSD_K0_finiteDimensional_inst_Q :
    FiniteDimensional ℚ ↥BSD_K0_Q :=
  BSD_K0_finiteDimensional_Q

/-- **`K0` is a number field** as a standalone type:
    char zero from `ℚ̄`, finite-dimensional by
    `BSD_K0_finiteDimensional_Q`. -/
instance BSD_K0_numberField_Q : NumberField ↥BSD_K0_Q :=
  ⟨⟩

/-- **A finite intermediate field of `ℚ̄` is a number
    field** as a standalone type. -/
theorem BSD_numberField_of_finite_intermediate_Q
    (M : IntermediateField ℚ BSD_KbarQ)
    [FiniteDimensional ℚ ↥M] : NumberField ↥M :=
  ⟨⟩

/-- **A finite intermediate field of `ℚ̄` over `K0` is a
    number field** as a standalone type: ℚ-finiteness by
    the tower `ℚ → ↥K0 → ↥M` (`FiniteDimensional.trans`
    as a term, the pattern TauCeti itself uses for
    intermediate-field towers). -/
theorem BSD_numberField_of_finite_intermediate_over_K0_Q
    (M : IntermediateField ↥BSD_K0_Q BSD_KbarQ)
    [FiniteDimensional ↥BSD_K0_Q ↥M] : NumberField ↥M := by
  haveI : FiniteDimensional ℚ ↥M :=
    FiniteDimensional.trans ℚ ↥BSD_K0_Q ↥M
  exact ⟨⟩

/-- **(S1), packaged**: for a finite Galois intermediate
    field `M` of `ℚ̄` over `K0` and every conjugacy class
    `C` of `Gal(M/K0)`, the Frobenius prime set of `C` in
    `𝓞 K0` is infinite. This is the vendored
    `NumberField.Chebotarev.infinite_frobeniusPrimeSet`
    (TauCeti, Chebotarev.lean): the `K0` number-field
    instance is the instance above; the `M` number-field
    instance is carried as a hypothesis, produced at
    call sites by
    `BSD_numberField_of_finite_intermediate_over_K0_Q`.
    The bridge assembly supplies `M` and `C`. -/
theorem BSD_infinite_frobeniusPrimeSet_Q
    (M : IntermediateField ↥BSD_K0_Q BSD_KbarQ)
    [FiniteDimensional ↥BSD_K0_Q ↥M] [IsGalois ↥BSD_K0_Q ↥M]
    [NumberField ↥M]
    (C : ConjClasses (↥M ≃ₐ[↥BSD_K0_Q] ↥M)) :
    (NumberField.Chebotarev.frobeniusPrimeSet
      ↥BSD_K0_Q ↥M C).Infinite :=
  NumberField.Chebotarev.infinite_frobeniusPrimeSet
    ↥BSD_K0_Q ↥M C

/-- **Restriction to a normal intermediate field is
    trivial iff the automorphism fixes the field
    pointwise** — the `BSD_closed_of_cont_Q` pattern
    (restrictNormalHom kernel = fixing subgroup), banked
    as a named lemma for the bridge assembly's
    restriction manipulations. -/
theorem BSD_restrictNormalHom_eq_one_iff_Q
    (N : IntermediateField ℚ BSD_KbarQ) [Normal ℚ ↥N]
    (τ : BSD_FixSubgroup_Q) :
    (AlgEquiv.restrictNormalHom ↥N) τ.1 = 1
      ↔ ∀ z ∈ N, τ.1 z = z := by
  rw [← MonoidHom.mem_ker, IntermediateField.restrictNormalHom_ker,
    IntermediateField.mem_fixingSubgroup_iff]

end Towers.BSD
