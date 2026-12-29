import Mathlib
import Towers.BSD.BSD_HMW_BC_A3

/-!
# BSD_HMW_BC_LocalIndex — (b)+(c) research programme, the local-index brick:
the trace-dual lattice index identity named by B5's stop

Programme fire: David's word 2026-12-13 17:00 PST (FIRE LOCAL-INDEX
BRICK), under the (b)+(c) programme's founding scoping
`BC-PROGRAMME-SCOPING-2026-12-11.md` (16df2993…), discharging the
single named unblock in `b5/STOPPED-B5-RECORD-2026-12-13.md`
(f8a88ca3…). Pin v4.12.0, build-head tree. This module is banked in
the programme's bank first and landed byte-identical; no landed file
is edited by it.

## What this brick is

B5's assembly stop reduced (b)'s prime-local identity to ONE numeric
input, stated by no landed brick: the trace-dual lattice index
identity

`Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L)) = Ideal.absNorm
(BSD_A1_discrIdeal c hc)`

for the integral-basis package `(c, hc, hspan)` of A1–A3. This brick
proves exactly that identity, from only (1) the pin's
`FractionalIdeal.dual` API (`coeIdeal_differentIdeal`, dual
involutive) and (2) A2/A3's dual-basis determinant content. It is new
theory, not assembly: the crux (§3) is the
determinant-of-restriction-of-scalars identity
`det_ℚ (T.restrictScalars ℚ) = Algebra.norm ℚ (det_K T)` for the
transition map `T` of §1, proved in-house by simultaneous
diagonalisation of the multiplication algebra over the algebraic
closure — the pin carries no `det_restrictScalars` /
norm-of-determinant lemma in any form (census in the landing
record).

## Route

* §1: the transition map `T : L →ₗ[K] L`, `c j ↦ dualBasis c j`;
  `det_K T = (Algebra.discr K c)⁻¹` is A2's
  `BSD_A2_det_dualBasis_inv` restated as a `LinearMap.det`.
* §2: the inverse different, as a fractional ideal, has
  `FractionalIdeal.absNorm D⁻¹ = |det_ℚ (T.restrictScalars ℚ)|`:
  the pin's `FractionalIdeal.abs_det_basis_change` applied to the
  `ℤ`-basis of `𝓞 L` built from A3's integral basis by
  `Basis.smulTower`, and to the matching `ℤ`-basis of the inverse
  different built from A2's dual-basis description of it
  (`BSD_A2_differentIdeal_inv_restrictScalars`); the two bases are
  related by exactly `T` after localisation.
* §3: `det_ℚ (T.restrictScalars ℚ) = (Algebra.norm ℚ
  (Algebra.discr K c))⁻¹`, by §1 and the restriction-of-scalars
  determinant identity.
* §4: assembly inside this brick only: `absNorm` is a
  `MonoidWithZeroHom` and `D ≠ 0`, so `absNorm D = |norm ℚ discr|`;
  A3 §3b (`BSD_A3_absNorm_discrIdeal`) gives the same value for the
  discriminant ideal; equality in `ℚ` of two natural casts is the
  identity in `ℕ`.

## Caveats carried forward, printed

(i) INSTANCE-BINDER CAVEAT (standing since L1): the localised
`𝓞 K → 𝓞 L → L` package is supplied in this file by the same three
local instances A3 carries (`BSD_A2_isScalarTower_ringOfIntegers`,
`BSD_A2_noZeroSMulDivisors_ringOfIntegers`,
`BSD_A2_isIntegralClosure_ringOfIntegers`, registered as local
instances below, copied from A3); L3's A3-basis package still owes
the corresponding discharge at the assembly level. Nothing here
absorbs that caveat.
(ii) BUDGET: one budget-only `set_option` line is used in this
file, under the T2 precedent: `set_option maxHeartbeats 1600000`
immediately before the §3 Lemma B theorem
(`BSD_LI_det_restrictScalars`), scoping the remainder of the
file. It raises only the elaboration heartbeat budget for that
one large proof; it changes no statement and no tactic.

## What this brick is not

It is not B5: no prime-local identity is assembled here, and B5 does
not re-fire in this run. It is not (a) closed and not (b) closed.
No contraposition shortcut is used anywhere: the identity is proved
directly. Route 3 (re-scoping H3) is held by David's ruling and is
not used here. No finiteness of any Selmer group or of any H¹ is
claimed. No `axiom`, no `opaque`, no `sorry`, no `native_decide` in
this file.

BSD: OPEN (Clay). Classical trio. No Clay claim.

PORT NOTE (Route 1 S3, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim.
Repairs: (1) `Basis` -> `Module.Basis` in binder/return types and in
`Basis.constr_basis` / `Basis.det_apply` / `Basis.mk` /
`Basis.mk_apply` / `Basis.smulTower_apply` /
`Basis.localizationLocalization_apply` / `Basis.toMatrix_apply`
(Basis moved into the Module namespace at this pin); (2)
`FiniteDimensional.finrank` -> `Module.finrank` and
`FiniteDimensional.finrank_eq_card_chooseBasisIndex` ->
`Module.finrank_eq_card_chooseBasisIndex`; (3)
`NoZeroSMulDivisors.algebraMap_injective` ->
`FaithfulSMul.algebraMap_injective`; (4) `Matrix.mul_eq_one_comm`
-> the root `mul_eq_one_comm`; (5) `Finsupp.finset_sum_apply` ->
`Finset.sum_apply'`; (6) in `BSD_LI_dual_expansion` the
nondegeneracy application is `(traceForm_nondegenerate ℚ K).1`
(at this pin `BilinForm.Nondegenerate` is the conjunction
`SeparatingLeft ∧ SeparatingRight`, the left component being the
old application form); (7) in `BSD_LI_absNorm_invDifferent` the
`FractionalIdeal.abs_det_basis_change` basis argument is first
named by `set` (`bI₀`, the same smulTower basis term) so its type
unifies with the pin's fractional-ideal coercion sort, and is
rewritten back by the `set` equation before
`BSD_LI_det_localized` applies. Original header above carried
verbatim.
-/

namespace Towers.BSD

open scoped NumberField nonZeroDivisors

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] BSD_A2_isScalarTower_ringOfIntegers
attribute [local instance] BSD_A2_noZeroSMulDivisors_ringOfIntegers
attribute [local instance] BSD_A2_isIntegralClosure_ringOfIntegers

/-! ### §1. The transition map and its determinant over `K` -/

/-- **Local-index §1 — the transition map.** The `K`-linear map
sending the integral basis `c` to its trace-dual basis. -/
noncomputable def BSD_LI_transitionMap (c : Module.Basis κ K L) : L →ₗ[K] L :=
  c.constr K fun j => BSD_A2_dualBasis c j

theorem BSD_LI_transitionMap_apply (c : Module.Basis κ K L) (j : κ) :
    BSD_LI_transitionMap c (c j) = BSD_A2_dualBasis c j :=
  Module.Basis.constr_basis c K _ j

/-- **Local-index §1 — the determinant over `K`.** A2's dual
determinant identity `BSD_A2_det_dualBasis_inv`, restated as the
determinant of the transition map. -/
theorem BSD_LI_det_transitionMap (c : Module.Basis κ K L) :
    LinearMap.det (BSD_LI_transitionMap c) = (Algebra.discr K ⇑c)⁻¹ := by
  rw [← LinearMap.det_toMatrix c (BSD_LI_transitionMap c),
    ← BSD_A2_det_dualBasis_inv c, Module.Basis.det_apply]
  congr 1
  ext i j
  simp [LinearMap.toMatrix_apply, BSD_LI_transitionMap_apply,
    Module.Basis.toMatrix_apply]

/-! ### §2. The inverse different and its absolute norm -/

/-- **Local-index §2 — the inverse different**, as a fractional
ideal: the inverse of the coercion of `differentIdeal`. The fields
are explicit arguments (the `differentIdeal` idiom), so that
references pin the tower before instance synthesis. -/
noncomputable def BSD_LI_invDifferent (K L : Type*) [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] [IsScalarTower ℚ K L]
    [FiniteDimensional K L] : FractionalIdeal (𝓞 L)⁰ L :=
  ((differentIdeal (𝓞 K) (𝓞 L) : FractionalIdeal (𝓞 L)⁰ L))⁻¹

/-- **Local-index §2 — the dual lattice.** The inverse different,
as an `𝓞 K`-submodule of `L`. -/
noncomputable def BSD_LI_dualSubmodule (K L : Type*) [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] [IsScalarTower ℚ K L]
    [FiniteDimensional K L] : Submodule (𝓞 K) L :=
  (FractionalIdeal.coeToSubmodule (BSD_LI_invDifferent K L)).restrictScalars
    (𝓞 K)

/-- **Local-index §2 — A2's description of the dual lattice**: it
is the `𝓞 K`-span of the dual basis. This is
`BSD_A2_differentIdeal_inv_restrictScalars`, unchanged. -/
theorem BSD_LI_dualSubmodule_eq_span (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K)) :
    BSD_LI_dualSubmodule K L =
      Submodule.span (𝓞 K) (Set.range ⇑(BSD_A2_dualBasis c)) :=
  BSD_A2_differentIdeal_inv_restrictScalars c hc hspan

/-- **Local-index §2 — the dual lattice elements.** The dual basis,
seen inside the dual lattice. -/
noncomputable def BSD_LI_dualElem (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K)) (j : κ) :
    ↥(BSD_LI_dualSubmodule K L) :=
  ⟨BSD_A2_dualBasis c j, by
    rw [BSD_LI_dualSubmodule_eq_span c hc hspan]
    exact Submodule.subset_span (Set.mem_range_self j)⟩

theorem BSD_LI_dualElem_coe (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K)) (j : κ) :
    ((BSD_LI_dualElem c hc hspan j : ↥(BSD_LI_dualSubmodule K L)) : L) =
      BSD_A2_dualBasis c j :=
  rfl

/-- **Local-index §2 — the dual lattice basis** over `𝓞 K`:
linear independence is A3's `BSD_A3_linearIndependent_scalars`
applied to the dual basis; the span is A2's description, pulled
back along the subtype. -/
noncomputable def BSD_LI_dualSubmoduleBasis (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K)) :
    Module.Basis κ (𝓞 K) ↥(BSD_LI_dualSubmodule K L) :=
  Module.Basis.mk
    (by
      have hcomp : (BSD_LI_dualSubmodule K L).subtype ∘
          (fun j => BSD_LI_dualElem c hc hspan j) =
          ⇑(BSD_A2_dualBasis c) := funext fun j => rfl
      apply LinearIndependent.of_comp (BSD_LI_dualSubmodule K L).subtype
      rw [hcomp]
      exact BSD_A3_linearIndependent_scalars (BSD_A2_dualBasis c))
    (by
      have hmap : (Submodule.span (𝓞 K)
            (Set.range fun j => BSD_LI_dualElem c hc hspan j)).map
            (BSD_LI_dualSubmodule K L).subtype = BSD_LI_dualSubmodule K L := by
        have hcomp : (BSD_LI_dualSubmodule K L).subtype ∘
            (fun j => BSD_LI_dualElem c hc hspan j) =
            ⇑(BSD_A2_dualBasis c) := funext fun j => rfl
        rw [Submodule.map_span, ← Set.range_comp, hcomp,
          BSD_LI_dualSubmodule_eq_span c hc hspan]
      have htop : (⊤ : Submodule (𝓞 K) ↥(BSD_LI_dualSubmodule K L)).map
            (BSD_LI_dualSubmodule K L).subtype = BSD_LI_dualSubmodule K L := by
        ext y
        constructor
        · rintro ⟨x, -, hx⟩
          rw [← hx]
          exact x.2
        · intro hy
          exact ⟨⟨y, hy⟩, Submodule.mem_top, rfl⟩
      exact le_of_eq
        ((Submodule.map_injective_of_injective
          (Submodule.injective_subtype _) (hmap.trans htop.symm)).symm))

/-- **Local-index §2 — the integral basis of `𝓞 L` over `ℤ`**,
assembled from `𝓞 K`'s `ℤ`-basis and A3's integral basis. -/
noncomputable def BSD_LI_intBasisZ (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K)) :
    Module.Basis (Module.Free.ChooseBasisIndex ℤ (𝓞 K) × κ) ℤ (𝓞 L) :=
  (NumberField.RingOfIntegers.basis K).smulTower (BSD_A3_intBasis c hc hspan)

/-- **Local-index §2 — the `ℤ`-basis of the inverse different**,
assembled from `𝓞 K`'s `ℤ`-basis and the dual lattice basis, and
its values in `L`. The basis is used in the form in which the pin's
`FractionalIdeal.abs_det_basis_change` takes it: that lemma's
basis argument ranges over the coercion sort of the inverse
different's underlying submodule, which is definitionally the
dual lattice's coercion sort; the two forms are identified at the
application in Lemma A below. -/
theorem BSD_LI_dualBasisZ_apply (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K))
    (x : Module.Free.ChooseBasisIndex ℤ (𝓞 K) × κ) :
    (((NumberField.RingOfIntegers.basis K).smulTower
        (BSD_LI_dualSubmoduleBasis c hc hspan) x :
      ↥(BSD_LI_dualSubmodule K L)) : L) =
      (algebraMap (𝓞 K) K (NumberField.RingOfIntegers.basis K x.1)) •
        BSD_A2_dualBasis c x.2 := by
  obtain ⟨i, j⟩ := x
  simp only [Module.Basis.smulTower_apply, Submodule.coe_smul,
    BSD_LI_dualSubmoduleBasis, Module.Basis.mk_apply, BSD_LI_dualElem_coe,
    BSD_A3_smul_coe]

theorem BSD_LI_intBasisZ_localized_apply (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K))
    (x : Module.Free.ChooseBasisIndex ℤ (𝓞 K) × κ) :
    ((BSD_LI_intBasisZ c hc hspan).localizationLocalization ℚ ℤ⁰ L) x =
      (algebraMap (𝓞 K) K (NumberField.RingOfIntegers.basis K x.1)) •
        c x.2 := by
  obtain ⟨i, j⟩ := x
  rw [Module.Basis.localizationLocalization_apply]
  simp only [BSD_LI_intBasisZ, Module.Basis.smulTower_apply]
  rw [BSD_A3_algebraMap_smul (F := K) (E := L), BSD_A3_intBasis_apply]

/-- **Local-index §2 — the localised determinant.** After
localisation, the `ℤ`-basis of the inverse different is the image
under the transition map of the localised integral basis of
`𝓞 L`; so the basis-change determinant is `det_ℚ` of the
restriction of scalars of `T`. -/
theorem BSD_LI_det_localized (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K)) :
    ((BSD_LI_intBasisZ c hc hspan).localizationLocalization ℚ ℤ⁰ L).det
        (Subtype.val ∘ ⇑((NumberField.RingOfIntegers.basis K).smulTower
          (BSD_LI_dualSubmoduleBasis c hc hspan))) =
      LinearMap.det ((BSD_LI_transitionMap c).restrictScalars ℚ) := by
  classical
  rw [Module.Basis.det_apply, ← LinearMap.det_toMatrix
    ((BSD_LI_intBasisZ c hc hspan).localizationLocalization ℚ ℤ⁰ L)
    ((BSD_LI_transitionMap c).restrictScalars ℚ)]
  congr 1
  ext y x
  have hT : (BSD_LI_transitionMap c)
        ((algebraMap (𝓞 K) K (NumberField.RingOfIntegers.basis K x.1)) •
          c x.2) =
      (algebraMap (𝓞 K) K (NumberField.RingOfIntegers.basis K x.1)) •
        BSD_A2_dualBasis c x.2 := by
    rw [map_smul, BSD_LI_transitionMap_apply]
  rw [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply,
    LinearMap.restrictScalars_apply, Function.comp_apply,
    BSD_LI_dualBasisZ_apply c hc hspan x,
    BSD_LI_intBasisZ_localized_apply c hc hspan x, hT]

/-- **Local-index §2 — Lemma A.** The absolute norm of the inverse
different is the absolute value of `det_ℚ (T.restrictScalars ℚ)`,
by the pin's `FractionalIdeal.abs_det_basis_change`. -/
theorem BSD_LI_absNorm_invDifferent (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K)) :
    FractionalIdeal.absNorm (BSD_LI_invDifferent K L) =
      |LinearMap.det ((BSD_LI_transitionMap c).restrictScalars ℚ)| := by
  set bI₀ := (NumberField.RingOfIntegers.basis K).smulTower
      (BSD_LI_dualSubmoduleBasis c hc hspan) with hbI₀
  have key := FractionalIdeal.abs_det_basis_change
    (BSD_LI_intBasisZ c hc hspan) (BSD_LI_invDifferent K L) bI₀
  have key' : |((BSD_LI_intBasisZ c hc hspan).localizationLocalization
        ℚ ℤ⁰ L).det (Subtype.val ∘ ⇑bI₀)| =
      FractionalIdeal.absNorm (BSD_LI_invDifferent K L) := key
  rw [hbI₀] at key'
  rw [BSD_LI_det_localized c hc hspan] at key'
  exact key'.symm

/-! ### §3. The determinant of the restriction of scalars -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Local-index §3 — coordinates via the trace.** For a basis
`b` of `K/ℚ`, the coordinates of `y` are the traces against the
trace-dual basis. -/
theorem BSD_LI_trace_dualBasis (b : Module.Basis ι ℚ K) (i : ι) (y : K) :
    Algebra.trace ℚ K
      ((Algebra.traceForm ℚ K).dualBasis (traceForm_nondegenerate ℚ K) b i *
        y) =
      b.repr y i := by
  conv_lhs => rw [← b.sum_repr y, Finset.mul_sum]
  rw [map_sum]
  rw [Finset.sum_eq_single i]
  · simp [mul_smul_comm, ← Algebra.traceForm_apply,
      LinearMap.BilinForm.apply_dualBasis_left]
  · intro j _ hji
    simp [mul_smul_comm, ← Algebra.traceForm_apply,
      LinearMap.BilinForm.apply_dualBasis_left, hji]
  · simp

/-- **Local-index §3 — the dual expansion.** The `τ`-th dual basis
vector, multiplied by `m`, expands in the dual basis with
coefficients the coordinates of the products `m * b τ'`. Proved by
trace nondegeneracy against every basis vector, using
`BSD_LI_trace_dualBasis`. -/
theorem BSD_LI_dual_expansion (b : Module.Basis ι ℚ K) (m : K) (τ : ι) :
    (∑ τ', (b.repr (m * b τ') τ) •
      ((Algebra.traceForm ℚ K).dualBasis (traceForm_nondegenerate ℚ K)
        b τ')) =
      m * (Algebra.traceForm ℚ K).dualBasis (traceForm_nondegenerate ℚ K)
        b τ := by
  have hzero : ∀ n : K, Algebra.trace ℚ K
      (((∑ τ', (b.repr (m * b τ') τ) •
          ((Algebra.traceForm ℚ K).dualBasis
            (traceForm_nondegenerate ℚ K) b τ')) -
        m * (Algebra.traceForm ℚ K).dualBasis
          (traceForm_nondegenerate ℚ K) b τ) * n) = 0 := by
    intro n
    have e1 : Algebra.trace ℚ K
        ((∑ τ', (b.repr (m * b τ') τ) •
          ((Algebra.traceForm ℚ K).dualBasis
            (traceForm_nondegenerate ℚ K) b τ')) * n) =
        b.repr (m * n) τ := by
      rw [Finset.sum_mul, map_sum]
      have e2 : ∀ τ' : ι, Algebra.trace ℚ K
          (((b.repr (m * b τ') τ) •
            ((Algebra.traceForm ℚ K).dualBasis
              (traceForm_nondegenerate ℚ K) b τ')) * n) =
          (b.repr (m * b τ') τ) * (b.repr n τ') := by
        intro τ'
        rw [smul_mul_assoc, map_smul, smul_eq_mul, BSD_LI_trace_dualBasis]
      rw [Finset.sum_congr rfl (fun τ' _ => e2 τ')]
      have e3 : m * n = ∑ τ', (b.repr n τ') • (m * b τ') := by
        conv_lhs => rw [← b.sum_repr n, Finset.mul_sum]
        exact Finset.sum_congr rfl fun τ' _ => by rw [mul_smul_comm]
      conv_rhs => rw [e3]
      rw [map_sum, Finset.sum_apply']
      exact Finset.sum_congr rfl fun τ' _ => by
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    have e4 : Algebra.trace ℚ K
        ((m * (Algebra.traceForm ℚ K).dualBasis
            (traceForm_nondegenerate ℚ K) b τ) * n) =
        b.repr (m * n) τ := by
      have hrw : (m * (Algebra.traceForm ℚ K).dualBasis
            (traceForm_nondegenerate ℚ K) b τ) * n =
          (Algebra.traceForm ℚ K).dualBasis (traceForm_nondegenerate ℚ K)
            b τ * (m * n) := by ring
      rw [hrw, BSD_LI_trace_dualBasis]
    rw [sub_mul, map_sub, e1, e4, sub_self]
  have h := (traceForm_nondegenerate ℚ K).1
    ((∑ τ', (b.repr (m * b τ') τ) •
        ((Algebra.traceForm ℚ K).dualBasis (traceForm_nondegenerate ℚ K)
          b τ')) -
      m * (Algebra.traceForm ℚ K).dualBasis (traceForm_nondegenerate ℚ K)
        b τ)
    (fun n => by rw [Algebra.traceForm_apply]; exact hzero n)
  exact sub_eq_zero.mp h

set_option maxHeartbeats 1600000

/-- **Local-index §3 — Lemma B (the crux).** The determinant of
the restriction of scalars of the transition map is the norm of
its determinant over `K`: `det_ℚ (T.restrictScalars ℚ) =
(Algebra.norm ℚ (Algebra.discr K c))⁻¹`. New theory: the pin has
no `det_restrictScalars` / norm-of-determinant lemma in any form.
The proof diagonalises the multiplication algebra of `K/ℚ` over
the algebraic closure: in the basis of embeddings, the matrix of
`T` becomes block-diagonal with blocks the conjugates of the
matrix of `T` over `K`, and the determinant of a block-diagonal
matrix is the product of the conjugate determinants, i.e. the
norm. -/
theorem BSD_LI_det_restrictScalars (c : Module.Basis κ K L) :
    LinearMap.det ((BSD_LI_transitionMap c).restrictScalars ℚ) =
      (Algebra.norm ℚ (Algebra.discr K ⇑c))⁻¹ := by
  classical
  set F := AlgebraicClosure ℚ with hFdef
  set Emb := K →ₐ[ℚ] F with hEmbdef
  have hcardι : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) =
      Module.finrank ℚ K := by
    rw [← Module.finrank_eq_card_chooseBasisIndex]
    exact NumberField.RingOfIntegers.rank K
  have hcardEmb : Fintype.card Emb = Module.finrank ℚ K :=
    AlgHom.card ℚ K F
  set e : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Emb :=
    Fintype.equivOfCardEq (hcardι.trans hcardEmb.symm) with hedef
  set ω : Module.Basis Emb ℚ K :=
    ((NumberField.RingOfIntegers.basis K).localizationLocalization ℚ ℤ⁰
      K).reindex e with hωdef
  set A : Matrix κ κ K := LinearMap.toMatrix c c (BSD_LI_transitionMap c)
    with hAdef
  have hdetA : A.det = (Algebra.discr K ⇑c)⁻¹ := by
    rw [hAdef, LinearMap.det_toMatrix, BSD_LI_det_transitionMap]
  set b₀ : Module.Basis (Emb × κ) ℚ L := ω.smulTower c with hb₀def
  set Mt : Matrix (Emb × κ) (Emb × κ) ℚ :=
    LinearMap.toMatrix b₀ b₀ ((BSD_LI_transitionMap c).restrictScalars ℚ)
    with hMtdef
  have hdetMt : Mt.det =
      LinearMap.det ((BSD_LI_transitionMap c).restrictScalars ℚ) := by
    rw [hMtdef, LinearMap.det_toMatrix]
  have hMtentry : ∀ x y : Emb × κ, Mt x y = ω.repr (A x.2 y.2 * ω y.1) x.1 := by
    intro x y
    obtain ⟨τ, j⟩ := x
    obtain ⟨τ', j'⟩ := y
    rw [hMtdef, LinearMap.toMatrix_apply, LinearMap.restrictScalars_apply]
    have hT : (BSD_LI_transitionMap c) (b₀ (τ', j')) =
        ω τ' • BSD_A2_dualBasis c j' := by
      rw [hb₀def, Module.Basis.smulTower_apply, map_smul,
        BSD_LI_transitionMap_apply]
    rw [hT, hb₀def, Module.Basis.smulTower_repr_mk, map_smul, Finsupp.smul_apply,
      smul_eq_mul, hAdef, LinearMap.toMatrix_apply,
      BSD_LI_transitionMap_apply, mul_comm]
  -- The two change-of-basis matrices over `F`: `P` (the embedding
  -- matrix of `ω`) and its inverse `R` (built from the trace-dual
  -- basis).
  set P : Matrix Emb Emb F := fun σ τ => σ (ω τ) with hPdef
  set R : Matrix Emb Emb F := fun τ σ => σ
    ((Algebra.traceForm ℚ K).dualBasis (traceForm_nondegenerate ℚ K) ω τ)
    with hRdef
  have hRP : R * P = 1 := by
    ext τ τ'
    rw [Matrix.mul_apply]
    trans (∑ σ : Emb, σ
      ((Algebra.traceForm ℚ K).dualBasis (traceForm_nondegenerate ℚ K)
        ω τ * ω τ'))
    · exact Finset.sum_congr rfl fun σ _ => (map_mul σ _ _).symm
    · rw [← trace_eq_sum_embeddings F (x :=
        (Algebra.traceForm ℚ K).dualBasis (traceForm_nondegenerate ℚ K)
          ω τ * ω τ')]
      have h2 : Algebra.trace ℚ K
          ((Algebra.traceForm ℚ K).dualBasis (traceForm_nondegenerate ℚ K)
            ω τ * ω τ') = if τ' = τ then 1 else 0 := by
        rw [← Algebra.traceForm_apply,
          LinearMap.BilinForm.apply_dualBasis_left]
      rw [h2, Matrix.one_apply]
      by_cases h : τ = τ'
      · rw [if_pos h.symm, if_pos h, map_one]
      · rw [if_neg (Ne.symm h), if_neg h, map_zero]
  have hPR : P * R = 1 := mul_eq_one_comm.mp hRP
  -- The eigen identity: the embedding matrix `P` intertwines
  -- multiplication by `m` (in the basis `ω`) with the diagonal
  -- action of the embeddings.
  have hEid : ∀ (m : K) (τ'' σ : Emb),
      (∑ τ : Emb, σ (ω τ) * (algebraMap ℚ F (ω.repr (m * ω τ'') τ))) =
        σ (m * ω τ'') := by
    intro m τ'' σ
    have h1 : σ (m * ω τ'') =
        ∑ τ : Emb, (algebraMap ℚ F (ω.repr (m * ω τ'') τ)) * σ (ω τ) := by
      conv_lhs => rw [← ω.sum_repr (m * ω τ'')]
      rw [map_sum]
      exact Finset.sum_congr rfl fun τ _ => by
        rw [Algebra.smul_def, map_mul σ, AlgHom.commutes σ]
    rw [h1]
    exact Finset.sum_congr rfl fun τ _ => by rw [mul_comm]
  -- Conjugation: `Q'` and `Q` are the block forms of `R` and `P`.
  set MtF : Matrix (Emb × κ) (Emb × κ) F := Mt.map (algebraMap ℚ F)
    with hMtFdef
  set Q : Matrix (Emb × κ) (Emb × κ) F :=
    fun x y => if x.2 = y.2 then P x.1 y.1 else 0 with hQdef
  set Q' : Matrix (Emb × κ) (Emb × κ) F :=
    fun x y => if x.2 = y.2 then R x.1 y.1 else 0 with hQ'def
  have hMtFQ' : ∀ (τ : Emb) (j : κ) (σ' : Emb) (j' : κ),
      (MtF * Q') (τ, j) (σ', j') =
        ∑ τ'' : Emb, (algebraMap ℚ F (ω.repr (A j j' * ω τ'') τ)) *
          σ' ((Algebra.traceForm ℚ K).dualBasis
            (traceForm_nondegenerate ℚ K) ω τ'') := by
    intro τ j σ' j'
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    trans (∑ τ'' : Emb, MtF (τ, j) (τ'', j') * Q' (τ'', j') (σ', j'))
    · exact Finset.sum_eq_single j'
        (fun k _ hk => Finset.sum_eq_zero fun τ'' _ => by
          have e0 : Q' (τ'', k) (σ', j') = 0 := by
            simp only [hQ'def, hk, if_false]
          rw [e0, mul_zero])
        (fun h => absurd (Finset.mem_univ j') h)
    · exact Finset.sum_congr rfl fun τ'' _ => by
        have e1 : Q' (τ'', j') (σ', j') =
            σ' ((Algebra.traceForm ℚ K).dualBasis
              (traceForm_nondegenerate ℚ K) ω τ'') := by
          simp only [hQ'def, hRdef, eq_self_iff_true, if_true]
        rw [e1, hMtFdef, Matrix.map_apply, hMtentry]
  have hQQ : Q * Q' = 1 := by
    ext x z
    obtain ⟨σ, j⟩ := x
    obtain ⟨σ'', j''⟩ := z
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    by_cases hjj : j = j''
    · subst hjj
      trans (∑ σ' : Emb, Q (σ, j) (σ', j) * Q' (σ', j) (σ'', j))
      · exact Finset.sum_eq_single j
          (fun j' _ hj'j => Finset.sum_eq_zero fun σ' _ => by
            have e0 : Q' (σ', j') (σ'', j) = 0 := by
              simp only [hQ'def, hj'j, if_false]
            rw [e0, mul_zero])
          (fun h => absurd (Finset.mem_univ j) h)
      · trans (∑ σ' : Emb, P σ σ' * R σ' σ'')
        · exact Finset.sum_congr rfl fun σ' _ => by
            simp only [hQdef, hQ'def, hPdef, hRdef, eq_self_iff_true,
              if_true]
        · have h := congrFun (congrFun hPR σ) σ''
          rw [Matrix.mul_apply] at h
          simpa [Matrix.one_apply, Prod.mk.injEq] using h
    · trans (0 : F)
      · apply Finset.sum_eq_zero
        intro j' _
        apply Finset.sum_eq_zero
        intro σ' _
        by_cases hj' : j' = j
        · have e0 : Q' (σ', j') (σ'', j'') = 0 := by
            simp only [hQ'def, show ¬(j' = j'') from
              fun h => hjj (hj'.symm.trans h), if_false]
          rw [e0, mul_zero]
        · have e0 : Q (σ, j) (σ', j') = 0 := by
            simp only [hQdef, Ne.symm hj', if_false]
          rw [e0, zero_mul]
      · rw [Matrix.one_apply]
        exact (if_neg (fun h => hjj (congrArg Prod.snd h))).symm
  have hconj : ∀ (σ : Emb) (j : κ) (σ' : Emb) (j' : κ),
      (Q * (MtF * Q')) (σ, j) (σ', j') =
        if σ = σ' then σ (A j j') else 0 := by
    intro σ j σ' j'
    have hterm : ∀ τ : Emb, Q (σ, j) (τ, j) * (MtF * Q') (τ, j) (σ', j') =
        ∑ τ'' : Emb, σ (ω τ) * ((algebraMap ℚ F
          (ω.repr (A j j' * ω τ'') τ)) *
            σ' ((Algebra.traceForm ℚ K).dualBasis
              (traceForm_nondegenerate ℚ K) ω τ'')) := by
      intro τ
      have e1 : Q (σ, j) (τ, j) = σ (ω τ) := by
        simp only [hQdef, hPdef, eq_self_iff_true, if_true]
      rw [e1, hMtFQ' τ j σ' j', Finset.mul_sum]
    have hinner : ∀ τ'' : Emb, (∑ τ : Emb, σ (ω τ) *
        ((algebraMap ℚ F (ω.repr (A j j' * ω τ'') τ)) *
          σ' ((Algebra.traceForm ℚ K).dualBasis
            (traceForm_nondegenerate ℚ K) ω τ''))) =
        σ (A j j') * (σ (ω τ'') *
          σ' ((Algebra.traceForm ℚ K).dualBasis
            (traceForm_nondegenerate ℚ K) ω τ'')) := by
      intro τ''
      trans ((∑ τ : Emb, σ (ω τ) *
        (algebraMap ℚ F (ω.repr (A j j' * ω τ'') τ))) *
          σ' ((Algebra.traceForm ℚ K).dualBasis
            (traceForm_nondegenerate ℚ K) ω τ''))
      · rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun τ _ => by rw [mul_assoc]
      · rw [hEid (A j j') τ'' σ, map_mul, mul_assoc]
    have hort : (∑ τ'' : Emb, σ (ω τ'') *
        σ' ((Algebra.traceForm ℚ K).dualBasis
          (traceForm_nondegenerate ℚ K) ω τ'')) =
        if σ = σ' then 1 else 0 := by
      have h := congrFun (congrFun hPR σ) σ'
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      rw [← h]
      first
        | exact Finset.sum_congr rfl fun τ _ => by
            simp only [hPdef, hRdef]
        | skip
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    trans (∑ τ : Emb, Q (σ, j) (τ, j) * (MtF * Q') (τ, j) (σ', j'))
    · exact Finset.sum_eq_single j
        (fun k _ hk => Finset.sum_eq_zero fun τ _ => by
          have e0 : Q (σ, j) (τ, k) = 0 := by
            simp only [hQdef, Ne.symm hk, if_false]
          rw [e0, zero_mul])
        (fun h => absurd (Finset.mem_univ j) h)
    · rw [Finset.sum_congr rfl (fun τ _ => hterm τ), Finset.sum_comm,
        Finset.sum_congr rfl (fun τ'' _ => hinner τ'')]
      trans (σ (A j j') * ∑ τ'' : Emb, σ (ω τ'') *
        σ' ((Algebra.traceForm ℚ K).dualBasis
          (traceForm_nondegenerate ℚ K) ω τ''))
      · rw [← Finset.mul_sum]
      · rw [hort]
        by_cases hσσ' : σ = σ'
        · rw [if_pos hσσ', if_pos hσσ', mul_one]
        · rw [if_neg hσσ', if_neg hσσ', mul_zero]
  -- The determinant of the conjugate is the norm of `A.det`.
  have hprod : ∏ σ : Emb, σ A.det =
      (algebraMap ℚ F) (Algebra.norm ℚ A.det) :=
    (Algebra.norm_eq_prod_embeddings ℚ F A.det).symm
  have hN' : Matrix.reindex (Equiv.prodComm Emb κ) (Equiv.prodComm Emb κ)
        (Q * (MtF * Q')) =
      Matrix.blockDiagonal (fun σ : Emb => A.map σ) := by
    ext x y
    obtain ⟨j, σ⟩ := x
    obtain ⟨j', σ'⟩ := y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.blockDiagonal_apply, Matrix.map_apply]
    have hsymm : ∀ (a : κ) (b : Emb),
        (Equiv.prodComm Emb κ).symm (a, b) = (b, a) := fun a b => rfl
    rw [hsymm, hsymm, hconj]
  have hdet1 : (Q * (MtF * Q')).det =
      (algebraMap ℚ F) (Algebra.norm ℚ A.det) := by
    have hdetN : (Matrix.reindex (Equiv.prodComm Emb κ)
          (Equiv.prodComm Emb κ) (Q * (MtF * Q'))).det =
        (algebraMap ℚ F) (Algebra.norm ℚ A.det) := by
      rw [hN', Matrix.det_blockDiagonal]
      have hfac : ∀ σ : Emb, (A.map σ).det = σ A.det :=
        fun σ => (AlgHom.map_det σ A).symm
      trans ∏ σ : Emb, σ A.det
      · exact Finset.prod_congr rfl fun σ _ => hfac σ
      · exact hprod
    rwa [Matrix.det_reindex_self] at hdetN
  have hdet2 : (Q * (MtF * Q')).det = MtF.det := by
    have hQQdet : Q.det * Q'.det = 1 := by
      rw [← Matrix.det_mul, hQQ, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_mul]
    have hcalc : Q.det * (MtF.det * Q'.det) = (Q.det * Q'.det) * MtF.det := by
      ring
    rw [hcalc, hQQdet, one_mul]
  -- Conclusion: compare determinants over `F` and cancel the
  -- embedding of `ℚ`.
  have hinj : Function.Injective (algebraMap ℚ F) :=
    FaithfulSMul.algebraMap_injective ℚ F
  have hMtFdet : MtF.det = (algebraMap ℚ F) Mt.det :=
    (RingHom.map_det (algebraMap ℚ F) Mt).symm
  have hnorm : Mt.det = Algebra.norm ℚ A.det := by
    apply hinj
    rw [← hMtFdet, ← hdet2, hdet1]
  rw [← hdetMt, hnorm, hdetA]
  have hdiscr : Algebra.discr K ⇑c ≠ 0 := Algebra.discr_not_zero_of_basis K c
  have hnormne : Algebra.norm ℚ (Algebra.discr K ⇑c) ≠ 0 :=
    Algebra.norm_ne_zero_iff.mpr hdiscr
  refine hinj ?_
  rw [map_inv₀ (algebraMap ℚ F),
    Algebra.norm_eq_prod_embeddings ℚ F ((Algebra.discr K ⇑c)⁻¹),
    Algebra.norm_eq_prod_embeddings ℚ F (Algebra.discr K ⇑c),
    ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun σ _ => map_inv₀ σ _

/-- **Local-index §4 — the different is nonzero** as a fractional
ideal: by `coeIdeal_differentIdeal` it is the inverse of the trace
dual of `1`, and the dual of `1` is nonzero since `1 ≠ 0`. -/
theorem BSD_LI_differentIdeal_ne_zero :
    (differentIdeal (𝓞 K) (𝓞 L) : FractionalIdeal (𝓞 L)⁰ L) ≠ 0 := by
  have hdual : FractionalIdeal.dual (𝓞 K) K
      (1 : FractionalIdeal (𝓞 L)⁰ L) ≠ 0 :=
    FractionalIdeal.dual_ne_zero (𝓞 K) K one_ne_zero
  rw [coeIdeal_differentIdeal (𝓞 K) K L (𝓞 L)]
  exact inv_ne_zero hdual

/-- **Local-index §4 — THE LOCAL-INDEX IDENTITY** (the headline of
this brick): the absolute norm of the different ideal equals the
absolute norm of the discriminant ideal, for every integral basis
`c` of `L/K` spanning `𝓞 L` over `𝓞 K`. This is exactly the
numeric input named by B5's stop:
`Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L)) = Ideal.absNorm
(BSD_A1_discrIdeal c hc)`. Proof: over `ℚ`, `absNorm (↑D) *
absNorm (D⁻¹) = 1`; Lemma A + Lemma B evaluate `absNorm (D⁻¹) =
|norm ℚ (discr)|⁻¹`; A3 §3b evaluates the discriminant side. -/
theorem BSD_LI_absNorm_differentIdeal (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K)) :
    Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L)) =
      Ideal.absNorm (BSD_A1_discrIdeal c hc) := by
  have hdiscr : Algebra.discr K ⇑c ≠ 0 :=
    Algebra.discr_not_zero_of_basis K c
  have hnormne : (Algebra.norm ℚ (Algebra.discr K ⇑c)) ≠ 0 :=
    Algebra.norm_ne_zero_iff.mpr hdiscr
  have habsne : |(Algebra.norm ℚ (Algebra.discr K ⇑c))| ≠ 0 :=
    abs_ne_zero.mpr hnormne
  have hmul : FractionalIdeal.absNorm
        ((differentIdeal (𝓞 K) (𝓞 L) : FractionalIdeal (𝓞 L)⁰ L)) *
      FractionalIdeal.absNorm (BSD_LI_invDifferent K L) = 1 := by
    rw [← map_mul, show (differentIdeal (𝓞 K) (𝓞 L) :
        FractionalIdeal (𝓞 L)⁰ L) * BSD_LI_invDifferent K L = 1 from
      mul_inv_cancel₀ BSD_LI_differentIdeal_ne_zero, map_one]
  have hA' : FractionalIdeal.absNorm (BSD_LI_invDifferent K L) =
      |(Algebra.norm ℚ (Algebra.discr K ⇑c))|⁻¹ := by
    rw [BSD_LI_absNorm_invDifferent c hc hspan,
      BSD_LI_det_restrictScalars c, abs_inv]
  have hD : FractionalIdeal.absNorm
        ((differentIdeal (𝓞 K) (𝓞 L) : FractionalIdeal (𝓞 L)⁰ L)) =
      |(Algebra.norm ℚ (Algebra.discr K ⇑c))| := by
    rw [hA'] at hmul
    have h1 := (mul_inv_eq_iff_eq_mul₀ habsne).mp hmul
    rwa [one_mul] at h1
  have key : (Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L)) : ℚ) =
      (Ideal.absNorm (BSD_A1_discrIdeal c hc) : ℚ) := by
    rw [← FractionalIdeal.coeIdeal_absNorm (K := L), hD,
      BSD_A3_absNorm_discrIdeal c hc]
  exact Nat.cast_injective key

end Towers.BSD
