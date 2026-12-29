import Mathlib
import Towers.BSD.BSD_HMW_BC_A1

/-!
# BSD_HMW_BC_A2 — (b)+(c) research programme, Step 1 = (a), file A2:
the dual-basis determinant identity (the core of (a))

Programme fire: David's word 2026-12-11 18:35 PST (FIRE (a)/A2),
under the (b)+(c) programme's founding scoping
`BC-PROGRAMME-SCOPING-2026-12-11.md` (16df2993…), Step 1, file A2;
statements of (a)–(c) frozen in `AD-SCOPING-2026-12-11.md`
(0b86d5ac…). Pin v4.12.0, build-head tree. This module is banked
in the programme's bank first and landed byte-identical; no landed
file is edited by it.

## What A2 is

The CORE of (a). For a tower of number fields `ℚ ⊆ K ⊆ L` and a
basis `c : Basis κ K L` forming an integral basis — the elementwise
integrality half `hc` (A1's hypothesis) together with the span
half `hspan`: the `𝓞 K`-span of `c` in `L` is `𝓞 L` — A2 proves:

1. The trace-dual basis exists at the pin: `BSD_A2_dualBasis c`,
   Mathlib's `LinearMap.BilinForm.dualBasis` of the trace form
   (`traceForm_nondegenerate` supplies nondegeneracy),
   with the pairing `Tr(dualBasis i * c j) = if j = i then 1
   else 0` (`BSD_A2_trace_dualBasis_mul`), the expansion
   `x = ∑ i, Tr(x * c i) • dualBasis i`
   (`BSD_A2_sum_trace_dualBasis`), and the coordinate formula
   `(dualBasis c).repr x i = Tr(x * c i)`
   (`BSD_A2_repr_dualBasis`).
2. The determinant identity at the submodule-dual level: the
   determinant of `c` measured against the dual basis is the
   discriminant, `(dualBasis c).det c = Algebra.discr K c`
   (`BSD_A2_det_dualBasis`), and the dual determinant measured
   back against `c` is its inverse, `c.det (dualBasis c) =
   (Algebra.discr K c)⁻¹` (`BSD_A2_det_dualBasis_inv`); hence
   `discr * (dual index determinant) = 1`
   (`BSD_A2_discr_mul_dualDet`): the discriminant is the element
   whose inverse is the dual index determinant.
3. The headline, in `𝓞 K`: the transported dual determinant
   element `BSD_A2_dualDetElem c hc` equals A1's `discrElem`
   (`BSD_A2_dualDetElem_eq`), so A1's discriminant ideal is the
   span of the dual determinant:
   `BSD_A1_discrIdeal c hc = Ideal.span {BSD_A2_dualDetElem c hc}`
   (`BSD_A2_discrIdeal_eq`).
4. The dual description of the different: the trace dual of
   `𝓞 L`, restricted to `𝓞 K`, is the `𝓞 K`-span of the dual
   basis (`BSD_A2_traceDual_one_restrictScalars`), and through
   the pin's `coeIdeal_differentIdeal` + `coe_dual_one` this is
   the inverse of the different ideal:
   `(((differentIdeal (𝓞 K) (𝓞 L))⁻¹ : FractionalIdeal …) :
   Submodule (𝓞 L) L)` restricted to `𝓞 K` is that same span
   (`BSD_A2_differentIdeal_inv_restrictScalars`).

## Local instances (recorded, not hidden)

Three AKLB instances the pin does not carry for `A = 𝓞 K`,
`B = 𝓞 L` are proved in §1 and registered as LOCAL instances of
this file only: `IsScalarTower (𝓞 K) (𝓞 L) L`,
`NoZeroSMulDivisors (𝓞 K) (𝓞 L)`, and
`IsIntegralClosure (𝓞 L) (𝓞 K) L` (the last by the pin's
`IsIntegralClosure.tower_top` over `ℤ`). They do not leave this
file; A3/A4 supply their own where needed.

## What A2 is not

It is not (a): the identification
`Ideal.span {discrElem c} = Ideal.relNorm (𝓞 K)
(differentIdeal (𝓞 K) (𝓞 L))` is A4's assembly, standing on A3
(the relNorm computation) as well as this file. No finiteness
of any Selmer group or of any H¹ is claimed anywhere in the
programme until Hermite + class group + units + the engine have
all gated. Fixed-field identification stays with item 3b;
nothing here asserts it. No bundled Kummer `AddMonoidHom` term
is assumed (carry-forward rule). Route 3 (re-scoping H3) is
held by David's ruling and is not used here. No `axiom`, no
`opaque`, no `sorry`, no `native_decide` in this file.

BSD: OPEN (Clay). Classical trio. No Clay claim.

PORT NOTE (Route 1 S1, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim.
Repairs: (1) `Basis` -> `Module.Basis` in binder types and the
`BSD_A2_dualBasis` return type, and `Basis.det_apply` /
`Basis.toMatrix_apply` / `Basis.toMatrix_mul_toMatrix_flip` ->
`Module.Basis.*` (Basis moved into the Module namespace at this
pin); (2) `NoZeroSMulDivisors.of_algebraMap_injective` is removed
at this pin and `NoZeroSMulDivisors.algebraMap_injective` is
renamed `FaithfulSMul.algebraMap_injective` — the
`BSD_A2_noZeroSMulDivisors_ringOfIntegers` proof is rebuilt on the
class constructor with the same composite-injectivity argument
read through `FaithfulSMul.algebraMap_injective` (one proof
repair, statement unchanged); (3)
`LinearMap.BilinForm.apply_dualBasis_left` and
`LinearMap.BilinForm.dualBasis_repr_apply` take the bilinear form
implicitly at this pin — the explicit trace-form argument is
dropped at both call sites; (4) `Finsupp.not_mem_support_iff` ->
`Finsupp.notMem_support_iff`. Original header above carried
verbatim.
-/

namespace Towers.BSD

open scoped NumberField nonZeroDivisors

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-! ### §1. Local AKLB instances for `𝓞 K ⊆ 𝓞 L ⊆ L` -/

/-- **A2 plumbing** — the scalar tower `𝓞 K → 𝓞 L → L`, which the
pin does not carry as an instance. The composite is the pin's own
`Algebra (𝓞 K) L` (the ring-of-integers algebra of `Basic.lean:90`),
checked by the `𝓞 K → K → L` tower and the definitional behaviour
of `RingOfIntegers.mapRingHom`. Local instance of this file only. -/
theorem BSD_A2_isScalarTower_ringOfIntegers : IsScalarTower (𝓞 K) (𝓞 L) L :=
  IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K L x]
    rfl

attribute [local instance] BSD_A2_isScalarTower_ringOfIntegers

/-- **A2 plumbing** — `NoZeroSMulDivisors (𝓞 K) (𝓞 L)`, which the
pin does not carry as an instance: the algebra map `𝓞 K → 𝓞 L` is
injective because its composite with `𝓞 L → L` is the injective
`𝓞 K → K → L`. Local instance of this file only. -/
theorem BSD_A2_noZeroSMulDivisors_ringOfIntegers :
    NoZeroSMulDivisors (𝓞 K) (𝓞 L) :=
  by
  refine ⟨fun {c x} h => ?_⟩
  by_cases hc : c = 0
  · exact Or.inl hc
  · right
    have hinj : Function.Injective (algebraMap (𝓞 L) L) :=
      FaithfulSMul.algebraMap_injective (𝓞 L) L
    apply hinj
    rw [map_zero]
    have hmap : algebraMap (𝓞 L) L (c • x) = 0 := by rw [h]; exact map_zero _
    have key := IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L c
    rw [Algebra.smul_def, map_mul, key.symm] at hmap
    rcases mul_eq_zero.mp hmap with h1 | h1
    · exfalso; apply hc
      apply FaithfulSMul.algebraMap_injective (𝓞 K) K
      rw [map_zero]
      exact (algebraMap K L).injective (by rw [map_zero]; exact h1)
    · exact h1

attribute [local instance] BSD_A2_noZeroSMulDivisors_ringOfIntegers

/-- **A2 plumbing** — `𝓞 L` is an integral closure of `𝓞 K` in
`L`, by the pin's tower theorem over `ℤ` (`𝓞 L` is the integral
closure of `ℤ` in `L`, and `𝓞 K` is integral over `ℤ`). Local
instance of this file only. -/
theorem BSD_A2_isIntegralClosure_ringOfIntegers :
    IsIntegralClosure (𝓞 L) (𝓞 K) L :=
  IsIntegralClosure.tower_top (R := ℤ)

attribute [local instance] BSD_A2_isIntegralClosure_ringOfIntegers

/-! ### §2. The trace-dual basis -/

/-- **A2 — the trace-dual basis** of `c`: the pin's
`LinearMap.BilinForm.dualBasis` for the trace form
`Algebra.traceForm K L`, nondegenerate by
`traceForm_nondegenerate`. -/
noncomputable def BSD_A2_dualBasis (c : Module.Basis κ K L) : Module.Basis κ K L :=
  (Algebra.traceForm K L).dualBasis (traceForm_nondegenerate K L) c

/-- **A2 — the pairing.** `Tr(dualBasis i * c j) = if j = i then
1 else 0`: the dual basis is dual to `c` under the trace form. -/
theorem BSD_A2_trace_dualBasis_mul (c : Module.Basis κ K L) (i j : κ) :
    Algebra.trace K L (BSD_A2_dualBasis c i * c j) = if j = i then 1 else 0 := by
  have h := LinearMap.BilinForm.apply_dualBasis_left
    (traceForm_nondegenerate K L) c i j
  rwa [Algebra.traceForm_apply] at h

/-- **A2 — the pairing, other side.** `Tr(c i * dualBasis j) =
if i = j then 1 else 0`, from the pairing and commutativity. -/
theorem BSD_A2_trace_mul_dualBasis (c : Module.Basis κ K L) (i j : κ) :
    Algebra.trace K L (c i * BSD_A2_dualBasis c j) = if i = j then 1 else 0 := by
  rw [mul_comm]
  exact BSD_A2_trace_dualBasis_mul c j i

/-- **A2 — coordinates against the dual basis.** The `i`-th
coordinate of `x` in the dual basis is `Tr(x * c i)`: the pin's
`dualBasis_repr_apply` read through `traceForm_apply`. -/
theorem BSD_A2_repr_dualBasis (c : Module.Basis κ K L) (x : L) (i : κ) :
    (BSD_A2_dualBasis c).repr x i = Algebra.trace K L (x * c i) := by
  have h := LinearMap.BilinForm.dualBasis_repr_apply
    (traceForm_nondegenerate K L) c x i
  rwa [Algebra.traceForm_apply] at h

/-- **A2 — the expansion.** Every `x : L` is the combination of
the dual basis with coefficients `Tr(x * c i)`. -/
theorem BSD_A2_sum_trace_dualBasis (c : Module.Basis κ K L) (x : L) :
    x = ∑ i, (Algebra.trace K L (x * c i)) • BSD_A2_dualBasis c i := by
  conv_lhs => rw [← (BSD_A2_dualBasis c).sum_repr x]
  exact Finset.sum_congr rfl fun i _ => by rw [BSD_A2_repr_dualBasis]

/-! ### §3. The determinant identity -/

/-- **A2 — the dual-basis determinant identity.** The determinant
of `c` measured against the dual basis is the discriminant:
`(dualBasis c).det c = Algebra.discr K c`. The transition matrix
is the transpose of the trace matrix (coordinates by
`BSD_A2_repr_dualBasis`), and `Matrix.det_transpose` +
`Algebra.discr_def` finish. -/
theorem BSD_A2_det_dualBasis (c : Module.Basis κ K L) :
    (BSD_A2_dualBasis c).det ⇑c = Algebra.discr K ⇑c := by
  have hM : (BSD_A2_dualBasis c).toMatrix ⇑c
      = Matrix.transpose (Algebra.traceMatrix K ⇑c) := by
    ext i j
    rw [Module.Basis.toMatrix_apply, BSD_A2_repr_dualBasis, Matrix.transpose_apply,
      Algebra.traceMatrix_apply, Algebra.traceForm_apply]
  rw [Module.Basis.det_apply, hM, Matrix.det_transpose, Algebra.discr_def]

/-- **A2 — the dual determinant, measured back.** `c.det
(dualBasis c) = (Algebra.discr K c)⁻¹`: the two transition
matrices are inverse (`Module.Basis.toMatrix_mul_toMatrix_flip`), so
their determinants multiply to `1`, and the forward determinant
is the discriminant. This determinant — of the dual basis
measured against `c` — is the dual index determinant. -/
theorem BSD_A2_det_dualBasis_inv (c : Module.Basis κ K L) :
    c.det ⇑(BSD_A2_dualBasis c) = (Algebra.discr K ⇑c)⁻¹ := by
  have h2 := congrArg Matrix.det
    (Module.Basis.toMatrix_mul_toMatrix_flip c (BSD_A2_dualBasis c))
  rw [Matrix.det_mul, Matrix.det_one] at h2
  simp only [← Module.Basis.det_apply] at h2
  rw [BSD_A2_det_dualBasis] at h2
  exact eq_inv_of_mul_eq_one_left h2

/-- **A2 — discriminant times dual index is `1`.** The
discriminant is the element whose inverse is the dual index
determinant `c.det (dualBasis c)`. -/
theorem BSD_A2_discr_mul_dualDet (c : Module.Basis κ K L) :
    (Algebra.discr K ⇑c) * (c.det ⇑(BSD_A2_dualBasis c)) = 1 := by
  rw [BSD_A2_det_dualBasis_inv]
  exact mul_inv_cancel₀ (Algebra.discr_not_zero_of_basis K c)

/-! ### §4. The headline in `𝓞 K`: the discriminant ideal is the
span of the dual determinant -/

/-- **A2 — integrality of the dual determinant.** The dual
determinant `(dualBasis c).det c` is integral over `𝓞 K`: it is
the discriminant (`BSD_A2_det_dualBasis`), integral by A1. -/
theorem BSD_A2_isIntegral_det_dualBasis (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i)) :
    IsIntegral (𝓞 K) ((BSD_A2_dualBasis c).det ⇑c) := by
  rw [BSD_A2_det_dualBasis]
  exact BSD_A1_isIntegral_discr c hc

/-- **A2 — the transported dual determinant element**: the
element of `𝓞 K` whose image in `K` is the dual determinant
`(dualBasis c).det c`, supplied by its integrality and the
integral closedness of `𝓞 K` in `K` — A1's transport, applied
to the dual determinant. -/
noncomputable def BSD_A2_dualDetElem (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i)) : 𝓞 K :=
  Classical.choose (IsIntegrallyClosed.isIntegral_iff.1
    (BSD_A2_isIntegral_det_dualBasis c hc))

/-- **A2 — transport identity for the dual determinant.** -/
theorem BSD_A2_algebraMap_dualDetElem (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i)) :
    algebraMap (𝓞 K) K (BSD_A2_dualDetElem c hc)
      = (BSD_A2_dualBasis c).det ⇑c :=
  Classical.choose_spec (IsIntegrallyClosed.isIntegral_iff.1
    (BSD_A2_isIntegral_det_dualBasis c hc))

/-- **A2 — the transported dual determinant IS A1's
`discrElem`.** Both elements of `𝓞 K` map to the discriminant in
`K` — the dual determinant by `BSD_A2_det_dualBasis`, `discrElem`
by A1's transport identity — and `algebraMap (𝓞 K) K` is
injective. -/
theorem BSD_A2_dualDetElem_eq (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i)) :
    BSD_A2_dualDetElem c hc = BSD_A1_discrElem c hc := by
  apply FaithfulSMul.algebraMap_injective (𝓞 K) K
  rw [BSD_A2_algebraMap_dualDetElem, BSD_A2_det_dualBasis,
    BSD_A1_algebraMap_discrElem]

/-- **A2 — HEADLINE.** A1's discriminant ideal is the span of
the transported dual determinant:
`BSD_A1_discrIdeal c hc = Ideal.span {BSD_A2_dualDetElem c hc}`.
Together with `BSD_A2_discr_mul_dualDet` — the discriminant is
the element whose inverse is the dual index determinant — this
is the dual-basis determinant identity in the form A4's assembly
consumes: `span {discrElem c}` tied to the dual description. -/
theorem BSD_A2_discrIdeal_eq (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i)) :
    BSD_A1_discrIdeal c hc = Ideal.span {BSD_A2_dualDetElem c hc} := by
  show Ideal.span {BSD_A1_discrElem c hc} = Ideal.span {BSD_A2_dualDetElem c hc}
  rw [BSD_A2_dualDetElem_eq]

/-! ### §5. The trace dual of `𝓞 L` is the span of the dual basis -/

/-- **A2 — the dual module, identified.** Under the integral
basis package (`hc` + `hspan`), the trace dual of `𝓞 L` —
`Submodule.traceDual (𝓞 K) K (1 : Submodule (𝓞 L) L)`, which is
the different's dual description — restricted to `𝓞 K` is
exactly the `𝓞 K`-span of the dual basis. The `⊆` direction is
the expansion `BSD_A2_sum_trace_dualBasis` with coefficients in
`𝓞 K` by duality; the `⊇` direction is the pairing: a dual basis
element pairs with every `𝓞 K`-combination of `c` into `𝓞 K`. -/
theorem BSD_A2_traceDual_one_restrictScalars (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K)) :
    (Submodule.traceDual (𝓞 K) K (1 : Submodule (𝓞 L) L)).restrictScalars (𝓞 K) =
      Submodule.span (𝓞 K) (Set.range ⇑(BSD_A2_dualBasis c)) := by
  have hsmul : ∀ (b : 𝓞 K) (z : L),
      (algebraMap (𝓞 K) K b) • z = b • z := by
    intro b z
    simp only [Algebra.smul_def, IsScalarTower.algebraMap_apply (𝓞 K) K L]
  apply le_antisymm
  · intro x hx
    rw [Submodule.restrictScalars_mem, Submodule.mem_traceDual] at hx
    have hci : ∀ i, c i ∈ (1 : Submodule (𝓞 L) L) := by
      intro i
      have hi : c i ∈ Submodule.span (𝓞 K) (Set.range ⇑c) :=
        Submodule.subset_span (Set.mem_range_self i)
      rw [hspan] at hi
      rwa [Submodule.restrictScalars_mem] at hi
    have hcoef : ∀ i, ∃ a : 𝓞 K,
        algebraMap (𝓞 K) K a = Algebra.trace K L (x * c i) := by
      intro i
      have hxi := hx (c i) (hci i)
      rwa [Algebra.traceForm_apply] at hxi
    choose a ha using hcoef
    rw [BSD_A2_sum_trace_dualBasis c x]
    apply sum_mem
    intro i _
    rw [← ha i, hsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  · rw [Submodule.span_le]
    rintro z ⟨i, rfl⟩
    rw [SetLike.mem_coe, Submodule.restrictScalars_mem, Submodule.mem_traceDual]
    intro a ha
    have ha' : a ∈ Submodule.span (𝓞 K) (Set.range ⇑c) := by
      rw [hspan]
      exact (Submodule.restrictScalars_mem (𝓞 K) _ _).mpr ha
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at ha'
    obtain ⟨f, rfl⟩ := ha'
    have hterm : ∀ (b : 𝓞 K) (m : κ),
        Algebra.trace K L (BSD_A2_dualBasis c i * (b • c m))
          = algebraMap (𝓞 K) K b * (if m = i then 1 else 0) := by
      intro b m
      rw [Algebra.smul_def, mul_left_comm,
        IsScalarTower.algebraMap_apply (𝓞 K) K L, ← Algebra.smul_def,
        LinearMap.map_smul, smul_eq_mul, BSD_A2_trace_dualBasis_mul]
    have hsum : (f.sum fun m b => b • c m)
        = ∑ m ∈ f.support, f m • c m := rfl
    have hcalc : Algebra.traceForm K L (BSD_A2_dualBasis c i)
        (f.sum fun m b => b • c m) = algebraMap (𝓞 K) K (f i) := by
      calc Algebra.traceForm K L (BSD_A2_dualBasis c i)
            (f.sum fun m b => b • c m)
          = ∑ m ∈ f.support,
              algebraMap (𝓞 K) K (f m) * (if m = i then 1 else 0) := by
            rw [Algebra.traceForm_apply, hsum, Finset.mul_sum, map_sum]
            exact Finset.sum_congr rfl fun m _ => hterm (f m) m
        _ = algebraMap (𝓞 K) K (f i) * (if i = i then 1 else 0) :=
            Finset.sum_eq_single i
              (fun m _ hm => by rw [if_neg hm, mul_zero])
              (fun hi => by simp [(Finsupp.notMem_support_iff).mp hi])
        _ = algebraMap (𝓞 K) K (f i) := by rw [if_pos rfl, mul_one]
    rw [hcalc]
    exact RingHom.mem_range.mpr ⟨f i, rfl⟩

/-! ### §6. The different, through its dual description -/

/-- **A2 — the dual of `1` is the trace dual.** The pin's
`FractionalIdeal.coe_dual_one`, named for A4: the fractional
ideal dual of `1`, as a submodule, is `Submodule.traceDual
(𝓞 K) K 1`. -/
theorem BSD_A2_dual_one_eq :
    (FractionalIdeal.dual (𝓞 K) K (1 : FractionalIdeal (𝓞 L)⁰ L) :
      Submodule (𝓞 L) L) =
      Submodule.traceDual (𝓞 K) K 1 :=
  FractionalIdeal.coe_dual_one (𝓞 K) K L (𝓞 L)

/-- **A2 — the dual of `1` is the inverse of the different.**
The pin's `coeIdeal_differentIdeal`, inverted and named for
A4: `FractionalIdeal.dual (𝓞 K) K 1 = ((differentIdeal (𝓞 K)
(𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L)⁻¹`. -/
theorem BSD_A2_dual_eq_inv_differentIdeal :
    FractionalIdeal.dual (𝓞 K) K (1 : FractionalIdeal (𝓞 L)⁰ L) =
      ((differentIdeal (𝓞 K) (𝓞 L) : FractionalIdeal (𝓞 L)⁰ L))⁻¹ := by
  rw [coeIdeal_differentIdeal (𝓞 K) K L (𝓞 L), inv_inv]

/-- **A2 — the different's inverse, identified.** Under the
integral basis package, the inverse of the different ideal —
as a submodule of `L`, restricted to `𝓞 K` — is the `𝓞 K`-span
of the dual basis: §5 read through the pin's identification of
the different with the inverse dual (`BSD_A2_dual_one_eq`,
`BSD_A2_dual_eq_inv_differentIdeal`). This is the form in which
A3's relNorm computation and A4's assembly consume the dual
description of the different. -/
theorem BSD_A2_differentIdeal_inv_restrictScalars (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K)) :
    ((↑((differentIdeal (𝓞 K) (𝓞 L) : FractionalIdeal (𝓞 L)⁰ L)⁻¹) :
      Submodule (𝓞 L) L)).restrictScalars (𝓞 K) =
      Submodule.span (𝓞 K) (Set.range ⇑(BSD_A2_dualBasis c)) := by
  have h1 : (↑((differentIdeal (𝓞 K) (𝓞 L) : FractionalIdeal (𝓞 L)⁰ L)⁻¹) :
      Submodule (𝓞 L) L) = Submodule.traceDual (𝓞 K) K 1 := by
    rw [← BSD_A2_dual_eq_inv_differentIdeal]
    exact BSD_A2_dual_one_eq
  rw [h1]
  exact BSD_A2_traceDual_one_restrictScalars c hc hspan

end Towers.BSD
