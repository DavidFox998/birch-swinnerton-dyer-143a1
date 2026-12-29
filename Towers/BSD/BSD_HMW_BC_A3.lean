import Mathlib
import Towers.BSD.BSD_HMW_BC_A1
import Towers.BSD.BSD_HMW_BC_A2

/-!
# BSD_HMW_BC_A3 — (a) programme Step 3 (A3): the relative norm of the different

PIN: build-head tree, Lean / Mathlib **v4.12.0**. Imports: Mathlib,
`Towers.BSD.BSD_HMW_BC_A1` (landed, `dbd9d714…`),
`Towers.BSD.BSD_HMW_BC_A2` (landed, `791ec8d4…`). One module of the
BC programme (Route 1 of David's 2026-12-11 ruling) inside the hMW
programme on build-head. Frozen target (BC-PROGRAMME-SCOPING, A3):
the computation of `Ideal.relNorm (𝓞 K) (differentIdeal (𝓞 K) (𝓞 L))`
in the form A4's assembly consumes toward (a):
`Ideal.span {discrElem c} = Ideal.relNorm (𝓞 K) (differentIdeal (𝓞 K) (𝓞 L))`,
where `discrElem` is A1's `BSD_A1_discrElem c hc`.

## Verdict: A3 is OPEN — the reverse inclusion is the exact piece still missing

What this module proves, under A2's hypothesis package (a basis
`c : Basis κ K L`, `hc : ∀ i, IsIntegral (𝓞 K) (c i)`, and
`hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
(1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K)`):

* (§0) the integral basis `BSD_A3_intBasis` of `𝓞 L` over `𝓞 K`
  attached to the package, with `Module.Free` / `Module.Finite`
  derived (`BSD_A3_free`, `BSD_A3_finite`);
* (§1) norm compatibility in algebra towers
  (`BSD_A3_norm_map`), applied to `(𝓞 K, 𝓞 L, K, L)` and to
  `(ℤ, 𝓞 K, ℚ, K)`;
* (§2–§3) the inclusion
  `Ideal.relNorm (𝓞 K) (differentIdeal (𝓞 K) (𝓞 L)) ≤
  BSD_A1_discrIdeal c hc` (`BSD_A3_relNorm_different_le`), by a
  determinant argument through A2's dual basis;
* (§3b) the numeric right-hand side
  `(Ideal.absNorm (BSD_A1_discrIdeal c hc) : ℚ) =
  |Algebra.norm ℚ (Algebra.discr K ⇑c)|`
  (`BSD_A3_absNorm_discrIdeal`);
* (§3c) the sandwich's lower bound
  `(BSD_A1_discrIdeal c hc) ^ Fintype.card κ ≤
  Ideal.relNorm (𝓞 K) (differentIdeal (𝓞 K) (𝓞 L))`
  (`BSD_A3_pow_discrIdeal_le_relNorm`), via the adjugate identity
  `Matrix.adjugate (Algebra.traceMatrix K ⇑c) =
  Algebra.discr K ⇑c • (dual Gram matrix)` and
  `BSD_A3_discrElem_mem_different`.

THE EXACT PIECE STILL MISSING is the reverse inclusion at the
ideal level:
`BSD_A1_discrIdeal c hc ≤ Ideal.relNorm (𝓞 K) (differentIdeal (𝓞 K) (𝓞 L))`.
Given §3 and Dedekind multiplicativity of `Ideal.absNorm`, it is
equivalent to the numeric identity
`Ideal.absNorm (Ideal.relNorm (𝓞 K) (differentIdeal (𝓞 K) (𝓞 L)))
= |Algebra.norm ℚ (Algebra.discr K ⇑c)|`,
and to the prime-local norm identity at each maximal ideal of
`𝓞 K`. Every route to it at this pin — prime-local via
`spanNorm_localization`, prime factorisation of the relNorm,
absNorm transitivity in the tower, local monogenicity — terminates
at local different/trace theory that does not exist at v4.12.0
(no `relNorm` of a prime, no localised different compatibility,
no semilocal decomposition for this ideal in Mathlib; verified by
census of `Mathlib/RingTheory/Ideal/Norm.lean` and
`Mathlib/RingTheory/DedekindDomain/Different.lean`). That theory
is the BC programme's own (b)-stage content (B1 prime-local
reformulation; B2/B3 the bridges). A4's assembly therefore still
carries this one inclusion as its named gap; this module does not
close the (a) equality, and does not claim to.

AMBIGUITY (named per the fire; resolved by the canonical reading
the A1/A2 landings fix): the frozen A3 statement's
`Ideal.relNorm (𝓞 K)` elaborates only under `Module.Free (𝓞 K)
(𝓞 L)` and `Module.Finite (𝓞 K) (𝓞 L)` instances, and no global
such instances exist at this pin (only `Module.Free ℤ (𝓞 K)` is
global). A3's statements are therefore made under A2's hypothesis
package, the two classes derived from the package in §0 and taken
as instance arguments where a statement needs them (§3, §3c.8).
Both classes are `Prop`-valued, so the statements are independent
of the instance chosen.

ROUTE NOTE: the scoping priced A3 as "relNorm via spanNorm
prime-localisation". The proved inclusion goes by the pin's own
unfolding `Ideal.relNorm_apply` (relNorm is the span of the
element norms — the spanNorm content) plus a global
determinant/dual-basis argument from A2's machinery. The
prime-local computation is exactly the missing reverse half.

CENSUS CORRECTION (flagged here; the scoping is not amended): the
BC scoping's framing line for (a) — "no mathematical input is
missing; what is missing is the formalisation itself" — is
measured inaccurate for A3's reverse half: the local
different/trace theory is a mathematical input, absent at the pin
and staged as (b)-programme content in the same scoping.

PORT NOTE (Route 1 S1, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim.
Repairs: (1) `Basis` -> `Module.Basis` in binder types and the
`BSD_A3_intBasis` return type, and `Basis.det_apply` /
`Basis.det_comp` / `Basis.localizationLocalization_apply` /
`Basis.mk` / `Basis.mk_apply` / `Basis.repr_linearCombination` /
`Basis.toMatrix_apply` -> `Module.Basis.*` (Basis moved into the
Module namespace at this pin); (2) `Int.cast_natAbs` ->
`Nat.cast_natAbs`; (3) `Matrix.mul_eq_one_comm` -> the root
`mul_eq_one_comm`; (4) `FiniteDimensional.finrank_eq_card_basis`
-> `Module.finrank_eq_card_basis`; (5) `Ideal.relNorm` is now
spanned by `Algebra.intNorm` values — in
`BSD_A3_relNorm_different_le` the membership goal is rewritten by
`Algebra.intNorm_eq_norm` before the original term applies;
(6) `Submodule.span_induction` at this pin takes the membership
argument last and its add/smul cases carry the membership proofs
as extra binders — the call in `BSD_A3_discrElem_mem_different`
is reordered and the two case intros extended accordingly;
(7) in `BSD_A3_norm_mem_discrIdeal` the `mapMatrix` entry identity
is proved by `rfl` and then rewritten by the original
`BSD_A3_repr_map` / `hz` / `Module.Basis.toMatrix_apply` steps
(the pin's `RingHom.mapMatrix_apply` simp form no longer fires
there). Original header above carried verbatim.
-/

namespace Towers.BSD

open scoped NumberField

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] BSD_A2_isScalarTower_ringOfIntegers
attribute [local instance] BSD_A2_noZeroSMulDivisors_ringOfIntegers
attribute [local instance] BSD_A2_isIntegralClosure_ringOfIntegers

/-- **A3 §0 — the integral elements.** The element of `𝓞 L` above
`c i`, supplied by the landed `IsIntegralClosure (𝓞 L) (𝓞 K) L`
(A2 §1) from the integrality `hc i`. -/
noncomputable def BSD_A3_intElem (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i)) (i : κ) : 𝓞 L :=
  IsIntegralClosure.mk' (𝓞 L) (c i) (hc i)

theorem BSD_A3_intElem_spec (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i)) (i : κ) :
    algebraMap (𝓞 L) L (BSD_A3_intElem c hc i) = c i :=
  IsIntegralClosure.algebraMap_mk' (𝓞 L) (c i) (hc i)

/-- Auxiliary: the `𝓞 K`-action on `L` is the `K`-action through the
coercion `𝓞 K → K`. -/
theorem BSD_A3_smul_coe (a : 𝓞 K) (x : L) :
    a • x = (algebraMap (𝓞 K) K a) • x := by
  simp only [Algebra.smul_def, IsScalarTower.algebraMap_eq (𝓞 K) K L,
    RingHom.comp_apply]

/-- The basis `c` of `L/K`, seen as a family in `L`, is linearly
independent over the subring `𝓞 K`. -/
theorem BSD_A3_linearIndependent_scalars (c : Module.Basis κ K L) :
    LinearIndependent (𝓞 K) (⇑c : κ → L) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hgK : ∑ j ∈ s, (algebraMap (𝓞 K) K (g j)) • c j = 0 := by
    have h := hg
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [BSD_A3_smul_coe]
  have h2 : algebraMap (𝓞 K) K (g i) = 0 :=
    (linearIndependent_iff'.1 c.linearIndependent) s
      (fun j => algebraMap (𝓞 K) K (g j)) hgK i hi
  have h3 : algebraMap (𝓞 K) K (g i) = algebraMap (𝓞 K) K 0 := by
    rw [h2, map_zero]
  exact (IsFractionRing.injective (𝓞 K) K) h3

/-- The integral family `BSD_A3_intElem c hc` is linearly independent
over `𝓞 K` in `𝓞 L`. -/
theorem BSD_A3_linearIndependent_intBasis (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i)) :
    LinearIndependent (𝓞 K) (fun i => BSD_A3_intElem c hc i) := by
  apply LinearIndependent.of_comp
    ((Algebra.linearMap (𝓞 L) L).restrictScalars (𝓞 K))
  have hcomp : ((Algebra.linearMap (𝓞 L) L).restrictScalars (𝓞 K) ∘
      fun i => BSD_A3_intElem c hc i) = ⇑c := by
    funext i
    exact BSD_A3_intElem_spec c hc i
  rw [hcomp]
  exact BSD_A3_linearIndependent_scalars c

/-- The integral family spans `𝓞 L` over `𝓞 K`, given the span half
`hspan` of the integral-basis package. -/
theorem BSD_A3_span_intBasis (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K)) :
    Submodule.span (𝓞 K) (Set.range (fun i => BSD_A3_intElem c hc i)) =
      ⊤ := by
  have hcomp : ((Algebra.linearMap (𝓞 L) L).restrictScalars (𝓞 K) ∘
      fun i => BSD_A3_intElem c hc i) = ⇑c := by
    funext i
    exact BSD_A3_intElem_spec c hc i
  have hginj : Function.Injective
      ((Algebra.linearMap (𝓞 L) L).restrictScalars (𝓞 K)) :=
    fun x y h => (IsFractionRing.injective (𝓞 L) L) h
  have hmap : (Submodule.span (𝓞 K)
        (Set.range (fun i => BSD_A3_intElem c hc i))).map
        ((Algebra.linearMap (𝓞 L) L).restrictScalars (𝓞 K)) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K) := by
    rw [Submodule.map_span, ← hspan, ← Set.range_comp, hcomp]
  have htop : (⊤ : Submodule (𝓞 K) (𝓞 L)).map
        ((Algebra.linearMap (𝓞 L) L).restrictScalars (𝓞 K)) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K) := by
    rw [Submodule.map_top]
    ext y
    constructor
    · rintro ⟨x, hx⟩
      show y ∈ (1 : Submodule (𝓞 L) L)
      rw [Submodule.one_eq_range]
      exact ⟨x, hx⟩
    · intro hy
      have hy2 : y ∈ (1 : Submodule (𝓞 L) L) := hy
      rw [Submodule.one_eq_range] at hy2
      obtain ⟨x, hx⟩ := hy2
      exact ⟨x, hx⟩
  exact (Submodule.map_injective_of_injective hginj) (hmap.trans htop.symm)

/-- **A3 §0 — the integral basis.** The basis of `𝓞 L` over `𝓞 K`
transported from the integral-basis package `(c, hc, hspan)`. -/
noncomputable def BSD_A3_intBasis (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K)) :
    Module.Basis κ (𝓞 K) (𝓞 L) :=
  Module.Basis.mk (BSD_A3_linearIndependent_intBasis c hc)
    (le_of_eq (BSD_A3_span_intBasis c hc hspan).symm)

theorem BSD_A3_intBasis_apply (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K)) (i : κ) :
    algebraMap (𝓞 L) L (BSD_A3_intBasis c hc hspan i) = c i := by
  simp only [BSD_A3_intBasis, Module.Basis.mk_apply]
  exact BSD_A3_intElem_spec c hc i

/-- The freeness instance for `𝓞 L` over `𝓞 K` derived from the
integral-basis package. At this pin there is no global
`Module.Free (𝓞 K) (𝓞 L)` instance; `Ideal.relNorm (𝓞 K)` in A3's
statements is elaborated under this derived instance. `Module.Free`
is a `Prop`-valued class, so the resulting statements do not depend
on the instance chosen. -/
theorem BSD_A3_free (c : Module.Basis κ K L) (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K)) :
    Module.Free (𝓞 K) (𝓞 L) :=
  Module.Free.of_basis (BSD_A3_intBasis c hc hspan)

/-- The finiteness instance for `𝓞 L` over `𝓞 K` derived from the
integral-basis package. -/
theorem BSD_A3_finite (c : Module.Basis κ K L) (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K)) :
    Module.Finite (𝓞 K) (𝓞 L) :=
  Module.Finite.of_basis (BSD_A3_intBasis c hc hspan)

section NormCompat

variable {A B F E : Type*} [CommRing A] [CommRing B] [Field F] [Field E]
  [Algebra A F] [Algebra B E] [Algebra A B] [Algebra F E] [Algebra A E]
  [IsScalarTower A B E] [IsScalarTower A F E] [IsFractionRing A F]
  [IsFractionRing B E] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Auxiliary (general tower form): the `A`-action on `E` is the
`F`-action through `A → F`. -/
theorem BSD_A3_smul_coe_gen (a : A) (y : E) :
    a • y = (algebraMap A F a) • y := by
  simp only [Algebra.smul_def, IsScalarTower.algebraMap_eq A F E,
    RingHom.comp_apply]

/-- Auxiliary (general tower form): `algebraMap B E` intertwines the
`A`-actions. -/
theorem BSD_A3_algebraMap_smul (a : A) (w : B) :
    algebraMap B E (a • w) = (algebraMap A F a) • algebraMap B E w := by
  have h1 : algebraMap B E (a • w) = algebraMap A E a * algebraMap B E w := by
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply A B E a]
  rw [h1, Algebra.smul_def, ← IsScalarTower.algebraMap_apply A F E a]

/-- **A3 §1 (general tower form) — repr compatibility.** Coordinates
of an element of the integral ring `B` in an `A`-basis map to the
coordinates of its image in `E` in the transported `F`-basis. -/
theorem BSD_A3_repr_map (bB : Module.Basis ι A B) (bE : Module.Basis ι F E)
    (hcompat : ∀ i, algebraMap B E (bB i) = bE i) (z : B) (i : ι) :
    algebraMap A F (bB.repr z i) = bE.repr (algebraMap B E z) i := by
  have h1 : algebraMap B E z =
      ∑ j, (algebraMap A F (bB.repr z j)) • bE j := by
    have h2 : algebraMap B E z =
        algebraMap B E (∑ j, bB.repr z j • bB j) := by rw [bB.sum_repr]
    rw [h2, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [BSD_A3_algebraMap_smul (F := F) (E := E) (bB.repr z j) (bB j),
      hcompat]
  have hlc : Finsupp.linearCombination F (⇑bE)
      ((bB.repr z).mapRange (algebraMap A F) (map_zero _)) =
        algebraMap B E z := by
    rw [Finsupp.linearCombination_apply, h1,
      Finsupp.sum_fintype _ _ (fun i => zero_smul F (bE i))]
    simp only [Finsupp.mapRange_apply]
  have hfin : bE.repr (algebraMap B E z) =
      (bB.repr z).mapRange (algebraMap A F) (map_zero _) := by
    rw [← hlc, Module.Basis.repr_linearCombination]
  have hi : bE.repr (algebraMap B E z) i =
      algebraMap A F (bB.repr z i) := by
    rw [hfin]
    simp only [Finsupp.mapRange_apply]
  exact hi.symm

/-- **A3 §1 (general tower form) — norm compatibility.** The norm
from `B` to `A` maps to the norm from `E` to `F`. -/
theorem BSD_A3_norm_map (bB : Module.Basis ι A B) (bE : Module.Basis ι F E)
    (hcompat : ∀ i, algebraMap B E (bB i) = bE i) (x : B) :
    algebraMap A F (Algebra.norm A x) =
      Algebra.norm F (algebraMap B E x) := by
  rw [Algebra.norm_eq_matrix_det bB x,
    Algebra.norm_eq_matrix_det bE (algebraMap B E x), RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply,
    Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply,
    Algebra.coe_lmul_eq_mul, LinearMap.mul_apply',
    BSD_A3_repr_map bB bE hcompat, map_mul, hcompat]

end NormCompat

/-- **A3 §1 — norm compatibility for the tower `K ⊆ L`.** -/
theorem BSD_A3_algebraMap_norm (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K)) (x : 𝓞 L) :
    algebraMap (𝓞 K) K (Algebra.norm (𝓞 K) x) =
      Algebra.norm K (algebraMap (𝓞 L) L x) :=
  BSD_A3_norm_map (BSD_A3_intBasis c hc hspan) c
    (fun i => BSD_A3_intBasis_apply c hc hspan i) x

/-- **A3 §1′ — norm compatibility for `ℤ ⊆ 𝓞 K ⊆ K`, applied to the
transported discriminant element.** -/
theorem BSD_A3_norm_discrElem (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i)) :
    algebraMap ℤ ℚ (Algebra.norm ℤ (BSD_A1_discrElem c hc)) =
      Algebra.norm ℚ (Algebra.discr K ⇑c) := by
  have h := BSD_A3_norm_map (Module.Free.chooseBasis ℤ (𝓞 K))
    ((Module.Free.chooseBasis ℤ (𝓞 K)).localizationLocalization ℚ
      (nonZeroDivisors ℤ) K)
    (fun i => (Module.Basis.localizationLocalization_apply ℚ (nonZeroDivisors ℤ) K
      (Module.Free.chooseBasis ℤ (𝓞 K)) i).symm) (BSD_A1_discrElem c hc)
  rwa [BSD_A1_algebraMap_discrElem] at h

/-- Membership in the different, transported to the field: `x`
lies in `differentIdeal (𝓞 K) (𝓞 L)` iff its image in `L` lies in
the ideal's `coeSubmodule`. -/
theorem BSD_A3_mem_different (x : 𝓞 L) :
    x ∈ differentIdeal (𝓞 K) (𝓞 L) ↔
      (algebraMap (𝓞 L) L x) ∈
        IsLocalization.coeSubmodule L (differentIdeal (𝓞 K) (𝓞 L)) := by
  rw [IsLocalization.mem_coeSubmodule]
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hxy⟩
    have h : y = x := (IsFractionRing.injective (𝓞 L) L) hxy
    rwa [h] at hy

/-- The dual basis vectors lie in the trace dual of `𝓞 L`: they
span it over `𝓞 K` (A2 §5). -/
theorem BSD_A3_dualBasis_mem_traceDual (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K)) (i : κ) :
    BSD_A2_dualBasis c i ∈
      Submodule.traceDual (𝓞 K) K (1 : Submodule (𝓞 L) L) := by
  have hmem : BSD_A2_dualBasis c i ∈
      (Submodule.traceDual (𝓞 K) K (1 : Submodule (𝓞 L) L)).restrictScalars
        (𝓞 K) := by
    rw [BSD_A2_traceDual_one_restrictScalars c hc hspan]
    exact Submodule.subset_span (Set.mem_range_self i)
  exact hmem

/-- For `x` in the different, every product `x • dualBasis i` is
integral: it lies in `𝓞 L`. This is the divisibility reading of
the different through `coeSubmodule_differentIdeal` (the pin's
`1 / traceDual` description) and `mem_div_iff_forall_mul_mem`. -/
theorem BSD_A3_different_mul_dualBasis (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K)) {x : 𝓞 L}
    (hx : x ∈ differentIdeal (𝓞 K) (𝓞 L)) (i : κ) :
    ∃ z : 𝓞 L, algebraMap (𝓞 L) L z =
      (algebraMap (𝓞 L) L x) * BSD_A2_dualBasis c i := by
  have hx2 : (algebraMap (𝓞 L) L x) ∈
      IsLocalization.coeSubmodule L (differentIdeal (𝓞 K) (𝓞 L)) :=
    (BSD_A3_mem_different x).1 hx
  rw [coeSubmodule_differentIdeal (𝓞 K) K (𝓞 L)] at hx2
  have h3 := (Submodule.mem_div_iff_forall_mul_mem.1 hx2)
    (BSD_A2_dualBasis c i) (BSD_A3_dualBasis_mem_traceDual c hc hspan i)
  rw [Submodule.one_eq_range] at h3
  obtain ⟨z, hz⟩ := h3
  exact ⟨z, hz⟩

/-- **A3 §2 — the determinant argument (the `⊆` half).** For `x` in
the different, `Algebra.norm (𝓞 K) x` lies in the discriminant
ideal: the matrix of `𝓞 K`-coordinates of the integral elements
`x • dualBasis i` in the integral basis has determinant in
`𝓞 K`, and its determinant identity in `K` (A2's
`det (dualBasis) = discr ⁻¹`) gives
`norm x = (that determinant) * discrElem`. -/
theorem BSD_A3_norm_mem_discrIdeal (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K)) {x : 𝓞 L}
    (hx : x ∈ differentIdeal (𝓞 K) (𝓞 L)) :
    Algebra.norm (𝓞 K) x ∈ BSD_A1_discrIdeal c hc := by
  have hex : ∀ i, ∃ z : 𝓞 L, algebraMap (𝓞 L) L z =
      (algebraMap (𝓞 L) L x) * BSD_A2_dualBasis c i :=
    fun i => BSD_A3_different_mul_dualBasis c hc hspan hx i
  choose z hz using hex
  set M : Matrix κ κ (𝓞 K) :=
    fun j i => (BSD_A3_intBasis c hc hspan).repr (z i) j with hMdef
  have hM : (algebraMap (𝓞 K) K).mapMatrix M =
      c.toMatrix (fun i => (algebraMap (𝓞 L) L x) * BSD_A2_dualBasis c i) := by
    ext j i
    have h1 : (algebraMap (𝓞 K) K).mapMatrix M j i =
        algebraMap (𝓞 K) K ((BSD_A3_intBasis c hc hspan).repr (z i) j) := rfl
    rw [h1, BSD_A3_repr_map (BSD_A3_intBasis c hc hspan) c
      (fun i => BSD_A3_intBasis_apply c hc hspan i) (z i) j, hz,
      Module.Basis.toMatrix_apply]
  have hdet : algebraMap (𝓞 K) K (Matrix.det M) =
      Algebra.norm K (algebraMap (𝓞 L) L x) * (Algebra.discr K ⇑c)⁻¹ := by
    rw [RingHom.map_det, hM, ← Module.Basis.det_apply,
      show (fun i => (algebraMap (𝓞 L) L x) * BSD_A2_dualBasis c i) =
        (Algebra.lmul K L (algebraMap (𝓞 L) L x)) ∘ (BSD_A2_dualBasis c) from
        funext fun i => rfl,
      Module.Basis.det_comp, ← Algebra.norm_apply, BSD_A2_det_dualBasis_inv]
  have hnorm : algebraMap (𝓞 K) K (Algebra.norm (𝓞 K) x) =
      algebraMap (𝓞 K) K (Matrix.det M * BSD_A1_discrElem c hc) := by
    rw [map_mul, BSD_A1_algebraMap_discrElem,
      BSD_A3_algebraMap_norm c hc hspan x, hdet,
      inv_mul_cancel_right₀ (Algebra.discr_not_zero_of_basis K c)]
  have hEq : Algebra.norm (𝓞 K) x = Matrix.det M * BSD_A1_discrElem c hc :=
    (IsFractionRing.injective (𝓞 K) K) hnorm
  show Algebra.norm (𝓞 K) x ∈ Ideal.span {BSD_A1_discrElem c hc}
  rw [Ideal.mem_span_singleton]
  exact ⟨Matrix.det M, by rw [hEq, mul_comm]⟩

/-- **A3 §3 — the proved inclusion.** `Ideal.relNorm (𝓞 K)` of the
different is contained in the discriminant ideal, via
`relNorm_apply` (the relative norm is the span of the norms of the
ideal's elements) and §2. The `Module.Free` / `Module.Finite`
instance arguments are the ones derived from the integral-basis
package (`BSD_A3_free`, `BSD_A3_finite`); both classes are
`Prop`-valued, so the statement is independent of the instance
chosen. -/
theorem BSD_A3_relNorm_different_le (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K))
    [Module.Free (𝓞 K) (𝓞 L)] [Module.Finite (𝓞 K) (𝓞 L)] :
    Ideal.relNorm (𝓞 K) (differentIdeal (𝓞 K) (𝓞 L)) ≤
      BSD_A1_discrIdeal c hc := by
  rw [Ideal.relNorm_apply]
  refine Ideal.span_le.2 ?_
  rintro y ⟨x, hx, rfl⟩
  rw [Algebra.intNorm_eq_norm]
  exact BSD_A3_norm_mem_discrIdeal c hc hspan hx

/-- **A3 §3b — the numeric corollary's right-hand side, assembled
on the discriminant side.** The absolute norm of the discriminant
ideal is `|Algebra.norm ℚ (Algebra.discr K ⇑c)|`: the ideal is
principal (`absNorm_span_singleton`), and the norm of the
transported discriminant element is computed by §1 in the tower
`ℤ ⊆ 𝓞 K ⊆ K`. -/
theorem BSD_A3_absNorm_discrIdeal (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i)) :
    (Ideal.absNorm (BSD_A1_discrIdeal c hc) : ℚ) =
      |Algebra.norm ℚ (Algebra.discr K ⇑c)| := by
  have h1 : Ideal.absNorm (BSD_A1_discrIdeal c hc) =
      (Algebra.norm ℤ (BSD_A1_discrElem c hc)).natAbs := by
    show Ideal.absNorm (Ideal.span {BSD_A1_discrElem c hc}) = _
    rw [Ideal.absNorm_span_singleton]
  have h2 : ((Algebra.norm ℤ (BSD_A1_discrElem c hc) : ℤ) : ℚ) =
      Algebra.norm ℚ (Algebra.discr K ⇑c) := by
    rw [← map_intCast (algebraMap ℤ ℚ)]
    exact BSD_A3_norm_discrElem c hc
  rw [h1, Nat.cast_natAbs, Int.cast_abs, ← h2]

/-- **A3 §3c.1 — trace elements are integral.** The trace of a
product of integral basis elements is integral over `𝓞 K`
(`Algebra.isIntegral_trace` of `IsIntegral.mul`), transported into
`𝓞 K` through the pin's integrally-closed description, A1's
idiom. -/
noncomputable def BSD_A3_traceElem (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i)) (i j : κ) : 𝓞 K :=
  Classical.choose (IsIntegrallyClosed.isIntegral_iff.1
    (Algebra.isIntegral_trace (R := 𝓞 K) (L := K) (F := L)
      (IsIntegral.mul (hc i) (hc j))))

/-- The transport specification for `BSD_A3_traceElem`. -/
theorem BSD_A3_algebraMap_traceElem (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i)) (i j : κ) :
    algebraMap (𝓞 K) K (BSD_A3_traceElem c hc i j) =
      Algebra.trace K L (c i * c j) :=
  Classical.choose_spec (IsIntegrallyClosed.isIntegral_iff.1
    (Algebra.isIntegral_trace (R := 𝓞 K) (L := K) (F := L)
      (IsIntegral.mul (hc i) (hc j))))

/-- **A3 §3c.2 — the integral trace matrix maps to the field trace
matrix.** -/
theorem BSD_A3_traceMatrix_map (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i)) :
    (algebraMap (𝓞 K) K).mapMatrix (Matrix.of fun i j => BSD_A3_traceElem c hc i j) =
      Algebra.traceMatrix K ⇑c := by
  ext i j
  show (algebraMap (𝓞 K) K) (BSD_A3_traceElem c hc i j) =
    Algebra.traceMatrix K ⇑c i j
  rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply,
    BSD_A3_algebraMap_traceElem]

/-- **A3 §3c.3 — coordinates of a dual basis vector.** The
`j`-th coordinate of `dualBasis i` in the basis `c` is the trace
pairing of the two dual basis vectors: expand in `c` and pair
with `dualBasis j` (A2's `trace_dualBasis_mul` picks out the
coefficient). -/
theorem BSD_A3_repr_dualBasis (c : Module.Basis κ K L) (i j : κ) :
    c.repr (BSD_A2_dualBasis c i) j =
      Algebra.trace K L (BSD_A2_dualBasis c j * BSD_A2_dualBasis c i) := by
  have h2 : (Algebra.traceForm K L (BSD_A2_dualBasis c j)) (BSD_A2_dualBasis c i) =
      (Algebra.traceForm K L (BSD_A2_dualBasis c j))
        (∑ m, c.repr (BSD_A2_dualBasis c i) m • c m) := by
    rw [c.sum_repr]
  rw [map_sum] at h2
  have h3 : ∀ m, (Algebra.traceForm K L (BSD_A2_dualBasis c j))
        (c.repr (BSD_A2_dualBasis c i) m • c m) =
      c.repr (BSD_A2_dualBasis c i) m * (if m = j then 1 else 0) := by
    intro m
    rw [map_smul, Algebra.traceForm_apply, BSD_A2_trace_dualBasis_mul c j m,
      smul_eq_mul]
  rw [Finset.sum_congr rfl (fun m _ => h3 m), Finset.sum_eq_single j] at h2
  · rw [if_pos rfl, mul_one, Algebra.traceForm_apply] at h2
    exact h2.symm
  · intro m _ hmj
    rw [if_neg hmj, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- **A3 §3c.4 — the trace matrix times the dual Gram matrix is
the identity.** Entrywise: pair the expansion of `c i` in the
dual basis (A2's `repr_dualBasis`) with `dualBasis j`. -/
theorem BSD_A3_traceMatrix_mul_dualGram (c : Module.Basis κ K L) :
    Algebra.traceMatrix K ⇑c *
        (Matrix.of fun i j =>
          Algebra.trace K L (BSD_A2_dualBasis c i * BSD_A2_dualBasis c j)) = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.of_apply]
  have key : ∀ l, Algebra.traceMatrix K ⇑c i l *
        Algebra.trace K L (BSD_A2_dualBasis c l * BSD_A2_dualBasis c j) =
      (Algebra.traceForm K L (BSD_A2_dualBasis c j))
        (Algebra.trace K L (c i * c l) • BSD_A2_dualBasis c l) := by
    intro l
    rw [map_smul, smul_eq_mul, Algebra.traceForm_apply,
      mul_comm (BSD_A2_dualBasis c j) (BSD_A2_dualBasis c l),
      Algebra.traceMatrix_apply, Algebra.traceForm_apply]
  rw [Finset.sum_congr rfl (fun l _ => key l)]
  have hsum : ∑ l, (Algebra.traceForm K L (BSD_A2_dualBasis c j))
        (Algebra.trace K L (c i * c l) • BSD_A2_dualBasis c l) =
      (Algebra.traceForm K L (BSD_A2_dualBasis c j)) (c i) := by
    rw [← map_sum]
    congr 1
    conv_rhs => rw [← (BSD_A2_dualBasis c).sum_repr (c i)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [BSD_A2_repr_dualBasis c (c i) l]
  rw [hsum, Algebra.traceForm_apply, BSD_A2_trace_dualBasis_mul c j i]

/-- **A3 §3c.5 — the adjugate of the trace matrix is the
discriminant times the dual Gram matrix.** From §3c.4 (so the
dual Gram matrix is the inverse) and `Matrix.mul_adjugate`. -/
theorem BSD_A3_adjugate_traceMatrix (c : Module.Basis κ K L) :
    Matrix.adjugate (Algebra.traceMatrix K ⇑c) =
      Algebra.discr K ⇑c •
        (Matrix.of fun i j =>
          Algebra.trace K L (BSD_A2_dualBasis c i * BSD_A2_dualBasis c j)) := by
  set U : Matrix κ κ K := Matrix.of fun i j =>
    Algebra.trace K L (BSD_A2_dualBasis c i * BSD_A2_dualBasis c j) with hU
  have hTU : Algebra.traceMatrix K ⇑c * U = 1 :=
    BSD_A3_traceMatrix_mul_dualGram c
  have hUT : U * Algebra.traceMatrix K ⇑c = 1 :=
    mul_eq_one_comm.1 hTU
  have hdet : (Algebra.traceMatrix K ⇑c).det = Algebra.discr K ⇑c :=
    (Algebra.discr_def K ⇑c).symm
  calc Matrix.adjugate (Algebra.traceMatrix K ⇑c)
      = U * (Algebra.traceMatrix K ⇑c *
          Matrix.adjugate (Algebra.traceMatrix K ⇑c)) := by
        rw [← Matrix.mul_assoc, hUT, Matrix.one_mul]
    _ = U * ((Algebra.traceMatrix K ⇑c).det • 1) := by
        rw [Matrix.mul_adjugate]
    _ = Algebra.discr K ⇑c • U := by
        rw [hdet, Matrix.mul_smul, Matrix.mul_one]

/-- **A3 §3c.6 — the discriminant times a dual basis vector is
integral.** The witness is the adjugate column: §3c.5 entrywise,
transported through §3c.2 and `RingHom.map_adjugate`. -/
theorem BSD_A3_discr_smul_dualBasis_mem (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K)) (i : κ) :
    ∃ z : 𝓞 L, algebraMap (𝓞 L) L z =
      algebraMap K L (Algebra.discr K ⇑c) * BSD_A2_dualBasis c i := by
  classical
  refine ⟨∑ j, (Matrix.adjugate
    (Matrix.of fun a b => BSD_A3_traceElem c hc a b)) j i •
      BSD_A3_intBasis c hc hspan j, ?_⟩
  have hadjmap : (algebraMap (𝓞 K) K).mapMatrix
      (Matrix.adjugate (Matrix.of fun a b => BSD_A3_traceElem c hc a b)) =
      Matrix.adjugate (Algebra.traceMatrix K ⇑c) := by
    rw [RingHom.map_adjugate, BSD_A3_traceMatrix_map c hc]
  have hentry : ∀ j, algebraMap (𝓞 K) K ((Matrix.adjugate
        (Matrix.of fun a b => BSD_A3_traceElem c hc a b)) j i) =
      Algebra.discr K ⇑c *
        Algebra.trace K L (BSD_A2_dualBasis c j * BSD_A2_dualBasis c i) := by
    intro j
    have h : (algebraMap (𝓞 K) K).mapMatrix
          (Matrix.adjugate (Matrix.of fun a b => BSD_A3_traceElem c hc a b)) j i =
        Matrix.adjugate (Algebra.traceMatrix K ⇑c) j i :=
      congrArg (fun M : Matrix κ κ K => M j i) hadjmap
    have h2 : (Algebra.discr K ⇑c •
        (Matrix.of fun a b =>
          Algebra.trace K L (BSD_A2_dualBasis c a * BSD_A2_dualBasis c b))) j i =
        Algebra.discr K ⇑c *
          Algebra.trace K L (BSD_A2_dualBasis c j * BSD_A2_dualBasis c i) := by
      simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply,
      BSD_A3_adjugate_traceMatrix, h2] at h
    exact h
  have hterm : ∀ j, algebraMap (𝓞 L) L ((Matrix.adjugate
        (Matrix.of fun a b => BSD_A3_traceElem c hc a b)) j i •
        BSD_A3_intBasis c hc hspan j) =
      (Algebra.discr K ⇑c *
        Algebra.trace K L (BSD_A2_dualBasis c j * BSD_A2_dualBasis c i)) • c j := by
    intro j
    rw [Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
      IsScalarTower.algebraMap_apply (𝓞 K) K L,
      BSD_A3_intBasis_apply c hc hspan j, hentry j, Algebra.smul_def]
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => hterm j) ?_
  have hsum : (∑ j, Algebra.trace K L (BSD_A2_dualBasis c j * BSD_A2_dualBasis c i) •
        c j) = BSD_A2_dualBasis c i := by
    conv_rhs => rw [← c.sum_repr (BSD_A2_dualBasis c i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [BSD_A3_repr_dualBasis c i j]
  simp only [mul_smul]
  rw [← Finset.smul_sum, hsum, Algebra.smul_def]

/-- **A3 §3c.7 — the transported discriminant element lies in the
different.** By §3c.6 every product of the discriminant with a
dual basis vector is integral; the dual basis vectors span the
trace dual over `𝓞 K` (A2 §5), and the claim follows by span
induction through the `1 / traceDual` description of the
different. -/
theorem BSD_A3_discrElem_mem_different (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K)) :
    algebraMap (𝓞 K) (𝓞 L) (BSD_A1_discrElem c hc) ∈
      differentIdeal (𝓞 K) (𝓞 L) := by
  have hval : algebraMap (𝓞 L) L
        (algebraMap (𝓞 K) (𝓞 L) (BSD_A1_discrElem c hc)) =
      algebraMap K L (Algebra.discr K ⇑c) := by
    rw [← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
      IsScalarTower.algebraMap_apply (𝓞 K) K L, BSD_A1_algebraMap_discrElem]
  rw [BSD_A3_mem_different, hval, coeSubmodule_differentIdeal (𝓞 K) K (𝓞 L),
    Submodule.mem_div_iff_forall_mul_mem]
  intro y hy
  have hy2 : y ∈ Submodule.span (𝓞 K) (Set.range (BSD_A2_dualBasis c)) := by
    have h := BSD_A2_traceDual_one_restrictScalars c hc hspan
    rw [← h]
    exact hy
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy2
  · rintro y ⟨i, rfl⟩
    obtain ⟨z, hz⟩ := BSD_A3_discr_smul_dualBasis_mem c hc hspan i
    rw [Submodule.one_eq_range]
    exact ⟨z, by rw [Algebra.linearMap_apply]; exact hz⟩
  · rw [mul_zero]
    exact Submodule.zero_mem _
  · intro y₁ y₂ _ _ h₁ h₂
    rw [mul_add]
    exact Submodule.add_mem _ h₁ h₂
  · intro a y _ hy
    have e1 : algebraMap K L (Algebra.discr K ⇑c) * (a • y) =
        (algebraMap (𝓞 K) (𝓞 L) a) •
          (algebraMap K L (Algebra.discr K ⇑c) * y) := by
      have hsm : (algebraMap (𝓞 K) (𝓞 L) a) •
            (algebraMap K L (Algebra.discr K ⇑c) * y) =
          algebraMap (𝓞 K) L a * (algebraMap K L (Algebra.discr K ⇑c) * y) := by
        rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L]
      rw [hsm, BSD_A3_smul_coe, Algebra.smul_def,
        IsScalarTower.algebraMap_apply (𝓞 K) K L]
      ring
    rw [e1]
    exact Submodule.smul_mem _ _ hy

/-- **A3 §3c.8 — the sandwich's lower bound.** The
`Fintype.card κ`-th power of the discriminant ideal is contained
in the relative norm of the different: the discriminant element
lies in the different (§3c.7), and its relative norm is the
corresponding power of itself (computed through §1 and the field
case of `Algebra.norm_algebraMap`). -/
theorem BSD_A3_pow_discrIdeal_le_relNorm (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K))
    [Module.Free (𝓞 K) (𝓞 L)] [Module.Finite (𝓞 K) (𝓞 L)] :
    (BSD_A1_discrIdeal c hc) ^ Fintype.card κ ≤
      Ideal.relNorm (𝓞 K) (differentIdeal (𝓞 K) (𝓞 L)) := by
  have hmem : Algebra.norm (𝓞 K)
        (algebraMap (𝓞 K) (𝓞 L) (BSD_A1_discrElem c hc)) ∈
      Ideal.relNorm (𝓞 K) (differentIdeal (𝓞 K) (𝓞 L)) :=
    Ideal.norm_mem_relNorm (𝓞 K) _ (BSD_A3_discrElem_mem_different c hc hspan)
  have hnorm : Algebra.norm (𝓞 K)
        (algebraMap (𝓞 K) (𝓞 L) (BSD_A1_discrElem c hc)) =
      (BSD_A1_discrElem c hc) ^ Fintype.card κ := by
    apply (IsFractionRing.injective (𝓞 K) K)
    have h1 : algebraMap (𝓞 K) K (Algebra.norm (𝓞 K)
          (algebraMap (𝓞 K) (𝓞 L) (BSD_A1_discrElem c hc))) =
        Algebra.norm K (algebraMap K L (Algebra.discr K ⇑c)) := by
      rw [BSD_A3_algebraMap_norm c hc hspan, ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
        IsScalarTower.algebraMap_apply (𝓞 K) K L, BSD_A1_algebraMap_discrElem]
    have h2 : Algebra.norm K (algebraMap K L (Algebra.discr K ⇑c)) =
        (Algebra.discr K ⇑c) ^ Fintype.card κ := by
      rw [Algebra.norm_algebraMap, Module.finrank_eq_card_basis c]
    have h3 : algebraMap (𝓞 K) K ((BSD_A1_discrElem c hc) ^ Fintype.card κ) =
        (Algebra.discr K ⇑c) ^ Fintype.card κ := by
      rw [map_pow, BSD_A1_algebraMap_discrElem]
    rw [h1, h2, ← h3]
  rw [hnorm] at hmem
  show (Ideal.span {BSD_A1_discrElem c hc}) ^ Fintype.card κ ≤ _
  rw [Ideal.span_singleton_pow]
  exact Ideal.span_le.2 (Set.singleton_subset_iff.2 hmem)

end Towers.BSD
