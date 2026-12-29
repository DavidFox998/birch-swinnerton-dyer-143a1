import Mathlib
import Towers.BSD.BSD_HMW_BC_A2

/-!
# BSD_HMW_BC_C1 — (c) programme Stage C1: the different tower identity

PIN: build-head tree, Lean / Mathlib **v4.12.0**. Imports: Mathlib,
`Towers.BSD.BSD_HMW_BC_A2` (landed, `791ec8d4…`) — for its
ring-of-integers AKLB plumbing theorems, re-attributed as local
instances in §0 (the (K, M) pair is obtained from A2's generic
theorems once the ℚ-scalar tower for the composite is supplied,
§0's first lemma). One module of the BC programme (Route 1 of
David's 2026-12-11 ruling) inside the hMW programme on build-head.

## Frozen target (BC-PROGRAMME-SCOPING-2026-12-11, stage C1)

Multiplicativity of the different in a tower `K ⊆ L ⊆ M` of number
fields:

  `differentIdeal (𝓞 K) (𝓞 M) = differentIdeal (𝓞 L) (𝓞 M) ·
   conorm of differentIdeal (𝓞 K) (𝓞 L)`

The scoping's "conorm" is read in the only form the pin carries:
the ideal extension along the ring map, i.e.
`(differentIdeal (𝓞 K) (𝓞 L)).map (algebraMap (𝓞 L) (𝓞 M))`.
The headline is `BSD_C1_differentIdeal_tower` (§9).

## Route (measured at the pin, census in the landing record)

The pin has no different tower identity (only the monogenic
`conductor_mul_differentIdeal`). The proof here is the classical
codifferent argument, carried out entirely inside the pin's own
`FractionalIdeal.dual` calculus (Different.lean) plus trace
transitivity (`Algebra.trace_trace`, Trace/Defs.lean:131):

* §3 (relative description): the trace of a codifferent element
  of `M/K` down to `L` lies in the codifferent of `L/K`.
* §5: `dual_{𝓞 L}(ext 𝔇_{L/K}) ≤ dual_{𝓞 K}(1)`, by the same
  relative description read through `mem_inv_iff`.
* §6: `ext 𝔇_{L/K} ≤ dual_{𝓞 L}(dual_{𝓞 K}(1))`, by
  `le_dual_iff` and a span induction on the extended ideal.
* §7–§8: the product formula `dual_eq_mul_inv` and
  `dual_injective`-free antisymmetry (`dual_le_dual` +
  `dual_dual`) assemble the codifferent identity
  `dual_{𝓞 L}(1) · (ext 𝔇_{L/K})⁻¹ = dual_{𝓞 K}(1)`, and §9
  inverts it through `coeIdeal_differentIdeal`.

No bases, no localisation, no ramification filtration: nothing
from stage C2 is touched. C1 is one stage of (c); this module
makes no (c)-level claim.

## Caveats carried forward (printed, not absorbed)

* The instance-binder caveat from L1/T4/B4 stands: L3 still owes
  the A3-basis localised algebra package. This module does not
  consume it; the three ring-of-integers AKLB packages it needs
  are proved in §0 from A2's landed plumbing theorems (local
  instances of this file only), not carried as hypotheses.
* Budget: no `set_option` lines are used in this module.

PORT NOTE (Route 1 S1, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim.
Repairs: (1) `NoZeroSMulDivisors.algebraMap_injective` ->
`FaithfulSMul.algebraMap_injective` (one call site); (2)
`Submodule.span_induction` at this pin takes the membership
argument last and its add/smul cases carry the membership proofs
as extra binders — the call in `BSD_C1_mapD_le_dualL` is
reordered and the two case intros extended accordingly.
Original header above carried verbatim.
-/

namespace Towers.BSD

open scoped NumberField nonZeroDivisors

variable {K L M : Type*} [Field K] [Field L] [Field M]
  [NumberField K] [NumberField L] [NumberField M]
  [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
  [IsScalarTower ℚ K L] [IsScalarTower ℚ L M]
  [FiniteDimensional K L] [FiniteDimensional L M]

/-! ### §0. Plumbing: the composite ℚ-tower and the AKLB packages -/

/-- **C1 §0 — the composite ℚ-scalar tower.** `IsScalarTower ℚ K M`
is not a pin instance from the two given towers; it holds because
a ring hom out of `ℚ` is determined by the cast. With this in
place, A2's generic ring-of-integers plumbing theorems (stated for
a pair of number fields) supply the AKLB packages for all three
pairs `(K, L)`, `(L, M)`, `(K, M)` of the tower. -/
theorem BSD_C1_isScalarTower_rat_KM : IsScalarTower ℚ K M :=
  IsScalarTower.of_algebraMap_eq fun x => by
    simp only [eq_ratCast, map_ratCast]

attribute [local instance] BSD_C1_isScalarTower_rat_KM
attribute [local instance] BSD_A2_isScalarTower_ringOfIntegers
attribute [local instance] BSD_A2_noZeroSMulDivisors_ringOfIntegers
attribute [local instance] BSD_A2_isIntegralClosure_ringOfIntegers

/-- **C1 §0 — `(1 : FractionalIdeal (𝓞 L)⁰ L) ≠ 0`**, stated at a
fully concrete type: the pin's `one_ne_zero` carries a `NeZero 1`
instance argument, which synthesises only once the fractional
type is pinned. -/
theorem BSD_C1_one_ne_zero_L : (1 : FractionalIdeal (𝓞 L)⁰ L) ≠ 0 := one_ne_zero

/-- **C1 §0 — `(1 : FractionalIdeal (𝓞 M)⁰ M) ≠ 0`**, likewise. -/
theorem BSD_C1_one_ne_zero_M : (1 : FractionalIdeal (𝓞 M)⁰ M) ≠ 0 := one_ne_zero

/-! ### §1. The trace in the tower -/

/-- **C1 §1 — `L`-linearity of the trace**, in algebraMap form:
`Tr_{M/L}(algebraMap L M d * y) = d * Tr_{M/L}(y)`. -/
theorem BSD_C1_trace_algebraMap_mul (d : L) (y : M) :
    Algebra.trace L M (algebraMap L M d * y) = d * Algebra.trace L M y := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

/-! ### §2. Nonvanishing of the different and of its extension -/

/-- **C1 §2 — the different of `L/K` is nonzero as a fractional
ideal**: it is the inverse of the codifferent, and the pin's dual
of `1` is nonzero. -/
theorem BSD_C1_coeIdeal_differentIdeal_ne_zero :
    ((differentIdeal (𝓞 K) (𝓞 L) : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) ≠ 0 := by
  rw [coeIdeal_differentIdeal (𝓞 K) K L (𝓞 L)]
  exact inv_ne_zero (FractionalIdeal.dual_ne_zero (𝓞 K) K (B := 𝓞 L) (L := L)
    BSD_C1_one_ne_zero_L)

/-- **C1 §2 — the different of `L/K` is not the bottom ideal.** -/
theorem BSD_C1_differentIdeal_ne_bot : differentIdeal (𝓞 K) (𝓞 L) ≠ ⊥ := by
  intro h
  exact BSD_C1_coeIdeal_differentIdeal_ne_zero (K := K) (L := L)
    (by rw [h, FractionalIdeal.coeIdeal_bot])

/-- **C1 §2 — the extended different is not the bottom ideal.**
The extended different is the scoping's "conorm of
`differentIdeal (𝓞 K) (𝓞 L)`": the ideal extension of
`differentIdeal (𝓞 K) (𝓞 L)` to `𝓞 M` along
`algebraMap (𝓞 L) (𝓞 M)`, written out in full everywhere in this
module (no abbreviation, so that every occurrence pins the
tower). The algebra map `𝓞 L → 𝓞 M` is injective, so a nonzero
element of the different extends to a nonzero element. -/
theorem BSD_C1_map_differentIdeal_ne_bot :
    (differentIdeal (𝓞 K) (𝓞 L)).map (algebraMap (𝓞 L) (𝓞 M)) ≠ ⊥ := by
  intro h
  obtain ⟨d₀, hd₀, hd₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (BSD_C1_differentIdeal_ne_bot (K := K) (L := L))
  have hmem : algebraMap (𝓞 L) (𝓞 M) d₀ ∈
      (differentIdeal (𝓞 K) (𝓞 L)).map (algebraMap (𝓞 L) (𝓞 M)) :=
    Ideal.mem_map_of_mem _ hd₀
  rw [h] at hmem
  have h0 : algebraMap (𝓞 L) (𝓞 M) d₀ = algebraMap (𝓞 L) (𝓞 M) 0 := by
    rw [map_zero]
    exact Ideal.mem_bot.mp hmem
  exact hd₀0 ((FaithfulSMul.algebraMap_injective (𝓞 L) (𝓞 M)) h0)

/-- **C1 §2 — the extended different is nonzero as a fractional
ideal of `M`.** -/
theorem BSD_C1_coeIdeal_map_differentIdeal_ne_zero :
    (((differentIdeal (𝓞 K) (𝓞 L)).map (algebraMap (𝓞 L) (𝓞 M)) : Ideal (𝓞 M)) :
      FractionalIdeal (𝓞 M)⁰ M) ≠ 0 := by
  intro h
  exact BSD_C1_map_differentIdeal_ne_bot (K := K) (L := L) (M := M)
    (FractionalIdeal.coeIdeal_injective (K := M) (by
      show (((differentIdeal (𝓞 K) (𝓞 L)).map (algebraMap (𝓞 L) (𝓞 M)) : Ideal (𝓞 M)) :
          FractionalIdeal (𝓞 M)⁰ M) = ((⊥ : Ideal (𝓞 M)) : FractionalIdeal (𝓞 M)⁰ M)
      rw [h, FractionalIdeal.coeIdeal_bot]))

/-! ### §3. The relative description of the codifferent -/

/-- **C1 §3 — relative description.** If `y ∈ M` lies in the
codifferent of `M/K`, then `Tr_{M/L}(y)` lies in the codifferent
of `L/K`. The proof is trace transitivity
(`Algebra.trace_trace`) read through `FractionalIdeal.mem_dual`
on both sides. -/
theorem BSD_C1_trace_mem_codiff (y : M)
    (hy : y ∈ FractionalIdeal.dual (𝓞 K) K (1 : FractionalIdeal (𝓞 M)⁰ M)) :
    Algebra.trace L M y ∈ FractionalIdeal.dual (𝓞 K) K (1 : FractionalIdeal (𝓞 L)⁰ L) := by
  rw [FractionalIdeal.mem_dual BSD_C1_one_ne_zero_L]
  intro a ha
  obtain ⟨a₀, ha₀⟩ := (FractionalIdeal.mem_one_iff _).mp ha
  have e1 : Algebra.trace L M (y * algebraMap (𝓞 L) M a₀)
      = Algebra.trace L M y * algebraMap (𝓞 L) L a₀ := by
    rw [mul_comm y, IsScalarTower.algebraMap_apply (𝓞 L) L M a₀,
      BSD_C1_trace_algebraMap_mul, mul_comm]
  have hu : algebraMap (𝓞 L) M a₀ ∈ (1 : FractionalIdeal (𝓞 M)⁰ M) := by
    rw [IsScalarTower.algebraMap_apply (𝓞 L) (𝓞 M) M a₀]
    exact FractionalIdeal.coe_mem_one _ _
  have h2 := (FractionalIdeal.mem_dual BSD_C1_one_ne_zero_M).mp hy _ hu
  rw [Algebra.traceForm_apply] at h2
  have htr := Algebra.trace_trace (R := K) (S := L) (T := M) (y * algebraMap (𝓞 L) M a₀)
  rw [← htr] at h2
  rw [Algebra.traceForm_apply, ← ha₀, ← e1]
  exact h2

/-! ### §4. Membership in the codifferent of `L/K` -/

/-- **C1 §4 — the codifferent of `L/K` tested against the
different.** An element `z ∈ L` lies in the codifferent of `L/K`
as soon as `z * algebraMap (𝓞 L) L d₀` is integral over `𝓞 L`
for every `d₀` in the different of `L/K`: the codifferent is the
inverse of the different (`coeIdeal_differentIdeal`), and
membership in the inverse is `FractionalIdeal.mem_inv_iff`. -/
theorem BSD_C1_mem_codiffLK {z : L}
    (hz : ∀ d₀ : 𝓞 L, d₀ ∈ differentIdeal (𝓞 K) (𝓞 L) →
      ∃ t : 𝓞 L, algebraMap (𝓞 L) L t = z * algebraMap (𝓞 L) L d₀) :
    z ∈ FractionalIdeal.dual (𝓞 K) K (1 : FractionalIdeal (𝓞 L)⁰ L) := by
  have hclk : FractionalIdeal.dual (𝓞 K) K (1 : FractionalIdeal (𝓞 L)⁰ L)
      = ((differentIdeal (𝓞 K) (𝓞 L) : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L)⁻¹ := by
    rw [coeIdeal_differentIdeal (𝓞 K) K L (𝓞 L), inv_inv]
  rw [hclk, FractionalIdeal.mem_inv_iff
    (BSD_C1_coeIdeal_differentIdeal_ne_zero (K := K) (L := L))]
  intro d hd
  obtain ⟨d₀, hd₀, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hd
  exact (FractionalIdeal.mem_one_iff _).mpr (hz d₀ hd₀)

/-! ### §5. First inclusion: `dual_{𝓞 L}(ext 𝔇_{L/K}) ≤ dual_{𝓞 K}(1)` -/

/-- **C1 §5.** The `𝓞 L`-dual of the extended different is
contained in the codifferent of `M/K`: for `x` in the dual and
`u ∈ 𝓞 M`, the relative description (§4) puts
`Tr_{M/L}(x * u)` in the codifferent of `L/K` — tested against
`d₀ ∈ differentIdeal (𝓞 K) (𝓞 L)`, the product `u * (ext d₀)`
lies in the extended different, where the hypothesis on `x`
applies — and one more trace lands in `𝓞 K`. -/
theorem BSD_C1_dualL_mapD_le :
    FractionalIdeal.dual (𝓞 L) L
        ((((differentIdeal (𝓞 K) (𝓞 L)).map (algebraMap (𝓞 L) (𝓞 M)) : Ideal (𝓞 M)) : FractionalIdeal (𝓞 M)⁰ M)) ≤
      FractionalIdeal.dual (𝓞 K) K (1 : FractionalIdeal (𝓞 M)⁰ M) := by
  intro x hx
  show x ∈ FractionalIdeal.dual (𝓞 K) K (1 : FractionalIdeal (𝓞 M)⁰ M)
  rw [FractionalIdeal.mem_dual BSD_C1_one_ne_zero_M]
  intro u hu
  obtain ⟨u₀, hu₀⟩ := (FractionalIdeal.mem_one_iff _).mp hu
  have hw : Algebra.trace L M (x * u) ∈
      FractionalIdeal.dual (𝓞 K) K (1 : FractionalIdeal (𝓞 L)⁰ L) := by
    apply BSD_C1_mem_codiffLK
    intro d₀ hd₀
    have hmem : u * algebraMap (𝓞 L) M d₀ ∈
        (((differentIdeal (𝓞 K) (𝓞 L)).map (algebraMap (𝓞 L) (𝓞 M)) : Ideal (𝓞 M)) : FractionalIdeal (𝓞 M)⁰ M) := by
      apply (FractionalIdeal.mem_coeIdeal _).mpr
      refine ⟨u₀ * algebraMap (𝓞 L) (𝓞 M) d₀, ?_, ?_⟩
      · exact Ideal.mul_mem_left _ u₀ (Ideal.mem_map_of_mem (algebraMap (𝓞 L) (𝓞 M)) hd₀)
      · rw [map_mul, ← hu₀, IsScalarTower.algebraMap_apply (𝓞 L) (𝓞 M) M d₀]
    have h2 := (FractionalIdeal.mem_dual BSD_C1_coeIdeal_map_differentIdeal_ne_zero).mp hx _ hmem
    rw [Algebra.traceForm_apply] at h2
    obtain ⟨t, ht⟩ := RingHom.mem_range.mp h2
    refine ⟨t, ht.trans ?_⟩
    rw [← mul_assoc, IsScalarTower.algebraMap_apply (𝓞 L) L M d₀, mul_comm (x * u),
      BSD_C1_trace_algebraMap_mul, mul_comm]
  have h3 := (FractionalIdeal.mem_dual BSD_C1_one_ne_zero_L).mp hw 1
    ((FractionalIdeal.mem_one_iff _).mpr ⟨1, RingHom.map_one _⟩)
  rw [Algebra.traceForm_apply, mul_one] at h3
  have htr := Algebra.trace_trace (R := K) (S := L) (T := M) (x * u)
  rw [Algebra.traceForm_apply, ← htr]
  exact h3

/-! ### §6. Second inclusion: `ext 𝔇_{L/K} ≤ dual_{𝓞 L}(dual_{𝓞 K}(1))` -/

/-- **C1 §6 — the generator computation.** For `d₀` in the
different of `L/K` and `z` in the codifferent of `M/K`, the
product `(ext d₀) * z` lies in the codifferent of `M/L`: tested
against `u ∈ 𝓞 M`, its trace to `L` is
`algebraMap (𝓞 L) L d₀ * Tr_{M/L}(z * u)`, the trace factor lies
in the codifferent of `L/K` by §3, and codifferent times
different is `1`. -/
theorem BSD_C1_gen_mem (d₀ : 𝓞 L) (hd₀ : d₀ ∈ differentIdeal (𝓞 K) (𝓞 L)) (z : M)
    (hz : z ∈ FractionalIdeal.dual (𝓞 K) K (1 : FractionalIdeal (𝓞 M)⁰ M)) :
    algebraMap (𝓞 L) M d₀ * z ∈
      FractionalIdeal.dual (𝓞 L) L (1 : FractionalIdeal (𝓞 M)⁰ M) := by
  rw [FractionalIdeal.mem_dual BSD_C1_one_ne_zero_M]
  intro u hu
  obtain ⟨u₀, hu₀⟩ := (FractionalIdeal.mem_one_iff _).mp hu
  have hzu : z * u ∈ FractionalIdeal.dual (𝓞 K) K (1 : FractionalIdeal (𝓞 M)⁰ M) := by
    have h2 := Submodule.smul_mem _ u₀ hz
    rw [Algebra.smul_def, hu₀, mul_comm] at h2
    exact h2
  have hw := BSD_C1_trace_mem_codiff (K := K) (L := L) (M := M) _ hzu
  have hd : algebraMap (𝓞 L) L d₀ ∈
      ((differentIdeal (𝓞 K) (𝓞 L) : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) :=
    (FractionalIdeal.mem_coeIdeal _).mpr ⟨d₀, hd₀, rfl⟩
  have hprod := FractionalIdeal.mul_mem_mul hw hd
  rw [coeIdeal_differentIdeal (𝓞 K) K L (𝓞 L), mul_inv_cancel₀
    (FractionalIdeal.dual_ne_zero (𝓞 K) K (B := 𝓞 L) (L := L)
      BSD_C1_one_ne_zero_L)] at hprod
  obtain ⟨t, ht⟩ := (FractionalIdeal.mem_one_iff _).mp hprod
  refine ⟨t, ?_⟩
  rw [ht, Algebra.traceForm_apply, mul_assoc, IsScalarTower.algebraMap_apply (𝓞 L) L M d₀,
    BSD_C1_trace_algebraMap_mul, mul_comm]

/-- **C1 §6.** The extended different is contained in
`dual_{𝓞 L}` of the codifferent of `M/K`. By
`FractionalIdeal.le_dual_iff` this is the product inclusion
`ext 𝔇_{L/K} * dual_{𝓞 K}(1) ≤ dual_{𝓞 L}(1)`, proved by span
induction on the extended ideal: the generator case is
`BSD_C1_gen_mem`. -/
theorem BSD_C1_mapD_le_dualL :
    (((differentIdeal (𝓞 K) (𝓞 L)).map (algebraMap (𝓞 L) (𝓞 M)) : Ideal (𝓞 M)) : FractionalIdeal (𝓞 M)⁰ M) ≤
      FractionalIdeal.dual (𝓞 L) L
        (FractionalIdeal.dual (𝓞 K) K (1 : FractionalIdeal (𝓞 M)⁰ M)) := by
  rw [FractionalIdeal.le_dual_iff (𝓞 L) L (B := 𝓞 M) (L := M)
    (FractionalIdeal.dual_ne_zero (𝓞 K) K (B := 𝓞 M) (L := M)
      BSD_C1_one_ne_zero_M),
    ← FractionalIdeal.coe_le_coe, FractionalIdeal.coe_mul, Submodule.mul_le]
  intro y hy z hz
  have hy' : y ∈ (((differentIdeal (𝓞 K) (𝓞 L)).map (algebraMap (𝓞 L) (𝓞 M)) : Ideal (𝓞 M)) : FractionalIdeal (𝓞 M)⁰ M) := hy
  have hz' : z ∈ FractionalIdeal.dual (𝓞 K) K (1 : FractionalIdeal (𝓞 M)⁰ M) := hz
  obtain ⟨y₀, hy₀, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy'
  have hy₀' : y₀ ∈ Submodule.span (𝓞 M)
      ((algebraMap (𝓞 L) (𝓞 M)) '' ↑(differentIdeal (𝓞 K) (𝓞 L))) := hy₀
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy₀'
  · -- mem case: generators of the extended ideal
    intro y₀ hy₀
    obtain ⟨d₀, hd₀, rfl⟩ := hy₀
    rw [← IsScalarTower.algebraMap_apply (𝓞 L) (𝓞 M) M d₀]
    exact BSD_C1_gen_mem d₀ hd₀ z hz'
  · -- zero case
    rw [map_zero, zero_mul]
    exact zero_mem _
  · -- add case
    intro y₁ y₂ _ _ ih₁ ih₂
    rw [map_add, add_mul]
    exact add_mem ih₁ ih₂
  · -- smul case
    intro c y₀ _ ih
    rw [smul_eq_mul, map_mul, mul_assoc]
    exact Submodule.smul_mem _ c ih

/-! ### §7. The dual of the extended different, and the product formula -/

/-- **C1 §7.** `dual_{𝓞 L}` of the codifferent of `M/K` is the
extended different: §6 is one inclusion; the other is §5 read
through `FractionalIdeal.dual_le_dual` and `dual_dual`. -/
theorem BSD_C1_dualL_codiffMK :
    FractionalIdeal.dual (𝓞 L) L
        (FractionalIdeal.dual (𝓞 K) K (1 : FractionalIdeal (𝓞 M)⁰ M)) =
      (((differentIdeal (𝓞 K) (𝓞 L)).map (algebraMap (𝓞 L) (𝓞 M)) : Ideal (𝓞 M)) : FractionalIdeal (𝓞 M)⁰ M) :=
  le_antisymm (by
    have h := (FractionalIdeal.dual_le_dual (A := 𝓞 L) (K := L) (B := 𝓞 M) (L := M)
      (FractionalIdeal.dual_ne_zero (𝓞 K) K (B := 𝓞 M) (L := M)
        BSD_C1_one_ne_zero_M)
      (FractionalIdeal.dual_ne_zero (𝓞 L) L (B := 𝓞 M) (L := M)
        BSD_C1_coeIdeal_map_differentIdeal_ne_zero)).mpr
      BSD_C1_dualL_mapD_le
    rwa [FractionalIdeal.dual_dual] at h) BSD_C1_mapD_le_dualL

/-- **C1 §7 — the product formula.** `dual_{𝓞 L}` of
`dual_{𝓞 L}(1) * (ext 𝔇_{L/K})⁻¹` is the extended different:
`FractionalIdeal.dual_eq_mul_inv` expands the dual of the
product, and the codifferent factor cancels against its own
inverse. -/
theorem BSD_C1_dualL_codiffL_mul :
    FractionalIdeal.dual (𝓞 L) L
        (FractionalIdeal.dual (𝓞 L) L (1 : FractionalIdeal (𝓞 M)⁰ M) *
          ((((differentIdeal (𝓞 K) (𝓞 L)).map (algebraMap (𝓞 L) (𝓞 M)) : Ideal (𝓞 M)) : FractionalIdeal (𝓞 M)⁰ M))⁻¹)
      = (((differentIdeal (𝓞 K) (𝓞 L)).map (algebraMap (𝓞 L) (𝓞 M)) : Ideal (𝓞 M)) : FractionalIdeal (𝓞 M)⁰ M) := by
  rw [FractionalIdeal.dual_eq_mul_inv, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (FractionalIdeal.dual_ne_zero (𝓞 L) L (B := 𝓞 M) (L := M)
      BSD_C1_one_ne_zero_M), one_mul, inv_inv]

/-! ### §8. The codifferent tower identity -/

/-- **C1 §8 — codifferent tower identity.** In
`FractionalIdeal (𝓞 M)⁰ M`:
`dual_{𝓞 L}(1) * (ext 𝔇_{L/K})⁻¹ = dual_{𝓞 K}(1)`.
Both inclusions are §7's two computations of a `dual_{𝓞 L}`,
transported by `FractionalIdeal.dual_le_dual`. -/
theorem BSD_C1_codiff_tower :
    FractionalIdeal.dual (𝓞 L) L (1 : FractionalIdeal (𝓞 M)⁰ M) *
        ((((differentIdeal (𝓞 K) (𝓞 L)).map (algebraMap (𝓞 L) (𝓞 M)) : Ideal (𝓞 M)) : FractionalIdeal (𝓞 M)⁰ M))⁻¹ =
      FractionalIdeal.dual (𝓞 K) K (1 : FractionalIdeal (𝓞 M)⁰ M) := by
  apply le_antisymm
  · exact (FractionalIdeal.dual_le_dual (A := 𝓞 L) (K := L) (B := 𝓞 M) (L := M)
      (FractionalIdeal.dual_ne_zero (𝓞 K) K (B := 𝓞 M) (L := M)
        BSD_C1_one_ne_zero_M)
      (mul_ne_zero (FractionalIdeal.dual_ne_zero (𝓞 L) L (B := 𝓞 M) (L := M)
          BSD_C1_one_ne_zero_M)
        (inv_ne_zero BSD_C1_coeIdeal_map_differentIdeal_ne_zero))).mp
      (le_of_eq (BSD_C1_dualL_codiffMK.trans BSD_C1_dualL_codiffL_mul.symm))
  · exact (FractionalIdeal.dual_le_dual (A := 𝓞 L) (K := L) (B := 𝓞 M) (L := M)
      (mul_ne_zero (FractionalIdeal.dual_ne_zero (𝓞 L) L (B := 𝓞 M) (L := M)
          BSD_C1_one_ne_zero_M)
        (inv_ne_zero BSD_C1_coeIdeal_map_differentIdeal_ne_zero))
      (FractionalIdeal.dual_ne_zero (𝓞 K) K (B := 𝓞 M) (L := M)
        BSD_C1_one_ne_zero_M)).mp
      (le_of_eq (BSD_C1_dualL_codiffL_mul.trans BSD_C1_dualL_codiffMK.symm))

/-! ### §9. The different tower identity -/

/-- **C1 — THE DIFFERENT TOWER IDENTITY** (frozen form,
BC-PROGRAMME-SCOPING-2026-12-11, stage C1; the scoping's
"conorm" is the ideal extension along `algebraMap (𝓞 L) (𝓞 M)`).
For a tower `K ⊆ L ⊆ M` of number fields:

`differentIdeal (𝓞 K) (𝓞 M) = differentIdeal (𝓞 L) (𝓞 M) *
  (differentIdeal (𝓞 K) (𝓞 L)).map (algebraMap (𝓞 L) (𝓞 M))`.

Inverting §8's codifferent identity through
`coeIdeal_differentIdeal` on both sides. -/
theorem BSD_C1_differentIdeal_tower :
    differentIdeal (𝓞 K) (𝓞 M) =
      differentIdeal (𝓞 L) (𝓞 M) *
        (differentIdeal (𝓞 K) (𝓞 L)).map (algebraMap (𝓞 L) (𝓞 M)) := by
  have key : ((differentIdeal (𝓞 K) (𝓞 M) : Ideal (𝓞 M)) : FractionalIdeal (𝓞 M)⁰ M) =
      ((differentIdeal (𝓞 L) (𝓞 M) : Ideal (𝓞 M)) : FractionalIdeal (𝓞 M)⁰ M) *
        (((differentIdeal (𝓞 K) (𝓞 L)).map (algebraMap (𝓞 L) (𝓞 M)) : Ideal (𝓞 M)) : FractionalIdeal (𝓞 M)⁰ M) := by
    rw [coeIdeal_differentIdeal (𝓞 K) K M (𝓞 M),
      ← BSD_C1_codiff_tower (K := K) (L := L) (M := M), mul_inv,
      coeIdeal_differentIdeal (𝓞 L) L M (𝓞 M), inv_inv]
  exact FractionalIdeal.coeIdeal_injective (K := M)
    (key.trans (FractionalIdeal.coeIdeal_mul _ _).symm)


end Towers.BSD
