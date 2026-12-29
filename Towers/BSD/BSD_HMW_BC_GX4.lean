import Mathlib
import Towers.BSD.BSD_HMW_BC_GX3

/-!
# BSD_HMW_BC_GX4 — good-x construction, brick GX-4 of 5:
# conductor → equality

Fired by David's word 2026-12-15 20:32 PST. Contents are
exactly the frozen GX-4 deliverable of
`GOODX-SCOPING-2026-12-15.md` §4: for the good `x`
constructed by GX-3 (`BSD_GX3_good_x`) over the inertia
fixed field
`F₀ := BSD_C2Gen_fixedField (BSD_C2_ramificationGroup 𝔓 0)`
and the prime `𝔓₀F := 𝔓.comap (algebraMap (𝓞 ↥F₀) (𝓞 L))`
below `𝔓`,

(i) C3α-2's (a) in its true form:
    `factorization (conductor (𝓞 K) x) 𝔓₀F = 0`
    for the CONSTRUCTED `x` (§1), via the (α-split): the
    pin's `conductor_mul_differentIdeal` writes
    `conductor * differentIdeal = span {f′(x)}`, B4 §2.4
    kills the factorisation of the right side at `𝔓₀F`
    by clause (3) of the good `x`, and both summands of
    the split are ≥ 0;
(ii) `A_loc = S` (§2): the localised order at `𝔓₀F`
    equals `S := Localization.AtPrime 𝔓₀F`, assembled
    over the localised order `A_loc` only — from (i),
    the conductor is not contained in `𝔓₀F`, so an
    element `c` of the conductor outside `𝔓₀F` clears
    every denominator: the canonical map
    `A_loc →+* S` is surjective. Nakayama over
    `(𝓞 K)_𝔭` is NOT used (recorded no-purchase: `S` is
    neither finite nor integral over `(𝓞 K)_𝔭`).

The statements are quantified over an `x` carrying
clauses (1) and (3) of GX-3's existential, so they apply
to the constructed good `x` on the nose. The (a) landed
here is for GX-3's constructed `x` ONLY — no claim is
made about C3α-1's `x` (that form is false, on the
record: `STOPPED-C3ALPHA2-RERUN-2026-12-15.md`).

No (α)-level and no (c)-level claim is made here: this
is GX-4 of 5, conductor → equality. (α) itself is GX-5.

PIN: build-head tree, Lean / Mathlib **v4.12.0**.

## Caveats carried forward (printed, not absorbed)

* The instance-binder caveat from L1/T4/B4 stands: L3
  still owes the A3-basis localised algebra package. This
  module does not consume it; the localised algebra
  packages it needs over the intermediate field are
  supplied locally from A2's landed plumbing (the local
  instance lines after the namespace opening), as in
  GX-1/GX-2/GX-3.
* Budget `set_option` lines: disclosed at their sites if
  any are needed (T2 precedent); they raise only
  elaboration budgets, no statement is altered.

PORT NOTE (Route 1 S11, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim.
Repairs: (1) `IsLocalization.mk'_surjective` at this pin is
surjectivity of the uncurried `mk'` on `R × M`: the
destructuring in `BSD_GX4_localized_order_surjective` is
`⟨⟨b, s⟩, hs⟩` in place of `⟨b, s, hs⟩`. No statement
changed. Original header above carried verbatim.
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

/-! ### §1. The conductor exponent at `𝔓₀F` vanishes -/

/-- **GX-4 §1.1 — the derivative evaluation is nonzero.**
For `x : 𝓞 ↥F₀`, `f′(x) ≠ 0` in `𝓞 ↥F₀`: the minimal
polynomial is separable (characteristic zero), and its
derivative does not vanish at the root. -/
theorem BSD_GX4_aeval_derivative_ne_zero
    {x : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))} :
    Polynomial.aeval x (Polynomial.derivative (minpoly (𝓞 K) x)) ≠ 0 := by
  haveI : NumberField ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) :=
    { to_charZero := inferInstance,
      to_finiteDimensional := FiniteDimensional.trans ℚ K _ }
  have hAx : IsIntegral (𝓞 K) x :=
    IsIntegralClosure.isIntegral (𝓞 K)
      ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) x
  have hne₁ : Polynomial.aeval
      (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
        ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) x)
      (Polynomial.derivative
        (minpoly K
          (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
            ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) x))) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable K
      (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
        ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) x)).aeval_derivative_ne_zero
      (minpoly.aeval K _)
  have hne : algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
      ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))
      (Polynomial.aeval x (Polynomial.derivative (minpoly (𝓞 K) x))) ≠ 0 := by
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions K
        ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) hAx,
      Polynomial.derivative_map, Polynomial.aeval_map_algebraMap,
      Polynomial.aeval_algebraMap_apply] at hne₁
  exact fun h => hne (by rw [h, map_zero])

/-- **GX-4 §1.2 — the conductor is nonzero.** If the
conductor of the constructed `x` were `⊥`, the (α-split)
would force `span {f′(x)} = ⊥`, against §1.1. -/
theorem BSD_GX4_conductor_ne_bot
    {x : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))}
    (hx1 : Algebra.adjoin K
      {algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
        ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) x} = ⊤) :
    conductor (𝓞 K) x ≠ ⊥ := by
  haveI : NumberField ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) :=
    { to_charZero := inferInstance,
      to_finiteDimensional := FiniteDimensional.trans ℚ K _ }
  have hsplit := conductor_mul_differentIdeal (𝓞 K) K
    ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) x hx1
  intro h
  rw [h, Ideal.bot_mul] at hsplit
  exact BSD_GX4_aeval_derivative_ne_zero (Ideal.span_singleton_eq_bot.mp hsplit.symm)

/-- **GX-4 §1.3 — (a) for the constructed `x`.**
`factorization (conductor (𝓞 K) x) 𝔓₀F = 0`: the
(α-split) at `𝔓₀F` reads
`factorization (span {f′(x)}) 𝔓₀F = factorization
(conductor) 𝔓₀F + factorization (different) 𝔓₀F`;
B4 §2.4 kills the left side by clause (3), and a sum of
naturals is zero only if both summands are. -/
theorem BSD_GX4_conductor_factorization_eq_zero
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
    factorization (conductor (𝓞 K) x)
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

/-! ### §2. `A_loc = S` -/

/- **GX-4 §2.1 — the canonical map `A_loc →+* S`.**
For `A := Algebra.adjoin (𝓞 K) {x}` and
`𝔓_A := 𝔓₀F.comap A.val`, the localisation of `A` at
`𝔓_A` maps canonically to `S = Localization.AtPrime
𝔓₀F`, since elements of `A` outside `𝔓_A` land outside
`𝔓₀F`. §2.2 is the statement `A_loc = S` in the form the
pin states it: this map is surjective (it is the
canonical map of localisations of an injective ring hom
at comap primes, hence also injective).
Budget disclosure (T2 precedent): the two `set_option`
lines below raise only elaboration budgets for this
declaration (instance synthesis for the localised order
at the comap prime exceeds the default budget at this
pin); no statement is altered. -/
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
noncomputable def BSD_GX4_localMap
    {x : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))} :
    Localization ((𝔓.comap
        (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
          (𝓞 L))).comap
      (Algebra.adjoin (𝓞 K) {x}).val.toRingHom).primeCompl →+*
      Localization.AtPrime (𝔓.comap
        (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
          (𝓞 L))) :=
  IsLocalization.map
    (Localization.AtPrime (𝔓.comap
      (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
        (𝓞 L))))
    (Algebra.adjoin (𝓞 K) {x}).val.toRingHom
    (show ((𝔓.comap
        (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
          (𝓞 L))).comap (Algebra.adjoin (𝓞 K) {x}).val.toRingHom).primeCompl
      ≤ Submonoid.comap (Algebra.adjoin (𝓞 K) {x}).val.toRingHom
        (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
          (𝓞 L))).primeCompl from
      fun y hy => hy)

/- **GX-4 §2.2 — `A_loc = S`.** The canonical map of
§2.1 is surjective: given `b / s ∈ S`, an element
`c` of the conductor outside `𝔓₀F` (which exists by
§1.3 and B4 §2.0/§2.1: the conductor is not contained
in `𝔓₀F`) puts both `c * b` and `c * s` in the order
`A`, and `c * s ∉ 𝔓₀F`, so `b / s = (c * b) / (c * s)`
is in the image. The assembly runs over the localised
order only; no Nakayama over `(𝓞 K)_𝔭` is used.
Budget disclosure (T2 precedent): the two `set_option`
lines below raise only elaboration budgets for this
declaration (statement and `mk'` elaboration at the
comap prime exceed the default budgets at this pin);
no statement is altered. (Plain block comment: a doc
comment cannot precede `set_option … in` at this pin —
GX-1 precedent.) -/
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
theorem BSD_GX4_localized_order_surjective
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
    Function.Surjective (BSD_GX4_localMap (x := x)) := by
  have hprime : (𝔓.comap
      (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
        (𝓞 L))).IsPrime :=
    Ideal.IsPrime.comap _
  have hP0 : 𝔓.comap
      (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
        (𝓞 L)) ≠ ⊥ :=
    BSD_C3Alpha1_inertiaPrime_ne_bot h𝔭0 h𝔓𝔭
  have ha : factorization (conductor (𝓞 K) x)
      (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
        (𝓞 L))) = 0 :=
    BSD_GX4_conductor_factorization_eq_zero h𝔭0 h𝔓0 h𝔓𝔭 hx1 hx3
  have hcond : conductor (𝓞 K) x ≠ ⊥ := BSD_GX4_conductor_ne_bot hx1
  obtain ⟨c, hccond, hcP⟩ : ∃ c ∈ conductor (𝓞 K) x, c ∉
      𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
        (𝓞 L)) := by
    by_contra h
    push_neg at h
    have hle : conductor (𝓞 K) x ≤
        𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
          (𝓞 L)) := h
    have h1 : factorization
          (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
            (𝓞 L)))
          (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
            (𝓞 L)))
        ≤ factorization (conductor (𝓞 K) x)
          (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
            (𝓞 L))) :=
      BSD_B4_factorization_le_of_dvd hP0 hcond (Ideal.dvd_iff_le.mpr hle) _
    rw [BSD_B4_factorization_self hprime hP0, ha] at h1
    omega
  intro z
  obtain ⟨⟨b, s⟩, hs⟩ := IsLocalization.mk'_surjective
    (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
      (𝓞 L))).primeCompl z
  have hsP : (s : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) ∉
      𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
        (𝓞 L)) := s.2
  have hcb : c * b ∈ Algebra.adjoin (𝓞 K) {x} := mem_conductor_iff.mp hccond b
  have hcs : c * (s : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) ∈
      Algebra.adjoin (𝓞 K) {x} :=
    mem_conductor_iff.mp hccond (s : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
  have hcsP : c * (s : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) ∉
      𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
        (𝓞 L)) := by
    intro hmem
    rcases hprime.mem_or_mem hmem with h | h
    · exact hcP h
    · exact hsP h
  have hcsP' : (⟨c * (s : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))),
        hcs⟩ : ↥(Algebra.adjoin (𝓞 K) {x})) ∉
      (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
        (𝓞 L))).comap (Algebra.adjoin (𝓞 K) {x}).val.toRingHom := by
    intro hmem
    exact hcsP (Ideal.mem_comap.mp hmem)
  refine ⟨IsLocalization.mk'
    (Localization ((𝔓.comap
        (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
          (𝓞 L))).comap (Algebra.adjoin (𝓞 K) {x}).val.toRingHom).primeCompl)
    (⟨c * b, hcb⟩ : ↥(Algebra.adjoin (𝓞 K) {x}))
    (⟨⟨c * (s : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))), hcs⟩,
      hcsP'⟩ : ↥((𝔓.comap
        (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
          (𝓞 L))).comap (Algebra.adjoin (𝓞 K) {x}).val.toRingHom).primeCompl), ?_⟩
  have hstep : (BSD_GX4_localMap (x := x)) (IsLocalization.mk'
        (Localization ((𝔓.comap
            (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
              (𝓞 L))).comap (Algebra.adjoin (𝓞 K) {x}).val.toRingHom).primeCompl)
        (⟨c * b, hcb⟩ : ↥(Algebra.adjoin (𝓞 K) {x}))
        (⟨⟨c * (s : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))), hcs⟩,
          hcsP'⟩ : ↥((𝔓.comap
            (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
              (𝓞 L))).comap (Algebra.adjoin (𝓞 K) {x}).val.toRingHom).primeCompl))
      = IsLocalization.mk' _ (c * b) ⟨c *
          (s : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))), hcsP⟩ :=
    IsLocalization.map_mk' _ _ _
  rw [hstep, ← hs, IsLocalization.mk'_eq_iff_eq]
  congr 1
  show (s : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) * (c * b)
    = c * (s : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) * b
  ring

end Towers.BSD
