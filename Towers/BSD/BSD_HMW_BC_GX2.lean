import Mathlib
import Towers.BSD.BSD_HMW_BC_GX1

/-!
# BSD_HMW_BC_GX2 — the good-x programme, brick GX-2: the collision identity

Brick 2 of 5 of the good-x construction scoped at
`hmw/hermite/ad/bc-programme/c3alpha/goodx/GOODX-SCOPING-2026-12-15.md`
(sha256 cc74d78c…).  Content: EXACTLY the scoping's frozen GX-2 deliverable —
the collision identity: for the inertia fixed field
`F₀ := BSD_C2Gen_fixedField (BSD_C2_ramificationGroup 𝔓 0)`, for `x : 𝓞 ↥F₀`
with clause (1) of the good-x existential (primitivity), the derivative
evaluation `f′(x)`, `f = minpoly (𝓞 K) x`, vanishes at the comap prime
`𝔓₀F = 𝔓.comap (algebraMap (𝓞 ↥F₀) (𝓞 L))` if and only if some embedding
`ρ : ↥F₀ →ₐ[K] L` different from the inclusion collides with the inclusion at
`x` modulo `𝔓`.  Route: the scoping's embeddings-product route — `f` splits in
`L` with roots the `ρ (x : ↥F₀)`, the derivative at the root `x` is the product
of the differences `(x − ρ(x))` over `ρ ≠ incl` (the `minpolyDiv` identity),
and `𝔓` prime turns product membership into factor membership.

The identity is proved once for an arbitrary intermediate field
(`BSD_GX2_collision_identity_aux`) and specialised to the inertia fixed field
in the deliverable `BSD_GX2_collision_identity`; the fixed field's nature is
not used by the identity itself.

No CRT avoidance is touched (GX-3's content); no (α)/(c)-level claim is made.
This is GX-2 of 5: the collision identity.

Statement-spelling notes (recorded, not deviations): the scoping writes the
inclusion as prose (`(Algebra.ofId K ↥F).comp (inclusion)`); at this pin the
intermediate-field inclusion is `F₀.val : ↥F₀ →ₐ[K] L`, and the theorem uses
`ρ ≠ F₀.val`.  The scoping's `ρ(x) − x ∈ 𝔓` is spelled with the difference's
canonical representative in `𝓞 L` (the difference is integral, and the
representative is unique since `𝓞 L ↪ L`); the two spellings are the same
proposition.

INSTANCE-BINDER CAVEAT (carried, printed per the programme's standing rule):
the localised `A → B` algebra package is carried as instance binders where
this tree's earlier bricks do; the pin does not synthesise it.  L3 still owes
the A3-basis package; nothing here discharges it.

Budget `set_option` lines: NONE in this module.

PORT NOTE (Route 1 S11, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim.
Repairs: (1) one local `IsScalarTower ℤ (𝓞 K) ↥F₀` instance
supplied inside `BSD_GX2_collision_identity_aux` via
`IsScalarTower.of_algebraMap_eq` (C3Alpha1 (6) precedent; no
longer synthesised at this pin); (2)
`NoZeroSMulDivisors.algebraMap_injective` ->
`FaithfulSMul.algebraMap_injective` (1 site); (3)
`Algebra.adjoin_induction` in its new form: membership-carrying
motive (`fun w _ => ρ₁ w = ρ₂ w`), hypothesis last, membership
arguments added in the add/mul cases; (4) `Polynomial.Splits`
at this pin is the one-argument predicate on the mapped
polynomial (R41 (2) precedent): `Splits (algebraMap K L) p`
restated as `(p.map (algebraMap K L)).Splits` at `hsplit` and
`hL`, `Polynomial.splits_id_iff_splits` dropped,
`Splits.eq_prod_roots_of_monic` used directly, and
`Polynomial.natDegree_map` inserted in the `hcle` rewrite
chain; (5) `FiniteDimensional.finrank` -> `Module.finrank`
(5 sites). No statement changed. Original header above
carried verbatim.
-/

set_option linter.style.longLine false

open scoped NumberField nonZeroDivisors Pointwise Classical

namespace Towers.BSD

attribute [local instance] Ideal.Quotient.field

attribute [local instance] BSD_A2_isScalarTower_ringOfIntegers
attribute [local instance] BSD_A2_noZeroSMulDivisors_ringOfIntegers
attribute [local instance] BSD_A2_isIntegralClosure_ringOfIntegers

/-- The collision identity for an arbitrary intermediate field `F₀` of a
Galois extension `L/K` (the general form of GX-2; the deliverable below is
its specialisation to the inertia fixed field). -/
theorem BSD_GX2_collision_identity_aux
    {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L] [IsGalois K L]
    {𝔭 : Ideal (𝓞 K)} [𝔭.IsMaximal] {𝔓 : Ideal (𝓞 L)} [𝔓.IsPrime]
    (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    (F₀ : IntermediateField K L)
    (x : 𝓞 ↥F₀)
    (hx : Algebra.adjoin K {algebraMap (𝓞 ↥F₀) ↥F₀ x} = ⊤) :
    Polynomial.aeval x (Polynomial.derivative (minpoly (𝓞 K) x)) ∈
        𝔓.comap (algebraMap (𝓞 ↥F₀) (𝓞 L)) ↔
      ∃ ρ : ↥F₀ →ₐ[K] L, ρ ≠ F₀.val ∧
        ∃ z : 𝓞 L, (z : L) = ρ (x : ↥F₀) - ((x : ↥F₀) : L) ∧ z ∈ 𝔓 := by
  -- Step A: the derivative evaluation transports to the field minpoly.
  have hyZ : IsIntegral ℤ (x : ↥F₀) := x.2
  have hxZ : IsIntegral (𝓞 K) (x : ↥F₀) := by
    refine ⟨(minpoly ℤ (x : ↥F₀)).map (algebraMap ℤ (𝓞 K)),
      (minpoly.monic hyZ).map _, ?_⟩
    haveI : IsScalarTower ℤ (𝓞 K) ↥F₀ :=
      IsScalarTower.of_algebraMap_eq (fun x => by simp)
    rw [Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq ℤ (𝓞 K) ↥F₀]
    exact minpoly.aeval ℤ _
  haveI : IsScalarTower (𝓞 K) (𝓞 ↥F₀) ↥F₀ :=
    IsScalarTower.of_algebraMap_eq (fun y => rfl)
  have hA : algebraMap (𝓞 ↥F₀) ↥F₀
      (Polynomial.aeval x (Polynomial.derivative (minpoly (𝓞 K) x))) =
    Polynomial.aeval (x : ↥F₀)
      (Polynomial.derivative (minpoly K (x : ↥F₀))) := by
    have h1 : minpoly K (x : ↥F₀) =
        (minpoly (𝓞 K) (x : ↥F₀)).map (algebraMap (𝓞 K) K) :=
      minpoly.isIntegrallyClosed_eq_field_fractions' K hxZ
    have h2 : minpoly (𝓞 K) (x : ↥F₀) = minpoly (𝓞 K) x := by
      haveI : IsScalarTower (𝓞 K) (𝓞 ↥F₀) ↥F₀ :=
        IsScalarTower.of_algebraMap_eq (fun y => rfl)
      exact minpoly.algebraMap_eq
        (FaithfulSMul.algebraMap_injective (𝓞 ↥F₀) ↥F₀) x
    calc algebraMap (𝓞 ↥F₀) ↥F₀
          (Polynomial.aeval x (Polynomial.derivative (minpoly (𝓞 K) x)))
        = Polynomial.aeval (x : ↥F₀)
          (Polynomial.derivative (minpoly (𝓞 K) (x : ↥F₀))) := by
          rw [← h2]
          show algebraMap (𝓞 ↥F₀) ↥F₀
              (Polynomial.aeval x (Polynomial.derivative (minpoly (𝓞 K) (x : ↥F₀)))) =
            Polynomial.aeval (algebraMap (𝓞 ↥F₀) ↥F₀ x)
              (Polynomial.derivative (minpoly (𝓞 K) (x : ↥F₀)))
          exact (Polynomial.aeval_algebraMap_apply ↥F₀ x
            (Polynomial.derivative (minpoly (𝓞 K) (x : ↥F₀)))).symm
      _ = Polynomial.aeval (x : ↥F₀)
          (Polynomial.derivative (minpoly K (x : ↥F₀))) := by
          rw [h1, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap]
  -- Step C: embeddings are determined by their value at the primitive element.
  have hxK : IsIntegral K (x : ↥F₀) := Algebra.IsIntegral.isIntegral _
  have hinj : Function.Injective (fun ρ : ↥F₀ →ₐ[K] L => ρ (x : ↥F₀)) := by
    intro ρ₁ ρ₂ hρ
    apply AlgHom.ext
    intro z
    have key : ∀ w : ↥F₀, w ∈ Algebra.adjoin K ({(x : ↥F₀)} : Set ↥F₀) →
        ρ₁ w = ρ₂ w := by
      intro w hw
      refine Algebra.adjoin_induction (p := fun w _ => ρ₁ w = ρ₂ w) ?_ ?_ ?_ ?_ hw
      · intro w hw
        rw [Set.mem_singleton_iff] at hw
        rw [hw]
        exact hρ
      · intro y
        rw [AlgHom.commutes, AlgHom.commutes]
      · intro a b _ _ ih₁ ih₂
        rw [map_add, map_add, ih₁, ih₂]
      · intro a b _ _ ih₁ ih₂
        rw [map_mul, map_mul, ih₁, ih₂]
    exact key z (by rw [hx]; exact trivial)
  -- Step B: the minpoly splits in `L`, with roots exactly the `ρ (x)`.
  have hincl : Function.Injective (F₀.val : ↥F₀ →ₐ[K] L) :=
    fun a b h => by
      have h' : (a : L) = (b : L) := h
      exact Subtype.ext h'
  have hsplit : ((minpoly K (x : ↥F₀)).map (algebraMap K L)).Splits := by
    have h := Normal.splits (inferInstance : Normal K L) (F₀.val (x : ↥F₀))
    rwa [minpoly.algHom_eq _ hincl] at h
  have hfinrank : Module.finrank K ↥F₀ =
      (minpoly K (x : ↥F₀)).natDegree := by
    have e1 : Module.finrank K ↥(⊤ : Subalgebra K ↥F₀) =
        Module.finrank K ↥F₀ :=
      (Subalgebra.topEquiv (R := K) (A := ↥F₀)).toLinearEquiv.finrank_eq
    have e2 : Module.finrank K ↥(Algebra.adjoin K ({(x : ↥F₀)} : Set ↥F₀)) =
        Module.finrank K ↥(⊤ : Subalgebra K ↥F₀) :=
      (Subalgebra.equivOfEq _ _ hx).toLinearEquiv.finrank_eq
    have e3 : (Algebra.adjoin.powerBasis hxK).dim = (minpoly K (x : ↥F₀)).natDegree :=
      rfl
    rw [← e1, ← e2]
    exact (Algebra.adjoin.powerBasis hxK).finrank.trans e3
  have hcard : Fintype.card (↥F₀ →ₐ[K] L) = (minpoly K (x : ↥F₀)).natDegree := by
    have hL : ∀ z : ↥F₀, ((minpoly K z).map (algebraMap K L)).Splits := by
      intro z
      have h := Normal.splits (inferInstance : Normal K L) (F₀.val z)
      rwa [minpoly.algHom_eq _ hincl] at h
    rw [AlgHom.card_of_splits K ↥F₀ L hL, hfinrank]
  have hmonicL : ((minpoly K (x : ↥F₀)).map (algebraMap K L)).Monic :=
    (minpoly.monic hxK).map _
  have hroots : Finset.univ.val.map (fun ρ : ↥F₀ →ₐ[K] L => ρ (x : ↥F₀)) =
      ((minpoly K (x : ↥F₀)).map (algebraMap K L)).roots := by
    apply Multiset.eq_of_le_of_card_le
    · rw [Multiset.le_iff_subset (Multiset.Nodup.map_on
        (fun a _ b _ h => hinj h) Finset.univ.nodup)]
      intro p hp
      rw [Multiset.mem_map] at hp
      obtain ⟨ρ, -, rfl⟩ := hp
      rw [Polynomial.mem_roots hmonicL.ne_zero, Polynomial.IsRoot.def,
        Polynomial.eval_map, ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply,
        minpoly.aeval, map_zero]
    · have hcle : Multiset.card (((minpoly K (x : ↥F₀)).map (algebraMap K L)).roots) =
          Multiset.card (Finset.univ.val.map (fun ρ : ↥F₀ →ₐ[K] L => ρ (x : ↥F₀))) := by
        rw [← hsplit.natDegree_eq_card_roots, Polynomial.natDegree_map, ← hcard, Multiset.card_map,
          ← Finset.card_def, Finset.card_univ]
      exact hcle.le
  -- Step D: the derivative value is the product of the differences.
  have hfact : (minpoly K (x : ↥F₀)).map (algebraMap K L) =
      ∏ ρ : ↥F₀ →ₐ[K] L, (Polynomial.X - Polynomial.C (ρ (x : ↥F₀))) := by
    have h := hsplit.eq_prod_roots_of_monic hmonicL
    rw [← hroots] at h
    rw [h]
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  have hdiv : (minpolyDiv K (x : ↥F₀)).map (F₀.val : ↥F₀ →+* L) =
      ∏ ρ ∈ Finset.univ.erase F₀.val,
        (Polynomial.X - Polynomial.C (ρ (x : ↥F₀))) := by
    have e1 : (minpolyDiv K (x : ↥F₀)).map (F₀.val : ↥F₀ →+* L) *
        (Polynomial.X - Polynomial.C ((F₀.val : ↥F₀ →+* L) (x : ↥F₀))) =
        (minpoly K (x : ↥F₀)).map (algebraMap K L) := by
      have hspec := minpolyDiv_spec K (x : ↥F₀)
      have hcomp : (F₀.val : ↥F₀ →+* L).comp (algebraMap K ↥F₀) =
          algebraMap K L := by
        ext z
        show F₀.val (algebraMap K ↥F₀ z) = algebraMap K L z
        rw [IntermediateField.coe_val]
        exact IsScalarTower.algebraMap_apply K ↥F₀ L z
      calc (minpolyDiv K (x : ↥F₀)).map (F₀.val : ↥F₀ →+* L) *
          (Polynomial.X - Polynomial.C ((F₀.val : ↥F₀ →+* L) (x : ↥F₀)))
          = ((minpolyDiv K (x : ↥F₀)) *
            (Polynomial.X - Polynomial.C (x : ↥F₀))).map (F₀.val : ↥F₀ →+* L) := by
            rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
              Polynomial.map_C]
        _ = (minpoly K (x : ↥F₀)).map (algebraMap K L) := by
            rw [hspec, Polynomial.map_map, hcomp]
    apply mul_right_cancel₀ (b := (Polynomial.X -
      Polynomial.C ((F₀.val : ↥F₀ →+* L) (x : ↥F₀))))
      (Polynomial.monic_X_sub_C _).ne_zero
    rw [e1, hfact, mul_comm]
    exact (Finset.mul_prod_erase Finset.univ (fun ρ : ↥F₀ →ₐ[K] L =>
      (Polynomial.X - Polynomial.C (ρ (x : ↥F₀)))) (Finset.mem_univ F₀.val)).symm
  -- Step E: the derivative value in `L` is the product of the differences.
  have hE : ((Polynomial.aeval (x : ↥F₀)
      (Polynomial.derivative (minpoly K (x : ↥F₀))) : ↥F₀) : L) =
      ∏ ρ ∈ Finset.univ.erase F₀.val, (((x : ↥F₀) : L) - ρ (x : ↥F₀)) := by
    calc ((Polynomial.aeval (x : ↥F₀)
          (Polynomial.derivative (minpoly K (x : ↥F₀))) : ↥F₀) : L)
        = Polynomial.eval₂ (F₀.val : ↥F₀ →+* L) ((x : ↥F₀) : L)
          (minpolyDiv K (x : ↥F₀)) := by
          have hσ := eval₂_minpolyDiv_self (R := K) (x := (x : ↥F₀))
            (σ₁ := F₀.val) (σ₂ := F₀.val)
          rw [if_pos rfl] at hσ
          exact hσ.symm
      _ = ((minpolyDiv K (x : ↥F₀)).map (F₀.val : ↥F₀ →+* L)).eval
          ((x : ↥F₀) : L) := (Polynomial.eval_map _ _).symm
      _ = (∏ ρ ∈ Finset.univ.erase F₀.val,
          (Polynomial.X - Polynomial.C (ρ (x : ↥F₀)))).eval ((x : ↥F₀) : L) := by
          rw [hdiv]
      _ = ∏ ρ ∈ Finset.univ.erase F₀.val, (((x : ↥F₀) : L) - ρ (x : ↥F₀)) := by
          rw [Polynomial.eval_prod]
          apply Finset.prod_congr rfl
          intro ρ _
          rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  -- Step F: integrality of the differences, and the product in `𝓞 L`.
  have hint : ∀ ρ : ↥F₀ →ₐ[K] L,
      IsIntegral ℤ (((x : ↥F₀) : L) - ρ (x : ↥F₀)) := by
    intro ρ
    have h1 : IsIntegral ℤ ((x : ↥F₀) : L) :=
      (isIntegral_algHom_iff (F₀.val.restrictScalars ℤ) (RingHom.injective _)).mpr hyZ
    have h2 : IsIntegral ℤ (ρ (x : ↥F₀)) :=
      (isIntegral_algHom_iff (ρ.restrictScalars ℤ) (RingHom.injective _)).mpr hyZ
    exact IsIntegral.sub h1 h2
  set w : (↥F₀ →ₐ[K] L) → 𝓞 L :=
    fun ρ => ⟨((x : ↥F₀) : L) - ρ (x : ↥F₀), hint ρ⟩ with hw
  have hwcoe : ∀ ρ : ↥F₀ →ₐ[K] L,
      ((w ρ : 𝓞 L) : L) = ((x : ↥F₀) : L) - ρ (x : ↥F₀) := fun ρ => rfl
  have hprod : algebraMap (𝓞 ↥F₀) (𝓞 L)
      (Polynomial.aeval x (Polynomial.derivative (minpoly (𝓞 K) x))) =
      ∏ ρ ∈ Finset.univ.erase F₀.val, w ρ := by
    have hcoeL : ((algebraMap (𝓞 ↥F₀) (𝓞 L)
        (Polynomial.aeval x (Polynomial.derivative (minpoly (𝓞 K) x))) : 𝓞 L) : L) =
        ((Polynomial.aeval (x : ↥F₀)
          (Polynomial.derivative (minpoly K (x : ↥F₀))) : ↥F₀) : L) := by
      show algebraMap (𝓞 ↥F₀) L
          (Polynomial.aeval x (Polynomial.derivative (minpoly (𝓞 K) x))) =
        ((Polynomial.aeval (x : ↥F₀)
          (Polynomial.derivative (minpoly K (x : ↥F₀))) : ↥F₀) : L)
      rw [← hA]
      exact (IsScalarTower.algebraMap_apply (𝓞 ↥F₀) ↥F₀ L _).symm
    apply Subtype.ext
    show ((algebraMap (𝓞 ↥F₀) (𝓞 L)
      (Polynomial.aeval x (Polynomial.derivative (minpoly (𝓞 K) x))) : 𝓞 L) : L) =
      ((∏ ρ ∈ Finset.univ.erase F₀.val, w ρ : 𝓞 L) : L)
    rw [hcoeL, Finset.prod]
    show ((Polynomial.aeval (x : ↥F₀)
        (Polynomial.derivative (minpoly K (x : ↥F₀))) : ↥F₀) : L) =
      algebraMap (𝓞 L) L (Multiset.map w (Finset.univ.erase F₀.val).val).prod
    rw [map_multiset_prod (algebraMap (𝓞 L) L), Multiset.map_map, hE,
      Finset.prod_eq_multiset_prod]
    have hmap : (Finset.univ.erase F₀.val).val.map (fun ρ => ((x : ↥F₀) : L) - ρ (x : ↥F₀)) =
        (Finset.univ.erase F₀.val).val.map (⇑(algebraMap (𝓞 L) L) ∘ w) :=
      Multiset.map_congr rfl (fun ρ _ => (hwcoe ρ).symm)
    rw [hmap]
  -- Assembly: prime membership of the product is factor membership.
  rw [Ideal.mem_comap, hprod]
  constructor
  · intro hD
    have hD' : ((Finset.univ.erase F₀.val).val.map w).prod ∈ 𝔓 := by
      rw [← Finset.prod_eq_multiset_prod]
      exact hD
    rw [Ideal.IsPrime.multiset_prod_mem_iff_exists_mem inferInstance] at hD'
    obtain ⟨z, hzmem, hzP⟩ := hD'
    rw [Multiset.mem_map] at hzmem
    obtain ⟨ρ, hρmem, rfl⟩ := hzmem
    have hρmem' : ρ ∈ Finset.univ.erase F₀.val := hρmem
    rw [Finset.mem_erase] at hρmem'
    have hzint : IsIntegral ℤ (ρ (x : ↥F₀) - ((x : ↥F₀) : L)) := by
      rw [← neg_sub]
      exact (hint ρ).neg
    refine ⟨ρ, hρmem'.1, ⟨ρ (x : ↥F₀) - ((x : ↥F₀) : L), hzint⟩, rfl, ?_⟩
    have hzeq : (⟨ρ (x : ↥F₀) - ((x : ↥F₀) : L), hzint⟩ : 𝓞 L) = -w ρ :=
      Subtype.ext (neg_sub _ _).symm
    have hneg : -w ρ ∈ 𝔓 := by
      rw [← neg_one_mul (w ρ)]
      exact Ideal.mul_mem_left _ _ hzP
    exact hzeq.symm ▸ hneg
  · rintro ⟨ρ, hρne, z, hz, hzP⟩
    have hweq : w ρ = -z := by
      apply Subtype.ext
      show ((w ρ : 𝓞 L) : L) = -((z : 𝓞 L) : L)
      rw [hwcoe, hz, neg_sub]
    have hmem : ρ ∈ Finset.univ.erase F₀.val := by
      rw [Finset.mem_erase]
      exact ⟨hρne, Finset.mem_univ ρ⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase F₀.val) w hmem, hweq]
    have hneg : -z ∈ 𝔓 := by
      rw [← neg_one_mul z]
      exact Ideal.mul_mem_left _ _ hzP
    exact Ideal.mul_mem_right _ _ hneg

/-- **GX-2 — the collision identity** (GOODX-SCOPING-2026-12-15, §2 + §4 GX-2,
frozen): for `x : 𝓞 ↥F₀`, `F₀` the inertia fixed field, satisfying clause (1)
(primitivity), the derivative evaluation `f′(x)` at `f = minpoly (𝓞 K) x`
lies in the comap prime `𝔓₀F` if and only if some `K`-embedding
`ρ : ↥F₀ →ₐ[K] L` different from the inclusion `F₀.val` satisfies
`ρ(x) − x ∈ 𝔓`, the difference read through its canonical representative in
`𝓞 L`. -/
theorem BSD_GX2_collision_identity
    {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L] [IsGalois K L]
    {𝔭 : Ideal (𝓞 K)} [𝔭.IsMaximal] {𝔓 : Ideal (𝓞 L)} [𝔓.IsPrime]
    (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    (x : 𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
    (hx : Algebra.adjoin K
      {algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
        ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) x} = ⊤) :
    Polynomial.aeval x (Polynomial.derivative (minpoly (𝓞 K) x)) ∈
        𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L)) ↔
      ∃ ρ : ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) →ₐ[K] L,
        ρ ≠ (BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)).val ∧
        ∃ z : 𝓞 L, (z : L) = ρ (x : ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 0))) -
          ((x : ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 0))) : L) ∧ z ∈ 𝔓 :=
  BSD_GX2_collision_identity_aux h𝔭0 h𝔓0 h𝔓𝔭 _ x hx

end Towers.BSD
