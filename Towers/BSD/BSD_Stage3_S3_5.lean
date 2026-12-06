/-
# Stage 3, part S3-5: local conditions for the `3`-Selmer group (PIPE PART, scratch)

Scope: STUDY2-STAGE3-SELMER-GROUNDING-2026-12-05.md, step S3-5, taken
with the dependency ruling of the S3-3 report (S3-4's Selmer definition
needs the local conditions first). Contents and honest boundaries:

* **Setting A — field extensions (the pin's `Sha` form).** For a field
  extension `L` of `K43` (the pin's model of a place: see
  `ContinuousCohomology.tateShafarevich`, which localises along exactly
  these maps), the local coefficient module `E3TopRepL` (restriction of
  `E3TopRep` along `galMapL`), the localisation map `resLoc`, and the
  coherence theorem that the `resLoc` kernels cut out the pin's
  `tateShafarevich` at `E3TopRep`. The local point group `ELPoints` and
  its base-change inclusion `iotaEL` are also defined here.

* **Setting B — intermediate fields (decomposition subgroups).** For
  `M : IntermediateField K43 Kbar`, the decomposition subgroup
  `galSubgroup M = M.fixingSubgroup ≤ G_K`, the restricted coefficient
  module `E3TopRepSub M`, the local point group `E143MPoints`, and the
  full local Kummer theory: the connecting map
  `kummerDeltaSub M : E(M) →+ H¹(galSubgroup M, E[3])` built by
  transporting S3-3's cocycle machine (the preimages live in `E(Kbar)`,
  where S3-2's surjectivity already holds), with
  `ker kummerDeltaSub = 3E(M)`, the induced injection
  `E(M)/3E(M) ↪ H¹`, and the local condition subgroup
  `H1fSub M := range (kummerDeltaSub M)`.
  The restriction map `resSub M` (pin functoriality along the subgroup
  inclusion) satisfies the **restriction-compatibility**
  `resSub M (kummerDelta P) = kummerDeltaSub M (iotaKM M P)`, so global
  Kummer classes are everywhere locally in the condition
  (`kummerDelta_resSub_mem_H1fSub`) — the input S3-4 consumes.

* **Named walls (not socketed over).** (W1) In Setting A there is no
  local Kummer map at the pin: multiplication-by-`3` surjectivity is
  proved only on `E(Kbar)` (S3-2), not on `E(AlgebraicClosure L)` for a
  general extension `L`, and a general `L` admits no map
  `E(L) → E(Kbar)` at all. (W2) The pin's
  `Field.absoluteGaloisGroup.map` depends on an arbitrary choice of
  embedding of algebraic closures (its own docstring), and no
  fixed-point property for intermediate-field points is available for
  it; so S3-3's cocycle formula cannot be localised along `resLoc`.
  Hence `H¹_f` in Setting A is NOT defined in this part; the local
  condition is constructed in Setting B, where the decomposition
  subgroup fixes `M`-points by definition. Relating the two settings'
  localisation maps is S3-6-facing work. (W3) Local Tate duality (the
  pairing identifying `H¹_f` with the singular quotient, K10's `e ℓ`)
  is absent at the pin in all degrees (one bibliography comment); no
  deliverable here uses it. The tree carries no completions of `K43`,
  no places, and no local point groups for completions: `L` and `M`
  above are the local data at exactly the level the pin and the tree
  support.

No `axiom`, no `opaque`, no `sorry`. New file only; no tree file is
modified, so the K12 socket and the descent module are untouched.
-/

import Towers.BSD.BSD_Stage3_S3_3

open WeierstrassCurve CategoryTheory Limits
open scoped Pointwise Topology

namespace Towers.BSD

noncomputable section

/-! ### Setting A — field extensions (the pin's `Sha` form) -/

variable {L : Type} [Field L] [Algebra K43 L]

/-- The localisation homomorphism on absolute Galois groups attached to
a field extension `L/K43`: `G_L →ₜ* G_K`, the pin's
`Field.absoluteGaloisGroup.map` along `algebraMap`. -/
noncomputable def galMapL : Field.absoluteGaloisGroup L →ₜ* Field.absoluteGaloisGroup K43 :=
  Field.absoluteGaloisGroup.map (algebraMap K43 L)

/-- The local coefficient module at the extension `L`: `E[3]` with the
`G_L`-action restricted along `galMapL`. This is the coefficient module
of the local cohomology group `H¹(G_L, E[3])` in Setting A. -/
noncomputable def E3TopRepL : TopRep ℤ (Field.absoluteGaloisGroup L) :=
  TopRep.res (galMapL (L := L)) E3TopRep

/-- **The localisation (restriction) map** `resLoc`:
`H¹(G_K, E[3]) → H¹(G_L, E[3])`, in exactly the form the pin's
`tateShafarevich` uses (the map there is
`ContinuousCohomology.map (absoluteGaloisGroup.map (algebraMap K (f v))) (𝟙 _) n`). -/
noncomputable def resLoc :
    ↥(continuousCohomology 1 E3TopRep) →+ ↥(continuousCohomology 1 (E3TopRepL (L := L))) :=
  (ContinuousCohomology.map (galMapL (L := L)) (𝟙 _) 1).hom.toAddMonoidHom

/-- **Coherence with the pin's Tate–Shafarevich group**: for any family
`f` of field extensions of `K43` (the pin's model of the set of
places), a class lies in `ContinuousCohomology.tateShafarevich f
E3TopRep 1` iff it is killed by every localisation map `resLoc`. This
is the S3-6-facing interface: the pin's `Ш` is the joint kernel of the
`resLoc` family. -/
theorem mem_tateShafarevich_iff_resLoc {V : Type} (f : V → Type) [∀ v, Field (f v)]
    [∀ v, Algebra K43 (f v)] (x : ↥(continuousCohomology 1 E3TopRep)) :
    x ∈ ContinuousCohomology.tateShafarevich f E3TopRep 1 ↔
      ∀ v, resLoc (L := f v) x = 0 := by
  rw [ContinuousCohomology.mem_tateShafarevich]
  exact ⟨fun h v => h v, fun h v => h v⟩

/-- `143a1` base-changed to the extension `L`. -/
abbrev E143LCurve : WeierstrassCurve.Affine L :=
  WeierstrassCurve.Affine.baseChange E143K L

instance : (E143LCurve (L := L)).IsElliptic := by
  show (E143K.map (algebraMap K43 L)).IsElliptic
  infer_instance

/-- The local point group `E(L)` in Setting A: points of `143a1` over
the extension `L`. (At the pin, Mathlib's affine point group law is
stated under a `DecidableEq` hypothesis on the base field; the
hypothesis is carried explicitly here and is classically always
available.) -/
abbrev ELPoints [DecidableEq L] : Type :=
  WeierstrassCurve.Affine.Point (E143LCurve (L := L))

/-- Base change of points from `K43` to the extension `L`. -/
noncomputable def iotaEL [DecidableEq L] : E143KPoints →+ ELPoints (L := L) :=
  WeierstrassCurve.Affine.Point.baseChange (W' := E143K) K43 L

theorem iotaEL_injective [DecidableEq L] : Function.Injective (iotaEL (L := L)) :=
  WeierstrassCurve.Affine.Point.map_injective (W' := E143K) (Algebra.ofId K43 L)

/-! ### Setting B — intermediate fields (decomposition subgroups) -/

variable (M : IntermediateField K43 Kbar)

scoped instance : DecidableEq M := Classical.decEq _

/-- The **decomposition subgroup** of the intermediate field `M`: the
fixing subgroup `Gal(Kbar/M)`, viewed as a subgroup of
`G_K = Gal(Kbar/K43)`. This is the local Galois group in Setting B. -/
noncomputable def galSubgroup : Subgroup (Field.absoluteGaloisGroup K43) :=
  M.fixingSubgroup

/-- The inclusion of the decomposition subgroup into `G_K`, as a
continuous monoid homomorphism (the subspace topology). -/
noncomputable def subIncl : ↥(galSubgroup M) →ₜ* Field.absoluteGaloisGroup K43 where
  toFun σ := σ.1
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_subtype_val

/-- The local coefficient module over the decomposition subgroup:
`E[3]` with its `G_K`-action restricted along the inclusion. -/
noncomputable def E3TopRepSub : TopRep ℤ ↥(galSubgroup M) :=
  TopRep.res (subIncl M) E3TopRep

/-- The restriction map `H¹(G_K, E[3]) → H¹(Gal(Kbar/M), E[3])` along
the decomposition-subgroup inclusion, by the pin's continuous
cohomology functoriality. -/
noncomputable def resSub :
    ↥(continuousCohomology 1 E3TopRep) →+
      ↥(continuousCohomology 1 (E3TopRepSub M)) :=
  (ContinuousCohomology.map (subIncl M) (𝟙 _) 1).hom.toAddMonoidHom

/-- The curve `143a1` base-changed to `M`. -/
abbrev E143MCurve : WeierstrassCurve.Affine M :=
  WeierstrassCurve.Affine.baseChange E143K M

instance : (E143MCurve M).IsElliptic := by
  show (E143K.map (algebraMap K43 M)).IsElliptic
  infer_instance

/-- `E(M)` — the local point group in Setting B: points of `143a1`
over the intermediate field `M`. -/
abbrev E143MPoints : Type := WeierstrassCurve.Affine.Point (E143MCurve M)

/-- Base change of points from `M` to `Kbar`. -/
noncomputable def iotaM : E143MPoints M →+ E143KbarPoints :=
  WeierstrassCurve.Affine.Point.baseChange (W' := E143K) M Kbar

theorem iotaM_injective : Function.Injective (iotaM M) :=
  WeierstrassCurve.Affine.Point.map_injective (W' := E143K) (Algebra.ofId M Kbar)

/-- Base change of points from `K43` to `M`. -/
noncomputable def iotaKM : E143KPoints →+ E143MPoints M :=
  WeierstrassCurve.Affine.Point.baseChange (W' := E143K) K43 M

/-- The base-change triangle commutes: `K43 → M → Kbar` is
`K43 → Kbar`. -/
theorem iotaM_iotaKM (P : E143KPoints) : iotaM M (iotaKM M P) = iotaEK P := by
  cases P with
  | zero =>
    rw [← WeierstrassCurve.Affine.Point.zero_def, map_zero, map_zero, map_zero]
  | some x y h =>
    obtain ⟨pf1, h1⟩ : ∃ pf : (E143MCurve M).Nonsingular (algebraMap K43 M x)
        (algebraMap K43 M y),
        iotaKM M (WeierstrassCurve.Affine.Point.some x y h) =
          WeierstrassCurve.Affine.Point.some (algebraMap K43 M x)
            (algebraMap K43 M y) pf := ⟨_, rfl⟩
    obtain ⟨pf2, h2⟩ : ∃ pf : E143KbarCurve.Nonsingular
        (algebraMap M Kbar (algebraMap K43 M x)) (algebraMap M Kbar (algebraMap K43 M y)),
        iotaM M (WeierstrassCurve.Affine.Point.some (algebraMap K43 M x)
            (algebraMap K43 M y) pf1) =
          WeierstrassCurve.Affine.Point.some
            (algebraMap M Kbar (algebraMap K43 M x))
            (algebraMap M Kbar (algebraMap K43 M y)) pf := ⟨_, rfl⟩
    obtain ⟨pf3, h3⟩ : ∃ pf : E143KbarCurve.Nonsingular (algebraMap K43 Kbar x)
        (algebraMap K43 Kbar y),
        iotaEK (WeierstrassCurve.Affine.Point.some x y h) =
          WeierstrassCurve.Affine.Point.some (algebraMap K43 Kbar x)
            (algebraMap K43 Kbar y) pf := ⟨_, rfl⟩
    rw [h1, h2, h3, WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨IsScalarTower.algebraMap_apply K43 M Kbar x,
      IsScalarTower.algebraMap_apply K43 M Kbar y⟩

/-- **The fixing property**: elements of the decomposition subgroup of
`M` fix every `M`-point (viewed in `E(Kbar)`). This is the local
analogue of S3-3's `galAct_iotaEK`, and it holds by the definition of
the fixing subgroup — the property Setting A lacks for the pin's
`absoluteGaloisGroup.map` (wall W2 in the header). -/
theorem galAct_iotaM (σ : ↥(galSubgroup M)) (P : E143MPoints M) :
    galAct σ.1 (iotaM M P) = iotaM M P := by
  cases P with
  | zero =>
    rw [← WeierstrassCurve.Affine.Point.zero_def, map_zero, map_zero]
  | some x y h =>
    obtain ⟨pf, h1⟩ : ∃ pf : E143KbarCurve.Nonsingular (algebraMap M Kbar x)
        (algebraMap M Kbar y),
        iotaM M (WeierstrassCurve.Affine.Point.some x y h) =
          WeierstrassCurve.Affine.Point.some (algebraMap M Kbar x)
            (algebraMap M Kbar y) pf := ⟨_, rfl⟩
    have hσ : ∀ z ∈ M, (AlgEquiv.toAlgHom σ.1) z = z :=
      (IntermediateField.mem_fixingSubgroup_iff M σ.1).mp σ.2
    have hx : (AlgEquiv.toAlgHom σ.1) (algebraMap M Kbar x) = algebraMap M Kbar x := by
      have hval : algebraMap M Kbar x = (x : Kbar) := rfl
      rw [hval]
      exact hσ x x.2
    have hy : (AlgEquiv.toAlgHom σ.1) (algebraMap M Kbar y) = algebraMap M Kbar y := by
      have hval : algebraMap M Kbar y = (y : Kbar) := rfl
      rw [hval]
      exact hσ y y.2
    rw [h1, galAct_apply, WeierstrassCurve.Affine.Point.map_some,
      WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hx, hy⟩

/-- **Descent to `M`**: a `Kbar`-point fixed by the whole decomposition
subgroup of `M` comes from `E(M)`. The field-level input is the
infinite Galois correspondence (`fixedField (fixingSubgroup M) = M`). -/
theorem exists_iotaM_of_forall_galAct_eq (Q : E143KbarPoints)
    (hQ : ∀ σ : ↥(galSubgroup M), galAct σ.1 Q = Q) :
    ∃ P : E143MPoints M, iotaM M P = Q := by
  cases Q with
  | zero => exact ⟨0, map_zero (iotaM M)⟩
  | some x y h =>
    have key : ∀ σ : ↥(galSubgroup M),
        (AlgEquiv.toAlgHom σ.1) x = x ∧ (AlgEquiv.toAlgHom σ.1) y = y := by
      intro σ
      have hσ := hQ σ
      rw [galAct_apply, WeierstrassCurve.Affine.Point.map_some,
        WeierstrassCurve.Affine.Point.some.injEq] at hσ
      exact hσ
    have hxM : x ∈ M := by
      have hfix : ∀ f ∈ M.fixingSubgroup, f x = x := by
        intro f hf
        exact (key ⟨f, hf⟩).1
      have hmem : x ∈ IntermediateField.fixedField M.fixingSubgroup :=
        (IntermediateField.mem_fixedField_iff M.fixingSubgroup x).mpr hfix
      rwa [InfiniteGalois.fixedField_fixingSubgroup] at hmem
    have hyM : y ∈ M := by
      have hfix : ∀ f ∈ M.fixingSubgroup, f y = y := by
        intro f hf
        exact (key ⟨f, hf⟩).2
      have hmem : y ∈ IntermediateField.fixedField M.fixingSubgroup :=
        (IntermediateField.mem_fixedField_iff M.fixingSubgroup y).mpr hfix
      rwa [InfiniteGalois.fixedField_fixingSubgroup] at hmem
    set x₀ : M := ⟨x, hxM⟩ with hx₀def
    set y₀ : M := ⟨y, hyM⟩ with hy₀def
    have h₀ : (E143MCurve M).Nonsingular x₀ y₀ := by
      have h' : E143KbarCurve.Nonsingular (algebraMap M Kbar x₀)
          (algebraMap M Kbar y₀) := h
      exact (WeierstrassCurve.Affine.baseChange_nonsingular (E143MCurve M)
        (Algebra.ofId M Kbar).injective x₀ y₀).mp h'
    refine ⟨WeierstrassCurve.Affine.Point.some x₀ y₀ h₀, ?_⟩
    obtain ⟨pf, h2⟩ : ∃ pf : E143KbarCurve.Nonsingular (algebraMap M Kbar x₀)
        (algebraMap M Kbar y₀),
        iotaM M (WeierstrassCurve.Affine.Point.some x₀ y₀ h₀) =
          WeierstrassCurve.Affine.Point.some (algebraMap M Kbar x₀)
            (algebraMap M Kbar y₀) pf := ⟨_, rfl⟩
    rw [h2, WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨rfl, rfl⟩

/-! ### The local Kummer cocycle (S3-3's machine over the decomposition subgroup) -/

/-- The local cocycle value `(σ₁, σ₀) ↦ σ₁ • Q − σ₀ • Q` (actions
through the inclusion `galSubgroup M → G_K`) lies in `E[3]`: the local
form of S3-3's `kummerValue_mem`, with `galAct_iotaM` in place of
`galAct_iotaEK`. -/
theorem kummerValue_mem_sub (P : E143MPoints M) (Q : E143KbarPoints)
    (hQ : 3 • Q = iotaM M P) (σ₀ σ₁ : ↥(galSubgroup M)) :
    σ₁.1 • Q - σ₀.1 • Q ∈ E3 := by
  rw [mem_E3]
  have hsub : 3 • (σ₁.1 • Q - σ₀.1 • Q) = 3 • (σ₁.1 • Q) - 3 • (σ₀.1 • Q) := by
    show seqMul3 (σ₁.1 • Q - σ₀.1 • Q) = seqMul3 (σ₁.1 • Q) - seqMul3 (σ₀.1 • Q)
    exact map_sub seqMul3 _ _
  have e1 : ∀ σ : ↥(galSubgroup M), 3 • (σ.1 • Q) = σ.1 • (3 • Q) := by
    intro σ
    show 3 • (galBarCLM σ.1) Q = (galBarCLM σ.1) (3 • Q)
    exact (map_smul (galBarCLM σ.1) (3 : ℤ) Q).symm
  rw [hsub, e1 σ₁, e1 σ₀, hQ, galAct_smul, galAct_smul, galAct_iotaM, galAct_iotaM,
    sub_self]

/-- Orbit fibres for the local Galois action are open in the
decomposition subgroup: the preimage, under the continuous inclusion,
of S3-3's open orbit fibres in `G_K`. -/
theorem orbit_fiber_isOpen_sub (Q : E143KbarPoints) (R : E143KbarPoints) :
    IsOpen {σ : ↥(galSubgroup M) | σ.1 • Q = R} := by
  have hset : {σ : ↥(galSubgroup M) | σ.1 • Q = R} =
      (fun σ : ↥(galSubgroup M) => σ.1) ⁻¹'
        {g : Field.absoluteGaloisGroup K43 | g • Q = R} := by
    ext σ
    simp
  rw [hset]
  exact continuous_subtype_val.isOpen_preimage _ (orbit_fiber_isOpen Q R)

noncomputable def kummerCochainInnerFun_sub (Q : E143KbarPoints) (P : E143MPoints M)
    (hQ : 3 • Q = iotaM M P) (σ₀ σ₁ : ↥(galSubgroup M)) : ↥E3 :=
  ⟨σ₁.1 • Q - σ₀.1 • Q, kummerValue_mem_sub M P Q hQ σ₀ σ₁⟩

theorem kummerCochainInnerFun_sub_apply (Q : E143KbarPoints) (P : E143MPoints M)
    (hQ : 3 • Q = iotaM M P) (σ₀ σ₁ : ↥(galSubgroup M)) :
    (kummerCochainInnerFun_sub M Q P hQ σ₀ σ₁ : E143KbarPoints) =
      σ₁.1 • Q - σ₀.1 • Q := rfl

noncomputable def kummerCochainInner_sub (Q : E143KbarPoints) (P : E143MPoints M)
    (hQ : 3 • Q = iotaM M P) (σ₀ : ↥(galSubgroup M)) :
    C(↥(galSubgroup M), ↥E3) where
  toFun := kummerCochainInnerFun_sub M Q P hQ σ₀
  continuous_toFun := by
    apply IsLocallyConstant.continuous
    rw [IsLocallyConstant.iff_isOpen_fiber_apply]
    intro σ₁
    have hset : (kummerCochainInnerFun_sub M Q P hQ σ₀) ⁻¹'
        {kummerCochainInnerFun_sub M Q P hQ σ₀ σ₁} =
        {σ₁' : ↥(galSubgroup M) | σ₁'.1 • Q = σ₁.1 • Q} := by
      ext σ₁'
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · intro h
        have h4 : σ₁'.1 • Q - σ₀.1 • Q = σ₁.1 • Q - σ₀.1 • Q :=
          congrArg Subtype.val h
        have h5 := (sub_eq_sub_iff_add_eq_add).mp h4
        exact add_right_cancel h5
      · intro h
        apply Subtype.ext
        show σ₁'.1 • Q - σ₀.1 • Q = σ₁.1 • Q - σ₀.1 • Q
        rw [h]
    rw [hset]
    exact orbit_fiber_isOpen_sub M Q (σ₁.1 • Q)

theorem kummerCochainInner_sub_apply (Q : E143KbarPoints) (P : E143MPoints M)
    (hQ : 3 • Q = iotaM M P) (σ₀ σ₁ : ↥(galSubgroup M)) :
    (kummerCochainInner_sub M Q P hQ σ₀ σ₁ : E143KbarPoints) =
      σ₁.1 • Q - σ₀.1 • Q := rfl

theorem kummerCochainInner_sub_eq_of (Q : E143KbarPoints) (P : E143MPoints M)
    (hQ : 3 • Q = iotaM M P) {σ₀ σ₀' : ↥(galSubgroup M)}
    (h : σ₀'.1 • Q = σ₀.1 • Q) :
    kummerCochainInner_sub M Q P hQ σ₀' = kummerCochainInner_sub M Q P hQ σ₀ := by
  apply ContinuousMap.ext
  intro σ₁
  apply Subtype.ext
  show σ₁.1 • Q - σ₀'.1 • Q = σ₁.1 • Q - σ₀.1 • Q
  rw [h]

theorem kummerCochainInner_sub_inj (Q : E143KbarPoints) (P : E143MPoints M)
    (hQ : 3 • Q = iotaM M P) {σ₀ σ₀' : ↥(galSubgroup M)}
    (h : kummerCochainInner_sub M Q P hQ σ₀' = kummerCochainInner_sub M Q P hQ σ₀) :
    σ₀'.1 • Q = σ₀.1 • Q := by
  have h2 := ContinuousMap.congr_fun h 1
  have h4 : (1 : ↥(galSubgroup M)).1 • Q - σ₀'.1 • Q =
      (1 : ↥(galSubgroup M)).1 • Q - σ₀.1 • Q :=
    congrArg Subtype.val h2
  have hone : (1 : ↥(galSubgroup M)).1 = (1 : Field.absoluteGaloisGroup K43) := rfl
  rw [hone, one_smul] at h4
  have h5 := (sub_eq_sub_iff_add_eq_add).mp h4
  exact (add_left_cancel h5).symm

noncomputable def kummerCochainFun_sub (P : E143MPoints M) (Q : E143KbarPoints)
    (hQ : 3 • Q = iotaM M P) :
    C(↥(galSubgroup M), C(↥(galSubgroup M), ↥E3)) where
  toFun σ₀ := kummerCochainInner_sub M Q P hQ σ₀
  continuous_toFun := by
    apply IsLocallyConstant.continuous
    rw [IsLocallyConstant.iff_isOpen_fiber_apply]
    intro σ₀
    have hset : (fun σ₀' => kummerCochainInner_sub M Q P hQ σ₀') ⁻¹'
        {kummerCochainInner_sub M Q P hQ σ₀} =
        {σ₀' : ↥(galSubgroup M) | σ₀'.1 • Q = σ₀.1 • Q} := by
      ext σ₀'
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · intro h
        exact kummerCochainInner_sub_inj M Q P hQ h
      · intro h
        exact kummerCochainInner_sub_eq_of M Q P hQ h
    rw [hset]
    exact orbit_fiber_isOpen_sub M Q (σ₀.1 • Q)

theorem kummerCochainFun_sub_apply (P : E143MPoints M) (Q : E143KbarPoints)
    (hQ : 3 • Q = iotaM M P) (σ₀ σ₁ : ↥(galSubgroup M)) :
    (kummerCochainFun_sub M P Q hQ σ₀ σ₁ : E143KbarPoints) =
      σ₁.1 • Q - σ₀.1 • Q := rfl

/-- The local cocycle function is invariant for the restricted
representation's resolution action — S3-3's invariance computation,
with all Galois elements coerced through the subgroup inclusion. -/
theorem kummerCochainFun_sub_invariant (P : E143MPoints M) (Q : E143KbarPoints)
    (hQ : 3 • Q = iotaM M P) (g : ↥(galSubgroup M)) :
    (TopRep.resolutionX (E3TopRepSub M) 2).ρ g (kummerCochainFun_sub M P Q hQ) =
      kummerCochainFun_sub M P Q hQ := by
  ext x y
  apply Subtype.ext
  show (galAct g.1) ((kummerCochainFun_sub M P Q hQ) (g⁻¹ * x) (g⁻¹ * y) :
      E143KbarPoints) = (kummerCochainFun_sub M P Q hQ) x y
  rw [kummerCochainFun_sub_apply, kummerCochainFun_sub_apply]
  have hgx : (g⁻¹ * x).1 = g.1⁻¹ * x.1 := rfl
  have hgy : (g⁻¹ * y).1 = g.1⁻¹ * y.1 := rfl
  rw [hgx, hgy]
  show (galBarCLM g.1) ((g.1⁻¹ * y.1) • Q - (g.1⁻¹ * x.1) • Q) = y.1 • Q - x.1 • Q
  rw [map_sub]
  have e1 : ∀ τ : Field.absoluteGaloisGroup K43,
      (galBarCLM g.1) (τ • Q) = (g.1 * τ) • Q := by
    intro τ
    show g.1 • (τ • Q) = (g.1 * τ) • Q
    exact (mul_smul g.1 τ Q).symm
  rw [e1, e1, mul_inv_cancel_left, mul_inv_cancel_left]

/-- The local Kummer cocycle, as a homogeneous `1`-cochain of the
restricted representation. -/
noncomputable def kummerCochain_sub (P : E143MPoints M) (Q : E143KbarPoints)
    (hQ : 3 • Q = iotaM M P) :
    ↥((TopRep.homogeneousCochains (E3TopRepSub M)).X 1) :=
  ⟨kummerCochainFun_sub M P Q hQ, kummerCochainFun_sub_invariant M P Q hQ⟩

/-- The `d₁`-formula for the restricted representation: the local form
of S3-3's `d1_apply` (the pin's `TopRep.d` computation is generic in
the representation). -/
theorem d1_apply_sub (b : ↥(TopRep.resolutionX (E3TopRepSub M) 1))
    (x y : ↥(galSubgroup M)) :
    ((TopRep.d (E3TopRepSub M) 1).hom b) x y = b y - b x := by
  rw [TopRep.hom_d_succ]
  simp only [TopRep.d_zero, TopRep.hom_ofHom, ContIntertwiningMap.sub_apply,
    ContRepresentation.coind₁ι_toFun, ContRepresentation.coind₁Map_toFun,
    ContinuousMap.const_apply, ContinuousMap.comp_apply, ContinuousMap.sub_apply]
  rfl

/-- The local cocycle is a cocycle: `d₁` of the local Kummer cochain
vanishes. -/
theorem kummerCochain_sub_d (P : E143MPoints M) (Q : E143KbarPoints)
    (hQ : 3 • Q = iotaM M P) :
    ((TopRep.homogeneousCochains (E3TopRepSub M)).d 1 2).hom
      (kummerCochain_sub M P Q hQ) = 0 := by
  rw [TopRep.homogeneousCochains.d_eq]
  apply Subtype.ext
  show (TopRep.d (E3TopRepSub M) 2).hom (kummerCochain_sub M P Q hQ).1 = 0
  ext x y z
  simp only [TopRep.hom_d_succ, TopRep.d_zero, TopRep.hom_ofHom,
    ContIntertwiningMap.sub_apply, ContRepresentation.coind₁ι_toFun,
    ContRepresentation.coind₁Map_toFun, ContinuousMap.const_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_zero, Pi.zero_apply, ContinuousMap.sub_apply]
  show kummerCochainFun_sub M P Q hQ y z -
      (kummerCochainFun_sub M P Q hQ x z - kummerCochainFun_sub M P Q hQ x y) = 0
  apply Subtype.ext
  show (kummerCochainFun_sub M P Q hQ y z : E143KbarPoints) -
      ((kummerCochainFun_sub M P Q hQ x z : E143KbarPoints) -
        (kummerCochainFun_sub M P Q hQ x y : E143KbarPoints)) = 0
  rw [kummerCochainFun_sub_apply, kummerCochainFun_sub_apply, kummerCochainFun_sub_apply]
  abel

/-! ### The local connecting homomorphism -/

/-- The local `0`-cochain attached to `T ∈ E[3]`: `σ ↦ σ • T` for the
restricted representation. -/
noncomputable def kummerCoboundaryFun_sub (T : ↥E3) :
    C(↥(galSubgroup M), ↥E3) where
  toFun σ := σ.1 • T
  continuous_toFun := by
    apply IsLocallyConstant.continuous
    rw [IsLocallyConstant.iff_isOpen_fiber_apply]
    intro σ
    show IsOpen ((fun σ' : ↥(galSubgroup M) => σ'.1 • T) ⁻¹' {σ.1 • T})
    have hcont : Continuous fun σ' : ↥(galSubgroup M) => σ'.1 • T :=
      (continuous_id.smul continuous_const).comp continuous_subtype_val
    exact hcont.isOpen_preimage _ (isOpen_discrete _)

theorem kummerCoboundaryFun_sub_apply (T : ↥E3) (σ : ↥(galSubgroup M)) :
    (kummerCoboundaryFun_sub M T σ : E143KbarPoints) = σ.1 • (T : E143KbarPoints) := rfl

theorem kummerCoboundaryFun_sub_invariant (T : ↥E3) (g : ↥(galSubgroup M)) :
    (TopRep.resolutionX (E3TopRepSub M) 1).ρ g (kummerCoboundaryFun_sub M T) =
      kummerCoboundaryFun_sub M T := by
  ext σ
  have happ : ((TopRep.resolutionX (E3TopRepSub M) 1).ρ g (kummerCoboundaryFun_sub M T)) σ =
      (E3TopRepSub M).ρ g (kummerCoboundaryFun_sub M T (g⁻¹ * σ)) :=
    ContRepresentation.coind₁_apply_apply _ _ _ _
  rw [happ]
  show g.1 • ((g⁻¹ * σ).1 • T) = σ.1 • T
  have hgs : (g⁻¹ * σ).1 = g.1⁻¹ * σ.1 := rfl
  rw [hgs, ← mul_smul, mul_inv_cancel_left]

/-- The local coboundary `0`-cochain of `T`. -/
noncomputable def kummerCoboundary_sub (T : ↥E3) :
    ↥((TopRep.homogeneousCochains (E3TopRepSub M)).X 0) :=
  ⟨kummerCoboundaryFun_sub M T, kummerCoboundaryFun_sub_invariant M T⟩

/-- Changing the preimage changes the local cocycle by the coboundary
of the difference (an `E[3]`-point, S3-3's `kummerDiff`): the local
form of `kummerCoboundary_f`. -/
theorem kummerCoboundary_f_sub (P : E143MPoints M) (Q Qc : E143KbarPoints)
    (hQ : 3 • Q = iotaM M P) (hQc : 3 • Qc = iotaM M P) :
    ((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2).f
        (kummerCoboundary_sub M (kummerDiff Q Qc (hQ.trans hQc.symm))) =
      kummerCochain_sub M P Q hQ - kummerCochain_sub M P Qc hQc := by
  show ((TopRep.homogeneousCochains (E3TopRepSub M)).d 0 1).hom
      (kummerCoboundary_sub M (kummerDiff Q Qc (hQ.trans hQc.symm))) =
    kummerCochain_sub M P Q hQ - kummerCochain_sub M P Qc hQc
  rw [TopRep.homogeneousCochains.d_eq]
  apply Subtype.ext
  show (TopRep.d (E3TopRepSub M) 1).hom
      (kummerCoboundary_sub M (kummerDiff Q Qc (hQ.trans hQc.symm))).1 =
    kummerCochainFun_sub M P Q hQ - kummerCochainFun_sub M P Qc hQc
  ext x y
  rw [d1_apply_sub]
  apply Subtype.ext
  show (kummerCoboundaryFun_sub M (kummerDiff Q Qc (hQ.trans hQc.symm)) y :
      E143KbarPoints) -
      (kummerCoboundaryFun_sub M (kummerDiff Q Qc (hQ.trans hQc.symm)) x :
        E143KbarPoints) =
    (kummerCochainFun_sub M P Q hQ x y : E143KbarPoints) -
      (kummerCochainFun_sub M P Qc hQc x y : E143KbarPoints)
  rw [kummerCoboundaryFun_sub_apply, kummerCoboundaryFun_sub_apply,
    kummerCochainFun_sub_apply, kummerCochainFun_sub_apply]
  show y.1 • (Q - Qc) - x.1 • (Q - Qc) = (y.1 • Q - x.1 • Q) - (y.1 • Qc - x.1 • Qc)
  have e1 : ∀ σ : ↥(galSubgroup M), σ.1 • (Q - Qc) = σ.1 • Q - σ.1 • Qc := by
    intro σ
    show (galBarCLM σ.1) (Q - Qc) = (galBarCLM σ.1) Q - (galBarCLM σ.1) Qc
    exact map_sub (galBarCLM σ.1) _ _
  rw [e1, e1]
  abel

/-- A choice of `3`-division preimage of `ι_M(P)` in `E(Kbar)` —
available because S3-2's `seqMul3_surjective` is a statement about
`E(Kbar)`, the same group the global theory uses. This is the step
Setting A cannot perform for a general extension (wall W1). -/
noncomputable def kummerPreimage_sub (P : E143MPoints M) : E143KbarPoints :=
  Classical.choose (seqMul3_surjective (iotaM M P))

theorem kummerPreimage_sub_spec (P : E143MPoints M) :
    3 • kummerPreimage_sub M P = iotaM M P := by
  have h := Classical.choose_spec (seqMul3_surjective (iotaM M P))
  rwa [seqMul3_apply] at h

noncomputable def kummerKerElem_sub' (P : E143MPoints M) (Q : E143KbarPoints)
    (hQ : 3 • Q = iotaM M P) :
    ↥(TopModuleCat.ker ((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2).g) :=
  ⟨kummerCochain_sub M P Q hQ, by
    rw [LinearMap.mem_ker]
    have hg := HomologicalComplex.shortComplexFunctor'_obj_g (TopModuleCat ℤ)
      (ComplexShape.up ℕ) 0 1 2 (TopRep.homogeneousCochains (E3TopRepSub M))
    rw [hg]
    simp only [ContinuousLinearMap.coe_coe]
    exact kummerCochain_sub_d M P Q hQ⟩

noncomputable def kummerCycle_sub' (P : E143MPoints M) (Q : E143KbarPoints)
    (hQ : 3 • Q = iotaM M P) :
    ↥(((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2).cycles) :=
  (kummerData ((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2)).cyclesIso.inv
    (kummerKerElem_sub' M P Q hQ)

theorem kummerCycle_sub'_iCycles (P : E143MPoints M) (Q : E143KbarPoints)
    (hQ : 3 • Q = iotaM M P) :
    ((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2).iCycles
        (kummerCycle_sub' M P Q hQ) =
      kummerCochain_sub M P Q hQ := by
  have happ0 := ConcreteCategory.congr_hom
    (kummerData ((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2)).cyclesIso_inv_comp_iCycles
    (kummerKerElem_sub' M P Q hQ)
  have happ : ((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2).iCycles
        (kummerCycle_sub' M P Q hQ) =
      (kummerData ((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2)).i
        (kummerKerElem_sub' M P Q hQ) := happ0
  have hval : (kummerData ((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2)).i
      (kummerKerElem_sub' M P Q hQ) = kummerCochain_sub M P Q hQ := rfl
  exact happ.trans hval

/-- The local class in the `sc' 0 1 2` homology, before transport. -/
noncomputable def kummerDelta_sub' (P : E143MPoints M) :
    ↥(((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2).homology) :=
  ((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2).homologyπ
    (kummerCycle_sub' M P (kummerPreimage_sub M P) (kummerPreimage_sub_spec M P))

/-- The local class is independent of the chosen preimage. -/
theorem kummerDelta_sub'_eq (P : E143MPoints M) (Q : E143KbarPoints)
    (hQ : 3 • Q = iotaM M P) :
    ((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2).homologyπ
        (kummerCycle_sub' M P Q hQ) =
    ((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2).homologyπ
      (kummerCycle_sub' M P (kummerPreimage_sub M P) (kummerPreimage_sub_spec M P)) := by
  have h0 : ((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2).homologyπ
      (kummerCycle_sub' M P Q hQ - kummerCycle_sub' M P (kummerPreimage_sub M P)
        (kummerPreimage_sub_spec M P)) = 0 := by
    rw [homologyπ_eq_zero_iff]
    refine ⟨kummerCoboundary_sub M (kummerDiff Q (kummerPreimage_sub M P)
      (hQ.trans (kummerPreimage_sub_spec M P).symm)), ?_⟩
    have hsub : ((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2).iCycles
          (kummerCycle_sub' M P Q hQ - kummerCycle_sub' M P (kummerPreimage_sub M P)
            (kummerPreimage_sub_spec M P)) =
        ((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2).iCycles
            (kummerCycle_sub' M P Q hQ) -
          ((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2).iCycles
            (kummerCycle_sub' M P (kummerPreimage_sub M P)
              (kummerPreimage_sub_spec M P)) :=
      map_sub _ _ _
    rw [hsub, kummerCycle_sub'_iCycles, kummerCycle_sub'_iCycles]
    exact kummerCoboundary_f_sub M P Q (kummerPreimage_sub M P) hQ
      (kummerPreimage_sub_spec M P)
  have hsub : ((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2).homologyπ
        (kummerCycle_sub' M P Q hQ - kummerCycle_sub' M P (kummerPreimage_sub M P)
          (kummerPreimage_sub_spec M P)) =
      ((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2).homologyπ
          (kummerCycle_sub' M P Q hQ) -
        ((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2).homologyπ
          (kummerCycle_sub' M P (kummerPreimage_sub M P)
            (kummerPreimage_sub_spec M P)) :=
    map_sub _ _ _
  rw [hsub] at h0
  exact sub_eq_zero.mp h0

theorem kummerCochain_sub_add (P₁ P₂ : E143MPoints M) (Q₁ Q₂ : E143KbarPoints)
    (hQ₁ : 3 • Q₁ = iotaM M P₁) (hQ₂ : 3 • Q₂ = iotaM M P₂)
    (hsum : 3 • (Q₁ + Q₂) = iotaM M (P₁ + P₂)) :
    kummerCochain_sub M (P₁ + P₂) (Q₁ + Q₂) hsum =
      kummerCochain_sub M P₁ Q₁ hQ₁ + kummerCochain_sub M P₂ Q₂ hQ₂ := by
  apply Subtype.ext
  ext x y
  apply Subtype.ext
  show (kummerCochainFun_sub M (P₁ + P₂) (Q₁ + Q₂) hsum x y : E143KbarPoints) =
    (kummerCochainFun_sub M P₁ Q₁ hQ₁ x y : E143KbarPoints) +
      (kummerCochainFun_sub M P₂ Q₂ hQ₂ x y : E143KbarPoints)
  rw [kummerCochainFun_sub_apply, kummerCochainFun_sub_apply, kummerCochainFun_sub_apply]
  have e1 : ∀ σ : ↥(galSubgroup M), σ.1 • (Q₁ + Q₂) = σ.1 • Q₁ + σ.1 • Q₂ := by
    intro σ
    show (galBarCLM σ.1) (Q₁ + Q₂) = (galBarCLM σ.1) Q₁ + (galBarCLM σ.1) Q₂
    exact map_add (galBarCLM σ.1) _ _
  rw [e1, e1]
  abel

theorem kummerKerElem_sub'_add (P₁ P₂ : E143MPoints M) (Q₁ Q₂ : E143KbarPoints)
    (hQ₁ : 3 • Q₁ = iotaM M P₁) (hQ₂ : 3 • Q₂ = iotaM M P₂)
    (hsum : 3 • (Q₁ + Q₂) = iotaM M (P₁ + P₂)) :
    kummerKerElem_sub' M (P₁ + P₂) (Q₁ + Q₂) hsum =
      kummerKerElem_sub' M P₁ Q₁ hQ₁ + kummerKerElem_sub' M P₂ Q₂ hQ₂ := by
  apply Subtype.ext
  show kummerCochain_sub M (P₁ + P₂) (Q₁ + Q₂) hsum =
    (kummerKerElem_sub' M P₁ Q₁ hQ₁ + kummerKerElem_sub' M P₂ Q₂ hQ₂).1
  rw [kummerCochain_sub_add M P₁ P₂ Q₁ Q₂ hQ₁ hQ₂ hsum]
  rfl

theorem kummerCycle_sub'_add (P₁ P₂ : E143MPoints M) (Q₁ Q₂ : E143KbarPoints)
    (hQ₁ : 3 • Q₁ = iotaM M P₁) (hQ₂ : 3 • Q₂ = iotaM M P₂)
    (hsum : 3 • (Q₁ + Q₂) = iotaM M (P₁ + P₂)) :
    kummerCycle_sub' M (P₁ + P₂) (Q₁ + Q₂) hsum =
      kummerCycle_sub' M P₁ Q₁ hQ₁ + kummerCycle_sub' M P₂ Q₂ hQ₂ := by
  show (kummerData ((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2)).cyclesIso.inv
        (kummerKerElem_sub' M (P₁ + P₂) (Q₁ + Q₂) hsum) =
      (kummerData ((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2)).cyclesIso.inv
          (kummerKerElem_sub' M P₁ Q₁ hQ₁) +
        (kummerData ((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2)).cyclesIso.inv
          (kummerKerElem_sub' M P₂ Q₂ hQ₂)
  rw [kummerKerElem_sub'_add M P₁ P₂ Q₁ Q₂ hQ₁ hQ₂ hsum]
  exact map_add _ _ _

theorem kummerDelta_sub'_add (P₁ P₂ : E143MPoints M) :
    kummerDelta_sub' M (P₁ + P₂) = kummerDelta_sub' M P₁ + kummerDelta_sub' M P₂ := by
  have hsum : 3 • (kummerPreimage_sub M P₁ + kummerPreimage_sub M P₂)
      = iotaM M (P₁ + P₂) := by
    have e : seqMul3 (kummerPreimage_sub M P₁ + kummerPreimage_sub M P₂)
        = iotaM M (P₁ + P₂) := by
      rw [map_add, seqMul3_apply, seqMul3_apply, kummerPreimage_sub_spec,
        kummerPreimage_sub_spec, ← map_add]
    rwa [seqMul3_apply] at e
  show ((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2).homologyπ
      (kummerCycle_sub' M (P₁ + P₂) (kummerPreimage_sub M (P₁ + P₂))
        (kummerPreimage_sub_spec M (P₁ + P₂))) =
    kummerDelta_sub' M P₁ + kummerDelta_sub' M P₂
  rw [← kummerDelta_sub'_eq M (P₁ + P₂) (kummerPreimage_sub M P₁ + kummerPreimage_sub M P₂)
      hsum,
    kummerCycle_sub'_add M P₁ P₂ _ _ (kummerPreimage_sub_spec M P₁)
      (kummerPreimage_sub_spec M P₂) hsum]
  show ((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2).homologyπ
      (kummerCycle_sub' M P₁ (kummerPreimage_sub M P₁) (kummerPreimage_sub_spec M P₁) +
        kummerCycle_sub' M P₂ (kummerPreimage_sub M P₂) (kummerPreimage_sub_spec M P₂)) =
    ((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2).homologyπ
        (kummerCycle_sub' M P₁ (kummerPreimage_sub M P₁) (kummerPreimage_sub_spec M P₁)) +
      ((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2).homologyπ
        (kummerCycle_sub' M P₂ (kummerPreimage_sub M P₂) (kummerPreimage_sub_spec M P₂))
  exact map_add _ _ _

theorem kummerDelta_sub'_zero : kummerDelta_sub' M 0 = 0 := by
  have hQ : 3 • (0 : E143KbarPoints) = iotaM M 0 := by
    show seqMul3 0 = iotaM M 0
    rw [map_zero, map_zero]
  show ((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2).homologyπ
      (kummerCycle_sub' M 0 (kummerPreimage_sub M 0) (kummerPreimage_sub_spec M 0)) = 0
  rw [← kummerDelta_sub'_eq M 0 0 hQ]
  have hc0 : kummerCochain_sub M 0 0 hQ = 0 := by
    apply Subtype.ext
    ext x y
    apply Subtype.ext
    show (kummerCochainFun_sub M 0 0 hQ x y : E143KbarPoints) = 0
    rw [kummerCochainFun_sub_apply]
    have e0 : ∀ σ : ↥(galSubgroup M), σ.1 • (0 : E143KbarPoints) = 0 := by
      intro σ
      rw [galAct_smul]
      exact map_zero _
    rw [e0, e0, sub_zero]
  have hk0 : kummerKerElem_sub' M 0 0 hQ = 0 := Subtype.ext hc0
  have hcy0 : kummerCycle_sub' M 0 0 hQ = 0 := by
    show (kummerData ((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2)).cyclesIso.inv
        (kummerKerElem_sub' M 0 0 hQ) = 0
    rw [hk0]
    exact map_zero _
  rw [hcy0]
  exact map_zero _

/-- The `sc`-to-`sc'` transport for the restricted representation
(S3-3's `kummerIsoSc'`, generic in the representation). -/
noncomputable def kummerIsoSc_sub' :
    ((TopRep.homogeneousCochains (E3TopRepSub M)).sc 1) ≅
      ((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2) :=
  (TopRep.homogeneousCochains (E3TopRepSub M)).isoSc' 0 1 2
    (ComplexShape.prev_eq' (ComplexShape.up ℕ) (ComplexShape.up_mk 0 1 rfl))
    (ComplexShape.next_eq' (ComplexShape.up ℕ) (ComplexShape.up_mk 1 2 rfl))

noncomputable def kummerTransportSub :
    ↥(((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2).homology) →+
      ↥(continuousCohomology 1 (E3TopRepSub M)) where
  toFun := (ShortComplex.homologyMap (kummerIsoSc_sub' M).inv)
  map_zero' := map_zero _
  map_add' := fun x y => map_add _ x y

noncomputable def kummerTransportSubInv :
    ↥(continuousCohomology 1 (E3TopRepSub M)) →+
      ↥(((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2).homology) where
  toFun := (ShortComplex.homologyMap (kummerIsoSc_sub' M).hom)
  map_zero' := map_zero _
  map_add' := fun x y => map_add _ x y

theorem kummerTransportSubInv_kummerTransportSub
    (x : ↥(((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2).homology)) :
    kummerTransportSubInv M (kummerTransportSub M x) = x := by
  have hcomp : (ShortComplex.homologyMap (kummerIsoSc_sub' M).inv) ≫
        (ShortComplex.homologyMap (kummerIsoSc_sub' M).hom) = 𝟙 _ := by
    rw [← ShortComplex.homologyMap_comp, Iso.inv_hom_id, ShortComplex.homologyMap_id]
  have happ := ConcreteCategory.congr_hom hcomp x
  exact happ

theorem kummerTransportSub_kummerTransportSubInv
    (x : ↥(continuousCohomology 1 (E3TopRepSub M))) :
    kummerTransportSub M (kummerTransportSubInv M x) = x := by
  have hcomp : (ShortComplex.homologyMap (kummerIsoSc_sub' M).hom) ≫
        (ShortComplex.homologyMap (kummerIsoSc_sub' M).inv) = 𝟙 _ := by
    rw [← ShortComplex.homologyMap_comp, Iso.hom_inv_id, ShortComplex.homologyMap_id]
  have happ := ConcreteCategory.congr_hom hcomp x
  exact happ

theorem kummerTransportSub_eq_zero_iff
    (x : ↥(((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2).homology)) :
    kummerTransportSub M x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h2 := congrArg (kummerTransportSubInv M) h
    rw [map_zero, kummerTransportSubInv_kummerTransportSub] at h2
    exact h2
  · intro h
    rw [h]
    exact map_zero _

/-- **The local Kummer map** `δ_M : E(M) → H¹(Gal(Kbar/M), E[3])`:
the connecting homomorphism of the local Kummer sequence, built
directly as a cocycle on S3-2's sequence. This is deliverable (a) in
Setting B. -/
noncomputable def kummerDeltaSub : E143MPoints M →+
    ↥(continuousCohomology 1 (E3TopRepSub M)) where
  toFun P := kummerTransportSub M (kummerDelta_sub' M P)
  map_zero' := by rw [kummerDelta_sub'_zero]; exact map_zero _
  map_add' := fun P₁ P₂ => by rw [kummerDelta_sub'_add]; exact map_add _ _ _

theorem kummerDeltaSub_eq (P : E143MPoints M) (Q : E143KbarPoints)
    (hQ : 3 • Q = iotaM M P) :
    kummerDeltaSub M P = kummerTransportSub M
      (((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2).homologyπ
        (kummerCycle_sub' M P Q hQ)) := by
  have e : kummerDelta_sub' M P =
      ((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2).homologyπ
        (kummerCycle_sub' M P Q hQ) :=
    (kummerDelta_sub'_eq M P Q hQ).symm
  show kummerTransportSub M (kummerDelta_sub' M P) = kummerTransportSub M
    (((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2).homologyπ
      (kummerCycle_sub' M P Q hQ))
  rw [e]

/-- **The local Kummer kernel**: `δ_M(P) = 0 ↔ P ∈ 3E(M)`. The
forward direction is the local form of S3-3's descent step: a bounding
`0`-cochain makes `Q − ↑(y.1 1)` decomposition-invariant, hence an
`M`-point by `exists_iotaM_of_forall_galAct_eq`. -/
theorem kummerDeltaSub_eq_zero_iff (P : E143MPoints M) :
    kummerDeltaSub M P = 0 ↔ ∃ R : E143MPoints M, 3 • R = P := by
  rw [show kummerDeltaSub M P = kummerTransportSub M (kummerDelta_sub' M P) from rfl,
    kummerTransportSub_eq_zero_iff]
  constructor
  · intro h
    have h' : ((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2).homologyπ
        (kummerCycle_sub' M P (kummerPreimage_sub M P)
          (kummerPreimage_sub_spec M P)) = 0 := h
    rw [homologyπ_eq_zero_iff] at h'
    obtain ⟨y, hy⟩ := h'
    have e1 : ((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2).iCycles
        (kummerCycle_sub' M P (kummerPreimage_sub M P) (kummerPreimage_sub_spec M P)) =
      kummerCochain_sub M P (kummerPreimage_sub M P) (kummerPreimage_sub_spec M P) :=
      kummerCycle_sub'_iCycles _ _ _ _
    rw [e1] at hy
    have hb : ((TopRep.homogeneousCochains (E3TopRepSub M)).d 0 1).hom y =
        kummerCochain_sub M P (kummerPreimage_sub M P) (kummerPreimage_sub_spec M P) := hy
    rw [TopRep.homogeneousCochains.d_eq] at hb
    have hb1 : (TopRep.d (E3TopRepSub M) 1).hom y.1 =
        kummerCochainFun_sub M P (kummerPreimage_sub M P) (kummerPreimage_sub_spec M P) :=
      congrArg Subtype.val hb
    have hpt : ∀ σ : ↥(galSubgroup M),
        y.1 σ - y.1 1 =
          kummerCochainFun_sub M P (kummerPreimage_sub M P)
            (kummerPreimage_sub_spec M P) 1 σ := by
      intro σ
      have e : ((TopRep.d (E3TopRepSub M) 1).hom y.1) 1 σ =
          kummerCochainFun_sub M P (kummerPreimage_sub M P)
            (kummerPreimage_sub_spec M P) 1 σ :=
        DFunLike.congr_fun (DFunLike.congr_fun hb1 1) σ
      rwa [d1_apply_sub] at e
    have hinv : ∀ g : ↥(galSubgroup M),
        (TopRep.resolutionX (E3TopRepSub M) 1).ρ g y.1 = y.1 :=
      (ContRepresentation.mem_invariants y.1).mp y.2
    have hfix : ∀ σ : ↥(galSubgroup M),
        galAct σ.1 (kummerPreimage_sub M P - seqIncl (y.1 1)) =
          kummerPreimage_sub M P - seqIncl (y.1 1) := by
      intro σ
      have e : ((TopRep.resolutionX (E3TopRepSub M) 1).ρ σ y.1) σ = y.1 σ := by
        rw [hinv σ]
      have happ : ((TopRep.resolutionX (E3TopRepSub M) 1).ρ σ y.1) σ =
          (E3TopRepSub M).ρ σ (y.1 (σ⁻¹ * σ)) :=
        ContRepresentation.coind₁_apply_apply _ _ _ _
      rw [happ, inv_mul_cancel] at e
      have hA : σ.1 • seqIncl (y.1 1) = seqIncl (y.1 σ) :=
        congrArg (fun S : ↥E3 => (S : E143KbarPoints)) e
      have hB : seqIncl (y.1 σ) - seqIncl (y.1 1) =
          σ.1 • kummerPreimage_sub M P - kummerPreimage_sub M P := by
        have e2 : seqIncl (y.1 σ) - seqIncl (y.1 1) =
            (kummerCochainFun_sub M P (kummerPreimage_sub M P)
              (kummerPreimage_sub_spec M P) 1 σ : E143KbarPoints) :=
          congrArg (fun S : ↥E3 => (S : E143KbarPoints)) (hpt σ)
        rw [kummerCochainFun_sub_apply] at e2
        have hone : (1 : ↥(galSubgroup M)).1 =
            (1 : Field.absoluteGaloisGroup K43) := rfl
        rw [hone, one_smul] at e2
        exact e2
      rw [← galAct_smul]
      have esub : σ.1 • (kummerPreimage_sub M P - seqIncl (y.1 1)) =
          σ.1 • kummerPreimage_sub M P - σ.1 • seqIncl (y.1 1) := by
        show (galBarCLM σ.1) (kummerPreimage_sub M P - seqIncl (y.1 1)) =
          (galBarCLM σ.1) (kummerPreimage_sub M P) - (galBarCLM σ.1) (seqIncl (y.1 1))
        exact map_sub _ _ _
      rw [esub, hA, sub_eq_sub_iff_add_eq_add,
        add_comm (kummerPreimage_sub M P) (seqIncl (y.1 σ))]
      exact ((sub_eq_sub_iff_add_eq_add).mp hB).symm
    obtain ⟨R, hR⟩ := exists_iotaM_of_forall_galAct_eq M
      (kummerPreimage_sub M P - seqIncl (y.1 1)) hfix
    refine ⟨R, ?_⟩
    apply iotaM_injective M
    have e : iotaM M (3 • R) = 3 • iotaM M R := map_zsmul (iotaM M) 3 R
    rw [e, hR]
    have eT : 3 • seqIncl (y.1 1) = 0 := mem_E3.mp (y.1 1).2
    show seqMul3 (kummerPreimage_sub M P - seqIncl (y.1 1)) = iotaM M P
    rw [map_sub, seqMul3_apply, seqMul3_apply, kummerPreimage_sub_spec, eT, sub_zero]
  · rintro ⟨R, hR⟩
    have hQ : 3 • iotaM M R = iotaM M P := by
      have e : iotaM M (3 • R) = 3 • iotaM M R := map_zsmul (iotaM M) 3 R
      rw [hR] at e
      exact e.symm
    have hc0 : kummerCochain_sub M P (iotaM M R) hQ = 0 := by
      apply Subtype.ext
      ext x y
      apply Subtype.ext
      show (kummerCochainFun_sub M P (iotaM M R) hQ x y : E143KbarPoints) = 0
      rw [kummerCochainFun_sub_apply]
      have e0 : ∀ σ : ↥(galSubgroup M), σ.1 • iotaM M R = iotaM M R := by
        intro σ
        rw [galAct_smul]
        exact galAct_iotaM M σ R
      rw [e0, e0, sub_self]
    have hk0 : kummerKerElem_sub' M P (iotaM M R) hQ = 0 := Subtype.ext hc0
    have hcy0 : kummerCycle_sub' M P (iotaM M R) hQ = 0 := by
      show (kummerData ((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2)).cyclesIso.inv
          (kummerKerElem_sub' M P (iotaM M R) hQ) = 0
      rw [hk0]
      exact map_zero _
    have hδ' : kummerDelta_sub' M P = 0 := by
      have e := kummerDelta_sub'_eq M P (iotaM M R) hQ
      rw [hcy0] at e
      have e2 : ((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2).homologyπ
          (0 : ↥(((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2).cycles)) = 0 :=
        map_zero _
      rw [e2] at e
      exact e.symm
    exact hδ'

/-- `3E(M)`, the range of multiplication by `3` on the local point
group (the local form of S3-3's `D3`). -/
def D3M : AddSubgroup (E143MPoints M) :=
  (LinearMap.range ((3 : ℤ) • LinearMap.id :
    (E143MPoints M) →ₗ[ℤ] (E143MPoints M))).toAddSubgroup

theorem mem_D3M {P : E143MPoints M} : P ∈ D3M M ↔ ∃ R : E143MPoints M, 3 • R = P := by
  constructor
  · intro h
    obtain ⟨R, hR⟩ := LinearMap.mem_range.mp h
    have e : ((3 : ℤ) • LinearMap.id :
        (E143MPoints M) →ₗ[ℤ] (E143MPoints M)) R = 3 • R := rfl
    exact ⟨R, e.symm.trans hR⟩
  · rintro ⟨R, hR⟩
    have e : ((3 : ℤ) • LinearMap.id :
        (E143MPoints M) →ₗ[ℤ] (E143MPoints M)) R = 3 • R := rfl
    exact LinearMap.mem_range.mpr ⟨R, e.trans hR⟩

instance : (D3M M).Normal :=
  ⟨fun n hn g => by
    have e : g + n + -g = n := by abel
    rwa [e]⟩

theorem D3M_le_ker_kummerDeltaSub : D3M M ≤ AddMonoidHom.ker (kummerDeltaSub M) := by
  intro P hP
  rw [AddMonoidHom.mem_ker, kummerDeltaSub_eq_zero_iff]
  exact (mem_D3M M).mp hP

/-- The induced injection `E(M)/3E(M) ↪ H¹(Gal(Kbar/M), E[3])`. -/
noncomputable def kummerDeltaSubQuotient :
    (E143MPoints M) ⧸ (D3M M) →+ ↥(continuousCohomology 1 (E3TopRepSub M)) :=
  QuotientAddGroup.lift (D3M M) (kummerDeltaSub M) (D3M_le_ker_kummerDeltaSub M)

theorem kummerDeltaSubQuotient_mk (P : E143MPoints M) :
    kummerDeltaSubQuotient M (QuotientAddGroup.mk P) = kummerDeltaSub M P :=
  QuotientAddGroup.lift_mk' (D3M M) (D3M_le_ker_kummerDeltaSub M) P

theorem kummerDeltaSubQuotient_injective :
    Function.Injective (kummerDeltaSubQuotient M) := by
  intro x y h
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [kummerDeltaSubQuotient_mk, kummerDeltaSubQuotient_mk] at h
  have h0 : kummerDeltaSub M (a - b) = 0 := by
    rw [map_sub, h, sub_self]
  rw [kummerDeltaSub_eq_zero_iff] at h0
  obtain ⟨R, hR⟩ := h0
  have hmem : -a + b ∈ D3M M := by
    have h1 : a - b ∈ D3M M := (mem_D3M M).mpr ⟨R, hR⟩
    have h2 : -(a - b) ∈ D3M M := neg_mem h1
    rwa [show -(a - b) = -a + b by abel] at h2
  exact QuotientAddGroup.eq.mpr hmem

/-! ### Restriction compatibility and the local condition subgroup -/

/-- The `sc' 0 1 2` morphism induced by restriction along `subIncl M`
(continuous-cohomology functoriality at the short-complex level). -/
noncomputable def psiM :
    ((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2) ⟶
      ((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2) :=
  (HomologicalComplex.shortComplexFunctor' (TopModuleCat ℤ) (ComplexShape.up ℕ) 0 1 2).map
    (ContinuousCohomology.cochainsMap (subIncl M) (𝟙 (E3TopRepSub M)))

/-- The `sc 1` morphism induced by restriction along `subIncl M`
(the morphism whose `homologyMap` is `resSub M`). -/
noncomputable def thetaM :
    ((TopRep.homogeneousCochains E3TopRep).sc 1) ⟶
      ((TopRep.homogeneousCochains (E3TopRepSub M)).sc 1) :=
  (HomologicalComplex.shortComplexFunctor (TopModuleCat ℤ) (ComplexShape.up ℕ) 1).map
    (ContinuousCohomology.cochainsMap (subIncl M) (𝟙 (E3TopRepSub M)))

/-- Two cycles with the same `iCycles` image are equal (the cycles
object is the kernel of `g`, via S3-3's `kummerData`). -/
theorem cycles_ext {S : ShortComplex (TopModuleCat ℤ)} {z₁ z₂ : ↥S.cycles}
    (h : S.iCycles z₁ = S.iCycles z₂) : z₁ = z₂ := by
  have h1 : (kummerData S).cyclesIso.hom z₁ = (kummerData S).cyclesIso.hom z₂ := by
    apply Subtype.ext
    show (kummerData S).i ((kummerData S).cyclesIso.hom z₁) =
      (kummerData S).i ((kummerData S).cyclesIso.hom z₂)
    have e1 := CategoryTheory.ConcreteCategory.congr_hom
      (kummerData S).cyclesIso_hom_comp_i z₁
    have e2 := CategoryTheory.ConcreteCategory.congr_hom
      (kummerData S).cyclesIso_hom_comp_i z₂
    rw [CategoryTheory.ConcreteCategory.comp_apply] at e1 e2
    rw [e1, e2, h]
  have e1 := CategoryTheory.ConcreteCategory.congr_hom
    (kummerData S).cyclesIso.hom_inv_id z₁
  have e2 := CategoryTheory.ConcreteCategory.congr_hom
    (kummerData S).cyclesIso.hom_inv_id z₂
  rw [CategoryTheory.ConcreteCategory.comp_apply,
    CategoryTheory.ConcreteCategory.id_apply] at e1 e2
  rw [← e1, ← e2, h1]

/-- Restriction commutes with the `sc`/`sc'` transports (naturality
of the pin's `natIsoSc'` at the restriction cochain map). -/
theorem resSub_kummerTransport
    (x : ↥(((TopRep.homogeneousCochains E3TopRep).sc' 0 1 2).homology)) :
    resSub M (kummerTransport x) =
      kummerTransportSub M (ShortComplex.homologyMap (psiM M) x) := by
  have hnat : (thetaM M) ≫ (kummerIsoSc_sub' M).hom =
      (kummerIsoSc').hom ≫ (psiM M) :=
    (HomologicalComplex.natIsoSc' (TopModuleCat ℤ) (ComplexShape.up ℕ) 0 1 2
      (ComplexShape.prev_eq' (ComplexShape.up ℕ) (ComplexShape.up_mk 0 1 rfl))
      (ComplexShape.next_eq' (ComplexShape.up ℕ) (ComplexShape.up_mk 1 2 rfl))).hom.naturality
        (ContinuousCohomology.cochainsMap (subIncl M) (𝟙 (E3TopRepSub M)))
  have key : (kummerIsoSc').inv ≫ (thetaM M) = (psiM M) ≫ (kummerIsoSc_sub' M).inv := by
    rw [Iso.inv_comp_eq, ← CategoryTheory.Category.assoc, ← hnat,
      CategoryTheory.Category.assoc, Iso.hom_inv_id, CategoryTheory.Category.comp_id]
  have e1 := CategoryTheory.ConcreteCategory.congr_hom
    (ShortComplex.homologyMap_comp (kummerIsoSc').inv (thetaM M)) x
  have e2 := CategoryTheory.ConcreteCategory.congr_hom
    (ShortComplex.homologyMap_comp (psiM M) (kummerIsoSc_sub' M).inv) x
  rw [key] at e1
  rw [CategoryTheory.ConcreteCategory.comp_apply] at e1 e2
  show (ShortComplex.homologyMap (thetaM M))
      ((ShortComplex.homologyMap (kummerIsoSc').inv) x) =
    (ShortComplex.homologyMap (kummerIsoSc_sub' M).inv)
      ((ShortComplex.homologyMap (psiM M)) x)
  exact e1.symm.trans e2

/-- The `τ₂`-component of the restriction morphism sends the global
Kummer cocycle to the cocycle with the same formula over the subgroup:
the value computation is definitional (the pin's `cochainsMap`,
`resolutionMap`, `coind₁ResMap` and `mapInvariantsOfRes` apply-lemmas
are all `rfl`). -/
theorem psiM_tau₂_kummerCochain_apply (P : E143KPoints) (Q : E143KbarPoints)
    (hQ : 3 • Q = iotaEK P) (x y : ↥(galSubgroup M)) :
    (((psiM M).τ₂ (kummerCochain P Q hQ)).1 x y : ↥E3) =
      kummerCochainFun_sub M (iotaKM M P) Q (hQ.trans (iotaM_iotaKM M P).symm) x y := rfl

/-- The restriction morphism sends the global Kummer cycle of `P` to
the local Kummer cycle of `ι_KM(P)` (with the same preimage `Q`). -/
theorem cyclesMap_kummerCycle' (P : E143KPoints) (Q : E143KbarPoints)
    (hQ : 3 • Q = iotaEK P) :
    ShortComplex.cyclesMap (psiM M) (kummerCycle' P Q hQ) =
      kummerCycle_sub' M (iotaKM M P) Q (hQ.trans (iotaM_iotaKM M P).symm) := by
  apply cycles_ext
  have h1 := CategoryTheory.ConcreteCategory.congr_hom
    (ShortComplex.cyclesMap_i (psiM M)) (kummerCycle' P Q hQ)
  rw [CategoryTheory.ConcreteCategory.comp_apply, CategoryTheory.ConcreteCategory.comp_apply,
    kummerCycle'_iCycles] at h1
  rw [h1, kummerCycle_sub'_iCycles]
  apply Subtype.ext
  ext x y
  show (((psiM M).τ₂ (kummerCochain P Q hQ)).1 x y : ↥E3) =
    kummerCochainFun_sub M (iotaKM M P) Q (hQ.trans (iotaM_iotaKM M P).symm) x y
  exact psiM_tau₂_kummerCochain_apply M P Q hQ x y

/-- **Restriction-compatibility of the Kummer maps**: the global
Kummer class of `P ∈ E(K)` restricts along the decomposition subgroup
`Gal(Kbar/M)` to the local Kummer class of `P` viewed as an
`M`-point. This is the form of deliverable (a) that S3-4 consumes:
the global `δ` localizes, and its localizations land in the local
Kummer images. -/
theorem resSub_kummerDelta (P : E143KPoints) :
    resSub M (kummerDelta P) = kummerDeltaSub M (iotaKM M P) := by
  have hQ := kummerPreimage_spec P
  rw [kummerDelta_eq P (kummerPreimage P) hQ, resSub_kummerTransport,
    kummerDeltaSub_eq M (iotaKM M P) (kummerPreimage P)
      (hQ.trans (iotaM_iotaKM M P).symm)]
  have hn := CategoryTheory.ConcreteCategory.congr_hom
    (ShortComplex.homologyπ_naturality (psiM M)) (kummerCycle' P (kummerPreimage P) hQ)
  rw [CategoryTheory.ConcreteCategory.comp_apply,
    CategoryTheory.ConcreteCategory.comp_apply] at hn
  exact congrArg (kummerTransportSub M)
    (hn.trans (congrArg _ (cyclesMap_kummerCycle' M P (kummerPreimage P) hQ)))

/-- **The local condition subgroup** `H¹_f(Gal(Kbar/M), E[3])`: the
Kummer image `range δ_M` inside the local `H¹`. Deliverable (b). -/
def H1fSub : AddSubgroup ↥(continuousCohomology 1 (E3TopRepSub M)) :=
  AddMonoidHom.range (kummerDeltaSub M)

/-- Membership in the local condition: `c ∈ H¹_f` iff `c` is in the
local Kummer image. -/
theorem mem_H1fSub {c : ↥(continuousCohomology 1 (E3TopRepSub M))} :
    c ∈ H1fSub M ↔ ∃ P : E143MPoints M, kummerDeltaSub M P = c :=
  AddMonoidHom.mem_range

/-- Membership via the quotient: `c ∈ H¹_f` iff `c` is the image of a
class of `E(M)/3E(M)` under the induced injection. -/
theorem mem_H1fSub_quotient {c : ↥(continuousCohomology 1 (E3TopRepSub M))} :
    c ∈ H1fSub M ↔
      ∃ q : (E143MPoints M) ⧸ (D3M M), kummerDeltaSubQuotient M q = c := by
  rw [mem_H1fSub]
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨QuotientAddGroup.mk P, kummerDeltaSubQuotient_mk M P⟩
  · rintro ⟨q, hq⟩
    obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [kummerDeltaSubQuotient_mk] at hq
    exact ⟨P, hq⟩

/-- **The interface S3-4 consumes**: for every intermediate field `M`
(the decomposition-subgroup model of a place) and every global point
`P`, the localization of the global Kummer class satisfies the local
condition at `M`. With `Selmer := {c | ∀ M, resSub M c ∈ H1fSub M}`
this gives `range kummerDelta ≤ Selmer` one inclusion at a time. -/
theorem kummerDelta_resSub_mem_H1fSub (P : E143KPoints) :
    resSub M (kummerDelta P) ∈ H1fSub M := by
  rw [resSub_kummerDelta]
  exact (mem_H1fSub M).mpr ⟨iotaKM M P, rfl⟩

end

end Towers.BSD
