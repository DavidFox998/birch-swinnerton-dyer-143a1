/-
# BSD Stage 3 — S3-8: Chebotarev / Kolyvagin prime selection

Final part of the Stage 3 line. Its objects are the two prime-existence
fragments the programme consumes, stated at statement precision in the
tree's vocabulary, the conditional discharges they buy, and the walls
they leave. Nothing is socketed over; every unproved input is a named
`Prop` carried as a hypothesis, in the house conditional form.

Contents:

* **§1 — the `E[3]` division field.** `E3Field`, the subfield of
  `Kbar` generated over `K43` by the coordinates of the `E[3]` points
  (a finite intermediate field), and `E3ActionKernel`, the kernel of
  the `G_K`-action on `E[3]`. The two are tied by
  `galSubgroup E3Field = E3ActionKernel`: agreement on `E3Field` is
  agreement on `E[3]`.

* **§2 — shape (a): the Kummer prime selection and W-S3-6-3.**
  `KummerPrimeSelection` is the point-form selection statement: a
  point of `E(K43)` not divisible by `3` in `E(K43)` fails to be
  divisible by `3` in `E(decompField 𝔭)` for some prime `𝔭`. Under
  it, S3-6's wall W-S3-6-3 falls: `locTrivPlacesQuotientMap` is
  injective and `LocallyTrivialPlaces ⊓ range δ = ⊥` (both PROVED
  here, conditionally on the named `Prop`).

* **§3 — shape (b): Chebotarev existence and admissible primes.**
  `ChebotarevFrobeniusExistence` is the exact Chebotarev fragment
  consumed, in open-coset form: for every finite intermediate field
  `M` and every `σ₀ ∈ G_K` there is a prime `𝔭` and a
  `σ ∈ decompSubgroup 𝔭` agreeing with `σ₀` on `M`, with inertia at
  `𝔭` fixing `M`. From it (PROVED here) follows
  `AdmissiblePrimeExistence`: every model element of `G_K` whose
  action on `E[3]` has a nonzero fixed vector but is not the
  identity is realised, on the nose, by an element of a
  decomposition subgroup at an `E[3]`-unramified prime — the
  Kolyvagin-prime shape K10/K11 consume.

* **§4 — Chebotarev + detection ⟹ selection.** Under
  `ChebotarevFrobeniusExistence` and the detection statement
  `FrobeniusDetectionPoint` (a root of `P` in `E(Kbar)` moved by an
  element of `G_K` fixing `E[3]`, all roots rational over one finite
  field), `KummerPrimeSelection` follows (PROVED here).

* **§5 — detection from inflation vanishing.**
  `InflationVanishingE3Field` is the transported form of
  `H¹(Gal(K43(E[3])/K43), E[3]) = 0`: a class in `H¹(G_K, E[3])`
  trivial over `E3Field` is trivial. Under it,
  `FrobeniusDetectionPoint` follows (PROVED here): the case
  `P ∈ 3E(E3Field)` is vacuous by inflation vanishing, and in the
  remaining case the infinite Galois correspondence supplies an
  element of `Gal(Kbar/E3Field)` moving a cube root of `P`.

The two remaining inputs — `ChebotarevFrobeniusExistence` and
`InflationVanishingE3Field` — are NOT proved: Chebotarev is absent
at the pin in every form (grep evidence in the part report), and
the inflation vanishing is a finite-group cohomology computation
for the specific mod-`3` image of `143a1` over `K43`, whose
in-tree transport (inflation–restriction for continuous
cohomology) is itself absent at the pin. Both are registered as
walls W-S3-8-1 and W-S3-8-2 in the part report, at statement
precision. No `axiom`, no `opaque`, no `sorry`.
-/

import Towers.BSD.BSD_Stage3_S3_7

open WeierstrassCurve CategoryTheory Limits
open scoped Pointwise Topology

namespace Towers.BSD

noncomputable section

/-! ### §1 — Coordinates, the `E[3]` division field, the action kernel -/

/-- The `x`-coordinate of a `Kbar`-point of `143a1` (`0` at infinity). -/
def coordX : E143KbarPoints → Kbar
  | .zero => 0
  | .some x _ _ => x

/-- The `y`-coordinate of a `Kbar`-point of `143a1` (`0` at infinity). -/
def coordY : E143KbarPoints → Kbar
  | .zero => 0
  | .some _ y _ => y

theorem coordX_zero : coordX (0 : E143KbarPoints) = 0 := rfl

theorem coordY_zero : coordY (0 : E143KbarPoints) = 0 := rfl

theorem coordX_some (x y : Kbar) (h : E143KbarCurve.Nonsingular x y) :
    coordX (WeierstrassCurve.Affine.Point.some x y h) = x := rfl

theorem coordY_some (x y : Kbar) (h : E143KbarCurve.Nonsingular x y) :
    coordY (WeierstrassCurve.Affine.Point.some x y h) = y := rfl

/-- Coordinates are Galois-equivariant: the coordinates of `σ • P`
are the `σ`-images of the coordinates of `P`. -/
theorem coordX_galAct (σ : Field.absoluteGaloisGroup K43) (P : E143KbarPoints) :
    coordX (galAct σ P) = (AlgEquiv.toAlgHom σ) (coordX P) := by
  cases P with
  | zero =>
    rw [← WeierstrassCurve.Affine.Point.zero_def, map_zero, coordX_zero, map_zero]
  | some x y h =>
    rw [galAct_apply, WeierstrassCurve.Affine.Point.map_some, coordX_some, coordX_some]

theorem coordY_galAct (σ : Field.absoluteGaloisGroup K43) (P : E143KbarPoints) :
    coordY (galAct σ P) = (AlgEquiv.toAlgHom σ) (coordY P) := by
  cases P with
  | zero =>
    rw [← WeierstrassCurve.Affine.Point.zero_def, map_zero, coordY_zero, map_zero]
  | some x y h =>
    rw [galAct_apply, WeierstrassCurve.Affine.Point.map_some, coordY_some, coordY_some]

/-- A Galois element fixing both coordinates of a point fixes the
point. -/
theorem galAct_eq_of_coord_fixed (σ : Field.absoluteGaloisGroup K43)
    (P : E143KbarPoints)
    (hx : (AlgEquiv.toAlgHom σ) (coordX P) = coordX P)
    (hy : (AlgEquiv.toAlgHom σ) (coordY P) = coordY P) :
    galAct σ P = P := by
  cases P with
  | zero =>
    rw [← WeierstrassCurve.Affine.Point.zero_def, map_zero]
  | some x y h =>
    rw [coordX_some] at hx
    rw [coordY_some] at hy
    rw [galAct_apply, WeierstrassCurve.Affine.Point.map_some,
      WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hx, hy⟩

/-- The coordinates of all `E[3]` points, as a subset of `Kbar`. -/
def E3Coords : Set Kbar :=
  Set.range (fun T : ↥E3 => coordX T.1) ∪ Set.range (fun T : ↥E3 => coordY T.1)

theorem coordX_mem_E3Coords (T : ↥E3) : coordX T.1 ∈ E3Coords :=
  Or.inl ⟨T, rfl⟩

theorem coordY_mem_E3Coords (T : ↥E3) : coordY T.1 ∈ E3Coords :=
  Or.inr ⟨T, rfl⟩

theorem finite_E3Coords : E3Coords.Finite :=
  (Set.finite_range _).union (Set.finite_range _)

/-- **The `E[3]` division field** (surrogate): the subfield of
`Kbar` generated over `K43` by the coordinates of the `E[3]`
points. Every `E[3]` point is rational over it, and a Galois
element fixing it pointwise acts trivially on `E[3]`
(`galSubgroup_E3Field_le`). It is a finite extension of `K43`. -/
def E3Field : IntermediateField K43 Kbar :=
  IntermediateField.adjoin K43 E3Coords

theorem finiteDimensional_E3Field : FiniteDimensional K43 E3Field := by
  haveI : Finite E3Coords := finite_E3Coords.to_subtype
  exact IntermediateField.finiteDimensional_adjoin (fun x _ =>
    IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic x))

theorem toAlgHom_apply (σ : Field.absoluteGaloisGroup K43) (z : Kbar) :
    (AlgEquiv.toAlgHom σ) z = galEquiv σ z :=
  rfl

/-- The kernel of the `G_K`-action on `E[3]`: the subgroup fixing
every `3`-torsion point. -/
def E3ActionKernel : Subgroup (Field.absoluteGaloisGroup K43) where
  carrier := {σ | ∀ T : ↥E3, galActE3 σ T = T}
  one_mem' := by
    intro T
    apply Subtype.ext
    show galAct 1 T.1 = T.1
    exact galAct_one_apply T.1
  mul_mem' := by
    intro σ τ hσ hτ T
    have e1 : galActE3 (σ * τ) T = galActE3 σ (galActE3 τ T) := by
      apply Subtype.ext
      show galAct (σ * τ) T.1 = galAct σ (galAct τ T.1)
      exact galAct_mul_apply σ τ T.1
    rw [e1, hτ T, hσ T]
  inv_mem' := by
    intro σ hσ T
    have hinj : Function.Injective (galActE3 σ) := (galActE3 σ).injective
    apply hinj
    have e1 : galActE3 σ (galActE3 σ⁻¹ T) = galActE3 (σ * σ⁻¹) T := by
      apply Subtype.ext
      show galAct σ (galAct σ⁻¹ T.1) = galAct (σ * σ⁻¹) T.1
      exact (galAct_mul_apply σ σ⁻¹ T.1).symm
    rw [e1, mul_inv_cancel]
    have e2 : galActE3 1 T = T := by
      apply Subtype.ext
      show galAct 1 T.1 = T.1
      exact galAct_one_apply T.1
    rw [e2, hσ T]

theorem mem_E3ActionKernel {σ : Field.absoluteGaloisGroup K43} :
    σ ∈ E3ActionKernel ↔ ∀ T : ↥E3, galActE3 σ T = T :=
  Iff.rfl

theorem galActE3_one (T : ↥E3) : galActE3 1 T = T := by
  apply Subtype.ext
  show galAct 1 T.1 = T.1
  exact galAct_one_apply T.1

theorem galActE3_mul (σ τ : Field.absoluteGaloisGroup K43) (T : ↥E3) :
    galActE3 (σ * τ) T = galActE3 σ (galActE3 τ T) := by
  apply Subtype.ext
  show galAct (σ * τ) T.1 = galAct σ (galAct τ T.1)
  exact galAct_mul_apply σ τ T.1

/-- The fixing subgroup of the `E[3]` division field is contained
in the action kernel: an element fixing every `E[3]` coordinate
fixes every `E[3]` point. -/
theorem galSubgroup_E3Field_le : galSubgroup E3Field ≤ E3ActionKernel := by
  intro σ hσ
  rw [mem_E3ActionKernel]
  intro T
  apply Subtype.ext
  apply galAct_eq_of_coord_fixed
  · exact (IntermediateField.mem_fixingSubgroup_iff E3Field σ).mp hσ (coordX T.1)
      (IntermediateField.subset_adjoin K43 E3Coords (coordX_mem_E3Coords T))
  · exact (IntermediateField.mem_fixingSubgroup_iff E3Field σ).mp hσ (coordY T.1)
      (IntermediateField.subset_adjoin K43 E3Coords (coordY_mem_E3Coords T))

/-- The action kernel is contained in the fixing subgroup of the
`E[3]` division field: an element acting trivially on `E[3]` fixes
every `E[3]` coordinate, hence the field they generate. -/
theorem E3ActionKernel_le_galSubgroup : E3ActionKernel ≤ galSubgroup E3Field := by
  intro σ hσ
  have hker : ∀ T : ↥E3, galAct σ T.1 = T.1 := by
    intro T
    have h := mem_E3ActionKernel.mp hσ T
    have h2 : (galActE3 σ T).1 = T.1 := congrArg Subtype.val h
    exact h2
  show galEquiv σ ∈ E3Field.fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro z hz
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨T, rfl⟩ | ⟨T, rfl⟩)
    · have e : galEquiv σ (coordX T.1) = coordX T.1 := by
        rw [← toAlgHom_apply, ← coordX_galAct, hker T]
      exact e
    · have e : galEquiv σ (coordY T.1) = coordY T.1 := by
        rw [← toAlgHom_apply, ← coordY_galAct, hker T]
      exact e
  | algebraMap r =>
    exact AlgEquiv.commutes (galEquiv σ) r
  | add x y _ _ hx hy =>
    rw [map_add, hx, hy]
  | inv x _ hx =>
    rw [map_inv₀, hx]
  | mul x y _ _ hx hy =>
    rw [map_mul, hx, hy]

/-- The fixing subgroup of the `E[3]` division field *is* the
kernel of the action on `E[3]`. -/
theorem galSubgroup_E3Field_eq : galSubgroup E3Field = E3ActionKernel :=
  le_antisymm galSubgroup_E3Field_le E3ActionKernel_le_galSubgroup

/-- Agreement on `E3Field` is agreement on `E[3]`: if `σ₀⁻¹ * σ`
fixes `E3Field` pointwise, then `σ` and `σ₀` act identically on
`E[3]`. -/
theorem galActE3_eq_of_sub_mem {σ₀ σ : Field.absoluteGaloisGroup K43}
    (h : σ₀⁻¹ * σ ∈ galSubgroup E3Field) (T : ↥E3) :
    galActE3 σ T = galActE3 σ₀ T := by
  have hker : σ₀⁻¹ * σ ∈ E3ActionKernel := galSubgroup_E3Field_le h
  have hT : galActE3 (σ₀⁻¹ * σ) T = T := mem_E3ActionKernel.mp hker T
  rw [galActE3_mul] at hT
  have h2 := congrArg (galActE3 σ₀) hT
  rw [← galActE3_mul, mul_inv_cancel, galActE3_one] at h2
  exact h2

/-! ### §2 — Shape (a): the Kummer prime selection and W-S3-6-3 -/

/-- **The Kummer prime selection statement** (shape (a), point
form): a point of `E(K43)` not divisible by `3` in `E(K43)` is
not divisible by `3` in `E(decompField 𝔭)` for some prime `𝔭` of
`↥AbarSub`. This is the exact local–global `3`-divisibility
fragment W-S3-6-3 consumes. Classically it is proved by
Chebotarev density in the division field `K43(E[3], 3⁻¹P)`
together with the detection of the Kummer class on a Frobenius
element; §4–§5 decompose it into those two named inputs. It is
*not* proved in this part. -/
def KummerPrimeSelection : Prop :=
  ∀ P : E143KPoints, (¬ ∃ R : E143KPoints, 3 • R = P) →
    ∃ 𝔭 : Ideal ↥AbarSub, 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧
      ¬ ∃ R : E143MPoints (decompField 𝔭), 3 • R = iotaKM (decompField 𝔭) P

/-- The kernel step of the conditional W-S3-6-3 discharge: under
`KummerPrimeSelection`, a place-wise locally trivial Kummer class
is zero. -/
theorem kummer_class_eq_zero_of_locallyTrivial (h : KummerPrimeSelection)
    (c : ↥LocallyTrivialPlaces)
    (hc : locTrivPlacesQuotientMap c = 0) : c = 0 := by
  obtain ⟨x, hx⟩ := locTrivPlacesQuotientMap_eq_zero_iff.mp hc
  obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [kummerDeltaQuotient_mk] at hx
  by_cases hP : ∃ R : E143KPoints, 3 • R = P
  · have h0 : kummerDelta P = 0 := (kummerDelta_eq_zero_iff P).mpr hP
    rw [h0] at hx
    apply Subtype.ext
    simpa using hx.symm
  · obtain ⟨𝔭, h𝔭, hne, hsel⟩ := h P hP
    have hres : resSub (decompField 𝔭) (c : ↥(continuousCohomology 1 E3TopRep)) = 0 :=
      mem_LocallyTrivialPlaces.mp c.2 𝔭 h𝔭 hne
    rw [← hx, resSub_kummerDelta] at hres
    exact absurd ((kummerDeltaSub_eq_zero_iff (decompField 𝔭)
      (iotaKM (decompField 𝔭) P)).mp hres) hsel

/-- **W-S3-6-3, conditional discharge**: under
`KummerPrimeSelection`, S3-6's map from place-wise locally
trivial classes to the place-wise Sha group is injective — the
kernel `LocallyTrivialPlaces ∩ δ(E(K)/3E(K))` vanishes. -/
theorem locTrivPlacesQuotientMap_injective_of_kummerPrimeSelection
    (h : KummerPrimeSelection) :
    Function.Injective locTrivPlacesQuotientMap := by
  intro a b hab
  have hsub : locTrivPlacesQuotientMap (a - b) = 0 := by
    rw [map_sub, hab, sub_self]
  have h0 : a - b = 0 :=
    kummer_class_eq_zero_of_locallyTrivial h (a - b) hsub
  exact sub_eq_zero.mp h0

/-- **W-S3-6-3 in subgroup form**, conditional on
`KummerPrimeSelection`: the intersection of the place-wise
locally trivial classes with the Kummer image is zero. -/
theorem locallyTrivialPlaces_inf_range_kummerDeltaQuotient_eq_bot
    (h : KummerPrimeSelection) :
    LocallyTrivialPlaces ⊓ AddMonoidHom.range kummerDeltaQuotient = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [AddSubgroup.mem_inf] at hx
  have h0 : locTrivPlacesQuotientMap ⟨x, hx.1⟩ = 0 :=
    locTrivPlacesQuotientMap_eq_zero_iff.mpr hx.2
  have hinj := locTrivPlacesQuotientMap_injective_of_kummerPrimeSelection h
  have he : (⟨x, hx.1⟩ : ↥LocallyTrivialPlaces) = 0 := hinj (by rw [h0, map_zero])
  rw [AddSubgroup.mem_bot]
  have := congrArg Subtype.val he
  simpa using this

/-! ### §3 — Chebotarev existence and admissible primes -/

/-- **Chebotarev Frobenius existence** (the exact fragment the
programme consumes), in open-coset form: for every finite
intermediate field `M` and every model element `σ₀ ∈ G_K`, there
is a prime `𝔭` of `↥AbarSub` and an element `σ` of its
decomposition subgroup agreeing with `σ₀` on `M` (`σ₀⁻¹ * σ`
fixes `M` pointwise), with the inertia subgroup at `𝔭` fixing
`M` — the prime is unramified in `M`, so `σ` is a genuine
Frobenius lift of the automorphism `σ₀|_M`. This is Chebotarev
density for the Galois closure of `M`, in existence form. It is
*not* proved in this part: no form of Chebotarev exists at the
pin (wall W-S3-8-1 in the part report). -/
def ChebotarevFrobeniusExistence : Prop :=
  ∀ (M : IntermediateField K43 Kbar) [FiniteDimensional K43 M]
    (σ₀ : Field.absoluteGaloisGroup K43),
    ∃ 𝔭 : Ideal ↥AbarSub, 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧
      ∃ σ ∈ decompSubgroup 𝔭,
        σ₀⁻¹ * σ ∈ galSubgroup M ∧ inertiaSubgroupGen 𝔭 ≤ galSubgroup M

/-- **Admissible (Kolyvagin) prime existence** at `3`: every
model element `σ₀ ∈ G_K` whose action on `E[3]` has a nonzero
fixed vector (eigenvalue `1`, with a chosen eigenvector line)
but is not the identity is realised *exactly* — the same action
on `E[3]` — by an element of a decomposition subgroup at a
prime unramified in the `E[3]` division field. This is the
prime-selection shape the finite–singular comparison of K10 and
the dimension bound of K11 consume: at such a prime, the local
Galois group acts on `E[3]` through an element with eigenvalues
`1` and `λ ≠ 1`. -/
def AdmissiblePrimeExistence : Prop :=
  ∀ σ₀ : Field.absoluteGaloisGroup K43,
    (∃ T₀ : ↥E3, T₀ ≠ 0 ∧ galActE3 σ₀ T₀ = T₀) →
    (∃ T₁ : ↥E3, galActE3 σ₀ T₁ ≠ T₁) →
    ∃ 𝔭 : Ideal ↥AbarSub, 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧
      ∃ σ ∈ decompSubgroup 𝔭,
        (∀ T : ↥E3, galActE3 σ T = galActE3 σ₀ T) ∧
        inertiaSubgroupGen 𝔭 ≤ E3ActionKernel

/-- Chebotarev existence implies admissible prime existence:
apply the open-coset statement at the `E[3]` division field and
transport agreement on the field to agreement on `E[3]`
(`galActE3_eq_of_sub_mem`). -/
theorem admissiblePrimeExistence_of_chebotarev
    (hC : ChebotarevFrobeniusExistence) : AdmissiblePrimeExistence := by
  intro σ₀ _ _
  haveI : FiniteDimensional K43 E3Field := finiteDimensional_E3Field
  obtain ⟨𝔭, h𝔭, hne, σ, hσD, hsub, hinert⟩ := hC E3Field σ₀
  exact ⟨𝔭, h𝔭, hne, σ, hσD,
    fun T => galActE3_eq_of_sub_mem hsub T,
    hinert.trans galSubgroup_E3Field_le⟩

/-! ### §4 — Chebotarev + detection implies the Kummer selection -/

/-- Agreement on a field is agreement on its points: if
`σ₀⁻¹ * σ` fixes `M` pointwise, then `σ` and `σ₀` act
identically on points of `E(M)` viewed in `E(Kbar)`. -/
theorem galAct_iotaM_eq_of_sub_mem {M : IntermediateField K43 Kbar}
    {σ₀ σ : Field.absoluteGaloisGroup K43}
    (h : σ₀⁻¹ * σ ∈ galSubgroup M) (Q' : E143MPoints M) :
    galAct σ (iotaM M Q') = galAct σ₀ (iotaM M Q') := by
  have hfix : ∀ z ∈ M, (AlgEquiv.toAlgHom (σ₀⁻¹ * σ)) z = z :=
    (IntermediateField.mem_fixingSubgroup_iff M (σ₀⁻¹ * σ)).mp h
  have hagree : ∀ z ∈ M, galEquiv σ z = galEquiv σ₀ z := by
    intro z hz
    have hz' := hfix z hz
    rw [toAlgHom_apply, galEquiv_mul, AlgEquiv.mul_apply] at hz'
    -- hz' : galEquiv σ₀⁻¹ (galEquiv σ z) = z
    have key := congrArg (galEquiv σ₀) hz'
    rwa [← AlgEquiv.mul_apply, ← galEquiv_mul, mul_inv_cancel, galEquiv_one,
      AlgEquiv.one_apply] at key
  cases Q' with
  | zero =>
    rw [← WeierstrassCurve.Affine.Point.zero_def, map_zero, map_zero, map_zero]
  | some x y h =>
    obtain ⟨pf, h1⟩ : ∃ pf : E143KbarCurve.Nonsingular (algebraMap M Kbar x)
        (algebraMap M Kbar y),
        iotaM M (WeierstrassCurve.Affine.Point.some x y h) =
          WeierstrassCurve.Affine.Point.some (algebraMap M Kbar x)
            (algebraMap M Kbar y) pf := ⟨_, rfl⟩
    have hx : (AlgEquiv.toAlgHom σ) (algebraMap M Kbar x) =
        (AlgEquiv.toAlgHom σ₀) (algebraMap M Kbar x) := by
      have hval : algebraMap M Kbar x = (x : Kbar) := rfl
      rw [hval, toAlgHom_apply, toAlgHom_apply]
      exact hagree (x : Kbar) x.2
    have hy : (AlgEquiv.toAlgHom σ) (algebraMap M Kbar y) =
        (AlgEquiv.toAlgHom σ₀) (algebraMap M Kbar y) := by
      have hval : algebraMap M Kbar y = (y : Kbar) := rfl
      rw [hval, toAlgHom_apply, toAlgHom_apply]
      exact hagree (y : Kbar) y.2
    rw [h1, galAct_apply, galAct_apply, WeierstrassCurve.Affine.Point.map_some,
      WeierstrassCurve.Affine.Point.map_some,
      WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hx, hy⟩

/-- **The Frobenius detection statement** for a point `P`: some
finite field `M` over which all cube roots of `P` are rational,
and an element `σ₀ ∈ G_K` fixing `E[3]` pointwise but moving
every cube root of `P` in `E(Kbar)`. Combined with Chebotarev
existence at `M` applied to `σ₀`, it produces a prime at which
`P` is not `3`-divisible. Its proof from inflation vanishing is
§5; the statement is the exact seam where the arithmetic of the
division field `K43(E[3], 3⁻¹P)` enters. -/
def FrobeniusDetectionPoint : Prop :=
  ∀ P : E143KPoints, (¬ ∃ R : E143KPoints, 3 • R = P) →
    ∃ (M : IntermediateField K43 Kbar) (hM : FiniteDimensional K43 M)
      (σ₀ : Field.absoluteGaloisGroup K43),
      (∀ T : ↥E3, galActE3 σ₀ T = T) ∧
      (∀ Q : E143KbarPoints, 3 • Q = iotaEK P → galAct σ₀ Q ≠ Q) ∧
      (∀ Q : E143KbarPoints, 3 • Q = iotaEK P → ∃ Q' : E143MPoints M, iotaM M Q' = Q)

/-- Chebotarev existence plus Frobenius detection gives the
Kummer prime selection of §2: at the Chebotarev prime for the
detection data, a cube root of `P` in `E(decompField 𝔭)` would
be an `M`-rational cube root fixed by the decomposition group —
but the chosen `σ` in the decomposition group acts on it as
`σ₀` does, and `σ₀` moves it. -/
theorem kummerPrimeSelection_of_chebotarev_detection
    (hC : ChebotarevFrobeniusExistence) (hD : FrobeniusDetectionPoint) :
    KummerPrimeSelection := by
  intro P hP
  obtain ⟨M, hM, σ₀, _hσ₀E3, hmove, hroots⟩ := hD P hP
  haveI : FiniteDimensional K43 M := hM
  obtain ⟨𝔭, h𝔭, hne, σ, hσD, hsub, _hinert⟩ := hC M σ₀
  refine ⟨𝔭, h𝔭, hne, ?_⟩
  rintro ⟨R, hR⟩
  have hQ3 : 3 • iotaM (decompField 𝔭) R = iotaEK P := by
    rw [← map_nsmul, hR, iotaM_iotaKM]
  obtain ⟨Q', hQ'⟩ := hroots _ hQ3
  have hfix : galAct σ (iotaM (decompField 𝔭) R) = iotaM (decompField 𝔭) R :=
    galAct_iotaM (M := decompField 𝔭)
      ⟨σ, decompSubgroup_le_galSubgroup_decompField 𝔭 hσD⟩ R
  have hQ3' : 3 • iotaM M Q' = iotaEK P := by
    rw [hQ']
    exact hQ3
  have hne : galAct σ (iotaM (decompField 𝔭) R) ≠ iotaM (decompField 𝔭) R := by
    rw [← hQ', galAct_iotaM_eq_of_sub_mem hsub Q']
    exact hmove _ hQ3'
  exact hne hfix

/-! ### §5 — Detection from inflation vanishing -/

/-- **Inflation vanishing at the `E[3]` division field**: a
class in `H¹(G_K, E[3])` whose restriction to
`Gal(Kbar/E3Field)` vanishes is itself zero. This is the
transported form of `H¹(Gal(K43(E[3])/K43), E[3]) = 0`:
inflation–restriction for continuous cohomology (itself absent
at the pin) identifies the kernel of `resSub E3Field` with that
finite-group `H¹`. It is *not* proved in this part: it is a
finite computation about the specific mod-`3` Galois image of
`143a1` over `K43`, registered as wall W-S3-8-2 in the part
report. -/
def InflationVanishingE3Field : Prop :=
  ∀ c : ↥(continuousCohomology 1 E3TopRep), resSub E3Field c = 0 → c = 0

/-- Separation in a fixed field: an element outside an
intermediate field is moved by some element of its fixing
subgroup (the infinite Galois correspondence). -/
theorem exists_galSubgroup_ne_of_not_mem {M : IntermediateField K43 Kbar}
    {z : Kbar} (hz : z ∉ M) :
    ∃ σ ∈ galSubgroup M, galEquiv σ z ≠ z := by
  by_contra hcon
  push_neg at hcon
  apply hz
  have hmem : z ∈ IntermediateField.fixedField M.fixingSubgroup := by
    rw [IntermediateField.mem_fixedField_iff]
    intro f hf
    exact hcon f hf
  rwa [InfiniteGalois.fixedField_fixingSubgroup] at hmem

/-- A `Kbar`-point whose coordinates lie in `E3Field` is
rational over `E3Field`. -/
theorem exists_iotaM_E3Field_of_coords_mem (Q : E143KbarPoints)
    (hx : coordX Q ∈ E3Field) (hy : coordY Q ∈ E3Field) :
    ∃ Q' : E143MPoints E3Field, iotaM E3Field Q' = Q := by
  apply exists_iotaM_of_forall_galAct_eq
  intro σ
  apply galAct_eq_of_coord_fixed
  · exact (IntermediateField.mem_fixingSubgroup_iff E3Field σ.1).mp σ.2 (coordX Q) hx
  · exact (IntermediateField.mem_fixingSubgroup_iff E3Field σ.1).mp σ.2 (coordY Q) hy

/-- Inflation vanishing implies Frobenius detection. The case
`P ∈ 3E(E3Field)` is vacuous under `InflationVanishingE3Field`
(the Kummer class of `P` restricts to zero over `E3Field`, hence
is zero, hence `P ∈ 3E(K43)`). In the remaining case, a cube
root `Q` of `P` is not rational over `E3Field`; some coordinate
of `Q` lies outside `E3Field`, separation supplies
`σ₀ ∈ Gal(Kbar/E3Field)` moving that coordinate — hence moving
`Q`, hence (as `σ₀` fixes `E[3]`) moving every cube root — and
all cube roots are rational over the finite field generated by
the `E[3]` coordinates and the coordinates of `Q`. -/
theorem frobeniusDetectionPoint_of_inflationVanishing
    (hV : InflationVanishingE3Field) : FrobeniusDetectionPoint := by
  intro P hP
  by_cases hA : ∃ R : E143MPoints E3Field, 3 • R = iotaKM E3Field P
  · exfalso
    have h1 : kummerDeltaSub E3Field (iotaKM E3Field P) = 0 :=
      (kummerDeltaSub_eq_zero_iff E3Field (iotaKM E3Field P)).mpr hA
    have h2 : resSub E3Field (kummerDelta P) = 0 := by
      rw [resSub_kummerDelta]
      exact h1
    exact hP ((kummerDelta_eq_zero_iff P).mp (hV _ h2))
  · have hQspec : 3 • kummerPreimage P = iotaEK P := kummerPreimage_spec P
    have hQnot : ∀ Q' : E143MPoints E3Field,
        iotaM E3Field Q' ≠ kummerPreimage P := by
      intro Q' hQ'
      apply hA
      refine ⟨Q', ?_⟩
      apply iotaM_injective E3Field
      rw [map_nsmul, hQ', hQspec, iotaM_iotaKM]
    have hcoord : coordX (kummerPreimage P) ∉ E3Field ∨
        coordY (kummerPreimage P) ∉ E3Field := by
      by_contra hcon
      push_neg at hcon
      obtain ⟨Q', hQ'⟩ := exists_iotaM_E3Field_of_coords_mem _ hcon.1 hcon.2
      exact hQnot Q' hQ'
    obtain ⟨z, hzcoord, hznot⟩ :
        ∃ z : Kbar, (z = coordX (kummerPreimage P) ∨
          z = coordY (kummerPreimage P)) ∧ z ∉ E3Field := by
      rcases hcoord with h | h
      · exact ⟨coordX (kummerPreimage P), Or.inl rfl, h⟩
      · exact ⟨coordY (kummerPreimage P), Or.inr rfl, h⟩
    obtain ⟨σ₀, hσ₀mem, hσ₀move⟩ := exists_galSubgroup_ne_of_not_mem hznot
    have hσ₀ker : σ₀ ∈ E3ActionKernel := galSubgroup_E3Field_le hσ₀mem
    have hQmove : galAct σ₀ (kummerPreimage P) ≠ kummerPreimage P := by
      intro hfix
      apply hσ₀move
      rcases hzcoord with rfl | rfl
      · have h1 := congrArg coordX hfix
        rwa [coordX_galAct, toAlgHom_apply] at h1
      · have h1 := congrArg coordY hfix
        rwa [coordY_galAct, toAlgHom_apply] at h1
    refine ⟨IntermediateField.adjoin K43
      (E3Coords ∪ {coordX (kummerPreimage P), coordY (kummerPreimage P)}), ?_, σ₀,
      fun T => mem_E3ActionKernel.mp hσ₀ker T, ?_, ?_⟩
    · haveI : Finite ↥(E3Coords ∪
          {coordX (kummerPreimage P), coordY (kummerPreimage P)}) :=
        (finite_E3Coords.union ((Set.finite_singleton _).insert _)).to_subtype
      exact IntermediateField.finiteDimensional_adjoin (fun x _ =>
        IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic x))
    · intro Qr hQr hfix
      have hQrZ : (3 : ℤ) • Qr = iotaEK P := hQr
      have hQZ : (3 : ℤ) • kummerPreimage P = iotaEK P := hQspec
      have hmem : Qr - kummerPreimage P ∈ E3 := by
        rw [mem_E3]
        show (3 : ℤ) • (Qr - kummerPreimage P) = 0
        rw [zsmul_sub, hQrZ, hQZ, sub_self]
      obtain ⟨T, hT⟩ : ∃ T : ↥E3, Qr = kummerPreimage P + T.1 :=
        ⟨⟨Qr - kummerPreimage P, hmem⟩, (add_sub_cancel _ _).symm⟩
      have hT1 : galAct σ₀ T.1 = T.1 := by
        have h := mem_E3ActionKernel.mp hσ₀ker T
        have h2 : (galActE3 σ₀ T).1 = T.1 := congrArg Subtype.val h
        exact h2
      rw [hT, map_add, hT1] at hfix
      exact hQmove (add_right_cancel_iff.mp hfix)
    · intro Qr hQr
      apply exists_iotaM_of_forall_galAct_eq
      intro σ
      have hQrZ : (3 : ℤ) • Qr = iotaEK P := hQr
      have hQZ : (3 : ℤ) • kummerPreimage P = iotaEK P := hQspec
      have hmem : Qr - kummerPreimage P ∈ E3 := by
        rw [mem_E3]
        show (3 : ℤ) • (Qr - kummerPreimage P) = 0
        rw [zsmul_sub, hQrZ, hQZ, sub_self]
      obtain ⟨T, hT⟩ : ∃ T : ↥E3, Qr = kummerPreimage P + T.1 :=
        ⟨⟨Qr - kummerPreimage P, hmem⟩, (add_sub_cancel _ _).symm⟩
      rw [hT, map_add]
      congr 1
      · apply galAct_eq_of_coord_fixed
        · exact (IntermediateField.mem_fixingSubgroup_iff _ σ.1).mp σ.2 _
            (IntermediateField.subset_adjoin _ _ (by simp))
        · exact (IntermediateField.mem_fixingSubgroup_iff _ σ.1).mp σ.2 _
            (IntermediateField.subset_adjoin _ _ (by simp))
      · apply galAct_eq_of_coord_fixed
        · exact (IntermediateField.mem_fixingSubgroup_iff _ σ.1).mp σ.2 _
            (IntermediateField.subset_adjoin _ _
              (Set.mem_union_left _ (coordX_mem_E3Coords T)))
        · exact (IntermediateField.mem_fixingSubgroup_iff _ σ.1).mp σ.2 _
            (IntermediateField.subset_adjoin _ _
              (Set.mem_union_left _ (coordY_mem_E3Coords T)))

/-- **The conditional discharge of W-S3-6-3 from the two named
inputs**: Chebotarev Frobenius existence plus inflation
vanishing at the `E[3]` division field give the Kummer prime
selection, and with it the injectivity of S3-6's
`locTrivPlacesQuotientMap`. -/
theorem locTrivPlacesQuotientMap_injective_of_chebotarev_inflation
    (hC : ChebotarevFrobeniusExistence) (hV : InflationVanishingE3Field) :
    Function.Injective locTrivPlacesQuotientMap :=
  locTrivPlacesQuotientMap_injective_of_kummerPrimeSelection
    (kummerPrimeSelection_of_chebotarev_detection hC
      (frobeniusDetectionPoint_of_inflationVanishing hV))

end

end Towers.BSD
