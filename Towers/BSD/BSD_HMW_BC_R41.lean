import Mathlib
import Towers.BSD.BSD_HMW_BC_C2b
import Towers.BSD.BSD_HMW_BC_C2c
import Towers.BSD.BSD_HMW_BC_C2Gen

/-!
# BSD_HMW_BC_R41 — Route 4, brick R4-1: the inertia-chain package

Route 4 repair of TAIL-5, adopted by David's ruling of 2026-12-16
(`RULING-ROUTE4-2026-12-16.md`): the induction step of
`BSD_TAIL_bound` runs on the inertia chain
`K ⊆ L^{G₀} ⊆ L^{G₁} ⊆ ↥F ⊆ L` with `σ ∈ Z(G₁)` of order `p`,
in place of the scoped `(K, ↥F)` step (at a non-Galois pair the
filtration bricks C3 / (L7) are false as stated — see
`TAIL5-REPAIR-SCOPING-2026-12-16.md` §1). This brick is the
chain package of the repair scoping's Route 4 decomposition:

* §0: the algebra package for a pair of intermediate fields.
* §1: the fixed fields of `D`, `G₀`, `G₁`, `⟨σ⟩` as the chain,
  and `G₁ ⊲ G₀` from C2c §4.
* §2: the sub-pair Galois instances: for `H ≤ H₀` with
  `H ⊲ H₀`, the pair `(↥(fixedField H₀), ↥(fixedField H))` is
  Galois — proved by the direct Normal argument (separability
  by the tower, normality by the orbit characterisation plus
  the stability of `fixedField H` under `H₀`, which is exactly
  the normality hypothesis).
* §3: the two instances the chain consumes — `(L^{G₀}, L^{G₁})`
  and `(L^{G₁}, ↥F)` for a central `σ` — with `⟨σ⟩ ⊲ G₁` from
  centrality.

No numerics live here (R4-2), no central element is produced
(R4-3), no tower arithmetic (R4-4), and no `(TAIL)`- or
`(c)`-level claim is made: this is R4-1 of 5 under the Route 4
ruling.

**Instance-shape disclosure (this brick's first probe, per the
scoping).** At this pin there is *no* typeclass instance
`Algebra ↥E ↥F` for two intermediate fields `E ≤ F` of `L/K`
(probed: synthesis fails, not a budget timeout). The brick
therefore *defines* the inclusion algebra `BSD_R41_algebra`
in §0 and carries it explicitly in the statements of §2–§3
(the TAIL-3 §3 binder precedent); consumers install it by
`haveI := BSD_R41_algebra h`. The scalar towers and
finiteness over this algebra are §0's theorems.

**Caveats carried forward (printed, not absorbed).**
(i) The instance-binder caveat from L1/T4/B4 stands: L3 still
owes the A3-basis localised algebra package. Nothing here
touches it. (ii) Budget: two `set_option` lines are used,
both on `BSD_R41_isGalois_fixedField_pair` (§2) —
`synthInstance.maxHeartbeats 400000` and
`maxHeartbeats 1600000` — because the local inclusion-algebra
instances make the default budgets time out on this proof's
instance searches and defeq checks (measured; the T2
precedent carries the same pair). No other `set_option`
lines.
PORT NOTE (Route 1 S8, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim.
Repairs: (1) `isIntegral_algebraMap_iff` no longer takes the
injectivity argument (FaithfulSMul instance now, as in landed
C2Gen): the `NoZeroSMulDivisors.algebraMap_injective` argument
is dropped at `BSD_R41_isGalois_fixedField_pair`; (2)
`Polynomial.Splits` at this pin is the one-argument predicate
on the mapped polynomial: the three old two-argument forms
(`Splits (algebraMap F L) p`, `Splits (RingHom.id L) (p.map _)`,
`Splits (RingHom.id F) (p.map _)`) are restated as
`(p.map _).Splits`, `Polynomial.splits_id_iff_splits` is
dropped (the mapped form is the pin's own), and
`IsGalois.splits` already has the mapped form; (3)
`Multiset.count_eq_zero_of_not_mem` ->
`Multiset.count_eq_zero_of_notMem`; (4) `inv_inv` added to the
`simpa only` set of `BSD_R41_fixedField_stable` (the pin's
`Subgroup.coe_inv` normal form leaves `(τ₀⁻¹)⁻¹` unreduced).
No statement changed. Original header above carried verbatim.
-/

open scoped NumberField nonZeroDivisors Pointwise

namespace Towers.BSD

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L] [IsGalois K L]
variable {𝔓 : Ideal (𝓞 L)} [𝔓.IsPrime]

/-! ### §0. The inclusion algebra of a pair of intermediate fields -/

/-- **R4-1 §0 — the inclusion algebra:** for `E ≤ F` intermediate
fields of `L/K`, the algebra of `↥E` in `↥F` given by the
inclusion. This is a definition, not an instance: at this pin
no `Algebra ↥E ↥F` instance exists (see the header). -/
noncomputable def BSD_R41_algebra {E F : IntermediateField K L} (h : E ≤ F) :
    Algebra ↥E ↥F :=
  (IntermediateField.inclusion h).toRingHom.toAlgebra

/-- **R4-1 §0 — the inclusion algebra's map, on elements:** the
image of `x : ↥E` in `↥F`, coerced back to `L`, is `x` itself. -/
theorem BSD_R41_algebraMap_apply {E F : IntermediateField K L} (h : E ≤ F)
    (x : ↥E) :
    ((@algebraMap ↥E ↥F _ _ (BSD_R41_algebra h) x : ↥F) : L) = (x : L) :=
  rfl

/-- **R4-1 §0 — the `K`-tower equation for the inclusion
algebra:** the content of `IsScalarTower K ↥E ↥F` for
`BSD_R41_algebra`, exported as an equation (the pin's
`IsScalarTower` is `SMul`-keyed, so the instance itself is
rebuilt from this equation by `IsScalarTower.of_algebraMap_eq`
wherever it is consumed). -/
theorem BSD_R41_algebraMap_K {E F : IntermediateField K L} (h : E ≤ F)
    (x : K) :
    @algebraMap ↥E ↥F _ _ (BSD_R41_algebra h) (algebraMap K ↥E x)
      = algebraMap K ↥F x := by
  apply Subtype.ext
  show ((@algebraMap ↥E ↥F _ _ (BSD_R41_algebra h)
      (algebraMap K ↥E x) : ↥F) : L) = ((algebraMap K ↥F x : ↥F) : L)
  rw [BSD_R41_algebraMap_apply]
  rfl

/-- **R4-1 §0 — the `ℚ`-tower equation for the inclusion
algebra.** -/
theorem BSD_R41_algebraMap_ℚ {E F : IntermediateField K L} (h : E ≤ F)
    (x : ℚ) :
    @algebraMap ↥E ↥F _ _ (BSD_R41_algebra h) (algebraMap ℚ ↥E x)
      = algebraMap ℚ ↥F x := by
  apply Subtype.ext
  show ((@algebraMap ↥E ↥F _ _ (BSD_R41_algebra h)
      (algebraMap ℚ ↥E x) : ↥F) : L) = ((algebraMap ℚ ↥F x : ↥F) : L)
  rw [BSD_R41_algebraMap_apply]
  rfl

/-! ### §1. The chain of fixed fields, and `G₁ ⊲ G₀` -/

/-- **R4-1 §1 — fixed fields are antitone in the subgroup.** -/
theorem BSD_R41_fixedField_mono {H H₀ : Subgroup (L ≃ₐ[K] L)} (h : H ≤ H₀) :
    BSD_C2Gen_fixedField H₀ ≤ BSD_C2Gen_fixedField H := by
  intro y hy
  have hy' : ∀ τ : ↥H₀, τ • y = y := hy
  show ∀ τ : ↥H, τ • y = y
  intro τ
  exact hy' ⟨τ.1, h τ.2⟩

/-- **R4-1 §1 — the chain at the decomposition step:**
`L^{D} ≤ L^{G₀}` (fixed field of the decomposition group lies
below that of the inertia group). -/
theorem BSD_R41_chain_decomp :
    BSD_C2Gen_fixedField (BSD_C2_decompositionGroup 𝔓)
      ≤ BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0) :=
  BSD_R41_fixedField_mono
    (BSD_C2_ramificationGroup_le_decompositionGroup (K := K) 𝔓 0)

/-- **R4-1 §1 — the chain at the inertia step:**
`L^{G₀} ≤ L^{G₁}`. -/
theorem BSD_R41_chain_inertia :
    BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)
      ≤ BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1) :=
  BSD_R41_fixedField_mono
    (BSD_C2_ramificationGroup_antitone (K := K) 𝔓 (Nat.zero_le 1))

/-- **R4-1 §1 — the chain at the cyclic step:** for
`σ ∈ G₁`, `L^{G₁} ≤ L^{⟨σ⟩}`. -/
theorem BSD_R41_chain_zpowers {σ : L ≃ₐ[K] L}
    (hσ : σ ∈ BSD_C2_ramificationGroup (K := K) 𝔓 1) :
    BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1)
      ≤ BSD_C2Gen_fixedField (Subgroup.zpowers σ) :=
  BSD_R41_fixedField_mono (Subgroup.zpowers_le.mpr hσ)

/-- **R4-1 §1 — `G₁` is normal in `G₀`:** C2c §4 lands each
ramification group normal in the decomposition group `D`;
since `G₀ ≤ D`, the normality descends to `G₀`. -/
theorem BSD_R41_ramificationGroup_one_subgroupOf_zero_normal :
    ((BSD_C2_ramificationGroup (K := K) 𝔓 1).subgroupOf
      (BSD_C2_ramificationGroup (K := K) 𝔓 0)).Normal := by
  have hNormD := BSD_C2_ramificationGroup_subgroupOf_normal (K := K) 𝔓 1
  have hG0D : BSD_C2_ramificationGroup (K := K) 𝔓 0
      ≤ BSD_C2_decompositionGroup 𝔓 :=
    BSD_C2_ramificationGroup_le_decompositionGroup (K := K) 𝔓 0
  constructor
  intro n hn g
  -- `n : ↥G₀` with `(n : L ≃ₐ[K] L) ∈ G₁`; `g : ↥G₀`.
  -- Transport the conjugation into `↥D` and apply C2c §4 there.
  have hnD : (⟨(n : L ≃ₐ[K] L), hG0D n.2⟩ : ↥(BSD_C2_decompositionGroup 𝔓))
      ∈ (BSD_C2_ramificationGroup (K := K) 𝔓 1).subgroupOf
        (BSD_C2_decompositionGroup 𝔓) := hn
  have hconj := hNormD.conj_mem ⟨(n : L ≃ₐ[K] L), hG0D n.2⟩ hnD
    ⟨(g : L ≃ₐ[K] L), hG0D g.2⟩
  -- `hconj`, read back in the ambient group, is the goal.
  have hconj' : (g : L ≃ₐ[K] L) * (n : L ≃ₐ[K] L) * (g : L ≃ₐ[K] L)⁻¹
      ∈ BSD_C2_ramificationGroup (K := K) 𝔓 1 := hconj
  exact hconj'

/-! ### §2. The sub-pair Galois instances -/

/-- **R4-1 §2 — stability of the smaller fixed field:** if
`H ≤ H₀` and `H` is normal in `H₀`, then every element of
`H₀`, acting on `L`, preserves `fixedField H`. This is the
exact point where the normality hypothesis is spent. -/
theorem BSD_R41_fixedField_stable {H₀ H : Subgroup (L ≃ₐ[K] L)}
    (hle : H ≤ H₀) (hNorm : (H.subgroupOf H₀).Normal) :
    ∀ τ₀ : L ≃ₐ[K] L, τ₀ ∈ H₀ → ∀ z : L,
      z ∈ BSD_C2Gen_fixedField H → τ₀ z ∈ BSD_C2Gen_fixedField H := by
  intro τ₀ hτ₀ z hz
  have hz' : ∀ g : ↥H, g • z = z := hz
  show ∀ g : ↥H, g • (τ₀ z) = τ₀ z
  intro g
  show (g : L ≃ₐ[K] L) (τ₀ z) = τ₀ z
  have hconj : τ₀⁻¹ * (g : L ≃ₐ[K] L) * τ₀ ∈ H := by
    have key := hNorm.conj_mem ⟨(g : L ≃ₐ[K] L), hle g.2⟩
      (show (⟨(g : L ≃ₐ[K] L), hle g.2⟩ : ↥H₀) ∈ H.subgroupOf H₀ from g.2)
      ⟨τ₀⁻¹, inv_mem hτ₀⟩
    simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv,
        inv_inv] using key
  have hfix : (τ₀⁻¹ * (g : L ≃ₐ[K] L) * τ₀) z = z :=
    hz' ⟨τ₀⁻¹ * (g : L ≃ₐ[K] L) * τ₀, hconj⟩
  have h2 : τ₀ ((τ₀⁻¹ * (g : L ≃ₐ[K] L) * τ₀) z) = τ₀ z := congrArg τ₀ hfix
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply] at h2
  have h3 : τ₀ (τ₀⁻¹ ((g : L ≃ₐ[K] L) (τ₀ z))) = (g : L ≃ₐ[K] L) (τ₀ z) :=
    AlgEquiv.apply_symm_apply τ₀ _
  rwa [h3] at h2

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **R4-1 §2 — the general pair instance:** for `H ≤ H₀` with
`H` normal in `H₀`, the sub-extension
`fixedField H₀ ⊆ fixedField H` is Galois, for the inclusion
algebra `BSD_R41_algebra` (there is no ambient instance at
this pin — see the header). Proved by the direct Normal
argument: separability descends from `K ⊆ fixedField H`;
normality is checked on minpolynomials, whose roots over `L`
are carried back into `fixedField H` by the orbit description
of equal minpolynomials plus the stability lemma above. -/
theorem BSD_R41_isGalois_fixedField_pair {H₀ H : Subgroup (L ≃ₐ[K] L)}
    (hle : H ≤ H₀) (hNorm : (H.subgroupOf H₀).Normal) :
    @IsGalois ↥(BSD_C2Gen_fixedField H₀) _ ↥(BSD_C2Gen_fixedField H) _
      (BSD_R41_algebra (BSD_R41_fixedField_mono hle)) := by
  have hle' : BSD_C2Gen_fixedField H₀ ≤ BSD_C2Gen_fixedField H :=
    BSD_R41_fixedField_mono hle
  letI : Algebra ↥(BSD_C2Gen_fixedField H₀) ↥(BSD_C2Gen_fixedField H) :=
    BSD_R41_algebra hle'
  haveI : IsScalarTower K ↥(BSD_C2Gen_fixedField H₀) ↥(BSD_C2Gen_fixedField H) :=
    ⟨fun x y z => by
      simp_rw [Algebra.smul_def, RingHom.map_mul, mul_assoc]
      congr 1⟩
  haveI : IsScalarTower ↥(BSD_C2Gen_fixedField H₀) ↥(BSD_C2Gen_fixedField H) L :=
    ⟨fun x y z => by
      simp_rw [Algebra.smul_def, RingHom.map_mul, mul_assoc]
      congr 1⟩
  haveI : FiniteDimensional ↥(BSD_C2Gen_fixedField H₀) ↥(BSD_C2Gen_fixedField H) := by
    have hM : Module.Finite K ↥(BSD_C2Gen_fixedField H) := inferInstance
    show Module.Finite ↥(BSD_C2Gen_fixedField H₀) ↥(BSD_C2Gen_fixedField H)
    rw [Module.finite_def, Submodule.fg_def] at hM ⊢
    obtain ⟨S, hSfin, hSgen⟩ := hM
    refine ⟨S, hSfin, eq_top_iff.2 ?_⟩
    have hle := Submodule.span_le_restrictScalars K ↥(BSD_C2Gen_fixedField H₀)
      (S : Set ↥(BSD_C2Gen_fixedField H))
    rw [hSgen] at hle
    exact hle
  haveI : IsScalarTower ℚ ↥(BSD_C2Gen_fixedField H₀) ↥(BSD_C2Gen_fixedField H) :=
    ⟨fun x y z => by
      simp_rw [Algebra.smul_def, RingHom.map_mul, mul_assoc]
      congr 1⟩
  have hsep : Algebra.IsSeparable ↥(BSD_C2Gen_fixedField H₀)
      ↥(BSD_C2Gen_fixedField H) :=
    Algebra.isSeparable_tower_top_of_isSeparable K _ _
  have hstab := BSD_R41_fixedField_stable hle hNorm
  refine isGalois_iff.mpr ⟨hsep, ?_⟩
  rw [normal_iff]
  intro x
  have hxintK : IsIntegral K ((x : BSD_C2Gen_fixedField H) : L) :=
    isIntegral_of_noetherian (IsNoetherian.iff_fg.2 inferInstance) _
  have hxint₀ : IsIntegral ↥(BSD_C2Gen_fixedField H₀)
      ((x : BSD_C2Gen_fixedField H) : L) := hxintK.tower_top
  have hxint : IsIntegral ↥(BSD_C2Gen_fixedField H₀) x :=
    (isIntegral_algebraMap_iff).mp hxint₀
  refine ⟨hxint, ?_⟩
  have hp0 : (minpoly ↥(BSD_C2Gen_fixedField H₀) x) ≠ 0 :=
    minpoly.ne_zero hxint
  have haevalx : Polynomial.aeval ((x : BSD_C2Gen_fixedField H) : L)
      (minpoly ↥(BSD_C2Gen_fixedField H₀) x) = 0 := by
    have h2 : ((x : BSD_C2Gen_fixedField H) : L)
        = algebraMap (BSD_C2Gen_fixedField H) L x := rfl
    rw [h2, Polynomial.aeval_algebraMap_apply, minpoly.aeval]
    exact map_zero _
  have hpL : minpoly ↥(BSD_C2Gen_fixedField H₀)
      ((x : BSD_C2Gen_fixedField H) : L)
      = minpoly ↥(BSD_C2Gen_fixedField H₀) x := by
    apply Eq.symm
    apply minpoly.eq_of_irreducible_of_monic
    · exact minpoly.irreducible hxint
    · exact haevalx
    · exact minpoly.monic hxint
  have hsplitsL : ((minpoly ↥(BSD_C2Gen_fixedField H₀) x).map
      (algebraMap ↥(BSD_C2Gen_fixedField H₀) L)).Splits := by
    haveI : IsGalois ↥(BSD_C2Gen_fixedField H₀) L :=
      IsGalois.tower_top_intermediateField (BSD_C2Gen_fixedField H₀)
    have h := IsGalois.splits ↥(BSD_C2Gen_fixedField H₀)
      ((x : BSD_C2Gen_fixedField H) : L)
    exact hpL ▸ h
  have haevalroot : ∀ y : L,
      y ∈ ((minpoly ↥(BSD_C2Gen_fixedField H₀) x).map
        (algebraMap ↥(BSD_C2Gen_fixedField H₀) L)).roots →
      Polynomial.aeval y (minpoly ↥(BSD_C2Gen_fixedField H₀) x) = 0 := by
    intro y hy
    have hy0 : ((minpoly ↥(BSD_C2Gen_fixedField H₀) x).map
        (algebraMap ↥(BSD_C2Gen_fixedField H₀) L)) ≠ 0 :=
      Polynomial.map_ne_zero hp0
    have h : ((minpoly ↥(BSD_C2Gen_fixedField H₀) x).map
        (algebraMap ↥(BSD_C2Gen_fixedField H₀) L)).IsRoot y :=
      (Polynomial.mem_roots hy0).mp hy
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    exact h
  have hroot : ∀ y : L,
      y ∈ ((minpoly ↥(BSD_C2Gen_fixedField H₀) x).map
        (algebraMap ↥(BSD_C2Gen_fixedField H₀) L)).roots →
      y ∈ BSD_C2Gen_fixedField H := by
    intro y hy
    have hmin : minpoly ↥(BSD_C2Gen_fixedField H₀) y
        = minpoly ↥(BSD_C2Gen_fixedField H₀) x :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hxint)
        (haevalroot y hy) (minpoly.monic hxint)).symm
    have horbit : ((x : BSD_C2Gen_fixedField H) : L) ∈
        MulAction.orbit (L ≃ₐ[↥(BSD_C2Gen_fixedField H₀)] L) y :=
      (Normal.minpoly_eq_iff_mem_orbit L).mp (hpL.trans hmin.symm)
    obtain ⟨τ, hτ⟩ := MulAction.mem_orbit_iff.mp horbit
    have hτapply : τ y = ((x : BSD_C2Gen_fixedField H) : L) := hτ
    obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀ :
        ↥(IntermediateField.fixingSubgroup (BSD_C2Gen_fixedField H₀)),
        (IntermediateField.fixingSubgroupEquiv _) σ₀ = τ :=
      ⟨(IntermediateField.fixingSubgroupEquiv _).symm τ,
        MulEquiv.apply_symm_apply _ _⟩
    have hσ₀apply : ∀ z : L, (σ₀ : L ≃ₐ[K] L) z = τ z := fun z =>
      DFunLike.congr_fun hσ₀ z
    have hσ₀H₀ : (σ₀ : L ≃ₐ[K] L) ∈ H₀ := by
      have h : (σ₀ : L ≃ₐ[K] L) ∈ IntermediateField.fixingSubgroup
          (IntermediateField.fixedField H₀) := σ₀.2
      rwa [IntermediateField.fixingSubgroup_fixedField] at h
    have hy_eq : y = (σ₀ : L ≃ₐ[K] L)⁻¹ ((x : BSD_C2Gen_fixedField H) : L) := by
      have h1 : (σ₀ : L ≃ₐ[K] L) y = ((x : BSD_C2Gen_fixedField H) : L) := by
        rw [hσ₀apply]
        exact hτapply
      have h2 : (σ₀ : L ≃ₐ[K] L)⁻¹ ((σ₀ : L ≃ₐ[K] L) y)
          = (σ₀ : L ≃ₐ[K] L)⁻¹ ((x : BSD_C2Gen_fixedField H) : L) :=
        congrArg (fun w => (σ₀ : L ≃ₐ[K] L)⁻¹ w) h1
      have h3 : (σ₀ : L ≃ₐ[K] L)⁻¹ ((σ₀ : L ≃ₐ[K] L) y) = y :=
        AlgEquiv.symm_apply_apply _ _
      rwa [h3] at h2
    rw [hy_eq]
    exact hstab (σ₀ : L ≃ₐ[K] L)⁻¹ (inv_mem hσ₀H₀) _ x.2
  have hcardL : Multiset.card
      ((minpoly ↥(BSD_C2Gen_fixedField H₀) x).map
        (algebraMap ↥(BSD_C2Gen_fixedField H₀) L)).roots
      = (minpoly ↥(BSD_C2Gen_fixedField H₀) x).natDegree := by
    have h1 : ((minpoly ↥(BSD_C2Gen_fixedField H₀) x).map
          (algebraMap ↥(BSD_C2Gen_fixedField H₀) L)).Splits :=
      hsplitsL
    rwa [Polynomial.splits_iff_card_roots, Polynomial.natDegree_map] at h1
  have hnodup : ((minpoly ↥(BSD_C2Gen_fixedField H₀) x).map
      (algebraMap ↥(BSD_C2Gen_fixedField H₀) L)).roots.Nodup := by
    have hsepL : ((minpoly ↥(BSD_C2Gen_fixedField H₀) x).map
        (algebraMap ↥(BSD_C2Gen_fixedField H₀) L)).Separable :=
      (Polynomial.separable_map _).mpr (Algebra.isSeparable_iff.mp hsep x).2
    exact Polynomial.nodup_roots hsepL
  have hle1 : ((minpoly ↥(BSD_C2Gen_fixedField H₀) x).map
        (algebraMap ↥(BSD_C2Gen_fixedField H₀)
        ↥(BSD_C2Gen_fixedField H))).roots.map
        (algebraMap ↥(BSD_C2Gen_fixedField H) L)
      ≤ ((minpoly ↥(BSD_C2Gen_fixedField H₀) x).map
        (algebraMap ↥(BSD_C2Gen_fixedField H₀) L)).roots := by
    classical
    have hmap : ((minpoly ↥(BSD_C2Gen_fixedField H₀) x).map
          (algebraMap ↥(BSD_C2Gen_fixedField H₀)
          ↥(BSD_C2Gen_fixedField H))).map
          (algebraMap ↥(BSD_C2Gen_fixedField H) L)
        = (minpoly ↥(BSD_C2Gen_fixedField H₀) x).map
          (algebraMap ↥(BSD_C2Gen_fixedField H₀) L) := by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    rw [← hmap]
    exact Polynomial.map_roots_le_of_injective _
      (algebraMap ↥(BSD_C2Gen_fixedField H) L).injective
  have hle2 : ((minpoly ↥(BSD_C2Gen_fixedField H₀) x).map
        (algebraMap ↥(BSD_C2Gen_fixedField H₀) L)).roots
      ≤ ((minpoly ↥(BSD_C2Gen_fixedField H₀) x).map
        (algebraMap ↥(BSD_C2Gen_fixedField H₀)
        ↥(BSD_C2Gen_fixedField H))).roots.map
        (algebraMap ↥(BSD_C2Gen_fixedField H) L) := by
    classical
    rw [Multiset.le_iff_count]
    intro y
    by_cases hy : y ∈ ((minpoly ↥(BSD_C2Gen_fixedField H₀) x).map
      (algebraMap ↥(BSD_C2Gen_fixedField H₀) L)).roots
    · have hc1 : Multiset.count y
          ((minpoly ↥(BSD_C2Gen_fixedField H₀) x).map
            (algebraMap ↥(BSD_C2Gen_fixedField H₀) L)).roots ≤ 1 :=
        (Multiset.nodup_iff_count_le_one.mp hnodup) y
      have hmem : y ∈ ((minpoly ↥(BSD_C2Gen_fixedField H₀) x).map
          (algebraMap ↥(BSD_C2Gen_fixedField H₀)
          ↥(BSD_C2Gen_fixedField H))).roots.map
          (algebraMap ↥(BSD_C2Gen_fixedField H) L) := by
        rw [Multiset.mem_map]
        refine ⟨⟨y, hroot y hy⟩, ?_, rfl⟩
        rw [Polynomial.mem_roots (Polynomial.map_ne_zero hp0)]
        have h3 : algebraMap ↥(BSD_C2Gen_fixedField H) L
            (Polynomial.aeval (⟨y, hroot y hy⟩ : ↥(BSD_C2Gen_fixedField H))
              (minpoly ↥(BSD_C2Gen_fixedField H₀) x)) = 0 := by
          rw [← Polynomial.aeval_algebraMap_apply]
          exact haevalroot y hy
        have h4 : Polynomial.aeval (⟨y, hroot y hy⟩ : ↥(BSD_C2Gen_fixedField H))
            (minpoly ↥(BSD_C2Gen_fixedField H₀) x) = 0 := by
          apply (algebraMap ↥(BSD_C2Gen_fixedField H) L).injective
          rw [h3, map_zero]
        show ((minpoly ↥(BSD_C2Gen_fixedField H₀) x).map
          (algebraMap ↥(BSD_C2Gen_fixedField H₀)
          ↥(BSD_C2Gen_fixedField H))).eval
          (⟨y, hroot y hy⟩ : ↥(BSD_C2Gen_fixedField H)) = 0
        rw [Polynomial.eval_map, ← Polynomial.aeval_def]
        exact h4
      have hc2 : 1 ≤ Multiset.count y (((minpoly
          ↥(BSD_C2Gen_fixedField H₀) x).map (algebraMap
          ↥(BSD_C2Gen_fixedField H₀) ↥(BSD_C2Gen_fixedField H))).roots.map
          (algebraMap ↥(BSD_C2Gen_fixedField H) L)) :=
        Multiset.one_le_count_iff_mem.mpr hmem
      exact hc1.trans hc2
    · rw [Multiset.count_eq_zero_of_notMem hy]
      exact Nat.zero_le _
  have hcardeq : Multiset.card ((minpoly ↥(BSD_C2Gen_fixedField H₀) x).map
      (algebraMap ↥(BSD_C2Gen_fixedField H₀)
      ↥(BSD_C2Gen_fixedField H))).roots
      = (minpoly ↥(BSD_C2Gen_fixedField H₀) x).natDegree := by
    have heq : ((minpoly ↥(BSD_C2Gen_fixedField H₀) x).map
          (algebraMap ↥(BSD_C2Gen_fixedField H₀) L)).roots
        = ((minpoly ↥(BSD_C2Gen_fixedField H₀) x).map
          (algebraMap ↥(BSD_C2Gen_fixedField H₀)
          ↥(BSD_C2Gen_fixedField H))).roots.map
          (algebraMap ↥(BSD_C2Gen_fixedField H) L) := le_antisymm hle2 hle1
    rw [← hcardL, heq, Multiset.card_map]
  have hsplitsid : ((minpoly ↥(BSD_C2Gen_fixedField H₀) x).map
        (algebraMap ↥(BSD_C2Gen_fixedField H₀)
        ↥(BSD_C2Gen_fixedField H))).Splits := by
    rw [Polynomial.splits_iff_card_roots, Polynomial.natDegree_map]
    exact hcardeq
  exact hsplitsid

/-! ### §3. The two chain instances -/

/-- **R4-1 §3 — the inertia pair is Galois:** the sub-extension
`L^{G₀} ⊆ L^{G₁}` of the inertia chain is Galois (for the
inclusion algebra), from §2 and §1's `G₁ ⊲ G₀`. -/
theorem BSD_R41_isGalois_inertia_pair :
    @IsGalois ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) _
      ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1)) _
      (BSD_R41_algebra (BSD_R41_fixedField_mono
        (BSD_C2_ramificationGroup_antitone (K := K) 𝔓 (Nat.zero_le 1)))) :=
  BSD_R41_isGalois_fixedField_pair
    (BSD_C2_ramificationGroup_antitone (K := K) 𝔓 (Nat.zero_le 1))
    BSD_R41_ramificationGroup_one_subgroupOf_zero_normal

/-- **R4-1 §3 — centrality makes `⟨σ⟩` normal in `G₁`:** if
`σ ∈ G₁` commutes with every element of `G₁`, then the cyclic
subgroup it generates is normal in `G₁`. The conjugation is
computed on powers: `g σ^k g⁻¹ = σ^k` from `g σ = σ g` by
`Commute.zpow_right` — no division by the group order, so the
argument is characteristic-free (it is the wild case that
consumes it). -/
theorem BSD_R41_zpowers_subgroupOf_normal {σ : L ≃ₐ[K] L}
    (hσ : σ ∈ BSD_C2_ramificationGroup (K := K) 𝔓 1)
    (hσZ : ∀ τ ∈ BSD_C2_ramificationGroup (K := K) 𝔓 1, τ * σ = σ * τ) :
    ((Subgroup.zpowers σ).subgroupOf
      (BSD_C2_ramificationGroup (K := K) 𝔓 1)).Normal := by
  constructor
  intro n hn g
  have hn' : (n : L ≃ₐ[K] L) ∈ Subgroup.zpowers σ := hn
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hn'
  have hcomm : Commute (g : L ≃ₐ[K] L) (σ ^ k) :=
    Commute.zpow_right (hσZ (g : L ≃ₐ[K] L) g.2 :
      Commute (g : L ≃ₐ[K] L) σ) k
  have hconj : (g : L ≃ₐ[K] L) * (n : L ≃ₐ[K] L) * (g : L ≃ₐ[K] L)⁻¹
      = σ ^ k := by
    rw [← hk, hcomm.eq, mul_assoc, mul_inv_cancel, mul_one]
  show ((g * n * g⁻¹ :
      ↥(BSD_C2_ramificationGroup (K := K) 𝔓 1)) : L ≃ₐ[K] L)
    ∈ Subgroup.zpowers σ
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  exact Subgroup.mem_zpowers_iff.mpr ⟨k, hconj.symm⟩

/-- **R4-1 §3 — the wild pair is Galois:** for a central
`σ ∈ G₁`, the sub-extension `L^{G₁} ⊆ L^{⟨σ⟩}` — the top step
of the inertia chain, at the field `↥F` of the Route 4 step —
is Galois (for the inclusion algebra), from §2 and the
centrality normality above. Producing the central `σ` itself
is R4-3's content; here it is a hypothesis. -/
theorem BSD_R41_isGalois_wild_pair {σ : L ≃ₐ[K] L}
    (hσ : σ ∈ BSD_C2_ramificationGroup (K := K) 𝔓 1)
    (hσZ : ∀ τ ∈ BSD_C2_ramificationGroup (K := K) 𝔓 1, τ * σ = σ * τ) :
    @IsGalois ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1)) _
      ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)) _
      (BSD_R41_algebra (BSD_R41_fixedField_mono (Subgroup.zpowers_le.mpr hσ))) :=
  BSD_R41_isGalois_fixedField_pair (Subgroup.zpowers_le.mpr hσ)
    (BSD_R41_zpowers_subgroupOf_normal hσ hσZ)

end Towers.BSD
