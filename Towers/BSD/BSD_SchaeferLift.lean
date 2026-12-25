import Towers.BSD.BSD_SchaeferDecompRel
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.Galois.Infinite

/-!
# The (LIFT) existence layer

Statement sheet S-G2 (amended): the (⇒) direction of the
split criterion at a place `𝔮` of `ℚ̄` — if every element
of the relative decomposition group at `L` fixes
`√(ι₀ ã)`, then the class `a` has even valuation parity
at the contracted prime and a square unit part in
`κ(𝔮)`. The layer named (LIFT) in the S-G2 stop record
is the surjectivity at its heart: the decomposition
group of the absolute integral closure surjects, over
each finite Galois subextension `E/L`, onto the
decomposition group of the contracted prime in
`Gal(E/L)`.

This file proves that surjectivity in the model's form,
as `BSD_lift_decomp_Q`: given intermediate fields
`F ≤ E` of `ℚ̄`, a place `𝔮`, and a `ℚ`-automorphism
`τ` of `E` fixing `F` pointwise whose avatar action on
the `E`-part of the absolute integral closure preserves
the prime `𝔮.1`, the automorphism `τ` lifts to the
relative decomposition group at `F`. The two classical
halves are assembled from Mathlib at this pin: extension
of embeddings into an algebraically closed field across
an algebraic tower
(`IntermediateField.exists_algHom_of_splits'`, with the
finite-roots surjectivity argument), and transitivity
of a profinite Galois group on the primes above a fixed
contraction
(`Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite`,
with the Krull topology on the Galois group and the
discrete topology on the ring).

The remaining assembly of `BSD_resSq_of_splitsAt_Q`
from `BSD_lift_decomp_Q` — the quadratic stage: the
conjugation of `L(√ã)` over `L`, and the stability of
the contracted prime under it from the uniqueness of
the prime of the integral closure of `𝓞_L` in `L(√ã)`
above the contracted prime, in the two cases of odd
valuation parity and of a nonsquare unit part — is not
in this file. Model-internal. No finiteness / Sel² = 0
/ Ш[2] = 0 claim.
-/

namespace Towers.BSD

open IntermediateField

/-- The ring of integers of an intermediate field `F` of
    `ℚ̄`, as a subring of the absolute integral closure:
    the integral elements whose value lies in `F`. -/
def BSD_intClosureSub_Q (F : IntermediateField ℚ BSD_KbarQ) :
    Subring BSD_IntClosureQ where
  carrier := {x | x.1 ∈ F}
  mul_mem' := fun hx hy => F.mul_mem hx hy
  one_mem' := F.one_mem
  add_mem' := fun hx hy => F.add_mem hx hy
  zero_mem' := F.zero_mem
  neg_mem' := fun hx => F.neg_mem hx

/-- Membership in the integer subring of `F` is the
    value-in-`F` condition. -/
theorem BSD_mem_intClosureSub_Q {F : IntermediateField ℚ BSD_KbarQ}
    {x : BSD_IntClosureQ} :
    x ∈ BSD_intClosureSub_Q F ↔ x.1 ∈ F := Iff.rfl

/-- The action of the fixing subgroup of `F` on the
    absolute integral closure, as a monoid hom into ring
    equivalences: an element of the fixing subgroup acts
    through the absolute action `BSD_intClosureEquiv_Q`. -/
noncomputable def BSD_fixingActionHom_Q (F : IntermediateField ℚ BSD_KbarQ) :
    ↥F.fixingSubgroup →* (BSD_IntClosureQ ≃+* BSD_IntClosureQ) where
  toFun := fun σ => BSD_intClosureEquiv_Q σ.1
  map_one' := by
    ext x
    rfl
  map_mul' := fun σ τ => by
    ext x
    rfl

/-- The `↥F`-points of the absolute integral closure
    fixed by the fixing subgroup of an intermediate field
    `E ⊇ F` are detected at the level of `F`: this is the
    profinite transitivity of the relative Galois group
    on primes with a fixed contraction, in the model's
    form. Given two places of `ℚ̄` whose contractions to
    the integers of `F` agree, some element of the fixing
    subgroup of `F` carries the first prime to the
    second. Assembled from
    `Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite`
    applied to the integers of `F` inside the absolute
    integral closure, with the Krull topology on the
    Galois group and the discrete topology on the ring. -/
theorem BSD_exists_fixing_map_eq_of_contraction_eq_Q
    (F : IntermediateField ℚ BSD_KbarQ) (𝔮 𝔮' : BSD_PlaceQ)
    (h : ∀ x : BSD_IntClosureQ, x.1 ∈ F → (x ∈ 𝔮.1 ↔ x ∈ 𝔮'.1)) :
    ∃ σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ, σ ∈ F.fixingSubgroup ∧
      Ideal.map (BSD_intClosureEquiv_Q σ).toRingHom 𝔮.1 = 𝔮'.1 := by
  classical
  haveI : CompactSpace ↥F.fixingSubgroup :=
    isCompact_iff_compactSpace.mp
      (InfiniteGalois.fixingSubgroup_isClosed F).isCompact
  letI : TopologicalSpace BSD_IntClosureQ := ⊥
  letI : DiscreteTopology BSD_IntClosureQ := ⟨rfl⟩
  letI : MulSemiringAction ↥F.fixingSubgroup BSD_IntClosureQ :=
    MulSemiringAction.compHom BSD_IntClosureQ (BSD_fixingActionHom_Q F)
  have hsmul : ∀ (σ : ↥F.fixingSubgroup) (x : BSD_IntClosureQ),
      σ • x = BSD_intClosureEquiv_Q σ.1 x := fun σ x => rfl
  haveI hcomm : SMulCommClass ↥F.fixingSubgroup ↥(BSD_intClosureSub_Q F)
      BSD_IntClosureQ :=
    ⟨fun σ a b => by
      rw [Algebra.smul_def, Algebra.smul_def, hsmul, hsmul,
        map_mul]
      congr 1
      apply Subtype.ext
      exact (IntermediateField.mem_fixingSubgroup_iff F σ.1).mp σ.2 a.1.1 a.2⟩
  haveI hcont : ContinuousSMul ↥F.fixingSubgroup BSD_IntClosureQ := by
    rw [continuousSMul_iff_stabilizer_isOpen]
    intro b
    -- the open subgroup of elements fixing the finite field ℚ(b.1)
    set U : Subgroup ↥F.fixingSubgroup :=
      Subgroup.comap F.fixingSubgroup.subtype
        (IntermediateField.adjoin ℚ {b.1}).fixingSubgroup with hU
    have hUopen : IsOpen (U : Set ↥F.fixingSubgroup) := by
      have h1 : IsOpen ((IntermediateField.adjoin ℚ {b.1}).fixingSubgroup :
          Set (BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ)) :=
        IntermediateField.fixingSubgroup_isOpen _
      have h2 : Continuous fun σ : ↥F.fixingSubgroup =>
          (σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ) := continuous_subtype_val
      exact h1.preimage h2
    have hUle : U ≤ MulAction.stabilizer ↥F.fixingSubgroup b := by
      intro σ hσ
      rw [MulAction.mem_stabilizer_iff, hsmul]
      apply Subtype.ext
      have hσ' : σ.1 ∈ (IntermediateField.adjoin ℚ {b.1}).fixingSubgroup := hσ
      exact (IntermediateField.mem_fixingSubgroup_iff
        (IntermediateField.adjoin ℚ {b.1}) σ.1).mp hσ' b.1
        (IntermediateField.mem_adjoin_simple_self ℚ b.1)
    -- a subgroup containing an open subgroup is open
    have h1mem : (U : Set ↥F.fixingSubgroup) ⊆
        MulAction.stabilizer ↥F.fixingSubgroup b := hUle
    exact Subgroup.isOpen_of_mem_nhds _
      (mem_nhds_iff.mpr ⟨U, h1mem, hUopen, U.one_mem⟩)
  letI : Algebra.IsInvariant ↥(BSD_intClosureSub_Q F) BSD_IntClosureQ
      ↥F.fixingSubgroup :=
    ⟨fun b hb => by
      have hb1 : ∀ σ ∈ F.fixingSubgroup, σ b.1 = b.1 := by
        intro σ hσ
        have h2 := hb ⟨σ, hσ⟩
        exact congrArg Subtype.val h2
      have hbF : b.1 ∈ F := by
        have h3 : b.1 ∈ IntermediateField.fixedField F.fixingSubgroup := by
          rw [IntermediateField.mem_fixedField_iff]
          exact hb1
        rwa [InfiniteGalois.fixedField_fixingSubgroup] at h3
      exact ⟨⟨b, hbF⟩, Subtype.ext rfl⟩⟩
  have hunder : Ideal.under ↥(BSD_intClosureSub_Q F) 𝔮.1
      = Ideal.under ↥(BSD_intClosureSub_Q F) 𝔮'.1 := by
    ext x
    rw [Ideal.under, Ideal.mem_comap, Ideal.mem_comap]
    exact h x.1 x.2
  haveI := 𝔮.2.1
  haveI := 𝔮'.2.1
  obtain ⟨ρ, hρ⟩ := @Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    _ _ _ _ _ _ _ _ hcomm _ _ _ _ _ _ hcont _ 𝔮.1 𝔮'.1 _ _ hunder
  refine ⟨ρ.1, ρ.2, ?_⟩
  have hto : MulSemiringAction.toRingAut ↥F.fixingSubgroup BSD_IntClosureQ ρ
      = BSD_intClosureEquiv_Q ρ.1 := by
    ext x
    exact congrArg Subtype.val (hsmul ρ x)
  have h1 : Ideal.map (BSD_intClosureEquiv_Q ρ.1).toRingHom 𝔮.1
      = Ideal.comap (MulSemiringAction.toRingAut ↥F.fixingSubgroup
          BSD_IntClosureQ ρ).symm 𝔮.1 := by
    rw [hto]
    exact (Ideal.comap_symm _).symm
  have h2 : Ideal.comap (MulSemiringAction.toRingAut ↥F.fixingSubgroup
        BSD_IntClosureQ ρ).symm 𝔮.1 = 𝔮'.1 := by
    rw [← Ideal.pointwise_smul_eq_comap]
    exact hρ.symm
  exact h1.trans h2

/-- Extension of embeddings into the algebraic closure
    across an algebraic tower, in the model's form: a
    `ℚ`-embedding of an intermediate field `E ⊇ F` into
    `ℚ̄` that fixes `F` pointwise extends to a
    `ℚ`-endomorphism of `ℚ̄` fixing `F` pointwise.
    Assembled from
    `IntermediateField.exists_algHom_of_splits'`; the
    splitting hypothesis is automatic since the target
    is algebraically closed. -/
theorem BSD_exists_algHom_extending_Q (F E : IntermediateField ℚ BSD_KbarQ)
    (hFE : F ≤ E) (φ : ↥E →ₐ[ℚ] BSD_KbarQ)
    (hφ : ∀ a : ↥F, φ ⟨a.1, hFE a.2⟩ = a.1) :
    ∃ Ψ : BSD_KbarQ →ₐ[ℚ] BSD_KbarQ,
      (∀ a : ↥F, Ψ a.1 = a.1) ∧ ∀ x : ↥E, Ψ x.1 = φ x := by
  classical
  obtain ⟨Ψ, hΨ⟩ := IntermediateField.exists_algHom_of_splits' φ
    (fun (s : BSD_KbarQ) => ⟨
    (IsAlgebraic.tower_top ↥E
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) s)).isIntegral,
    IsAlgClosed.splits _⟩)
  have hext : ∀ x : ↥E, Ψ x.1 = φ x := by
    intro x
    have h2 := AlgHom.ext_iff.mp hΨ x
    exact h2
  have hfix : ∀ a : ↥F, Ψ a.1 = a.1 := by
    intro a
    calc Ψ a.1 = φ ⟨a.1, hFE a.2⟩ := hext ⟨a.1, hFE a.2⟩
      _ = a.1 := hφ a
  exact ⟨Ψ, hfix, hext⟩

/-- The extending endomorphism of the algebraic closure
    is an automorphism: an endomorphism of `ℚ̄` over
    `ℚ` permutes the finite root set of the minimal
    polynomial of each element, hence is surjective,
    and it is injective as a field homomorphism. -/
theorem BSD_algEquiv_extending_Q (F E : IntermediateField ℚ BSD_KbarQ)
    (hFE : F ≤ E) (φ : ↥E →ₐ[ℚ] BSD_KbarQ)
    (hφ : ∀ a : ↥F, φ ⟨a.1, hFE a.2⟩ = a.1) :
    ∃ σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ,
      (∀ a : ↥F, σ a.1 = a.1) ∧ ∀ x : ↥E, σ x.1 = φ x := by
  classical
  obtain ⟨Ψ, hfix, hext⟩ := BSD_exists_algHom_extending_Q F E hFE φ hφ
  have hinj : Function.Injective Ψ := Ψ.toRingHom.injective
  have hsurj : Function.Surjective Ψ := by
    intro x
    set p := minpoly ℚ x with hp
    set q := p.map (algebraMap ℚ BSD_KbarQ) with hq
    set S := q.roots.toFinset with hS
    have hxint : IsIntegral ℚ x :=
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral
    have hq0 : q ≠ 0 := ((minpoly.monic hxint).map _).ne_zero
    have hroot : ∀ y : BSD_KbarQ, q.IsRoot y
        ↔ (Polynomial.aeval y) p = 0 := by
      intro y
      show q.eval y = 0 ↔ _
      rw [hq, Polynomial.eval_map, ← Polynomial.aeval_def]
    have hxS : x ∈ S := by
      rw [hS, Multiset.mem_toFinset, Polynomial.mem_roots hq0, hroot]
      exact minpoly.aeval ℚ x
    have hmap : ∀ y ∈ S, Ψ y ∈ S := by
      intro y hy
      rw [hS, Multiset.mem_toFinset, Polynomial.mem_roots hq0, hroot] at hy
      rw [hS, Multiset.mem_toFinset, Polynomial.mem_roots hq0, hroot]
      rw [Polynomial.aeval_algHom_apply, hy, map_zero]
    have himg : Finset.image Ψ S = S :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hmap)
        (by rw [Finset.card_image_of_injective S hinj])
    have hximg : x ∈ Finset.image Ψ S := by
      rw [himg]
      exact hxS
    obtain ⟨y, -, hyx⟩ := Finset.mem_image.mp hximg
    exact ⟨y, hyx⟩
  exact ⟨AlgEquiv.ofBijective Ψ ⟨hinj, hsurj⟩, hfix, hext⟩

/-- A `ℚ`-automorphism of an intermediate field `E`
    preserves integrality over `ℤ`: a monic integral
    equation for `v` over `ℤ` maps, coefficientwise
    through `ℤ ⊆ ℚ`, to a monic equation over `ℚ` in
    `E`, is carried by `τ` inside `E`, and descends
    back to the same integral equation for `τ v`. -/
theorem BSD_isIntegral_algEquiv_apply_Q (E : IntermediateField ℚ BSD_KbarQ)
    (τ : ↥E ≃ₐ[ℚ] ↥E) (v : ↥E) (hv : IsIntegral ℤ v.1) :
    IsIntegral ℤ (τ v).1 := by
  classical
  obtain ⟨p, hpmonic, hp0⟩ := hv
  set p' := p.map (algebraMap ℤ ℚ) with hp'
  have h1 : (Polynomial.aeval v) p' = 0 := by
    apply Subtype.ext
    show E.val ((Polynomial.aeval v) p') = 0
    rw [← Polynomial.aeval_algHom_apply E.val v p']
    show (Polynomial.aeval v.1) p' = 0
    rw [hp', Polynomial.aeval_map_algebraMap ℚ v.1 p]
    exact hp0
  have h2 : (Polynomial.aeval (τ v)) p' = 0 := by
    have h3 : (Polynomial.aeval (τ.toAlgHom v)) p'
        = τ.toAlgHom ((Polynomial.aeval v) p') :=
      Polynomial.aeval_algHom_apply τ.toAlgHom v p'
    rw [h1, map_zero] at h3
    exact h3
  have h4 : (Polynomial.aeval (τ v).1) p = 0 := by
    have h5 : (Polynomial.aeval (τ v).1) p'
        = (Polynomial.aeval (τ v).1) p :=
      Polynomial.aeval_map_algebraMap ℚ (τ v).1 p
    rw [← h5]
    have h6 : (Polynomial.aeval (E.val (τ v))) p'
        = E.val ((Polynomial.aeval (τ v)) p') :=
      Polynomial.aeval_algHom_apply E.val (τ v) p'
    rw [h2, map_zero] at h6
    exact h6
  exact ⟨p, hpmonic, h4⟩

/-- The action of a `ℚ`-automorphism `τ` of an
    intermediate field `E` on the `E`-part of the
    absolute integral closure: the avatar of an
    integral element `x` with `x.1 ∈ E` is the integral
    element with value `τ x.1`. Well-defined by
    `BSD_isIntegral_algEquiv_apply_Q`. -/
noncomputable def BSD_intClosureAvatar_Q (E : IntermediateField ℚ BSD_KbarQ)
    (τ : ↥E ≃ₐ[ℚ] ↥E) (x : BSD_IntClosureQ) (hx : x.1 ∈ E) :
    BSD_IntClosureQ :=
  ⟨(τ ⟨x.1, hx⟩).1,
    BSD_isIntegral_algEquiv_apply_Q E τ ⟨x.1, hx⟩ x.2⟩

theorem BSD_intClosureAvatar_Q_val (E : IntermediateField ℚ BSD_KbarQ)
    (τ : ↥E ≃ₐ[ℚ] ↥E) (x : BSD_IntClosureQ) (hx : x.1 ∈ E) :
    (BSD_intClosureAvatar_Q E τ x hx).1 = (τ ⟨x.1, hx⟩).1 := rfl

/-- **(LIFT-gen)**: the general lifting statement for
    the absolute integral closure. Let `F ≤ E` be
    intermediate fields of `ℚ̄`, `𝔮` a place of `ℚ̄`,
    and `τ` a `ℚ`-automorphism of `E` fixing `F`
    pointwise whose avatar action on the `E`-part of
    the absolute integral closure preserves the prime
    `𝔮.1`. Then `τ` lifts to an element `σ` of the
    relative decomposition group
    `BSD_decompGroupRel_Q 𝔮 F` with `σ x.1 = (τ x).1`
    for every `x : ↥E`. Assembly: `τ` first extends to
    an automorphism `σ₀` of `ℚ̄` by
    `BSD_algEquiv_extending_Q`; the stability
    hypothesis says `𝔮` and `σ₀ 𝔮` have the same
    contraction to the integers of `E`; the profinite
    transitivity `BSD_exists_fixing_map_eq_of_contraction_eq_Q`
    at level `E` then supplies `ρ` fixing `E` pointwise
    with `ρ (σ₀ 𝔮) = 𝔮`, and `σ = ρ * σ₀` still
    restricts to `τ` on `E`. -/
theorem BSD_lift_decomp_Q (F E : IntermediateField ℚ BSD_KbarQ) (hFE : F ≤ E)
    (𝔮 : BSD_PlaceQ) (τ : ↥E ≃ₐ[ℚ] ↥E)
    (hτF : ∀ a : ↥F, τ ⟨a.1, hFE a.2⟩ = ⟨a.1, hFE a.2⟩)
    (hτstab : ∀ (x : BSD_IntClosureQ) (hx : x.1 ∈ E),
      BSD_intClosureAvatar_Q E τ x hx ∈ 𝔮.1 ↔ x ∈ 𝔮.1) :
    ∃ σ : BSD_KbarQ ≃ₐ[ℚ] BSD_KbarQ, σ ∈ BSD_decompGroupRel_Q 𝔮 F ∧
      ∀ x : ↥E, σ x.1 = (τ x).1 := by
  classical
  set φ : ↥E →ₐ[ℚ] BSD_KbarQ := E.val.comp τ.toAlgHom with hφdef
  have hφF : ∀ a : ↥F, φ ⟨a.1, hFE a.2⟩ = a.1 := by
    intro a
    show (τ ⟨a.1, hFE a.2⟩).1 = a.1
    rw [hτF]
  obtain ⟨σ₀, hσ₀F, hσ₀E⟩ := BSD_algEquiv_extending_Q F E hFE φ hφF
  have hσ₀E' : ∀ x : ↥E, σ₀ x.1 = (τ x).1 := hσ₀E
  -- stability for `τ⁻¹`, from stability for `τ`
  have hτstab' : ∀ (x : BSD_IntClosureQ) (hx : x.1 ∈ E),
      BSD_intClosureAvatar_Q E τ.symm x hx ∈ 𝔮.1 ↔ x ∈ 𝔮.1 := by
    intro x hx
    have hy : (BSD_intClosureAvatar_Q E τ.symm x hx).1 ∈ E := by
      rw [BSD_intClosureAvatar_Q_val]
      exact (τ.symm ⟨x.1, hx⟩).2
    have hcomp : BSD_intClosureAvatar_Q E τ
        (BSD_intClosureAvatar_Q E τ.symm x hx) hy = x := by
      apply Subtype.ext
      rw [BSD_intClosureAvatar_Q_val]
      have heta : (⟨(BSD_intClosureAvatar_Q E τ.symm x hx).1, hy⟩ : ↥E)
          = τ.symm ⟨x.1, hx⟩ := Subtype.ext rfl
      rw [heta, AlgEquiv.apply_symm_apply]
    have h := hτstab (BSD_intClosureAvatar_Q E τ.symm x hx) hy
    rw [hcomp] at h
    exact h.symm
  -- `𝔮` and `σ₀ 𝔮` have the same contraction to the integers of `E`
  have hcontr : ∀ x : BSD_IntClosureQ, x.1 ∈ E →
      (x ∈ (BSD_mapPlace_Q σ₀ 𝔮).1 ↔ x ∈ 𝔮.1) := by
    intro x hx
    have hmem : x ∈ (BSD_mapPlace_Q σ₀ 𝔮).1
        ↔ (BSD_intClosureEquiv_Q σ₀).symm x ∈ 𝔮.1 :=
      Ideal.symm_apply_mem_of_equiv_iff.symm
    rw [hmem]
    have hval : (BSD_intClosureEquiv_Q σ₀).symm x
        = BSD_intClosureAvatar_Q E τ.symm x hx := by
      apply Subtype.ext
      show σ₀.symm x.1 = (τ.symm ⟨x.1, hx⟩).1
      have h1 : σ₀ ((τ.symm ⟨x.1, hx⟩).1) = x.1 := by
        rw [hσ₀E', AlgEquiv.apply_symm_apply]
      exact AlgEquiv.injective σ₀ (by
        rw [AlgEquiv.apply_symm_apply]; exact h1.symm)
    rw [hval]
    exact hτstab' x hx
  obtain ⟨ρ, hρE, hρmap⟩ :=
    BSD_exists_fixing_map_eq_of_contraction_eq_Q E (BSD_mapPlace_Q σ₀ 𝔮) 𝔮
      hcontr
  refine ⟨ρ * σ₀, ?_, ?_⟩
  · rw [BSD_mem_decompGroupRel_Q]
    constructor
    · show Ideal.map (BSD_intClosureEquiv_Q (ρ * σ₀)).toRingHom 𝔮.1 = 𝔮.1
      rw [BSD_intClosureEquiv_Q_toRingHom_mul, ← Ideal.map_map]
      exact hρmap
    · intro x hx
      show ρ (σ₀ x) = x
      rw [hσ₀F ⟨x, hx⟩]
      exact (IntermediateField.mem_fixingSubgroup_iff E ρ).mp hρE x (hFE hx)
  · intro x
    show ρ (σ₀ x.1) = (τ x).1
    rw [hσ₀E']
    exact (IntermediateField.mem_fixingSubgroup_iff E ρ).mp hρE (τ x).1 (τ x).2

end Towers.BSD
