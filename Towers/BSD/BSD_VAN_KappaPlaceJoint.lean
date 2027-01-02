import Towers.BSD.BSD_VAN_FiberTrans
import Towers.BSD.BSD_VAN_KappaPlace

/-!
# VAN continuation — B-3: the finite-level joint reduction

Scoped in `BUILD-COMPOSITION-RECORD-2027-01-01.md`
§9. Brick B-1b (`BSD_VAN_KappaPlace`) reduced
(κ-PLACE) to the transporter condition

  `∃ d ∈ BSD_decompGroup 𝔓₀, BSD_restrictHom N₀ d = 1
     ∧ d⁻¹ • 𝔓t = σ⁻¹ • 𝔓t`,

and brick B-2 (`BSD_VAN_FiberTrans`) proved the two
halves separately: each prime's transfer conditions
cut out a closed subset of `BSD_GK` (B-2b), and the
kernel `ker (BSD_restrictHom N₀)` is transitive on
the fiber over a prime of `N₀` (B-2c, by the §D.4
compactness pattern). What B-3 needs is the two at
once. This module proves the reduction of the joint
condition to its finite stages, in-tree:

* the joint condition at one element `x` — the
  stabilizer conditions at `𝔓₀` and the transporter
  conditions at `(𝔓t, σ⁻¹ • 𝔓t)` together with
  `BSD_restrictHom N₀ e = 1` — is closed
  (`BSD_kappa_joint_condition_closed`: an
  intersection of two B-2b sets);
* hence, by the same compactness pattern as B-2c,
  the transporter condition holds if and only if
  every finite stage is satisfiable
  (`BSD_kappaPlace_transporter_iff_finite_stages`);
* chained with B-1b, the socket's good-lift
  existence is equivalent to the finite-stage joint
  conditions (`BSD_exists_good_lift_iff_finite_stages`).

The finite-stage joint condition is a statement in
the finite groups `Gal(L/N₀)`: an element of the
decomposition subgroup at the pre-chosen prime's
contraction meeting the transporter coset at the
produced prime's contraction. It is FALSE for
general finite Galois actions (the `S₃` obstruction,
build record §4), and no landed brick proves it at
the produced configuration. That nonemptiness — a
two-prime joint prescription — is the exact
remaining content of B-3; this module is its
reduction, not its discharge.
-/

namespace Towers.BSD

open NumberField IntermediateField WeierstrassCurve Polynomial
open scoped Pointwise

noncomputable section

/-- **B-3, joint closedness at one element.** The
stabilizer conditions at `𝔓₀`, the transporter
conditions at `(𝔓t, 𝔓t')`, and the kernel condition
`BSD_restrictHom N₀ e = 1`, at a single element `x`,
cut out a closed subset of `BSD_GK`: it is the
intersection of the two B-2b closed sets for the
pairs `(𝔓₀, 𝔓₀)` and `(𝔓t, 𝔓t')`. -/
theorem BSD_kappa_joint_condition_closed
    (N₀ : IntermediateField BSD_K43 BSD_Kbar43)
    [FiniteDimensional BSD_K43 N₀] [IsGalois BSD_K43 N₀]
    (𝔓₀ 𝔓t 𝔓t' : Ideal BSD_IntClosureK) (x : BSD_IntClosureK) :
    IsClosed {e : BSD_GK | BSD_restrictHom N₀ e = 1 ∧
      (x ∈ 𝔓₀ → e • x ∈ 𝔓₀) ∧ (x ∈ 𝔓₀ → e⁻¹ • x ∈ 𝔓₀) ∧
      (x ∈ 𝔓t → e • x ∈ 𝔓t') ∧ (x ∈ 𝔓t' → e⁻¹ • x ∈ 𝔓t)} := by
  have hset : {e : BSD_GK | BSD_restrictHom N₀ e = 1 ∧
        (x ∈ 𝔓₀ → e • x ∈ 𝔓₀) ∧ (x ∈ 𝔓₀ → e⁻¹ • x ∈ 𝔓₀) ∧
        (x ∈ 𝔓t → e • x ∈ 𝔓t') ∧ (x ∈ 𝔓t' → e⁻¹ • x ∈ 𝔓t)}
      = {e : BSD_GK | BSD_restrictHom N₀ e = 1 ∧
          (x ∈ 𝔓₀ → e • x ∈ 𝔓₀) ∧ (x ∈ 𝔓₀ → e⁻¹ • x ∈ 𝔓₀)}
        ∩ {e : BSD_GK | BSD_restrictHom N₀ e = 1 ∧
          (x ∈ 𝔓t → e • x ∈ 𝔓t') ∧ (x ∈ 𝔓t' → e⁻¹ • x ∈ 𝔓t)} := by
    ext e
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
    tauto
  rw [hset]
  exact (BSD_smul_prime_condition_closed N₀ 𝔓₀ 𝔓₀ x).inter
    (BSD_smul_prime_condition_closed N₀ 𝔓t 𝔓t' x)

/-- **B-3, the transporter in inverse form.** The
B-1b transporter condition, with the transporter
element inverted: a decomposition-group element of
the kernel moving `𝔓t` itself (rather than its
inverse moving it) to `σ⁻¹ • 𝔓t`. -/
theorem BSD_transporter_inv_iff
    (N₀ : IntermediateField BSD_K43 BSD_Kbar43)
    [FiniteDimensional BSD_K43 N₀] [IsGalois BSD_K43 N₀]
    (σ : BSD_GK) (𝔓₀ 𝔓t : Ideal BSD_IntClosureK) :
    (∃ d ∈ BSD_decompGroup 𝔓₀, BSD_restrictHom N₀ d = 1 ∧
        d⁻¹ • 𝔓t = σ⁻¹ • 𝔓t) ↔
      ∃ e ∈ BSD_decompGroup 𝔓₀, BSD_restrictHom N₀ e = 1 ∧
        e • 𝔓t = σ⁻¹ • 𝔓t := by
  constructor
  · rintro ⟨d, hdD, hdN, hd⟩
    exact ⟨d⁻¹, inv_mem hdD,
      by rw [map_inv, hdN, inv_one], hd⟩
  · rintro ⟨e, heD, heN, he⟩
    exact ⟨e⁻¹, inv_mem heD,
      by rw [map_inv, heN, inv_one], by rwa [inv_inv]⟩

/-- **B-3 reduced to its finite stages.** The
transporter condition of B-1b (inverse form) holds
if and only if at every finite stage — every finite
set of elements of the integral closure — some
kernel element satisfies the stabilizer conditions
at `𝔓₀` and the transporter conditions at `𝔓t`
simultaneously. The forward direction is the same
element at every stage; the reverse is the §D.4
compactness pattern of B-2c, with the joint
closedness above in place of B-2b. -/
theorem BSD_kappaPlace_transporter_iff_finite_stages
    (N₀ : IntermediateField BSD_K43 BSD_Kbar43)
    [FiniteDimensional BSD_K43 N₀] [IsGalois BSD_K43 N₀]
    (σ : BSD_GK) (𝔓₀ 𝔓t : Ideal BSD_IntClosureK) :
    (∃ e ∈ BSD_decompGroup 𝔓₀, BSD_restrictHom N₀ e = 1 ∧
        e • 𝔓t = σ⁻¹ • 𝔓t) ↔
      ∀ s : Finset BSD_IntClosureK, ∃ e : BSD_GK,
        BSD_restrictHom N₀ e = 1 ∧
        (∀ x ∈ s, (x ∈ 𝔓₀ → e • x ∈ 𝔓₀) ∧
          (x ∈ 𝔓₀ → e⁻¹ • x ∈ 𝔓₀)) ∧
        (∀ x ∈ s, (x ∈ 𝔓t → e • x ∈ σ⁻¹ • 𝔓t) ∧
          (x ∈ σ⁻¹ • 𝔓t → e⁻¹ • x ∈ 𝔓t)) := by
  classical
  constructor
  · rintro ⟨e, heD, he1, heP⟩ s
    have hstab0 : e • 𝔓₀ = 𝔓₀ := by
      rw [BSD_decompGroup_eq_stabilizer,
        MulAction.mem_stabilizer_iff] at heD
      exact heD
    have hstab0' : e⁻¹ • 𝔓₀ = 𝔓₀ :=
      inv_smul_eq_iff.mpr hstab0.symm
    refine ⟨e, he1, fun x _ => ⟨?_, ?_⟩, fun x _ => ⟨?_, ?_⟩⟩
    · intro hx
      have h2 : e • x ∈ e • 𝔓₀ := by
        rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem,
          inv_smul_smul]
        exact hx
      rwa [hstab0] at h2
    · intro hx
      have h2 : e⁻¹ • x ∈ e⁻¹ • 𝔓₀ := by
        rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem,
          inv_inv, smul_inv_smul]
        exact hx
      rwa [hstab0'] at h2
    · intro hx
      have h2 : e • x ∈ e • 𝔓t := by
        rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem,
          inv_smul_smul]
        exact hx
      rwa [heP] at h2
    · intro hx
      rw [← heP] at hx
      have h2 : e⁻¹ • x ∈ e⁻¹ • (e • 𝔓t) := by
        rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem,
          inv_inv, smul_inv_smul]
        exact hx
      rwa [inv_smul_smul] at h2
  · intro hfin
    obtain ⟨e, he⟩ :=
      IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        (fun s : Finset BSD_IntClosureK => ⋂ x ∈ s,
          {e : BSD_GK | BSD_restrictHom N₀ e = 1 ∧
            (x ∈ 𝔓₀ → e • x ∈ 𝔓₀) ∧ (x ∈ 𝔓₀ → e⁻¹ • x ∈ 𝔓₀) ∧
            (x ∈ 𝔓t → e • x ∈ σ⁻¹ • 𝔓t) ∧
            (x ∈ σ⁻¹ • 𝔓t → e⁻¹ • x ∈ 𝔓t)})
        (by
          intro s₁ s₂
          exact ⟨s₁ ∪ s₂,
            fun σ hσ => Set.mem_iInter₂.mpr fun x hx =>
              Set.mem_iInter₂.mp hσ x (Finset.mem_union_left _ hx),
            fun σ hσ => Set.mem_iInter₂.mpr fun x hx =>
              Set.mem_iInter₂.mp hσ x
                (Finset.mem_union_right _ hx)⟩)
        (by
          intro s
          obtain ⟨e, he1, he0, het⟩ := hfin s
          exact ⟨e, Set.mem_iInter₂.mpr fun x hx =>
            ⟨he1, (he0 x hx).1, (he0 x hx).2,
              (het x hx).1, (het x hx).2⟩⟩)
        (fun s => (isClosed_biInter fun x _ =>
          BSD_kappa_joint_condition_closed N₀ 𝔓₀ 𝔓t
            (σ⁻¹ • 𝔓t) x).isCompact)
        (fun s => isClosed_biInter fun x _ =>
          BSD_kappa_joint_condition_closed N₀ 𝔓₀ 𝔓t
            (σ⁻¹ • 𝔓t) x)
    have hcond : ∀ x : BSD_IntClosureK,
        BSD_restrictHom N₀ e = 1 ∧
          (x ∈ 𝔓₀ → e • x ∈ 𝔓₀) ∧ (x ∈ 𝔓₀ → e⁻¹ • x ∈ 𝔓₀) ∧
          (x ∈ 𝔓t → e • x ∈ σ⁻¹ • 𝔓t) ∧
          (x ∈ σ⁻¹ • 𝔓t → e⁻¹ • x ∈ 𝔓t) :=
      fun x => Set.mem_iInter₂.mp (Set.mem_iInter.mp he {x}) x
        (Finset.mem_singleton_self x)
    have he1 : BSD_restrictHom N₀ e = 1 := (hcond 0).1
    have hstab0 : e • 𝔓₀ = 𝔓₀ := by
      ext z
      simp only [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
      constructor
      · intro hz
        have h2 := (hcond (e⁻¹ • z)).2.1 hz
        rwa [smul_inv_smul] at h2
      · intro hz
        exact (hcond z).2.2.1 hz
    have htrans : e • 𝔓t = σ⁻¹ • 𝔓t := by
      ext z
      simp only [Ideal.mem_pointwise_smul_iff_inv_smul_mem,
        inv_inv]
      constructor
      · intro hz
        have h3 := (hcond (e⁻¹ • z)).2.2.2.1 hz
        rw [smul_inv_smul] at h3
        rwa [Ideal.mem_pointwise_smul_iff_inv_smul_mem,
          inv_inv] at h3
      · intro hz
        have hz' : z ∈ σ⁻¹ • 𝔓t := by
          rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem,
            inv_inv]
          exact hz
        exact (hcond z).2.2.2.2 hz'
    refine ⟨e, ?_, he1, htrans⟩
    rw [BSD_decompGroup_eq_stabilizer,
      MulAction.mem_stabilizer_iff]
    exact hstab0

/-- **B-3, full reduction.** The (κ-PLACE) good-lift
existence of B-1b is equivalent to the finite-stage
joint conditions: at every finite stage, a kernel
element meeting the `𝔓₀`-stabilizer conditions and
the `𝔓t`-transporter conditions at once. This is
the exact form in which a two-prime joint
prescription theorem would discharge the socket. -/
theorem BSD_exists_good_lift_iff_finite_stages
    (N₀ : IntermediateField BSD_K43 BSD_Kbar43)
    [FiniteDimensional BSD_K43 N₀] [IsGalois BSD_K43 N₀]
    (σ : BSD_GK) (τ₀ : Gal(↥N₀/BSD_K43))
    (hσ : BSD_restrictHom N₀ σ = τ₀)
    (𝔓t 𝔓₀ : Ideal BSD_IntClosureK) :
    (∃ ρ : BSD_GK, BSD_restrictHom N₀ ρ = τ₀ ∧
        ρ ∈ BSD_decompGroup 𝔓t ∧
        ρ⁻¹ * σ ∈ BSD_decompGroup 𝔓₀) ↔
      ∀ s : Finset BSD_IntClosureK, ∃ e : BSD_GK,
        BSD_restrictHom N₀ e = 1 ∧
        (∀ x ∈ s, (x ∈ 𝔓₀ → e • x ∈ 𝔓₀) ∧
          (x ∈ 𝔓₀ → e⁻¹ • x ∈ 𝔓₀)) ∧
        (∀ x ∈ s, (x ∈ 𝔓t → e • x ∈ σ⁻¹ • 𝔓t) ∧
          (x ∈ σ⁻¹ • 𝔓t → e⁻¹ • x ∈ 𝔓t)) :=
  (BSD_exists_good_lift_iff_transporter N₀ σ τ₀ hσ 𝔓t 𝔓₀).trans
    ((BSD_transporter_inv_iff N₀ σ 𝔓₀ 𝔓t).trans
      (BSD_kappaPlace_transporter_iff_finite_stages
        N₀ σ 𝔓₀ 𝔓t))

end

end Towers.BSD
