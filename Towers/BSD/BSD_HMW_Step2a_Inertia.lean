import Towers.BSD.BSD_KolyvaginGrounding
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Ideal.Pointwise

/-!
# BSD_HMW_Step2a_Inertia — Phase B brick B1: inertia for the model

Piece L4-B1 (David's fire 2026-12-30 08:01 PST; inventory
`INVENTORY-4B.md` §(c) brick B1). The Step2a grounding carries
the action of `G_K = BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43` on
`BSD_IntClosureK` only as the family `BSD_intClosureEquiv` of
ring equivalences, and the decomposition group
`BSD_decompGroup 𝔓` built by hand as a stabilizer under
`Ideal.map`. This brick bundles the action and names inertia:

* `BSD_intClosureMulSemiringAction`: the bundled
  `MulSemiringAction G_K BSD_IntClosureK`, `σ • x =
  BSD_intClosureEquiv σ x`.
* `BSD_decompGroup_eq_stabilizer`: `BSD_decompGroup 𝔓` is
  Mathlib's `MulAction.stabilizer G_K 𝔓` for that action.
* `BSD_inertiaGroup 𝔓`: the inertia subgroup of the
  decomposition group, `(𝔓.inertia G_K).subgroupOf
  (BSD_decompGroup 𝔓)`, with `BSD_inertia_le_decompGroup`.
* The residue-action characterisation
  `BSD_mem_inertiaGroup_iff_quotient` (σ lies in inertia iff
  it acts trivially on `BSD_IntClosureK ⧸ 𝔓`) and its
  stabilizer-hom form `BSD_mem_inertiaGroup_iff_ker_stabilizerHom`
  via `Ideal.Quotient.ker_stabilizerHom`.
-/

namespace Towers.BSD

open scoped Pointwise

/-- `G_K`, the absolute Galois group of the model, as it is
    written in the grounding. -/
abbrev BSD_GK : Type := BSD_Kbar43 ≃ₐ[BSD_K43] BSD_Kbar43

-- ============================================================
-- §1. The bundled action of G_K on BSD_IntClosureK
-- ============================================================

/-- **Brick B1, part 1 — the bundled action.** The family
    `BSD_intClosureEquiv` of ring equivalences of
    `BSD_IntClosureK`, bundled as a `MulSemiringAction` of
    `G_K`. The smul laws are the landed equiv laws:
    `BSD_intClosureEquiv_toRingHom_one`,
    `BSD_intClosureEquiv_toRingHom_mul`, and the ring-equiv
    `map_zero`/`map_add`/`map_one`/`map_mul` laws. -/
noncomputable instance BSD_intClosureMulSemiringAction :
    MulSemiringAction BSD_GK BSD_IntClosureK where
  smul σ x := BSD_intClosureEquiv σ x
  one_smul x := by
    show BSD_intClosureEquiv 1 x = x
    exact Subtype.ext (AlgEquiv.one_apply x.1)
  mul_smul σ τ x := by
    show BSD_intClosureEquiv (σ * τ) x = BSD_intClosureEquiv σ (BSD_intClosureEquiv τ x)
    exact Subtype.ext (AlgEquiv.mul_apply σ τ x.1)
  smul_zero σ := map_zero (BSD_intClosureEquiv σ)
  smul_add σ x y := map_add (BSD_intClosureEquiv σ) x y
  smul_one σ := map_one (BSD_intClosureEquiv σ)
  smul_mul σ x y := map_mul (BSD_intClosureEquiv σ) x y

/-- The bundled action applies as `BSD_intClosureEquiv`. -/
theorem BSD_intClosure_smul_def (σ : BSD_GK) (x : BSD_IntClosureK) :
    σ • x = BSD_intClosureEquiv σ x :=
  rfl

/-- Mathlib's `MulSemiringAction.toRingHom` for the bundled
    action is the landed equiv's ring hom. -/
theorem BSD_mulSemiringAction_toRingHom (σ : BSD_GK) :
    MulSemiringAction.toRingHom BSD_GK BSD_IntClosureK σ =
      (BSD_intClosureEquiv σ).toRingHom := by
  ext x
  rfl

-- ============================================================
-- §2. The decomposition group is the stabilizer
-- ============================================================

/-- **Brick B1, part 2a — identification.** The hand-built
    decomposition group of the grounding is Mathlib's
    stabilizer of `𝔓` under the bundled action: both are
    `{σ | Ideal.map (BSD_intClosureEquiv σ).toRingHom 𝔓 = 𝔓}`,
    the pointwise action on ideals being `Ideal.map` of
    `MulSemiringAction.toRingHom`. -/
theorem BSD_decompGroup_eq_stabilizer (𝔓 : Ideal BSD_IntClosureK) :
    BSD_decompGroup 𝔓 = MulAction.stabilizer BSD_GK 𝔓 := by
  ext σ
  show (Ideal.map (BSD_intClosureEquiv σ).toRingHom 𝔓 = 𝔓) ↔ σ • 𝔓 = 𝔓
  rw [Ideal.pointwise_smul_def, BSD_mulSemiringAction_toRingHom]

-- ============================================================
-- §3. The inertia subgroup of the decomposition group
-- ============================================================

/-- **Brick B1, part 2b — the inertia subgroup.** The inertia
    subgroup of the decomposition group at `𝔓`: Mathlib's
    `Ideal.inertia G_K 𝔓` (the subgroup of `G_K` acting
    trivially modulo `𝔓`), restricted to `BSD_decompGroup 𝔓`.
    It lies in the decomposition group by
    `Ideal.inertia_le_stabilizer` and the identification of
    §2 (`BSD_inertia_le_decompGroup`). -/
noncomputable def BSD_inertiaGroup (𝔓 : Ideal BSD_IntClosureK) :
    Subgroup (BSD_decompGroup 𝔓) :=
  (𝔓.inertia BSD_GK).subgroupOf (BSD_decompGroup 𝔓)

/-- Inertia lies in the decomposition group, in `G_K`. -/
theorem BSD_inertia_le_decompGroup (𝔓 : Ideal BSD_IntClosureK) :
    𝔓.inertia BSD_GK ≤ BSD_decompGroup 𝔓 := by
  rw [BSD_decompGroup_eq_stabilizer]
  exact Ideal.inertia_le_stabilizer (M := BSD_GK) 𝔓

/-- Membership in the inertia subgroup, elementwise: `σ` in
    the decomposition group lies in `BSD_inertiaGroup 𝔓` iff
    every element of `BSD_IntClosureK` is moved by `σ` only
    inside `𝔓`. -/
theorem BSD_mem_inertiaGroup {𝔓 : Ideal BSD_IntClosureK}
    {σ : BSD_decompGroup 𝔓} :
    σ ∈ BSD_inertiaGroup 𝔓 ↔ ∀ x : BSD_IntClosureK, (σ : BSD_GK) • x - x ∈ 𝔓 := by
  rw [BSD_inertiaGroup, Subgroup.mem_subgroupOf, Ideal.mem_inertia]

/-- The inertia subgroup is equally Mathlib's `Ideal.inertia`
    of the decomposition group itself, acting on
    `BSD_IntClosureK` by the subgroup action (which is the
    `G_K`-action of the underlying element). -/
theorem BSD_inertiaGroup_eq_inertia_decompGroup (𝔓 : Ideal BSD_IntClosureK) :
    BSD_inertiaGroup 𝔓 = 𝔓.inertia (BSD_decompGroup 𝔓) := by
  ext σ
  rw [BSD_mem_inertiaGroup, Ideal.mem_inertia]
  refine forall_congr' fun x => ?_
  exact Iff.rfl

-- ============================================================
-- §4. The residue-action characterisation
-- ============================================================

/-- **Brick B1, part 3a — residue-action form.** `σ` in the
    decomposition group lies in inertia iff it acts trivially
    on the residue ring `BSD_IntClosureK ⧸ 𝔓`: for every `x`,
    the class of `σ • x` equals the class of `x`. -/
theorem BSD_mem_inertiaGroup_iff_quotient {𝔓 : Ideal BSD_IntClosureK}
    {σ : BSD_decompGroup 𝔓} :
    σ ∈ BSD_inertiaGroup 𝔓 ↔
      ∀ x : BSD_IntClosureK,
        Ideal.Quotient.mk 𝔓 ((σ : BSD_GK) • x) = Ideal.Quotient.mk 𝔓 x := by
  rw [BSD_mem_inertiaGroup]
  refine forall_congr' fun x => ?_
  rw [Ideal.Quotient.eq]

/-- The contracted prime of `𝔓` in `ℤ`, the base prime for
    the residue action. -/
noncomputable def BSD_contractedPrimeInt (𝔓 : Ideal BSD_IntClosureK) : Ideal ℤ :=
  𝔓.comap (algebraMap ℤ BSD_IntClosureK)

instance BSD_liesOver_contractedPrimeInt (𝔓 : Ideal BSD_IntClosureK) :
    𝔓.LiesOver (BSD_contractedPrimeInt 𝔓) :=
  ⟨rfl⟩

/-- **Brick B1, part 3b — stabilizer-hom form.** Under the
    identification of §2, `σ` lies in inertia iff its image in
    the stabilizer of `𝔓` lies in the kernel of Mathlib's
    residue action `Ideal.Quotient.stabilizerHom` — by
    `Ideal.Quotient.ker_stabilizerHom` that kernel is exactly
    the inertia subgroup of the stabilizer. -/
theorem BSD_mem_inertiaGroup_iff_ker_stabilizerHom {𝔓 : Ideal BSD_IntClosureK}
    {σ : BSD_decompGroup 𝔓} :
    σ ∈ BSD_inertiaGroup 𝔓 ↔
      (⟨(σ : BSD_GK), by
        rw [← BSD_decompGroup_eq_stabilizer]
        exact σ.2⟩ : MulAction.stabilizer BSD_GK 𝔓) ∈
        (Ideal.Quotient.stabilizerHom 𝔓 (BSD_contractedPrimeInt 𝔓) BSD_GK).ker := by
  rw [BSD_inertiaGroup, Subgroup.mem_subgroupOf,
    Ideal.Quotient.ker_stabilizerHom, ← Ideal.coe_mem_inertia]

end Towers.BSD
