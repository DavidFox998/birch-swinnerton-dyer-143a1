import Mathlib
import Towers.BSD.BSD_HMW_BC_R44
import Towers.BSD.BSD_HMW_BC_TAIL3
import Towers.BSD.BSD_HMW_BC_GX5

/-! # BSD_HMW_BC_R45 — Route 4, brick R4-5 of 5: the chain instantiation

The last brick of the Route 4 repair (TAIL5-REPAIR-SCOPING-2026-12-16.md,
§5; RULING-ROUTE4-2026-12-16.md). R4-4 landed its chain theorems over
variable intermediate fields, with the instantiation at the inertia
chain named as this brick's job. Here they are instantiated at the
actual chain

```
E₀ = L^{G₀} ⊆ E₁ = L^{G₁} ⊆ E₂ = L^{⟨σ⟩} = ↥F ⊆ L,
```

`σ ∈ G₁` the central order-`p` element (supplied by R4-3 to the
consumer; here it is a hypothesis, the TAIL-3/TAIL-4 pattern), and the
leg evaluations are discharged from the landed bricks:

* top leg `(↥F, L)`: TAIL-4's (4a) — `v_𝔓(diff) = (p − 1) · i(σ)`;
* wild leg `(E₁, ↥F)`: carried as the induction hypothesis `hIH`
  (the re-fire's recursion at the Galois pair `(E₁, ↥F)`, R4-1);
* tame leg `(E₀, E₁)`: evaluated here (§2) to `e_t − 1` — C3 at the
  Galois sub-pair (R4-1's inertia pair), the sub-pair filtration
  collapsing at `i = 1` because `G₁(𝔓₁)` is a `p`-group (TAIL-2 at
  the sub-pair) whose order divides `e_t` while `p ∤ e_t` (R4-2);
* bottom leg `(K, E₀)`: GX-5's (α) — `v_{𝔓₀}(diff) = 0`.

The deliverables, in the forms the TAIL-5 re-fire consumes:

* `BSD_R45_different_factorization_chain`: the telescope identity
  at the chain;
* `BSD_R45_factorization_span_chain`: the `s`-split at the chain,
  `s = v_𝔓(e_t) + v_𝔓(p) + p · s_F`;
* `BSD_R45_ramificationIdx_eq`: `e = p · e_F · e_t`;
* `BSD_R45_step`: the step inequality — the bound at `(K, L)`
  from the bound at `(E₁, ↥F)`, closed by TAIL-3's jump estimate
  with slack `v_𝔓(e_t) ≥ 0` (the repair scoping's telescope).

`BSD_TAIL_bound` / `BSD_TAIL_inequality` do NOT land here; they land
verbatim at the TAIL-5 re-fire. No (TAIL)/(c)-level claim rides this
module: R4-5 of 5, the Route 4 repair complete on landing.

PIN: build-head tree, Lean / Mathlib **v4.12.0**.

## Caveats carried forward (printed, not absorbed)

* The instance-binder caveat from L1/T4/B4 stands: L3 still owes
  the A3-basis localised algebra package. The sub-pair packages
  here are supplied locally (R4-1's inclusion algebra installed
  by hand; the `NumberField` instances of the three fixed fields
  carried as binders, the TAIL-3 §3 / R4-2 pattern). No statement
  depends on the owed package.
* Disclosure (C3 precedent): A2's ring-of-integers plumbing
  theorems and `Ideal.Quotient.field` are installed as local
  instances of this file only, so the sub-pair packages over the
  fixed fields synthesise.
* Budget `set_option` lines: five pairs, before §§1, 2, 3,
  4, 6 (§5 none); they raise only elaboration budgets.
PORT NOTE (Route 1 S13, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim
except the pin's renamed-definition name forms in (1)–(2)
(same content, TAIL4/C2d precedent). Repairs: (1)
`Ideal.ramificationIdx (algebraMap R S) p P` ->
`Ideal.ramificationIdx' p P` (8 sites, statements included)
and `Ideal.IsDedekindDomain.ramificationIdx_ne_zero` ->
`Ideal.IsDedekindDomain.ramificationIdx'_ne_zero` (2 sites);
(2) sub-pair sites `Ideal.ramificationIdx
(BSD_R42_ringOfIntegersMap h) p P` -> `@Ideal.ramificationIdx'
_ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _
(BSD_R41_algebra h)) p P` (29 sites, statements included) —
the pin's `ramificationIdx'` under the ring-of-integers
algebra of R4-1's inclusion algebra; (3) §2's `hcard0`: the
v4.12 `rwa [← hmap] at h` (rewriting the explicit map inside
`ramificationIdx`) is discharged by `exact h` — at the pin
the map sits inside the instance and `h` is definitionally
the goal under the proof's `letI`; (4) §6's two sub-pair
`ramificationIdx'_ne_zero` applications (`het0`, `heF0`)
are proved in tactic mode: the inclusion algebra installed
by a type-annotated `letI` (§2's own pattern), the lemma
applied by `refine` with `(p := …) (P := …)` pinned, and
the `map_le_iff_le_comap` goal discharged by R4-2 §4's
`hmap` step before `BSD_R42_comap_ringOfIntegersMap`.
Original header above carried verbatim.
-/

open scoped NumberField nonZeroDivisors Pointwise Classical

namespace Towers.BSD

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L] [IsGalois K L]
variable {𝔭 : Ideal (𝓞 K)} [𝔭.IsMaximal] {𝔓 : Ideal (𝓞 L)} [𝔓.IsPrime]

-- Disclosure (C3 precedent): at this pin `Ideal.Quotient.field`
-- is not a global instance; installed here as a local instance only.
attribute [local instance] Ideal.Quotient.field

-- Disclosure (A2/B4/C1 precedent): A2's ring-of-integers
-- plumbing theorems, installed as local instances of this
-- file only, so that the AKLB packages over intermediate
-- fields synthesise.
attribute [local instance] BSD_A2_isScalarTower_ringOfIntegers
attribute [local instance] BSD_A2_noZeroSMulDivisors_ringOfIntegers
attribute [local instance] BSD_A2_isIntegralClosure_ringOfIntegers

/-! ### §1. The residue characteristic at a sub-pair prime -/

/- **R4-5 §1 — residue-characteristic transport:** for an
intermediate field `F`, the residue characteristic at the prime
of `𝓞 ↥F` below `𝔓` equals the residue characteristic at `𝔓`
itself. Both are read off the same natural casts: `(x : 𝓞 ↥F)`
lies in the comap prime iff its image `(x : 𝓞 L)` lies in `𝔓`,
so the two residue rings have the same `CharP`.
(Plain block comment: at this pin a doc comment cannot precede
`set_option … in` — the GX-1 pattern.) -/
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
theorem BSD_R45_ringChar_comap {F : IntermediateField K L}
    [NumberField ↥F] (h𝔓0 : 𝔓 ≠ ⊥) :
    ringChar (𝓞 ↥F ⧸ 𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L)))
      = ringChar (𝓞 L ⧸ 𝔓) := by
  classical
  have hchar : CharP (𝓞 ↥F ⧸ 𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L)))
      (ringChar (𝓞 L ⧸ 𝔓)) := by
    rw [charP_iff]
    intro x
    calc ((x : 𝓞 ↥F ⧸ 𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))) = 0)
        ↔ (x : 𝓞 ↥F) ∈ 𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L)) :=
          Ideal.Quotient.eq_zero_iff_mem
      _ ↔ algebraMap (𝓞 ↥F) (𝓞 L) (x : 𝓞 ↥F) ∈ 𝔓 := Ideal.mem_comap
      _ ↔ (x : 𝓞 L) ∈ 𝔓 := by rw [map_natCast]
      _ ↔ ((x : 𝓞 L ⧸ 𝔓) = 0) := Ideal.Quotient.eq_zero_iff_mem.symm
      _ ↔ ringChar (𝓞 L ⧸ 𝔓) ∣ x :=
          CharP.cast_eq_zero_iff (𝓞 L ⧸ 𝔓) (ringChar (𝓞 L ⧸ 𝔓)) x
  exact CharP.eq _ (ringChar.charP _) hchar

/-! ### §2. The tame leg: `v_{𝔓₁}(diff_{E₁/E₀}) = e_t − 1` -/

/- **R4-5 §2 — the tame leg evaluated.** At the Galois sub-pair
`(E₀, E₁) = (L^{G₀}, L^{G₁})` (R4-1's inertia pair), C3's Hilbert
formula collapses at `N = 1`: the sub-pair's wild inertia
`G₁(𝔓₁)` is trivial, because it is a `p`-group (TAIL-2 at the
sub-pair, the residue characteristic transported by §1) whose
cardinal divides `|G₀(𝔓₁)| = e_t` (Lagrange), while `p ∤ e_t`
(R4-2's `BSD_R42_not_dvd_ramificationIdx_tame_leg`, consuming
the uniformiser `π`). The surviving `i = 0` term is
`|G₀(𝔓₁)| − 1 = e_t − 1` by (L7) at the sub-pair.
(Plain block comment: a doc comment cannot precede
`set_option … in` at this pin.) -/
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
theorem BSD_R45_tame_leg_factorization
    [NumberField ↥(BSD_C2Gen_fixedField
      (BSD_C2_ramificationGroup (K := K) 𝔓 0))]
    [NumberField ↥(BSD_C2Gen_fixedField
      (BSD_C2_ramificationGroup (K := K) 𝔓 1))]
    (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    {π : 𝓞 L} (hπ : factorization (Ideal.span {π}) 𝔓 = 1) :
    factorization (BSD_R44_differentIdeal_subPair
        BSD_R41_chain_inertia)
      (𝔓.comap (algebraMap
        (𝓞 ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L)))
    = @Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra BSD_R41_chain_inertia)) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))) - 1 := by
  classical
  have h𝔓₀0 : 𝔓.comap (algebraMap
      (𝓞 ↥(BSD_C2Gen_fixedField
        (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L)) ≠ ⊥ :=
    BSD_TAIL4_comap_ne_bot h𝔓0
  have h𝔓₁0 : 𝔓.comap (algebraMap
      (𝓞 ↥(BSD_C2Gen_fixedField
        (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L)) ≠ ⊥ :=
    BSD_TAIL4_comap_ne_bot h𝔓0
  haveI : (𝔓.comap (algebraMap
      (𝓞 ↥(BSD_C2Gen_fixedField
        (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))).IsPrime :=
    Ideal.IsPrime.comap _
  haveI : (𝔓.comap (algebraMap
      (𝓞 ↥(BSD_C2Gen_fixedField
        (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))).IsPrime :=
    Ideal.IsPrime.comap _
  haveI : (𝔓.comap (algebraMap
      (𝓞 ↥(BSD_C2Gen_fixedField
        (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))).IsMaximal :=
    (inferInstance : (𝔓.comap (algebraMap
      (𝓞 ↥(BSD_C2Gen_fixedField
        (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
      (𝓞 L))).IsPrime).isMaximal h𝔓₀0
  letI : Algebra
      ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))
      ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1)) :=
    BSD_R41_algebra BSD_R41_chain_inertia
  haveI : IsScalarTower ℚ
      ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))
      ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1)) :=
    IsScalarTower.of_algebraMap_eq
      (BSD_R41_algebraMap_ℚ BSD_R41_chain_inertia)
  haveI : FiniteDimensional
      ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))
      ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1)) :=
    FiniteDimensional.of_injective
      ({ toFun := fun x => (x : L),
         map_add' := fun x y => rfl,
         map_smul' := fun r x => rfl } :
        ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))
          →ₗ[↥(BSD_C2Gen_fixedField
              (BSD_C2_ramificationGroup (K := K) 𝔓 0))] L)
      (fun x y hxy => Subtype.ext hxy)
  haveI : IsGalois
      ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))
      ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1)) :=
    BSD_R41_isGalois_inertia_pair
  -- The sub-pair ring map is the algebra map (R4-4 §2's pattern).
  have hmap : BSD_R42_ringOfIntegersMap BSD_R41_chain_inertia
      = algebraMap
          (𝓞 ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
          (𝓞 ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 1))) := by
    ext x
    have h1 : ((BSD_R42_ringOfIntegersMap BSD_R41_chain_inertia x :
        ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 1))) : L)
        = ((x : ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 0))) : L) := rfl
    have h2 : ((algebraMap
          (𝓞 ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
          (𝓞 ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 1))) x :
        ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 1))) : L)
        = ((algebraMap
            ↥(BSD_C2Gen_fixedField
              (BSD_C2_ramificationGroup (K := K) 𝔓 0))
            ↥(BSD_C2Gen_fixedField
              (BSD_C2_ramificationGroup (K := K) 𝔓 1))
            (x : ↥(BSD_C2Gen_fixedField
              (BSD_C2_ramificationGroup (K := K) 𝔓 0))) :
          ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 1))) : L) := rfl
    rw [h1, h2, BSD_R41_algebraMap_apply]
  -- The prime of `𝓞 ↥E₁` below `𝔓`, comapped to `𝓞 ↥E₀`, is `𝔓₀`.
  have hcomap : (𝔓.comap (algebraMap
        (𝓞 ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))).comap
        (algebraMap
          (𝓞 ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
          (𝓞 ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 1))))
      = 𝔓.comap (algebraMap
          (𝓞 ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L)) := by
    rw [← hmap]
    exact BSD_R42_comap_ringOfIntegersMap BSD_R41_chain_inertia
  -- (L7) at the sub-pair: `|G₀(𝔓₁)| = e_t`.
  have hcard0 : Nat.card ↥(BSD_C2_ramificationGroup
        (K := ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
        (𝔓.comap (algebraMap
          (𝓞 ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))) 0)
      = @Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra BSD_R41_chain_inertia)) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))) := by
    have h := BSD_C2_card_ramificationGroup_zero
      (K := ↥(BSD_C2Gen_fixedField
        (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
      (L := ↥(BSD_C2Gen_fixedField
        (BSD_C2_ramificationGroup (K := K) 𝔓 1)))
      h𝔓₀0 h𝔓₁0 hcomap
    exact h
  -- TAIL-2 at the sub-pair, characteristic transported by §1.
  obtain ⟨a, ha⟩ := BSD_TAIL2_card_eq_pow
    (K := ↥(BSD_C2Gen_fixedField
      (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
    (L := ↥(BSD_C2Gen_fixedField
      (BSD_C2_ramificationGroup (K := K) 𝔓 1)))
    h𝔓₀0 h𝔓₁0 hcomap
  rw [BSD_R45_ringChar_comap h𝔓0] at ha
  -- The sub-pair wild inertia is trivial.
  have hG1 : BSD_C2_ramificationGroup
        (K := ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
        (𝔓.comap (algebraMap
          (𝓞 ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))) 1
      = ⊥ := by
    have hdvd : Nat.card ↥(BSD_C2_ramificationGroup
          (K := ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
          (𝔓.comap (algebraMap
            (𝓞 ↥(BSD_C2Gen_fixedField
              (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))) 1)
        ∣ Nat.card ↥(BSD_C2_ramificationGroup
          (K := ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
          (𝔓.comap (algebraMap
            (𝓞 ↥(BSD_C2Gen_fixedField
              (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))) 0) :=
      Subgroup.card_dvd_of_le
        (BSD_C2_ramificationGroup_antitone
          (K := ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
          (𝔓.comap (algebraMap
            (𝓞 ↥(BSD_C2Gen_fixedField
              (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L)))
          (Nat.zero_le 1))
    rw [ha, hcard0] at hdvd
    have ha0 : a = 0 := by
      by_contra hane
      exact BSD_R42_not_dvd_ramificationIdx_tame_leg hπ h𝔓0
        ((dvd_pow_self _ hane).trans hdvd)
    rw [ha0, pow_zero] at ha
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro x hx
    haveI : Fintype ↥(BSD_C2_ramificationGroup
        (K := ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
        (𝔓.comap (algebraMap
          (𝓞 ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))) 1) :=
      Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card] at ha
    obtain ⟨u, hu⟩ := Fintype.card_eq_one_iff.mp ha
    have e1 := hu ⟨x, hx⟩
    have e2 := hu ⟨1, one_mem _⟩
    exact Subtype.ext_iff.mp (e1.trans e2.symm)
  -- C3 at the sub-pair, collapsed at `N = 1`.
  have hC3 := BSD_C3_hilbert_different_formula
    (K := ↥(BSD_C2Gen_fixedField
      (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
    (L := ↥(BSD_C2Gen_fixedField
      (BSD_C2_ramificationGroup (K := K) 𝔓 1)))
    h𝔓₀0 h𝔓₁0 hcomap (N := 1) hG1
  rw [Finset.sum_range_one, hcard0] at hC3
  exact hC3

/-! ### §3. The telescope identity at the chain -/

/- **R4-5 §3 — the telescope identity at the inertia chain:**
R4-4's four-term expansion instantiated at
`E₀ = L^{G₀}`, `E₁ = L^{G₁}`, `E₂ = ↥F`, with the top leg
evaluated by TAIL-4's (4a), the tame leg by §2, the bottom
leg by GX-5's (α), and the top coefficient by TAIL-3:
`v_𝔓(diff_{L/K}) = (p − 1) · i(σ) + p · v_{𝔓₂}(diff_{E₂/E₁})
+ p · e_F · (e_t − 1)`. The wild leg's different factor is
left unevaluated — it is the induction hypothesis's term.
(Plain block comment: a doc comment cannot precede
`set_option … in` at this pin.) -/
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
theorem BSD_R45_different_factorization_chain
    [NumberField ↥(BSD_C2Gen_fixedField
      (BSD_C2_ramificationGroup (K := K) 𝔓 0))]
    [NumberField ↥(BSD_C2Gen_fixedField
      (BSD_C2_ramificationGroup (K := K) 𝔓 1))]
    {σ : L ≃ₐ[K] L}
    [NumberField ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))]
    (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    (hσ : σ ∈ BSD_C2_ramificationGroup (K := K) 𝔓 1)
    (hσord : orderOf σ = ringChar (𝓞 L ⧸ 𝔓))
    {π : 𝓞 L} (hπ : factorization (Ideal.span {π}) 𝔓 = 1) :
    factorization (differentIdeal (𝓞 K) (𝓞 L)) 𝔓
      = (ringChar (𝓞 L ⧸ 𝔓) - 1)
          * factorization
              (Ideal.span {BSD_C2_restrictRingEquiv σ π - π}) 𝔓
        + ringChar (𝓞 L ⧸ 𝔓)
          * factorization (BSD_R44_differentIdeal_subPair
              (BSD_R41_chain_zpowers hσ))
              (𝔓.comap (algebraMap
                (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
                (𝓞 L)))
        + ringChar (𝓞 L ⧸ 𝔓)
          * @Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra (BSD_R41_chain_zpowers hσ))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L)))
          * (@Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra BSD_R41_chain_inertia)) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L)))
            - 1) := by
  classical
  have h𝔓₂0 : 𝔓.comap (algebraMap
      (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L))
      ≠ ⊥ :=
    BSD_TAIL4_comap_ne_bot h𝔓0
  have he₂ : Ideal.ramificationIdx' (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L))) 𝔓
      = ringChar (𝓞 L ⧸ 𝔓) :=
    BSD_TAIL3_ramificationIdx_fixedField_eq h𝔓0 hσ hσord h𝔓₂0
  have htop := BSD_TAIL4_different_factorization_fixedField
    h𝔭0 h𝔓0 h𝔓𝔭 hσ hσord hπ
  have htame := BSD_R45_tame_leg_factorization h𝔭0 h𝔓0 h𝔓𝔭 hπ
  have hbot := BSD_GX5_alpha h𝔭0 h𝔓0 h𝔓𝔭
  have hchain := BSD_R44_different_factorization_chain
    (E₀ := BSD_C2Gen_fixedField
      (BSD_C2_ramificationGroup (K := K) 𝔓 0))
    (E₁ := BSD_C2Gen_fixedField
      (BSD_C2_ramificationGroup (K := K) 𝔓 1))
    (E₂ := BSD_C2Gen_fixedField (Subgroup.zpowers σ))
    BSD_R41_chain_inertia (BSD_R41_chain_zpowers hσ) h𝔓0
  rw [hchain, he₂, htop, htame, hbot, mul_zero, add_zero]

/-! ### §4. The `s`-split at the chain -/

/- **R4-5 §4 — the `s`-split at the inertia chain:** R4-4's
span chain instantiated, with the bottom index `1` (R4-2)
and the top index `p` (TAIL-3), and the sub-pair span
transported by R4-4's `BSD_R44_factorization_span_subPairIdx`:
`s = v_𝔓((e_t : 𝓞 L)) + v_𝔓((p : 𝓞 L)) + p · s_F`, where
`s_F = v_{𝔓₂}((e_F : 𝓞 ↥E₂))`.
(Plain block comment: a doc comment cannot precede
`set_option … in` at this pin.) -/
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
theorem BSD_R45_factorization_span_chain
    [NumberField ↥(BSD_C2Gen_fixedField
      (BSD_C2_ramificationGroup (K := K) 𝔓 0))]
    [NumberField ↥(BSD_C2Gen_fixedField
      (BSD_C2_ramificationGroup (K := K) 𝔓 1))]
    {σ : L ≃ₐ[K] L}
    [NumberField ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))]
    (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    (hσ : σ ∈ BSD_C2_ramificationGroup (K := K) 𝔓 1)
    (hσord : orderOf σ = ringChar (𝓞 L ⧸ 𝔓)) :
    factorization (Ideal.span
        {(Ideal.ramificationIdx' 𝔭 𝔓
          : 𝓞 L)}) 𝔓
      = factorization (Ideal.span
          {(@Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra BSD_R41_chain_inertia)) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L)))
            : 𝓞 L)}) 𝔓
        + factorization (Ideal.span
            {(ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L)}) 𝔓
        + ringChar (𝓞 L ⧸ 𝔓)
          * factorization (Ideal.span
              {(@Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra (BSD_R41_chain_zpowers hσ))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L)))
                : 𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))})
              (𝔓.comap (algebraMap
                (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
                (𝓞 L))) := by
  classical
  have hE₁ : (𝔓.comap (algebraMap
        (𝓞 ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))).comap
        (algebraMap (𝓞 K) (𝓞 ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 1))))
      = 𝔭 :=
    BSD_R42_comap_algebraMap h𝔓𝔭
  have hE₂ : (𝔓.comap (algebraMap
        (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
        (𝓞 L))).comap
        (algebraMap (𝓞 K) (𝓞 ↥(BSD_C2Gen_fixedField
          (Subgroup.zpowers σ))))
      = 𝔭 :=
    BSD_TAIL4_comap_fixedField h𝔓𝔭
  have h𝔓₂0 : 𝔓.comap (algebraMap
      (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L))
      ≠ ⊥ :=
    BSD_TAIL4_comap_ne_bot h𝔓0
  have he₂ : Ideal.ramificationIdx' (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L))) 𝔓
      = ringChar (𝓞 L ⧸ 𝔓) :=
    BSD_TAIL3_ramificationIdx_fixedField_eq h𝔓0 hσ hσord h𝔓₂0
  have he₀ : Ideal.ramificationIdx' 𝔭 (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L)))
      = 1 :=
    BSD_R42_ramificationIdx_bottom_eq_one h𝔭0 h𝔓0 h𝔓𝔭
  have hspan := BSD_R44_factorization_span_chain
    BSD_R41_chain_inertia (BSD_R41_chain_zpowers hσ)
    h𝔭0 h𝔓0 h𝔓𝔭 hE₁ hE₂ he₂ he₀
  have hsub := BSD_R44_factorization_span_subPairIdx
    (BSD_R41_chain_zpowers hσ) h𝔓0
  rw [hspan, hsub, he₂]

/-! ### §5. The index product at the chain -/

/-- **R4-5 §5 — the index product:** `e = p · e_F · e_t`,
assembled from landed numerics alone: (L7) at `(K, L)`
reads `|G₀| = e`; R4-2's tame leg reads `|G₁| · e_t = |G₀|`;
R4-2's wild leg reads `p · e_F = |G₁|`. -/
theorem BSD_R45_ramificationIdx_eq
    [NumberField ↥(BSD_C2Gen_fixedField
      (BSD_C2_ramificationGroup (K := K) 𝔓 0))]
    [NumberField ↥(BSD_C2Gen_fixedField
      (BSD_C2_ramificationGroup (K := K) 𝔓 1))]
    {σ : L ≃ₐ[K] L}
    [NumberField ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))]
    (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    (hσ : σ ∈ BSD_C2_ramificationGroup (K := K) 𝔓 1)
    (hσord : orderOf σ = ringChar (𝓞 L ⧸ 𝔓)) :
    Ideal.ramificationIdx' 𝔭 𝔓
      = ringChar (𝓞 L ⧸ 𝔓)
        * @Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra (BSD_R41_chain_zpowers hσ))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L)))
        * @Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra BSD_R41_chain_inertia)) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))) := by
  classical
  have hL7 : Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0)
      = Ideal.ramificationIdx' 𝔭 𝔓 :=
    BSD_C2_card_ramificationGroup_zero h𝔭0 h𝔓0 h𝔓𝔭
  have hw := BSD_R42_ramificationIdx_wild_leg h𝔓0 hσ hσord
  have ht := BSD_R42_ramificationIdx_tame_leg (K := K) (𝔓 := 𝔓) h𝔓0
  rw [← hL7, ← ht, hw]

/-! ### §6. The step inequality -/

/- **R4-5 §6 — the step inequality:** the bound at `(K, L)`
from the bound at the Galois sub-pair `(E₁, ↥F)`. The chain
identity (§3) and the `s`-split (§4) rewrite both sides;
the induction hypothesis `hIH` at `(E₁, ↥F)` scales by `p`;
TAIL-3's jump estimate `(p − 1)(i(σ) − 1) ≤ v_𝔓((p : 𝓞 L))`
absorbs the top leg, with slack `v_𝔓((e_t : 𝓞 L)) ≥ 0`;
the index product (§5) closes the arithmetic. This is
exactly the step the TAIL-5 re-fire's induction consumes.
(Plain block comment: a doc comment cannot precede
`set_option … in` at this pin.) -/
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
theorem BSD_R45_step
    [NumberField ↥(BSD_C2Gen_fixedField
      (BSD_C2_ramificationGroup (K := K) 𝔓 0))]
    [NumberField ↥(BSD_C2Gen_fixedField
      (BSD_C2_ramificationGroup (K := K) 𝔓 1))]
    {σ : L ≃ₐ[K] L}
    [NumberField ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))]
    (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    (hσ : σ ∈ BSD_C2_ramificationGroup (K := K) 𝔓 1)
    (hσord : orderOf σ = ringChar (𝓞 L ⧸ 𝔓))
    {π : 𝓞 L} (hπ : factorization (Ideal.span {π}) 𝔓 = 1)
    (hIH : factorization (BSD_R44_differentIdeal_subPair
          (BSD_R41_chain_zpowers hσ))
        (𝔓.comap (algebraMap
          (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
          (𝓞 L)))
      ≤ (@Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra (BSD_R41_chain_zpowers hσ))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L))) - 1)
        + factorization (Ideal.span
            {(@Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra (BSD_R41_chain_zpowers hσ))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L)))
              : 𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))})
            (𝔓.comap (algebraMap
              (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
              (𝓞 L)))) :
    factorization (differentIdeal (𝓞 K) (𝓞 L)) 𝔓
      ≤ (Ideal.ramificationIdx' 𝔭 𝔓 - 1)
        + factorization (Ideal.span
            {(Ideal.ramificationIdx' 𝔭 𝔓
              : 𝓞 L)}) 𝔓 := by
  classical
  have hp : (ringChar (𝓞 L ⧸ 𝔓)).Prime :=
    BSD_TAIL2_residue_char_prime h𝔓0
  have hJ := BSD_TAIL3_jump_estimate h𝔭0 h𝔓0 h𝔓𝔭 hσ hσord hπ
  have het0 : @Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra BSD_R41_chain_inertia)) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L)))
      ≠ 0 := by
    letI : Algebra ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1)) :=
      BSD_R41_algebra BSD_R41_chain_inertia
    refine Ideal.IsDedekindDomain.ramificationIdx'_ne_zero
      (p := (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L)))) (P := (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))))
      (BSD_R44_map_prime_ne_bot_ringOfIntegersMap
        BSD_R41_chain_inertia h𝔓0) inferInstance ?_
    rw [Ideal.map_le_iff_le_comap]
    have hmap : BSD_R42_ringOfIntegersMap BSD_R41_chain_inertia
        = algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) := by
      ext x
      have h1 : ((BSD_R42_ringOfIntegersMap BSD_R41_chain_inertia x : ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) : L)
          = ((x : ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) : L) := rfl
      have h2 : ((algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) x : ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) : L)
          = ((algebraMap ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1)) (x : ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) : ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) : L) := rfl
      rw [h1, h2, BSD_R41_algebraMap_apply]
    rw [← hmap, BSD_R42_comap_ringOfIntegersMap]
  have heF0 : @Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra (BSD_R41_chain_zpowers hσ))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L)))
      ≠ 0 := by
    letI : Algebra ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1)) ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)) :=
      BSD_R41_algebra (BSD_R41_chain_zpowers hσ)
    refine Ideal.IsDedekindDomain.ramificationIdx'_ne_zero
      (p := (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L)))) (P := (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L))))
      (BSD_R44_map_prime_ne_bot_ringOfIntegersMap
        (BSD_R41_chain_zpowers hσ) h𝔓0) inferInstance ?_
    rw [Ideal.map_le_iff_le_comap]
    have hmap : BSD_R42_ringOfIntegersMap (BSD_R41_chain_zpowers hσ)
        = algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) := by
      ext x
      have h1 : ((BSD_R42_ringOfIntegersMap (BSD_R41_chain_zpowers hσ) x : ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) : L)
          = ((x : ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) : L) := rfl
      have h2 : ((algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) x : ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) : L)
          = ((algebraMap ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1)) ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)) (x : ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) : ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) : L) := rfl
      rw [h1, h2, BSD_R41_algebraMap_apply]
    rw [← hmap, BSD_R42_comap_ringOfIntegersMap]
  have het : 1 ≤ @Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra BSD_R41_chain_inertia)) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))) :=
    Nat.one_le_iff_ne_zero.mpr het0
  have heF : 1 ≤ @Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra (BSD_R41_chain_zpowers hσ))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L))) :=
    Nat.one_le_iff_ne_zero.mpr heF0
  have hV : ringChar (𝓞 L ⧸ 𝔓)
        * factorization (BSD_R44_differentIdeal_subPair
            (BSD_R41_chain_zpowers hσ))
            (𝔓.comap (algebraMap
              (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
              (𝓞 L)))
      ≤ ringChar (𝓞 L ⧸ 𝔓)
          * @Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra (BSD_R41_chain_zpowers hσ))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L)))
        - ringChar (𝓞 L ⧸ 𝔓)
        + ringChar (𝓞 L ⧸ 𝔓)
          * factorization (Ideal.span
              {(@Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra (BSD_R41_chain_zpowers hσ))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L)))
                : 𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))})
              (𝔓.comap (algebraMap
                (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
                (𝓞 L))) := by
    have h1 := Nat.mul_le_mul_left (ringChar (𝓞 L ⧸ 𝔓)) hIH
    have h2 : ringChar (𝓞 L ⧸ 𝔓)
          * ((@Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra (BSD_R41_chain_zpowers hσ))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L))) - 1)
            + factorization (Ideal.span
                {(@Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra (BSD_R41_chain_zpowers hσ))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L)))
                  : 𝓞 ↥(BSD_C2Gen_fixedField
                      (Subgroup.zpowers σ)))})
                (𝔓.comap (algebraMap
                  (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
                  (𝓞 L))))
        = (ringChar (𝓞 L ⧸ 𝔓)
            * @Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra (BSD_R41_chain_zpowers hσ))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L)))
          - ringChar (𝓞 L ⧸ 𝔓))
          + ringChar (𝓞 L ⧸ 𝔓)
            * factorization (Ideal.span
                {(@Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra (BSD_R41_chain_zpowers hσ))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L)))
                  : 𝓞 ↥(BSD_C2Gen_fixedField
                      (Subgroup.zpowers σ)))})
                (𝔓.comap (algebraMap
                  (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
                  (𝓞 L))) := by
      rw [mul_add, Nat.mul_sub, mul_one]
    rwa [h2] at h1
  have hJ' : (ringChar (𝓞 L ⧸ 𝔓) - 1)
        * factorization
            (Ideal.span {BSD_C2_restrictRingEquiv σ π - π}) 𝔓
      ≤ factorization (Ideal.span {(ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L)}) 𝔓
        + (ringChar (𝓞 L ⧸ 𝔓) - 1) := by
    rcases Nat.eq_zero_or_pos
        (factorization
          (Ideal.span {BSD_C2_restrictRingEquiv σ π - π}) 𝔓)
        with ht0 | ht0
    · simp [ht0]
    · have hts : factorization
            (Ideal.span {BSD_C2_restrictRingEquiv σ π - π}) 𝔓
          = (factorization
              (Ideal.span {BSD_C2_restrictRingEquiv σ π - π}) 𝔓
            - 1) + 1 :=
        (Nat.sub_add_cancel ht0).symm
      rw [hts, mul_add, mul_one]
      exact Nat.add_le_add_right hJ _
  have h3 : ringChar (𝓞 L ⧸ 𝔓)
        * @Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra (BSD_R41_chain_zpowers hσ))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L)))
        * (@Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra BSD_R41_chain_inertia)) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L)))
          - 1)
      = ringChar (𝓞 L ⧸ 𝔓)
          * @Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra (BSD_R41_chain_zpowers hσ))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L)))
          * @Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra BSD_R41_chain_inertia)) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L)))
        - ringChar (𝓞 L ⧸ 𝔓)
          * @Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra (BSD_R41_chain_zpowers hσ))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L))) := by
    rw [Nat.mul_sub, mul_one]
  have hFp : ringChar (𝓞 L ⧸ 𝔓)
      ≤ ringChar (𝓞 L ⧸ 𝔓)
        * @Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra (BSD_R41_chain_zpowers hσ))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L))) :=
    Nat.le_mul_of_pos_right _ heF
  have hEF : ringChar (𝓞 L ⧸ 𝔓)
        * @Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra (BSD_R41_chain_zpowers hσ))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L)))
      ≤ ringChar (𝓞 L ⧸ 𝔓)
        * @Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra (BSD_R41_chain_zpowers hσ))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L)))
        * @Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra BSD_R41_chain_inertia)) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L))) :=
    Nat.le_mul_of_pos_right _ het
  have hchain := BSD_R45_different_factorization_chain
    h𝔭0 h𝔓0 h𝔓𝔭 hσ hσord hπ
  have hspan := BSD_R45_factorization_span_chain
    h𝔭0 h𝔓0 h𝔓𝔭 hσ hσord
  have heq := BSD_R45_ramificationIdx_eq h𝔭0 h𝔓0 h𝔓𝔭 hσ hσord
  have hp2 : 2 ≤ ringChar (𝓞 L ⧸ 𝔓) := hp.two_le
  rw [hchain, hspan, heq, h3]
  omega

end Towers.BSD
