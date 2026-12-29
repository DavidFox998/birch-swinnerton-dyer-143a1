import Mathlib
import Towers.BSD.BSD_HMW_BC_C2c

/-!
# BSD_HMW_BC_C2d — (c) programme Stage C2, sub-brick C2d: cardinals + quotient injections

PIN: build-head tree, Lean / Mathlib **v4.12.0**. Imports: Mathlib,
`Towers.BSD.BSD_HMW_BC_C2c` (landed) — the filtration (D4),
(L2)–(L5), (L6′) this brick stands on; C2a (D1)/(D2), C2b (D3) +
the bridge (L1), and the generation brick C2gen come in
transitively through it.

Framing (David's word, 2026-12-14): Isaiah 40:28, Psalm 147:4.

## Frozen target (C2-SCOPING-2026-12-14, §2 (L7), (L8); §3, C2d)

* (L7) Cardinals, Galois case: `Nat.card (BSD_C2_decompositionGroup
  𝔓) = e * f` and `Nat.card (BSD_C2_ramificationGroup 𝔓 0) = e`,
  where `e = Ideal.ramificationIdx' 𝔭 𝔓`
  and `f = Ideal.inertiaDeg' 𝔭 𝔓` (§4, §6).
* (L8) Quotient injections: for a uniformizer `π` at `𝔓`, the map
  `σ ↦ (σπ / π mod 𝔓)` induces an injective group homomorphism
  `G₀ ⧸ G₁ →* (𝓞 L ⧸ 𝔓)ˣ` (§7), and for `i ≥ 1` the map
  `σ ↦ ((σπ - π) / π ^ (i + 1) mod 𝔓)` induces an injective
  additive homomorphism `G_i ⧸ G_{i+1} →+ (𝓞 L ⧸ 𝔓)` (§8).
  The divisions are taken in the local ring `A_𝔓`
  (C2a (D2)), whose residue field is identified with
  `𝓞 L ⧸ 𝔓` in §7.

C2d is the last sub-brick of C2, of four (C2a; C2b the bridge;
C2c the filtration; C2d cardinals + quotient injections). With
it, C2's four sub-bricks stand. It makes no (c)-level claim:
C3, C4-wild and C5 remain.

## Caveats carried forward (printed, not absorbed)

* The instance-binder caveat from L1/T4/B4 stands: L3 still owes
  the A3-basis localised algebra package. This module does not
  consume it.
* Budget: four declarations carry the disclosed budget pair
  (`set_option synthInstance.maxHeartbeats 400000` /
  `set_option maxHeartbeats 1600000`, the T2 values, under the
  T2 precedent): `BSD_C2_inertiaDeg_map_restrict` (§1),
  `BSD_C2d_card_quotient_le` (§5), `BSD_C2d_inertiaDeg_pos` (§5)
  and `BSD_C2_card_ramificationGroup_zero` (§6). No other
  `set_option` lines are used. The file also installs
  `attribute [local instance] Ideal.Quotient.field` (B4
  precedent, disclosed at its site) and opens the `Classical`
  and `Multiplicative` scoped locales.
PORT NOTE (Route 1 S8, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim
except the pin's renamed-definition name forms in (1), (3), (10)
(same content, B4/L1/C2Gen precedent). Repairs: (1)
`Ideal.ramificationIdx (algebraMap (𝓞 K) (𝓞 L)) 𝔭 𝔓` ->
`Ideal.ramificationIdx' 𝔭 𝔓` and the `inertiaDeg` analogue
throughout, statements included (the fixed-field forms likewise);
`Ideal.inertiaDeg_algebraMap` -> `Ideal.inertiaDeg'_algebraMap`;
(2) `FiniteDimensional.finrank` -> `Module.finrank` (11 sites);
(3) the pin removed the `ℤₘ₀` notation: spelled out as
`WithZero (Multiplicative ℤ)` (17 sites); (4) `LocalRing.` ->
`IsLocalRing.` (2 sites); (5) `inertiaDeg'_algebraMap` at this
pin needs a `LiesOver` instance: supplied from the comap
hypotheses / the section `Fact` at its four sites; (6)
`Finsupp.not_mem_support_iff` -> `Finsupp.notMem_support_iff`;
`NoZeroSMulDivisors.algebraMap_injective` ->
`FaithfulSMul.algebraMap_injective`; (7) the `quotientEquiv`
proof argument `σ.2.symm` -> `((BSD_C2_mem_decompositionGroup _
𝔓).mp σ.2).symm` (3 sites; membership is no longer the equality
on the nose), and the residue-equiv algebra step goes through a
`show` since `Ideal.quotientEquiv_mk` is `rfl` at this pin;
(8) `Ideal.sum_ramification_inertia` now sums over
`IsDedekindDomain.primesOverFinset`: converted to
`BSD_T1_primesAbove` by a membership ext at both sites;
`BSD_C2Gen_inertiaDeg_eq_one` is stated at this pin with
`Ideal.inertiaDeg`, so `hf2` closes through
`Ideal.inertiaDeg'_eq_inertiaDeg`; (9) the orbit-stabiliser
step of `BSD_C2_card_decompositionGroup` is recast in `Nat.card`
form (the pin's `MulAction.orbit` takes an `SMul` instance, so
the local `Fintype` instances of the two elaborated forms do
not unify for `rw`): the lemma is applied with
`BSD_C2_idealMulAction` explicit and all three cards are
converted by `Nat.card_eq_fintype_card`; (10)
`HeightOneSpectrum.valuation` takes the field explicitly:
`(v).valuation` -> `(v).valuation L` (25 sites, as in C2c);
(11) `IsLocalization.mk'_surjective` now quantifies over a
pair: `obtain ⟨⟨a, s⟩, hs⟩` and the `mk'` equation is used
through a beta `show` (2 sites); (12) `intValuation_apply` is
the `rfl` direction `intValuation = intValuationDef` at this
pin: dropped where the chain already has the `intValuation`
form, used as `←` before `intValuation_le_pow_iff_dvd`, with
`← WithZero.exp_eq_coe_ofAdd` turning the coe RHS into the
lemma's `exp` form; `WithZero.exp_eq_coe_ofAdd` closes the two
`intValuationDef` uniformizer seams; `ge_iff_le` dropped from
the `lt_iff_not_ge` chain (the pin's form already yields `≤`);
the Serre step ends `field_simp` + `ring`. No statement changed
beyond the name forms in (1), (3), (10). Original header above
carried verbatim.
-/

namespace Towers.BSD

open scoped NumberField nonZeroDivisors Pointwise Classical Multiplicative

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L]

-- Disclosure (B4 precedent): at this pin `Ideal.Quotient.field` is
-- not a global instance; installed here as a local instance only.
attribute [local instance] Ideal.Quotient.field

/-! ### §0. Restriction fixes the image of `𝓞 K` -/

/-- **C2d §0 — restriction fixes `𝓞 K`:** a `K`-automorphism of
`L` restricts to the identity on the image of `𝓞 K` in `𝓞 L`,
since it fixes `K` pointwise. -/
theorem BSD_C2_restrict_algebraMap (σ : L ≃ₐ[K] L) (a : 𝓞 K) :
    BSD_C2_restrictRingEquiv σ (algebraMap (𝓞 K) (𝓞 L) a)
      = algebraMap (𝓞 K) (𝓞 L) a := by
  apply Subtype.ext
  show σ (algebraMap K L (a : K)) = algebraMap K L (a : K)
  exact AlgEquiv.commutes σ (a : K)

/-- **C2d §0 — the inverse of a restriction is the
restriction of the inverse**, as ring equivalences of `𝓞 L`. -/
theorem BSD_C2_restrict_symm_apply (σ : L ≃ₐ[K] L) (x : 𝓞 L) :
    (BSD_C2_restrictRingEquiv σ).symm x = BSD_C2_restrictRingEquiv σ⁻¹ x := by
  apply Subtype.ext
  show σ.symm (x : L) = σ⁻¹ (x : L)
  rfl

/-- **C2d §0 — the extended prime is fixed by restriction:**
`map (restrict σ) (map (algebraMap (𝓞 K) (𝓞 L)) 𝔭)` is the
extended prime itself. -/
theorem BSD_C2_map_restrict_map_algebraMap (σ : L ≃ₐ[K] L) (𝔭 : Ideal (𝓞 K)) :
    Ideal.map (BSD_C2_restrictRingEquiv σ)
        (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) 𝔭)
      = Ideal.map (algebraMap (𝓞 K) (𝓞 L)) 𝔭 := by
  show Ideal.map ((BSD_C2_restrictRingEquiv σ : 𝓞 L ≃+* 𝓞 L) : 𝓞 L →+* 𝓞 L)
      (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) 𝔭) = _
  rw [Ideal.map_map]
  congr 1
  apply RingHom.ext
  intro a
  show BSD_C2_restrictRingEquiv σ (algebraMap (𝓞 K) (𝓞 L) a)
    = algebraMap (𝓞 K) (𝓞 L) a
  exact BSD_C2_restrict_algebraMap σ a

/-- **C2d §0 — transport and inverse transport cancel** on
ideals of `𝓞 L`. -/
theorem BSD_C2_map_restrict_inv_map_restrict (σ : L ≃ₐ[K] L) (I : Ideal (𝓞 L)) :
    Ideal.map (BSD_C2_restrictRingEquiv σ)
        (Ideal.map (BSD_C2_restrictRingEquiv σ⁻¹) I) = I := by
  show Ideal.map ((BSD_C2_restrictRingEquiv σ : 𝓞 L ≃+* 𝓞 L) : 𝓞 L →+* 𝓞 L)
      (Ideal.map ((BSD_C2_restrictRingEquiv σ⁻¹ : 𝓞 L ≃+* 𝓞 L) : 𝓞 L →+* 𝓞 L) I) = I
  rw [Ideal.map_map]
  have hcomp : ((BSD_C2_restrictRingEquiv σ : 𝓞 L ≃+* 𝓞 L) : 𝓞 L →+* 𝓞 L).comp
        ((BSD_C2_restrictRingEquiv σ⁻¹ : 𝓞 L ≃+* 𝓞 L) : 𝓞 L →+* 𝓞 L)
      = RingHom.id (𝓞 L) := by
    apply RingHom.ext
    intro x
    show BSD_C2_restrictRingEquiv σ (BSD_C2_restrictRingEquiv σ⁻¹ x) = x
    exact BSD_C2_restrict_apply_inv_apply σ x
  rw [hcomp, Ideal.map_id]

/-- **C2d §0 — inverse transport and transport cancel** on
ideals of `𝓞 L` (the other pairing). -/
theorem BSD_C2_map_restrict_map_restrict_inv (σ : L ≃ₐ[K] L) (I : Ideal (𝓞 L)) :
    Ideal.map (BSD_C2_restrictRingEquiv σ⁻¹)
        (Ideal.map (BSD_C2_restrictRingEquiv σ) I) = I := by
  simpa only [inv_inv] using BSD_C2_map_restrict_inv_map_restrict σ⁻¹ I

/-! ### §1. Transport of `e` and `f` under the Galois action -/

/-- **C2d §1 — the ramification index is invariant** under
transport of the prime by a `K`-automorphism: from the pin's
`sSup` definition, since restriction preserves powers and fixes
the extended prime. -/
theorem BSD_C2_ramificationIdx_map_restrict (σ : L ≃ₐ[K] L) (𝔭 : Ideal (𝓞 K))
    (𝔓 : Ideal (𝓞 L)) :
    Ideal.ramificationIdx' 𝔭
        (Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓)
      = Ideal.ramificationIdx' 𝔭 𝔓 := by
  unfold Ideal.ramificationIdx'
  congr 1
  ext n
  simp only [Set.mem_setOf_eq, ← Ideal.map_pow]
  constructor
  · intro h
    have h2 := Ideal.map_mono (f := BSD_C2_restrictRingEquiv σ⁻¹) h
    rwa [BSD_C2_map_restrict_map_algebraMap σ⁻¹ 𝔭,
      BSD_C2_map_restrict_map_restrict_inv σ (𝔓 ^ n)] at h2
  · intro h
    have h2 := Ideal.map_mono (f := BSD_C2_restrictRingEquiv σ) h
    rwa [BSD_C2_map_restrict_map_algebraMap σ 𝔭] at h2

/-- **C2d §1 — the comap of a transported prime** is the comap
of the prime: restriction fixes the image of `𝓞 K`. -/
theorem BSD_C2_comap_map_restrict (σ : L ≃ₐ[K] L) (𝔓 : Ideal (𝓞 L)) :
    (Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓).comap (algebraMap (𝓞 K) (𝓞 L))
      = 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) := by
  ext a
  simp only [Ideal.mem_comap, BSD_C2_mem_map_restrict_iff, BSD_C2_restrict_symm_apply,
    BSD_C2_restrict_algebraMap]

--- Budget disclosure (T2/C2Gen precedent): instance synthesis and
--- elaboration over the residue-field quotient terms exceed the
--- default budgets at this pin; the two options below are scoped
--- to this declaration only.
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **C2d §1 — the inertia degree is invariant** under
transport of the prime by a `K`-automorphism: the comap is
unchanged (§1 above), and restriction induces an
`(𝓞 K ⧸ 𝔭)`-algebra equivalence of the residue fields, so
their finranks over `𝓞 K ⧸ 𝔭` agree. The residue-field
algebra is B4 §0.3's, keyed on the `Fact` that the prime lies
over `𝔭`. -/
theorem BSD_C2_inertiaDeg_map_restrict (σ : L ≃ₐ[K] L) {𝔭 : Ideal (𝓞 K)}
    [𝔭.IsMaximal] {𝔓 : Ideal (𝓞 L)} [𝔓.IsPrime]
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) :
    Ideal.inertiaDeg' 𝔭
        (Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓)
      = Ideal.inertiaDeg' 𝔭 𝔓 := by
  have hcomap : (Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓).comap
      (algebraMap (𝓞 K) (𝓞 L)) = 𝔭 := by
    rw [BSD_C2_comap_map_restrict]; exact h𝔓𝔭
  haveI : Fact (𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) := ⟨h𝔓𝔭⟩
  haveI : Fact ((Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓).comap
      (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) := ⟨hcomap⟩
  haveI : 𝔓.LiesOver 𝔭 := ⟨h𝔓𝔭.symm⟩
  haveI : (Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓).LiesOver 𝔭 :=
    ⟨hcomap.symm⟩
  haveI : IsScalarTower (𝓞 K) (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) :=
    IsScalarTower.of_algebraMap_eq (fun x => rfl)
  haveI : IsScalarTower (𝓞 K) (𝓞 K ⧸ 𝔭)
      (𝓞 L ⧸ Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓) :=
    IsScalarTower.of_algebraMap_eq (fun x => rfl)
  have e1 : Ideal.inertiaDeg' 𝔭
        (Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓)
      = Module.finrank (𝓞 K ⧸ 𝔭)
        (𝓞 L ⧸ Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓) :=
    Ideal.inertiaDeg'_algebraMap 𝔭 (Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓)
  have e2 : Ideal.inertiaDeg' 𝔭 𝔓
      = Module.finrank (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) :=
    Ideal.inertiaDeg'_algebraMap 𝔭 𝔓
  have hΦ : (𝓞 L ⧸ 𝔓) ≃ₐ[𝓞 K ⧸ 𝔭]
      (𝓞 L ⧸ Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓) :=
    AlgEquiv.ofRingEquiv
      (f := Ideal.quotientEquiv 𝔓 _ (BSD_C2_restrictRingEquiv σ) rfl)
      (fun r => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
        show (Ideal.quotientEquiv 𝔓 _ (BSD_C2_restrictRingEquiv σ) rfl)
            (algebraMap (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) (Ideal.Quotient.mk 𝔭 a))
          = algebraMap (𝓞 K ⧸ 𝔭)
            (𝓞 L ⧸ Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓)
            (Ideal.Quotient.mk 𝔭 a)
        rw [show algebraMap (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) (Ideal.Quotient.mk 𝔭 a)
            = Ideal.Quotient.mk 𝔓 (algebraMap (𝓞 K) (𝓞 L) a) from rfl,
          Ideal.quotientEquiv_mk, BSD_C2_restrict_algebraMap]
        rfl)
  rw [e1, e2, LinearEquiv.finrank_eq hΦ.toLinearEquiv]

/-! ### §2. The Galois action on ideals of `𝓞 L`, and transitivity -/

/-- **C2d §2 — the Galois action on ideals of `𝓞 L`** by
transport along the restricted ring equivalence (C2a (D1)). -/
instance BSD_C2_idealMulAction : MulAction (L ≃ₐ[K] L) (Ideal (𝓞 L)) where
  smul σ I := Ideal.map (BSD_C2_restrictRingEquiv σ) I
  one_smul I := by
    ext y
    show y ∈ Ideal.map (BSD_C2_restrictRingEquiv 1) I ↔ y ∈ I
    rw [BSD_C2_mem_map_restrict_iff, BSD_C2_restrict_symm_apply]
    have h1 : BSD_C2_restrictRingEquiv (1 : L ≃ₐ[K] L)⁻¹ y = y := by
      rw [inv_one]
      apply Subtype.ext
      show (1 : L ≃ₐ[K] L) (y : L) = (y : L)
      simp
    rw [h1]
  mul_smul σ τ I := by
    ext y
    show y ∈ Ideal.map (BSD_C2_restrictRingEquiv (σ * τ)) I ↔
      y ∈ Ideal.map (BSD_C2_restrictRingEquiv σ)
        (Ideal.map (BSD_C2_restrictRingEquiv τ) I)
    have hsymm : (BSD_C2_restrictRingEquiv (σ * τ)).symm y
        = (BSD_C2_restrictRingEquiv τ).symm
          ((BSD_C2_restrictRingEquiv σ).symm y) := by
      rw [BSD_C2_restrict_symm_apply, BSD_C2_restrict_symm_apply,
        BSD_C2_restrict_symm_apply]
      apply Subtype.ext
      show ((σ * τ)⁻¹ : L ≃ₐ[K] L) (y : L) = τ⁻¹ (σ⁻¹ (y : L))
      rw [mul_inv_rev, AlgEquiv.mul_apply]
    rw [BSD_C2_mem_map_restrict_iff, BSD_C2_mem_map_restrict_iff,
      BSD_C2_mem_map_restrict_iff, hsymm]

/-- **C2d §2 — the stabiliser of `𝔓` under the Galois action
is the decomposition group** (C2b (D3)), by the carrier
definition on both sides. -/
theorem BSD_C2_stabilizer_eq_decompositionGroup {𝔓 : Ideal (𝓞 L)} [𝔓.IsPrime] :
    MulAction.stabilizer (L ≃ₐ[K] L) 𝔓 = BSD_C2_decompositionGroup 𝔓 := by
  ext σ
  constructor
  · intro h
    rw [MulAction.mem_stabilizer_iff] at h
    exact h
  · intro h
    rw [MulAction.mem_stabilizer_iff]
    exact h

/-- **C2d §2 — transport preserves the primes above `𝔭`:** a
transported prime is prime (§1 transport of the comap, and
primality transports along the equivalence). -/
theorem BSD_C2_mem_primesAbove_map_restrict (σ : L ≃ₐ[K] L) {𝔭 : Ideal (𝓞 K)}
    (h𝔭 : 𝔭.IsMaximal) (h𝔭0 : 𝔭 ≠ ⊥) {𝔓 : Ideal (𝓞 L)}
    (h𝔓 : 𝔓 ∈ BSD_T1_primesAbove 𝔭) :
    Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓 ∈ BSD_T1_primesAbove 𝔭 := by
  rw [BSD_T1_mem_primesAbove h𝔭 h𝔭0] at h𝔓 ⊢
  obtain ⟨hprime, hne, hcomap⟩ := h𝔓
  haveI := hprime
  refine ⟨Ideal.map_isPrime_of_equiv (BSD_C2_restrictRingEquiv σ), ?_, ?_⟩
  · intro hbot
    have h𝔓bot : 𝔓 = ⊥ := by
      have h := BSD_C2_map_restrict_map_restrict_inv σ 𝔓
      rw [hbot, Ideal.map_bot] at h
      exact h.symm
    exact hne h𝔓bot
  · rw [BSD_C2_comap_map_restrict]; exact hcomap

section Transitivity

variable {K' L' : Type*} [Field K'] [Field L'] [NumberField K'] [NumberField L']
  [Algebra K' L'] [IsScalarTower ℚ K' L'] [FiniteDimensional K' L'] [IsGalois K' L']

/-- **C2d §2 — GALOIS TRANSITIVITY on the primes above `𝔭`**
(general form, for any Galois extension of number fields; the
pin has no transitivity statement — `RamificationGroup.lean`
is 50 lines with no theorems — so this is the elementary norm
argument). If no automorphism carried `𝔓` to `𝔔`, prime
avoidance would give `x ∈ 𝔔` outside every transport of `𝔓`;
the product of the transports of `x` is the norm, an element
of `𝔭`, hence of `𝔓` — but no factor lies in the prime `𝔓`,
contradiction. -/
theorem BSD_C2_exists_map_restrict_eq {𝔭 : Ideal (𝓞 K')} (h𝔭 : 𝔭.IsMaximal)
    (h𝔭0 : 𝔭 ≠ ⊥) {𝔓 𝔔 : Ideal (𝓞 L')}
    (h𝔓 : 𝔓 ∈ BSD_T1_primesAbove 𝔭) (h𝔔 : 𝔔 ∈ BSD_T1_primesAbove 𝔭) :
    ∃ σ : L' ≃ₐ[K'] L', Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓 = 𝔔 := by
  classical
  obtain ⟨h𝔓prime, _h𝔓ne, h𝔓comap⟩ := (BSD_T1_mem_primesAbove h𝔭 h𝔭0).mp h𝔓
  obtain ⟨_h𝔔prime, _h𝔔ne, h𝔔comap⟩ := (BSD_T1_mem_primesAbove h𝔭 h𝔭0).mp h𝔔
  haveI : 𝔓.IsPrime := h𝔓prime
  have hσprime : ∀ σ : L' ≃ₐ[K'] L',
      (Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓).IsPrime :=
    fun σ => Ideal.map_isPrime_of_equiv (BSD_C2_restrictRingEquiv σ)
  have h𝔔max : 𝔔.IsMaximal := BSD_T1_isMaximal_of_mem_primesAbove h𝔭 h𝔭0 h𝔔
  by_contra hcon
  push_neg at hcon
  have hnotle : ∀ σ : L' ≃ₐ[K'] L',
      ¬ 𝔔 ≤ Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓 := by
    intro σ hle
    exact hcon σ (h𝔔max.eq_of_le (hσprime σ).ne_top hle).symm
  have hnotsub : ¬ (𝔔 : Set (𝓞 L')) ⊆
      ⋃ σ ∈ (↑(Finset.univ : Finset (L' ≃ₐ[K'] L')) : Set (L' ≃ₐ[K'] L')),
        (Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓 : Set (𝓞 L')) := by
    intro hsub
    obtain ⟨σ, -, hle⟩ :=
      (Ideal.subset_union_prime (s := (Finset.univ : Finset (L' ≃ₐ[K'] L')))
        (f := fun σ => Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓) (I := 𝔔)
        1 1 (fun σ _ _ _ => hσprime σ)).mp hsub
    exact hnotle σ hle
  obtain ⟨x, hx𝔔, hxnot⟩ := Set.not_subset.mp hnotsub
  rw [Set.mem_iUnion₂] at hxnot
  push_neg at hxnot
  have hxnot' : ∀ σ : L' ≃ₐ[K'] L',
      x ∉ Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓 := by
    intro σ
    have h := hxnot σ (by simp)
    rwa [SetLike.mem_coe] at h
  set yO : 𝓞 L' := ∏ σ : L' ≃ₐ[K'] L', BSD_C2_restrictRingEquiv σ x with hyO
  have hy𝔔 : yO ∈ 𝔔 := by
    have h1 : BSD_C2_restrictRingEquiv (1 : L' ≃ₐ[K'] L') x = x := by
      rw [map_one]
      rfl
    rw [hyO, ← Finset.mul_prod_erase Finset.univ
      (fun σ => BSD_C2_restrictRingEquiv σ x) (Finset.mem_univ 1), h1]
    exact Ideal.mul_mem_right _ _ hx𝔔
  have hyalg : algebraMap (𝓞 K') (𝓞 L') (RingOfIntegers.norm K' x) = yO := by
    apply Subtype.ext
    show algebraMap K' L' (Algebra.norm K' (x : L'))
      = ((∏ σ : L' ≃ₐ[K'] L', BSD_C2_restrictRingEquiv σ x : 𝓞 L') : L')
    rw [Algebra.norm_eq_prod_automorphisms,
      show ((∏ σ : L' ≃ₐ[K'] L', BSD_C2_restrictRingEquiv σ x : 𝓞 L') : L')
          = ∏ σ : L' ≃ₐ[K'] L', ((BSD_C2_restrictRingEquiv σ x : 𝓞 L') : L') from
        map_prod (algebraMap (𝓞 L') L') _ Finset.univ]
    exact Finset.prod_congr rfl
      (fun σ _ => (BSD_C2_restrictRingEquiv_coe σ x).symm)
  have hn𝔭 : RingOfIntegers.norm K' x ∈ 𝔭 := by
    rw [← h𝔔comap, Ideal.mem_comap, hyalg]
    exact hy𝔔
  have hy𝔓 : yO ∈ 𝔓 := by
    have hmem : RingOfIntegers.norm K' x ∈ 𝔓.comap (algebraMap (𝓞 K') (𝓞 L')) :=
      h𝔓comap.symm ▸ hn𝔭
    rwa [Ideal.mem_comap, hyalg] at hmem
  have hfactor : ∀ σ : L' ≃ₐ[K'] L', BSD_C2_restrictRingEquiv σ x ∉ 𝔓 := by
    intro σ hσx
    apply hxnot' σ⁻¹
    rw [BSD_C2_mem_map_restrict_iff, BSD_C2_restrict_symm_apply]
    exact hσx
  have hprod : yO ∉ 𝔓 := by
    intro hmem
    have h2 := (h𝔓prime.multiset_prod_mem_iff_exists_mem
      (Finset.univ.val.map fun σ => BSD_C2_restrictRingEquiv σ x)).mp hmem
    obtain ⟨y, hy, hy𝔓⟩ := h2
    rw [Multiset.mem_map] at hy
    obtain ⟨σ, -, rfl⟩ := hy
    exact hfactor σ hy𝔓
  exact hprod hy𝔓

end Transitivity

/-! ### §3. (L7a) — the cardinal of the decomposition group -/

/-- **C2d §3 — (L7), first cardinal:** in the Galois case, the
decomposition group of `𝔓` has cardinal `e * f`. Orbit–
stabiliser for the action of §2: the orbit of `𝔓` is the whole
finset of primes above `𝔭` (transitivity, §2), the stabiliser
is the decomposition group (§2), every prime above `𝔭` has the
same `e` and `f` (§1), and the fundamental identity
`∑ e * f = [L : K]` (the pin's
`Ideal.sum_ramification_inertia`, over T1's finset by B4's
factor identification) closes the count. -/
theorem BSD_C2_card_decompositionGroup [IsGalois K L] {𝔭 : Ideal (𝓞 K)}
    [𝔭.IsMaximal] (h𝔭0 : 𝔭 ≠ ⊥) {𝔓 : Ideal (𝓞 L)} [𝔓.IsPrime] (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) :
    Nat.card (BSD_C2_decompositionGroup (K := K) 𝔓)
      = Ideal.ramificationIdx' 𝔭 𝔓
        * Ideal.inertiaDeg' 𝔭 𝔓 := by
  classical
  haveI : Fintype (MulAction.orbit (L ≃ₐ[K] L) 𝔓) :=
    Set.Finite.fintype (Set.finite_range (fun σ : L ≃ₐ[K] L => σ • 𝔓))
  haveI : IsIntegralClosure (𝓞 L) (𝓞 K) L :=
    IsIntegralClosure.tower_top (R := ℤ)
  haveI : IsScalarTower (𝓞 K) (𝓞 L) L := BSD_A2_isScalarTower_ringOfIntegers
  haveI : IsNoetherian (𝓞 K) (𝓞 L) :=
    IsIntegralClosure.isNoetherian (𝓞 K) K L (𝓞 L)
  have h𝔓S : 𝔓 ∈ BSD_T1_primesAbove 𝔭 :=
    (BSD_T1_mem_primesAbove inferInstance h𝔭0).mpr ⟨inferInstance, h𝔓0, h𝔓𝔭⟩
  have horbit : MulAction.orbit (L ≃ₐ[K] L) 𝔓
      = ↑(BSD_T1_primesAbove (L := L) 𝔭) := by
    apply Set.Subset.antisymm
    · rintro 𝔔 ⟨σ, rfl⟩
      exact BSD_C2_mem_primesAbove_map_restrict σ inferInstance h𝔭0 h𝔓S
    · intro 𝔔 h𝔔
      rw [Finset.mem_coe] at h𝔔
      obtain ⟨σ, hσ⟩ := BSD_C2_exists_map_restrict_eq inferInstance h𝔭0 h𝔓S h𝔔
      exact ⟨σ, hσ⟩
  have hcard_orbit : Fintype.card (MulAction.orbit (L ≃ₐ[K] L) 𝔓)
      = (BSD_T1_primesAbove (L := L) 𝔭).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.cast (show ↥(MulAction.orbit (L ≃ₐ[K] L) 𝔓)
        = ↥(BSD_T1_primesAbove (L := L) 𝔭) by rw [horbit, Finset.coe_sort_coe]))
  have hcard_stab : Fintype.card (MulAction.stabilizer (L ≃ₐ[K] L) 𝔓)
      = Nat.card (BSD_C2_decompositionGroup (K := K) 𝔓) := by
    rw [BSD_C2_stabilizer_eq_decompositionGroup]
    exact Nat.card_eq_fintype_card.symm
  have hos : (BSD_T1_primesAbove (L := L) 𝔭).card
        * Nat.card (BSD_C2_decompositionGroup (K := K) 𝔓)
      = Module.finrank K L := by
    haveI : Fintype ↥(@MulAction.orbit (L ≃ₐ[K] L) (Ideal (𝓞 L))
        BSD_C2_idealMulAction.toSMul 𝔓) :=
      Set.Finite.fintype (Set.finite_range (fun σ : L ≃ₐ[K] L => σ • 𝔓))
    have h := @MulAction.card_orbit_mul_card_stabilizer_eq_card_group
      (L ≃ₐ[K] L) (Ideal (𝓞 L)) _ BSD_C2_idealMulAction 𝔓 _ _ _
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card] at h
    have h1 : Nat.card ↥(MulAction.orbit (L ≃ₐ[K] L) 𝔓)
        = (BSD_T1_primesAbove (L := L) 𝔭).card :=
      (Nat.card_congr (Equiv.cast (show ↥(MulAction.orbit (L ≃ₐ[K] L) 𝔓)
        = ↥(BSD_T1_primesAbove (L := L) 𝔭) by
          rw [horbit, Finset.coe_sort_coe]))).trans
        (by rw [Nat.card_eq_fintype_card, Fintype.card_coe])
    have h2 : Nat.card ↥(MulAction.stabilizer (L ≃ₐ[K] L) 𝔓)
        = Nat.card (BSD_C2_decompositionGroup (K := K) 𝔓) := by
      rw [Nat.card_eq_fintype_card]
      exact hcard_stab
    rw [← h1, ← h2]
    exact h.trans (IsGalois.card_aut_eq_finrank K L)
  have hsum : (BSD_T1_primesAbove (L := L) 𝔭).card
        * (Ideal.ramificationIdx' 𝔭 𝔓
          * Ideal.inertiaDeg' 𝔭 𝔓)
      = Module.finrank K L := by
    have h := Ideal.sum_ramification_inertia K L (R := 𝓞 K) (S := 𝓞 L) (p := 𝔭) h𝔭0
    have hfin : IsDedekindDomain.primesOverFinset 𝔭 (𝓞 L)
        = BSD_T1_primesAbove 𝔭 := by
      ext 𝔔
      rw [IsDedekindDomain.mem_primesOverFinset_iff h𝔭0]
      constructor
      · intro h𝔔
        exact (BSD_T1_mem_primesAbove inferInstance h𝔭0).mpr
          ⟨h𝔔.1, Ideal.ne_bot_of_mem_primesOver h𝔭0 h𝔔, h𝔔.2.over.symm⟩
      · intro h𝔔
        obtain ⟨h1, h2, h3⟩ := (BSD_T1_mem_primesAbove inferInstance h𝔭0).mp h𝔔
        exact ⟨h1, ⟨h3.symm⟩⟩
    rw [hfin] at h
    have hconst : ∀ 𝔔 ∈ BSD_T1_primesAbove (L := L) 𝔭,
        Ideal.ramificationIdx' 𝔭 𝔔
          * Ideal.inertiaDeg' 𝔭 𝔔
        = Ideal.ramificationIdx' 𝔭 𝔓
          * Ideal.inertiaDeg' 𝔭 𝔓 := by
      intro 𝔔 h𝔔
      obtain ⟨h𝔔prime, _h𝔔ne, _h𝔔comap⟩ :=
        (BSD_T1_mem_primesAbove inferInstance h𝔭0).mp h𝔔
      obtain ⟨σ, hσ⟩ := BSD_C2_exists_map_restrict_eq inferInstance h𝔭0 h𝔓S h𝔔
      haveI : (Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓).IsPrime :=
        hσ.symm ▸ h𝔔prime
      rw [← hσ, BSD_C2_ramificationIdx_map_restrict,
        BSD_C2_inertiaDeg_map_restrict σ h𝔓𝔭]
    rw [← h, Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      Nat.cast_id]
  have hSpos : 0 < (BSD_T1_primesAbove (L := L) 𝔭).card :=
    Finset.card_pos.mpr ⟨𝔓, h𝔓S⟩
  exact Nat.mul_left_cancel hSpos (hos.trans hsum.symm)

/-! ### §4. (L7b) step 1 — the residue action of the decomposition group -/

section ResidueAction

variable [IsGalois K L] {𝔭 : Ideal (𝓞 K)} [𝔭.IsMaximal] {𝔓 : Ideal (𝓞 L)}
  [𝔓.IsPrime] [Fact (𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)]

/-- **C2d §4 — the residue equivalence** induced by an element
of the decomposition group: restriction fixes `𝔓`, so it
descends to the residue field, and it fixes `𝓞 K ⧸ 𝔭`
pointwise (§0), so the descent is an `𝓞 K ⧸ 𝔭`-algebra
equivalence. The residue-field algebra is B4 §0.3's, keyed on
the `Fact` that `𝔓` lies over `𝔭`. -/
noncomputable def BSD_C2d_residueEquiv
    (σ : ↥(BSD_C2_decompositionGroup (K := K) 𝔓)) :
    (𝓞 L ⧸ 𝔓) ≃ₐ[𝓞 K ⧸ 𝔭] (𝓞 L ⧸ 𝔓) :=
  AlgEquiv.ofRingEquiv
    (f := Ideal.quotientEquiv 𝔓 𝔓 (BSD_C2_restrictRingEquiv σ.1)
      ((BSD_C2_mem_decompositionGroup _ 𝔓).mp σ.2).symm)
    (fun r => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
      show (Ideal.quotientEquiv 𝔓 𝔓 (BSD_C2_restrictRingEquiv σ.1)
        ((BSD_C2_mem_decompositionGroup _ 𝔓).mp σ.2).symm)
          (algebraMap (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) (Ideal.Quotient.mk 𝔭 a))
        = algebraMap (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) (Ideal.Quotient.mk 𝔭 a)
      show (Ideal.Quotient.mk 𝔓) (BSD_C2_restrictRingEquiv σ.1
          (algebraMap (𝓞 K) (𝓞 L) a))
        = Ideal.Quotient.mk 𝔓 (algebraMap (𝓞 K) (𝓞 L) a)
      rw [BSD_C2_restrict_algebraMap])

omit [IsGalois K L] in
/-- **C2d §4 — the residue equivalence on representatives.** -/
theorem BSD_C2d_residueEquiv_mk
    (σ : ↥(BSD_C2_decompositionGroup (K := K) 𝔓)) (x : 𝓞 L) :
    BSD_C2d_residueEquiv (𝔭 := 𝔭) σ (Ideal.Quotient.mk 𝔓 x)
      = Ideal.Quotient.mk 𝔓 (BSD_C2_restrictRingEquiv σ.1 x) :=
  Ideal.quotientEquiv_mk 𝔓 𝔓 (BSD_C2_restrictRingEquiv σ.1)
    ((BSD_C2_mem_decompositionGroup _ 𝔓).mp σ.2).symm x

/-- **C2d §4 — the residue action homomorphism** of the
decomposition group on the residue field. -/
noncomputable def BSD_C2d_residueHom :
    ↥(BSD_C2_decompositionGroup (K := K) 𝔓)
      →* ((𝓞 L ⧸ 𝔓) ≃ₐ[𝓞 K ⧸ 𝔭] (𝓞 L ⧸ 𝔓)) where
  toFun := BSD_C2d_residueEquiv (𝔭 := 𝔭)
  map_one' := by
    ext w
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective w
    rw [BSD_C2d_residueEquiv_mk]
    show Ideal.Quotient.mk 𝔓
        (BSD_C2_restrictRingEquiv
          ((1 : ↥(BSD_C2_decompositionGroup (K := K) 𝔓)) : L ≃ₐ[K] L) x)
      = Ideal.Quotient.mk 𝔓 x
    congr 1
  map_mul' := by
    intro σ τ
    ext w
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective w
    rw [AlgEquiv.mul_apply, BSD_C2d_residueEquiv_mk, BSD_C2d_residueEquiv_mk,
      BSD_C2d_residueEquiv_mk]
    congr 1

omit [IsGalois K L] in
/-- **C2d §4 — the kernel of the residue action is `G₀`:**
an element of the decomposition group acts trivially on the
residue field iff it is congruent to the identity modulo
`𝔓`, which is the defining condition of
`BSD_C2_ramificationGroup 𝔓 0` (C2c (D4) at `i = 0`). -/
theorem BSD_C2d_residueHom_ker :
    MonoidHom.ker (BSD_C2d_residueHom (L := L) (𝔭 := 𝔭) (𝔓 := 𝔓))
      = (BSD_C2_ramificationGroup (K := K) 𝔓 0).subgroupOf
        (BSD_C2_decompositionGroup (K := K) 𝔓) := by
  ext σ
  constructor
  · intro hσ
    rw [MonoidHom.mem_ker] at hσ
    rw [Subgroup.mem_subgroupOf]
    intro x
    have h1 : BSD_C2d_residueEquiv (𝔭 := 𝔭) σ (Ideal.Quotient.mk 𝔓 x)
        = Ideal.Quotient.mk 𝔓 x := by
      have h2 : BSD_C2d_residueHom (L := L) (𝔭 := 𝔭) (𝔓 := 𝔓) σ = 1 := hσ
      rw [show BSD_C2d_residueEquiv (𝔭 := 𝔭) σ
          = BSD_C2d_residueHom (L := L) (𝔭 := 𝔭) (𝔓 := 𝔓) σ from rfl, h2, AlgEquiv.one_apply]
    rw [BSD_C2d_residueEquiv_mk] at h1
    have hmem := (Ideal.Quotient.eq).mp h1
    simpa using hmem
  · intro hσ
    rw [Subgroup.mem_subgroupOf] at hσ
    rw [MonoidHom.mem_ker]
    ext w
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective w
    show BSD_C2d_residueEquiv (𝔭 := 𝔭) σ (Ideal.Quotient.mk 𝔓 x)
      = (1 : (𝓞 L ⧸ 𝔓) ≃ₐ[𝓞 K ⧸ 𝔭] (𝓞 L ⧸ 𝔓)) (Ideal.Quotient.mk 𝔓 x)
    rw [BSD_C2d_residueEquiv_mk]
    show Ideal.Quotient.mk 𝔓 (BSD_C2_restrictRingEquiv σ.1 x)
      = Ideal.Quotient.mk 𝔓 x
    rw [Ideal.Quotient.eq]
    have hmem : ∀ x : 𝓞 L, BSD_C2_restrictRingEquiv σ.1 x - x ∈ 𝔓 ^ (0 + 1) :=
      hσ
    simpa using hmem x

end ResidueAction

/-! ### §5. (L7b) step 2 — the index bound `[G₋₁ : G₀] ≤ f` -/

section IndexBound

variable [IsGalois K L] {𝔭 : Ideal (𝓞 K)} [𝔭.IsMaximal] {𝔓 : Ideal (𝓞 L)}
  [𝔓.IsPrime] [𝔓.IsMaximal]
  [Fact (𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)]

omit [IsGalois K L] in
---
--- Budget disclosure (T2 precedent): the residue-field instance
--- synthesis in this proof exceeds the default
--- `synthInstance.maxHeartbeats`; the pair below widens it for
--- this declaration only.
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **C2d §5 — the index bound:** the quotient of the
decomposition group by `G₀` embeds (§4: the residue action,
whose kernel is `G₀`) in the automorphism group of the residue
field extension, and that group has cardinal `f` (the residue
extension is Galois, as an extension of finite fields, and its
degree is the inertia degree, §1's algebra-map formula). -/
theorem BSD_C2d_card_quotient_le (h𝔓0 : 𝔓 ≠ ⊥) :
    Nat.card (↥(BSD_C2_decompositionGroup (K := K) 𝔓) ⧸
        (BSD_C2_ramificationGroup (K := K) 𝔓 0).subgroupOf
          (BSD_C2_decompositionGroup (K := K) 𝔓))
      ≤ Ideal.inertiaDeg' 𝔭 𝔓 := by
  haveI : Finite (𝓞 L ⧸ 𝔓) := BSD_B4_finite_quotient h𝔓0
  haveI : IsScalarTower (𝓞 K) (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) :=
    IsScalarTower.of_algebraMap_eq (fun x => rfl)
  have hker : (BSD_C2d_residueHom (L := L) (𝔭 := 𝔭) (𝔓 := 𝔓)).ker
      = (BSD_C2_ramificationGroup (K := K) 𝔓 0).subgroupOf
          (BSD_C2_decompositionGroup (K := K) 𝔓) :=
    BSD_C2d_residueHom_ker
  have h1 : Nat.card (↥(BSD_C2_decompositionGroup (K := K) 𝔓) ⧸
        (BSD_C2_ramificationGroup (K := K) 𝔓 0).subgroupOf
          (BSD_C2_decompositionGroup (K := K) 𝔓))
      = Nat.card ↥(BSD_C2d_residueHom (L := L) (𝔭 := 𝔭) (𝔓 := 𝔓)).range := by
    rw [← hker]
    exact Nat.card_congr
      (QuotientGroup.quotientKerEquivRange (BSD_C2d_residueHom (L := L) (𝔭 := 𝔭) (𝔓 := 𝔓))).toEquiv
  have h2 : Nat.card ↥(BSD_C2d_residueHom (L := L) (𝔭 := 𝔭) (𝔓 := 𝔓)).range
      ≤ Nat.card ((𝓞 L ⧸ 𝔓) ≃ₐ[𝓞 K ⧸ 𝔭] (𝓞 L ⧸ 𝔓)) :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  have hfact : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭 := Fact.out
  haveI : 𝔓.LiesOver 𝔭 := ⟨hfact.symm⟩
  have h3 : Nat.card ((𝓞 L ⧸ 𝔓) ≃ₐ[𝓞 K ⧸ 𝔭] (𝓞 L ⧸ 𝔓))
      = Ideal.inertiaDeg' 𝔭 𝔓 := by
    have e1 : Nat.card ((𝓞 L ⧸ 𝔓) ≃ₐ[𝓞 K ⧸ 𝔭] (𝓞 L ⧸ 𝔓))
        = Module.finrank (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) := by
      have h := IsGalois.card_aut_eq_finrank (F := 𝓞 K ⧸ 𝔭) (E := 𝓞 L ⧸ 𝔓)
      exact h
    have e2 : Module.finrank (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓)
        = Ideal.inertiaDeg' 𝔭 𝔓 :=
      (Ideal.inertiaDeg'_algebraMap 𝔭 𝔓).symm
    exact e1.trans e2
  rw [h1]
  exact h2.trans_eq h3

---
--- Budget disclosure (T2 precedent): the residue-field
--- instance synthesis in this proof exceeds the default
--- `synthInstance.maxHeartbeats`; the pair below widens it
--- for this declaration only.
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
omit [IsScalarTower ℚ K L] [FiniteDimensional K L] [IsGalois K L]
  [𝔓.IsPrime] in
/-- **C2d §5 — the inertia degree is positive:** it is the
degree of the residue field extension (§1's algebra-map
formula), and the residue field is nontrivial. -/
theorem BSD_C2d_inertiaDeg_pos (h𝔓0 : 𝔓 ≠ ⊥) :
    0 < Ideal.inertiaDeg' 𝔭 𝔓 := by
  have hfact : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭 := Fact.out
  haveI : 𝔓.LiesOver 𝔭 := ⟨hfact.symm⟩
  haveI : Finite (𝓞 L ⧸ 𝔓) := BSD_B4_finite_quotient h𝔓0
  haveI : Nontrivial (𝓞 L ⧸ 𝔓) := ⟨(1 : 𝓞 L ⧸ 𝔓), 0, one_ne_zero⟩
  haveI : IsScalarTower (𝓞 K) (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) :=
    IsScalarTower.of_algebraMap_eq (fun x => rfl)
  rw [Ideal.inertiaDeg'_algebraMap]
  exact Module.finrank_pos

end IndexBound

/-! ### §6. (L7b) step 3 — the tower identity and the fixed-field count -/

section FactorizationMap

variable {K' : Type*} {L' : Type*} [Field K'] [Field L'] [NumberField K']
  [NumberField L'] [Algebra K' L'] [IsScalarTower ℚ K' L']
  [FiniteDimensional K' L']

/-- **C2d §6 — multiplicativity of the factorisation under
extension of scalars** (the general-ideal form of B4 §6's
principal case): for `I ≠ ⊥` in `𝓞 K'` and a prime `𝔔 ≠ ⊥`
of `𝓞 L'` whose comap is nonzero, the factorisation of the
extended ideal at `𝔔` is the ramification index over the
comap times the factorisation of `I` at the comap. Proved by
transporting the factorisation product decomposition of `I`
(T4) along the algebra map and collapsing the sum over the
support: only the prime over the comap contributes (B4 §0.2),
the others vanish (a prime mapping into `𝔔` lies over the
comap). -/
theorem BSD_C2d_factorization_map {I : Ideal (𝓞 K')} (hI : I ≠ ⊥)
    {𝔔 : Ideal (𝓞 L')} (h𝔔 : 𝔔.IsPrime) (h𝔔0 : 𝔔 ≠ ⊥)
    (h𝔔c0 : 𝔔.comap (algebraMap (𝓞 K') (𝓞 L')) ≠ ⊥) :
    factorization (I.map (algebraMap (𝓞 K') (𝓞 L'))) 𝔔
      = Ideal.ramificationIdx'
          (𝔔.comap (algebraMap (𝓞 K') (𝓞 L'))) 𝔔
        * factorization I (𝔔.comap (algebraMap (𝓞 K') (𝓞 L'))) := by
  classical
  have hI0' : I ≠ 0 := by
    simpa only [Ideal.zero_eq_bot] using hI
  have hprod : (factorization I).prod (fun 𝔭₀ n => 𝔭₀ ^ n) = I :=
    BSD_T4_factorization_prod_K I hI
  have hmapprod : ∀ (s : Finset (Ideal (𝓞 K')))
      (g : Ideal (𝓞 K') → Ideal (𝓞 K')),
      (∏ 𝔭₀ ∈ s, g 𝔭₀).map (algebraMap (𝓞 K') (𝓞 L'))
        = ∏ 𝔭₀ ∈ s, (g 𝔭₀).map (algebraMap (𝓞 K') (𝓞 L')) := by
    intro s g
    induction s using Finset.induction with
    | empty =>
        rw [Finset.prod_empty, Finset.prod_empty, Ideal.one_eq_top,
          Ideal.map_top, Ideal.one_eq_top]
    | @insert b s hb ih =>
        rw [Finset.prod_insert hb, Ideal.map_mul, ih, Finset.prod_insert hb]
  have hfactor : factorization (I.map (algebraMap (𝓞 K') (𝓞 L'))) 𝔔
      = ∑ 𝔭₀ ∈ (factorization I).support,
          factorization I 𝔭₀
            * factorization (𝔭₀.map (algebraMap (𝓞 K') (𝓞 L'))) 𝔔 := by
    have e1 : I.map (algebraMap (𝓞 K') (𝓞 L'))
        = ∏ 𝔭₀ ∈ (factorization I).support,
            (𝔭₀ ^ (factorization I 𝔭₀)).map
              (algebraMap (𝓞 K') (𝓞 L')) := by
      conv_lhs => rw [← hprod]
      show ((factorization I).prod (fun 𝔭₀ n => 𝔭₀ ^ n)).map
            (algebraMap (𝓞 K') (𝓞 L'))
          = ∏ 𝔭₀ ∈ (factorization I).support,
              (𝔭₀ ^ (factorization I 𝔭₀)).map
                (algebraMap (𝓞 K') (𝓞 L'))
      rw [show ((factorization I).prod (fun 𝔭₀ n => 𝔭₀ ^ n))
          = ∏ 𝔭₀ ∈ (factorization I).support,
              𝔭₀ ^ (factorization I 𝔭₀) from by
            unfold Finsupp.prod
            rfl,
        hmapprod]
    rw [e1, BSD_B4_factorization_prod_apply _ _ _ (fun 𝔭₀ h𝔭₀ => by
      have h𝔭₀0 : 𝔭₀ ≠ ⊥ := by
        have hmem : 𝔭₀ ∈ UniqueFactorizationMonoid.normalizedFactors I := by
          rw [← Multiset.count_pos, ← factorization_eq_count]
          exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h𝔭₀)
        have hprime : Prime 𝔭₀ :=
          (UniqueFactorizationMonoid.mem_normalizedFactors_iff hI0').mp
            hmem |>.1
        intro hbot
        rw [hbot] at hprime
        exact hprime.ne_zero rfl
      rw [Ideal.map_pow]
      exact BSD_B4_pow_ne_bot (BSD_T1_map_ne_bot h𝔭₀0) _)]
    refine Finset.sum_congr rfl fun 𝔭₀ _ => ?_
    rw [Ideal.map_pow, BSD_B4_factorization_pow_apply]
  rw [hfactor]
  have hprime_of_mem : ∀ 𝔭₀ ∈ (factorization I).support,
      𝔭₀.IsPrime ∧ 𝔭₀ ≠ ⊥ := by
    intro 𝔭₀ h𝔭₀
    have hmem : 𝔭₀ ∈ UniqueFactorizationMonoid.normalizedFactors I := by
      rw [← Multiset.count_pos, ← factorization_eq_count]
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h𝔭₀)
    have hprime : Prime 𝔭₀ :=
      (UniqueFactorizationMonoid.mem_normalizedFactors_iff hI0').mp
        hmem |>.1
    refine ⟨Ideal.isPrime_of_prime hprime, fun hbot => by
      rw [hbot] at hprime
      exact hprime.ne_zero rfl⟩
  have hvanish : ∀ 𝔭₀ ∈ (factorization I).support,
      𝔭₀ ≠ 𝔔.comap (algebraMap (𝓞 K') (𝓞 L')) →
      factorization (𝔭₀.map (algebraMap (𝓞 K') (𝓞 L'))) 𝔔 = 0 := by
    intro 𝔭₀ h𝔭₀ hne
    have hdata := hprime_of_mem 𝔭₀ h𝔭₀
    by_contra hne0
    have hle : 𝔭₀.map (algebraMap (𝓞 K') (𝓞 L')) ≤ 𝔔 :=
      BSD_B4_le_of_factorization_ne_zero (BSD_T1_map_ne_bot hdata.2) hne0
    have hle2 : 𝔭₀ ≤ 𝔔.comap (algebraMap (𝓞 K') (𝓞 L')) :=
      Ideal.le_comap_of_map_le hle
    have hnetop : 𝔔.comap (algebraMap (𝓞 K') (𝓞 L')) ≠ ⊤ := by
      intro htop
      have h1 : (1 : 𝓞 K') ∈ 𝔔.comap (algebraMap (𝓞 K') (𝓞 L')) := by
        rw [htop]; exact trivial
      rw [Ideal.mem_comap, map_one] at h1
      exact h𝔔.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    exact hne ((hdata.1.isMaximal hdata.2).eq_of_le hnetop hle2)
  by_cases hmem : 𝔔.comap (algebraMap (𝓞 K') (𝓞 L'))
      ∈ (factorization I).support
  · rw [Finset.sum_eq_single_of_mem _ hmem (fun 𝔭₀ h𝔭₀ hne => by
      rw [hvanish 𝔭₀ h𝔭₀ hne, mul_zero])]
    rw [mul_comm, BSD_B4_ramificationIdx_eq_factorization h𝔔c0 h𝔔 h𝔔0]
  · rw [Finset.sum_eq_zero (fun 𝔭₀ h𝔭₀ => by
      rw [hvanish 𝔭₀ h𝔭₀ (fun h => hmem (h ▸ h𝔭₀)), mul_zero]),
      Finsupp.notMem_support_iff.mp hmem, mul_zero]

end FactorizationMap

/-- **C2d §6 — the fixed field's ring-of-integers map is the
algebra map:** C2gen's `BSD_C2Gen_ringOfIntegersMap` (the
pin's `RingOfIntegers.mapRingHom` of the fixed field's
inclusion) agrees with the algebra map on rings of integers,
so C2gen's fixed-field results can be consumed in
`algebraMap` form. -/
theorem BSD_C2d_ringOfIntegersMap_fixedField (H : Subgroup (L ≃ₐ[K] L)) :
    BSD_C2Gen_ringOfIntegersMap H
      = algebraMap (𝓞 (BSD_C2Gen_fixedField H)) (𝓞 L) := by
  ext b
  rw [BSD_C2Gen_ringOfIntegersMap_spec]
  rfl

section FixedField

variable [IsGalois K L] {𝔭 : Ideal (𝓞 K)} [𝔭.IsMaximal] {𝔓 : Ideal (𝓞 L)}
  [𝔓.IsPrime]

omit [IsGalois K L] [𝔭.IsMaximal] in
/-- **C2d §6 — the prime below `𝔓` over the inertia fixed
field is nonzero:** a nonzero element of `𝔭` maps to a
nonzero element of `𝓞 F₀` (injectivity) lying in the comap
(the `𝓞`-tower identity and `𝔓` lying over `𝔭`). -/
theorem BSD_C2d_comap_fixedField_ne_bot (h𝔭0 : 𝔭 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) :
    𝔓.comap (algebraMap
      (𝓞 (BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
      (𝓞 L)) ≠ ⊥ := by
  classical
  haveI : NumberField ↥(BSD_C2Gen_fixedField
      (BSD_C2_ramificationGroup (K := K) 𝔓 0)) :=
    { to_charZero := inferInstance,
      to_finiteDimensional := FiniteDimensional.trans ℚ K _ }
  haveI : IsScalarTower (𝓞 K)
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
      (𝓞 L) :=
    IsScalarTower.of_algebraMap_eq (fun x => by
      apply Subtype.ext
      show algebraMap ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L
          (algebraMap K ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 0)) (x : K))
        = algebraMap K L (x : K)
      rw [← IsScalarTower.algebraMap_apply K
        ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L])
  obtain ⟨a, ha𝔭, ha0⟩ : ∃ a ∈ 𝔭, a ≠ 0 := by
    by_contra h
    push_neg at h
    exact h𝔭0 (le_antisymm
      (fun x hx => Ideal.mem_bot.mpr (h x hx)) bot_le)
  haveI : NoZeroSMulDivisors (𝓞 K)
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) :=
    BSD_A2_noZeroSMulDivisors_ringOfIntegers
  have haF0 : algebraMap (𝓞 K)
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
        a ≠ 0 :=
    fun hzero => ha0 ((FaithfulSMul.algebraMap_injective (𝓞 K) _)
      (by rw [hzero, map_zero]))
  have hmem : algebraMap (𝓞 K)
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))) a
      ∈ 𝔓.comap (algebraMap
        (𝓞 ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L)) := by
    rw [Ideal.mem_comap, ← IsScalarTower.algebraMap_apply (𝓞 K)
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
      (𝓞 L)]
    have hcomp : a ∈ 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) :=
      h𝔓𝔭.symm ▸ ha𝔭
    exact Ideal.mem_comap.mp hcomp
  intro hbot
  rw [hbot] at hmem
  exact haF0 (Ideal.mem_bot.mp hmem)

omit [𝔭.IsMaximal] in
/-- **C2d §6 — over the inertia fixed field, `𝔓` is the only
prime above the prime below it:** any other such prime is
carried to `𝔓` by an `F₀`-automorphism (§2 transitivity at
`(F₀, L)`); that automorphism, read as a `K`-automorphism,
fixes `F₀` pointwise, so it lies in the fixing subgroup of
`F₀`, which is `G₀` itself (Galois theory at the pin); and
`G₀ ≤ G₋₁` (C2c (L4)) then fixes `𝔓`. -/
theorem BSD_C2d_primesAbove_fixedField (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) :
    BSD_T1_primesAbove (K := ↥(BSD_C2Gen_fixedField
        (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (L := L)
      (𝔓.comap (algebraMap
        (𝓞 ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L)))
    = {𝔓} := by
  classical
  haveI : NumberField ↥(BSD_C2Gen_fixedField
      (BSD_C2_ramificationGroup (K := K) 𝔓 0)) :=
    { to_charZero := inferInstance,
      to_finiteDimensional := FiniteDimensional.trans ℚ K _ }
  have hF0 : 𝔓.comap (algebraMap
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
      (𝓞 L)) ≠ ⊥ :=
    BSD_C2d_comap_fixedField_ne_bot h𝔭0 h𝔓𝔭
  have hFmax : (𝔓.comap (algebraMap
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
      (𝓞 L))).IsMaximal :=
    (inferInstance : (𝔓.comap (algebraMap
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
      (𝓞 L))).IsPrime).isMaximal hF0
  have h𝔓mem : 𝔓 ∈ BSD_T1_primesAbove (K := ↥(BSD_C2Gen_fixedField
        (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (L := L)
      (𝔓.comap (algebraMap
        (𝓞 ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) :=
    (BSD_T1_mem_primesAbove hFmax hF0).mpr ⟨inferInstance, h𝔓0, rfl⟩
  apply Finset.eq_singleton_iff_unique_mem.mpr
  refine ⟨h𝔓mem, fun 𝔔 h𝔔 => ?_⟩
  obtain ⟨τ, hτ⟩ := BSD_C2_exists_map_restrict_eq hFmax hF0 h𝔓mem h𝔔
  -- τ as a K-automorphism lies in the fixing subgroup of F₀, hence in G₀.
  set σ₀ := (IntermediateField.fixingSubgroupEquiv
    (BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))).symm τ
    with hσ₀def
  have hσmem : σ₀.1 ∈ BSD_C2_ramificationGroup (K := K) 𝔓 0 := by
    have h2 := IntermediateField.fixingSubgroup_fixedField
      (H := BSD_C2_ramificationGroup (K := K) 𝔓 0)
    have h3 : σ₀.1 ∈ IntermediateField.fixingSubgroup
        (IntermediateField.fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0)) := σ₀.2
    rwa [h2] at h3
  have hfix : Ideal.map (BSD_C2_restrictRingEquiv σ₀.1) 𝔓 = 𝔓 :=
    (BSD_C2_mem_decompositionGroup σ₀.1 𝔓).mpr
      ((BSD_C2_ramificationGroup_le_decompositionGroup 𝔓 0) hσmem)
  have hrestr : BSD_C2_restrictRingEquiv τ = BSD_C2_restrictRingEquiv σ₀.1 := by
    ext x
    rw [BSD_C2_restrictRingEquiv_coe, BSD_C2_restrictRingEquiv_coe, hσ₀def]
    rfl
  rw [hrestr, hfix] at hτ
  exact hτ.symm

/-- **C2d §6 — the fixed-field count:** `|G₀| = [L : F₀]`.
The fixing subgroup of the inertia fixed field `F₀` is `G₀`
itself (Galois theory at the pin), so `G₀` is the
automorphism group of `L` over `F₀`, whose cardinal is the
degree. -/
theorem BSD_C2d_card_fixedField :
    Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0)
      = Module.finrank
          ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))
          L := by
  classical
  have h2 := IntermediateField.fixingSubgroup_fixedField
    (H := BSD_C2_ramificationGroup (K := K) 𝔓 0)
  have e1 : Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0)
      = Nat.card (L ≃ₐ[↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0))] L) := by
    conv_lhs => rw [← h2]
    exact Nat.card_congr (IntermediateField.fixingSubgroupEquiv
      (BSD_C2Gen_fixedField
        (BSD_C2_ramificationGroup (K := K) 𝔓 0))).toEquiv
  have e2 : Nat.card (L ≃ₐ[↥(BSD_C2Gen_fixedField
        (BSD_C2_ramificationGroup (K := K) 𝔓 0))] L)
      = Module.finrank
          ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))
          L := by
    have h := IsGalois.card_aut_eq_finrank
      (F := ↥(BSD_C2Gen_fixedField
        (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (E := L)
    exact h
  exact e1.trans e2

---
--- Budget disclosure (T2 precedent): assembling the squeeze
--- over the fixed field exceeds the default instance and
--- elaboration budgets; the pair below widens them for this
--- declaration only.
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **C2d §6 — (L7), second cardinal:** in the Galois case,
`G₀` has cardinal `e`. The squeeze: `|G₋₁| = e * f` (§3) and
`|G₋₁| = [G₋₁ : G₀] * |G₀|` with `[G₋₁ : G₀] ≤ f` (§5) give
`e ≤ |G₀|`; over the inertia fixed field `F₀`, the
fundamental identity at the unique prime above `𝔓`'s comap
(the singleton above) gives `|G₀| = [L : F₀] = e₂ * f₂` with
`f₂ = 1` (C2gen: the residue degree over the inertia fixed
field is `1`), and the tower identity `e = e₂ * e₁` (§6's
factorisation multiplicativity at `(K, F₀)`) with
`e₁ ≥ 1` gives `|G₀| = e₂ ≤ e`. -/
theorem BSD_C2_card_ramificationGroup_zero (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) :
    Nat.card (BSD_C2_ramificationGroup (K := K) 𝔓 0)
      = Ideal.ramificationIdx' 𝔭 𝔓 := by
  classical
  haveI : Fact (𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) := ⟨h𝔓𝔭⟩
  haveI : 𝔓.IsMaximal := BSD_T1_isMaximal_of_mem_primesAbove inferInstance
    h𝔭0 ((BSD_T1_mem_primesAbove inferInstance h𝔭0).mpr
      ⟨inferInstance, h𝔓0, h𝔓𝔭⟩)
  haveI : NumberField ↥(BSD_C2Gen_fixedField
      (BSD_C2_ramificationGroup (K := K) 𝔓 0)) :=
    { to_charZero := inferInstance,
      to_finiteDimensional := FiniteDimensional.trans ℚ K _ }
  haveI : IsScalarTower (𝓞 K)
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
      (𝓞 L) :=
    IsScalarTower.of_algebraMap_eq (fun x => by
      apply Subtype.ext
      show algebraMap ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L
          (algebraMap K ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 0)) (x : K))
        = algebraMap K L (x : K)
      rw [← IsScalarTower.algebraMap_apply K
        ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L])
  have hF0 : 𝔓.comap (algebraMap
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
      (𝓞 L)) ≠ ⊥ :=
    BSD_C2d_comap_fixedField_ne_bot h𝔭0 h𝔓𝔭
  have hFmax : (𝔓.comap (algebraMap
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
      (𝓞 L))).IsMaximal :=
    (inferInstance : (𝔓.comap (algebraMap
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
      (𝓞 L))).IsPrime).isMaximal hF0
  -- (i) The lower bound `e ≤ |G₀|`.
  have hD : Nat.card ↥(BSD_C2_decompositionGroup (K := K) 𝔓)
      = Nat.card (↥(BSD_C2_decompositionGroup (K := K) 𝔓) ⧸
          (BSD_C2_ramificationGroup (K := K) 𝔓 0).subgroupOf
            (BSD_C2_decompositionGroup (K := K) 𝔓))
        * Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup
      ((BSD_C2_ramificationGroup (K := K) 𝔓 0).subgroupOf
        (BSD_C2_decompositionGroup (K := K) 𝔓))
    rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      (BSD_C2_ramificationGroup_le_decompositionGroup 𝔓 0)).toEquiv] at h
  have hfpos : 0 < Ideal.inertiaDeg' 𝔭 𝔓 :=
    BSD_C2d_inertiaDeg_pos h𝔓0
  have hlower : Ideal.ramificationIdx' 𝔭 𝔓
      ≤ Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) := by
    have hle : Ideal.ramificationIdx' 𝔭 𝔓
          * Ideal.inertiaDeg' 𝔭 𝔓
        ≤ Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0)
          * Ideal.inertiaDeg' 𝔭 𝔓 := by
      calc Ideal.ramificationIdx' 𝔭 𝔓
            * Ideal.inertiaDeg' 𝔭 𝔓
          = Nat.card ↥(BSD_C2_decompositionGroup (K := K) 𝔓) :=
            (BSD_C2_card_decompositionGroup h𝔭0 h𝔓0 h𝔓𝔭).symm
        _ = Nat.card (↥(BSD_C2_decompositionGroup (K := K) 𝔓) ⧸
              (BSD_C2_ramificationGroup (K := K) 𝔓 0).subgroupOf
                (BSD_C2_decompositionGroup (K := K) 𝔓))
            * Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) := hD
        _ ≤ Ideal.inertiaDeg' 𝔭 𝔓
            * Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) :=
            Nat.mul_le_mul (BSD_C2d_card_quotient_le h𝔓0) le_rfl
        _ = Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0)
            * Ideal.inertiaDeg' 𝔭 𝔓 :=
            Nat.mul_comm _ _
    exact Nat.le_of_mul_le_mul_right hle hfpos
  -- (ii) The fixed-field count `|G₀| = e₂`.
  have hF0card : Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0)
      = Module.finrank
          ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))
          L :=
    BSD_C2d_card_fixedField
  have hsumF : Module.finrank
        ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L
      = Ideal.ramificationIdx'
          (𝔓.comap (algebraMap
            (𝓞 ↥(BSD_C2Gen_fixedField
              (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) 𝔓
        * Ideal.inertiaDeg'
            (𝔓.comap (algebraMap
              (𝓞 ↥(BSD_C2Gen_fixedField
                (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) 𝔓 := by
    haveI : IsIntegralClosure (𝓞 L)
        (𝓞 ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0))) L :=
      IsIntegralClosure.tower_top (R := ℤ)
    haveI : IsScalarTower
        (𝓞 ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L) L :=
      BSD_A2_isScalarTower_ringOfIntegers
    haveI : IsNoetherian
        (𝓞 ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L) :=
      IsIntegralClosure.isNoetherian
        (𝓞 ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
        ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))
        L (𝓞 L)
    have h := Ideal.sum_ramification_inertia
      ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)) L
      (R := 𝓞 ↥(BSD_C2Gen_fixedField
        (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
      (S := 𝓞 L)
      (p := 𝔓.comap (algebraMap
        (𝓞 ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) hF0
    have hfin : IsDedekindDomain.primesOverFinset
          (𝔓.comap (algebraMap
            (𝓞 ↥(BSD_C2Gen_fixedField
              (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) (𝓞 L)
        = BSD_T1_primesAbove
            (𝔓.comap (algebraMap
              (𝓞 ↥(BSD_C2Gen_fixedField
                (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) := by
      ext 𝔔
      rw [IsDedekindDomain.mem_primesOverFinset_iff hF0]
      constructor
      · intro h𝔔
        exact (BSD_T1_mem_primesAbove hFmax hF0).mpr
          ⟨h𝔔.1, Ideal.ne_bot_of_mem_primesOver hF0 h𝔔, h𝔔.2.over.symm⟩
      · intro h𝔔
        obtain ⟨h1, h2, h3⟩ := (BSD_T1_mem_primesAbove hFmax hF0).mp h𝔔
        exact ⟨h1, ⟨h3.symm⟩⟩
    rw [hfin,
      BSD_C2d_primesAbove_fixedField h𝔭0 h𝔓0 h𝔓𝔭,
      Finset.sum_singleton] at h
    exact h.symm
  have hf2 : Ideal.inertiaDeg'
        (𝔓.comap (algebraMap
          (𝓞 ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) 𝔓
      = 1 := by
    haveI : (𝔓.comap (BSD_C2Gen_ringOfIntegersMap
        (BSD_C2_ramificationGroup (K := K) 𝔓 0))).IsMaximal := by
      rw [BSD_C2d_ringOfIntegersMap_fixedField]
      exact hFmax
    have h := BSD_C2Gen_inertiaDeg_eq_one
      (BSD_C2_ramificationGroup (K := K) 𝔓 0) 𝔓 h𝔓0 (fun σ hσ x => by
        have hmem : ∀ x : 𝓞 L,
            BSD_C2_restrictRingEquiv σ x - x ∈ 𝔓 ^ (0 + 1) :=
          (BSD_C2_mem_ramificationGroup σ 𝔓 0).mp hσ
        simpa using hmem x)
    haveI : 𝔓.IsMaximal := Ideal.IsPrime.isMaximal inferInstance h𝔓0
    haveI := hFmax
    exact (Ideal.inertiaDeg'_eq_inertiaDeg
      (𝔓.comap (algebraMap
        (𝓞 ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) 𝔓).trans h
  -- (iii) The tower identity `e = e₂ * e₁` and `e₁ ≥ 1`.
  have hcomapK : (𝔓.comap (algebraMap
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
      (𝓞 L))).comap (algebraMap (𝓞 K)
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0))))
      = 𝔭 := by
    rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq (𝓞 K)
      (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 0)))
      (𝓞 L)]
    exact h𝔓𝔭
  have he1 : 1 ≤ Ideal.ramificationIdx'
      𝔭 (𝔓.comap (algebraMap
        (𝓞 ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) := by
    have hne : 𝔭.map (algebraMap (𝓞 K)
        (𝓞 ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0)))) ≠ 0 := by
      have h0 := BSD_T1_map_ne_bot (K := K)
        (L := ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0))) h𝔭0
      simpa only [Ideal.zero_eq_bot] using h0
    have hmem : (𝔓.comap (algebraMap
        (𝓞 ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L)))
        ∈ UniqueFactorizationMonoid.normalizedFactors
          (𝔭.map (algebraMap (𝓞 K)
            (𝓞 ↥(BSD_C2Gen_fixedField
              (BSD_C2_ramificationGroup (K := K) 𝔓 0))))) := by
      rw [UniqueFactorizationMonoid.mem_normalizedFactors_iff hne]
      refine ⟨Ideal.prime_of_isPrime hF0 hFmax.isPrime, ?_⟩
      rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap, hcomapK]
    rw [BSD_B4_ramificationIdx_eq_factorization h𝔭0 hFmax.isPrime hF0,
      factorization_eq_count]
    exact Multiset.count_pos.mpr hmem

  have htower : Ideal.ramificationIdx' 𝔭 𝔓
      = Ideal.ramificationIdx'
          (𝔓.comap (algebraMap
            (𝓞 ↥(BSD_C2Gen_fixedField
              (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) 𝔓
        * Ideal.ramificationIdx' 𝔭
            (𝔓.comap (algebraMap
              (𝓞 ↥(BSD_C2Gen_fixedField
                (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))) := by
    have hmap : (𝔭.map (algebraMap (𝓞 K)
        (𝓞 ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0))))).map
        (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L))
      = 𝔭.map (algebraMap (𝓞 K) (𝓞 L)) := by
      rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq (𝓞 K)
        (𝓞 ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (𝓞 L)]
    have h1 := BSD_C2d_factorization_map (K' := ↥(BSD_C2Gen_fixedField
        (BSD_C2_ramificationGroup (K := K) 𝔓 0))) (L' := L)
      (I := 𝔭.map (algebraMap (𝓞 K)
        (𝓞 ↥(BSD_C2Gen_fixedField
          (BSD_C2_ramificationGroup (K := K) 𝔓 0)))))
      (BSD_T1_map_ne_bot h𝔭0) inferInstance h𝔓0 hF0
    rw [hmap, ← BSD_B4_ramificationIdx_eq_factorization h𝔭0 inferInstance
      h𝔓0, ← BSD_B4_ramificationIdx_eq_factorization h𝔭0 hFmax.isPrime
      hF0] at h1
    exact h1
  -- (iv) The squeeze.
  have hupper : Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0)
      ≤ Ideal.ramificationIdx' 𝔭 𝔓 := by
    rw [hF0card, hsumF, hf2, mul_one, htower]
    exact Nat.le_mul_of_pos_right _ he1
  exact le_antisymm hupper hlower

end FixedField

/-! ### §7. (L8) — the residue map of `A_𝔓` and the action of `D` -/

section SerreResidue

variable {𝔓 : Ideal (𝓞 L)} [𝔓.IsPrime] [𝔓.IsMaximal]

omit [NumberField L] in
/-- **C2d §7 — elements outside `𝔓` map to units of the
residue field** (the input to the localisation's universal
property for the residue map). -/
theorem BSD_C2d_localizationResidue_units (𝔓 : Ideal (𝓞 L))
    [𝔓.IsPrime] [𝔓.IsMaximal] (y : 𝔓.primeCompl) :
    IsUnit (Ideal.Quotient.mk 𝔓 (y : 𝓞 L)) :=
  isUnit_iff_ne_zero.mpr (by
    rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact y.2)

/-- **C2d §7 — the residue map of the localisation:** the
canonical map `(𝓞 L)_𝔓 → 𝓞 L ⧸ 𝔓` from the universal property
of the localisation. -/
noncomputable def BSD_C2d_localizationResidue (𝔓 : Ideal (𝓞 L))
    [𝔓.IsPrime] [𝔓.IsMaximal] :
    Localization.AtPrime 𝔓 →+* (𝓞 L ⧸ 𝔓) :=
  IsLocalization.lift (BSD_C2d_localizationResidue_units 𝔓)

omit [NumberField L] in
/-- **C2d §7 — the residue map of the localisation extends the
quotient map of `𝓞 L`.** -/
theorem BSD_C2d_localizationResidue_algebraMap (𝔓 : Ideal (𝓞 L))
    [𝔓.IsPrime] [𝔓.IsMaximal] (a : 𝓞 L) :
    BSD_C2d_localizationResidue 𝔓
        (algebraMap (𝓞 L) (Localization.AtPrime 𝔓) a)
      = Ideal.Quotient.mk 𝔓 a := by
  show (IsLocalization.lift (BSD_C2d_localizationResidue_units 𝔓))
      (algebraMap (𝓞 L) (Localization.AtPrime 𝔓) a)
    = Ideal.Quotient.mk 𝔓 a
  exact IsLocalization.lift_eq _ _

/-- **C2d §7 — the canonical map `(𝓞 L)_𝔓 → L` is
injective:** two elements of `𝓞 L` with the same image in the
localisation have the same image in `L`, hence are equal. -/
theorem BSD_C2d_localizationToField_injective (𝔓 : Ideal (𝓞 L))
    [𝔓.IsPrime] :
    Function.Injective (BSD_C2_localizationToField 𝔓) := by
  show Function.Injective (IsLocalization.lift
    (BSD_C2_localizationToField_isUnit 𝔓))
  rw [IsLocalization.lift_injective_iff]
  intro x y
  constructor
  · intro h
    have h2 := congrArg (BSD_C2_localizationToField 𝔓) h
    rwa [BSD_C2_localizationToField_algebraMap,
      BSD_C2_localizationToField_algebraMap] at h2
  · intro h
    have hxy : x = y := (IsFractionRing.injective (𝓞 L) L) h
    rw [hxy]

/-- **C2d §7 — the localisation as the valuation subring:**
`(𝓞 L)_𝔓` and `A_𝔓` are the same ring, via the canonical map
to `L` (C2a §3: the underlying subring of `A_𝔓` is its
range). -/
noncomputable def BSD_C2d_localizationEquiv (𝔓 : Ideal (𝓞 L))
    [𝔓.IsPrime] (h𝔓0 : 𝔓 ≠ ⊥) :
    Localization.AtPrime 𝔓 ≃+*
      ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓0) :=
  RingEquiv.ofBijective
    ((BSD_C2_localizationToField 𝔓).codRestrict
      (BSD_C2_valuationSubringAt 𝔓 h𝔓0).toSubring
      (fun w => by
        rw [BSD_C2_valuationSubringAt_toSubring]
        exact ⟨w, rfl⟩))
    ⟨fun x y h => BSD_C2d_localizationToField_injective 𝔓
        (Subtype.ext_iff.mp h),
     fun z => by
        have hz : (z : L) ∈ (BSD_C2_valuationSubringAt 𝔓 h𝔓0).toSubring :=
          z.2
        rw [BSD_C2_valuationSubringAt_toSubring] at hz
        obtain ⟨w, hw⟩ := hz
        exact ⟨w, Subtype.ext hw⟩⟩

/-- **C2d §7 — the residue map of `A_𝔓`:** the residue map of
the localisation, transported along the identification of
`A_𝔓` with `(𝓞 L)_𝔓`. Its kernel is the maximal ideal of
`A_𝔓` (the lemma `BSD_C2d_residueMap_eq_zero_iff` below). -/
noncomputable def BSD_C2d_residueMap (𝔓 : Ideal (𝓞 L))
    [𝔓.IsPrime] [𝔓.IsMaximal] (h𝔓0 : 𝔓 ≠ ⊥) :
    ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓0) →+* (𝓞 L ⧸ 𝔓) :=
  (BSD_C2d_localizationResidue 𝔓).comp
    (BSD_C2d_localizationEquiv 𝔓 h𝔓0).symm.toRingHom

/-- **C2d §7 — the residue map on elements of `𝓞 L`** is the
quotient map. -/
theorem BSD_C2d_residueMap_algebraMap (h𝔓0 : 𝔓 ≠ ⊥) (a : 𝓞 L)
    (ha : (a : L) ∈ BSD_C2_valuationSubringAt 𝔓 h𝔓0) :
    BSD_C2d_residueMap 𝔓 h𝔓0 ⟨(a : L), ha⟩
      = Ideal.Quotient.mk 𝔓 a := by
  have h1 : (BSD_C2d_localizationEquiv 𝔓 h𝔓0)
        (algebraMap (𝓞 L) (Localization.AtPrime 𝔓) a)
      = ⟨(a : L), ha⟩ :=
    Subtype.ext (BSD_C2_localizationToField_algebraMap 𝔓 a)
  show BSD_C2d_localizationResidue 𝔓
      ((BSD_C2d_localizationEquiv 𝔓 h𝔓0).symm ⟨(a : L), ha⟩) = _
  rw [← h1, RingEquiv.symm_apply_apply]
  exact BSD_C2d_localizationResidue_algebraMap 𝔓 a

omit [NumberField L] in
/-- **C2d §7 — the residue map of the localisation on a
fraction:** `a / s` maps to `ā · s̄⁻¹` in the residue field. -/
theorem BSD_C2d_localizationResidue_mk' (𝔓 : Ideal (𝓞 L))
    [𝔓.IsPrime] [𝔓.IsMaximal] (a : 𝓞 L) (s : 𝔓.primeCompl) :
    BSD_C2d_localizationResidue 𝔓
        (IsLocalization.mk' (Localization.AtPrime 𝔓) a s)
      = Ideal.Quotient.mk 𝔓 a
        * (Ideal.Quotient.mk 𝔓 (s : 𝓞 L))⁻¹ := by
  have hs0 : Ideal.Quotient.mk 𝔓 (s : 𝓞 L) ≠ 0 := by
    rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact s.2
  show (IsLocalization.lift (BSD_C2d_localizationResidue_units 𝔓))
      (IsLocalization.mk' (Localization.AtPrime 𝔓) a s) = _
  apply (IsLocalization.lift_mk'_spec _ _ _ _).mpr
  calc Ideal.Quotient.mk 𝔓 a
      = Ideal.Quotient.mk 𝔓 a
          * (Ideal.Quotient.mk 𝔓 (s : 𝓞 L)
            * (Ideal.Quotient.mk 𝔓 (s : 𝓞 L))⁻¹) := by
        rw [mul_inv_cancel₀ hs0, mul_one]
    _ = Ideal.Quotient.mk 𝔓 (s : 𝓞 L)
          * (Ideal.Quotient.mk 𝔓 a
            * (Ideal.Quotient.mk 𝔓 (s : 𝓞 L))⁻¹) := by ring

/-- **C2d §7 — the kernel of the residue map is the maximal
ideal of `A_𝔓`.** Both sides are tested on a fraction
`a / s` (`s ∉ 𝔓`): the residue vanishes iff `a ∈ 𝔓`, and the
maximal-ideal membership is `v (a / s) = v (a) < 1`, the same
condition (C2c §5). -/
theorem BSD_C2d_residueMap_eq_zero_iff (h𝔓0 : 𝔓 ≠ ⊥)
    (z : ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓0)) :
    BSD_C2d_residueMap 𝔓 h𝔓0 z = 0 ↔
      z ∈ IsLocalRing.maximalIdeal
        ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓0) := by
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.mk'_surjective 𝔓.primeCompl
    ((BSD_C2d_localizationEquiv 𝔓 h𝔓0).symm z)
  have hzw : (BSD_C2d_localizationEquiv 𝔓 h𝔓0)
      (IsLocalization.mk' (Localization.AtPrime 𝔓) a s) = z := by
    rw [show IsLocalization.mk' (Localization.AtPrime 𝔓) a s
        = (BSD_C2d_localizationEquiv 𝔓 h𝔓0).symm z from hs]
    exact (BSD_C2d_localizationEquiv 𝔓 h𝔓0).apply_symm_apply z
  have hρ : BSD_C2d_residueMap 𝔓 h𝔓0 z
      = BSD_C2d_localizationResidue 𝔓
        (IsLocalization.mk' (Localization.AtPrime 𝔓) a s) := by
    show BSD_C2d_localizationResidue 𝔓
        ((BSD_C2d_localizationEquiv 𝔓 h𝔓0).symm z) = _
    rw [← hzw, RingEquiv.symm_apply_apply]
  have hval : (z : L) = algebraMap (𝓞 L) L a
      / algebraMap (𝓞 L) L (s : 𝓞 L) := by
    have h1 : (z : L) = BSD_C2_localizationToField 𝔓
        (IsLocalization.mk' (Localization.AtPrime 𝔓) a s) := by
      rw [← hzw]
      rfl
    rw [h1, BSD_C2_localizationToField_mk']
  have hfrac : BSD_C2d_localizationResidue 𝔓
        (IsLocalization.mk' (Localization.AtPrime 𝔓) a s) = 0
      ↔ a ∈ 𝔓 := by
    rw [BSD_C2d_localizationResidue_mk', mul_eq_zero]
    constructor
    · intro h
      rcases h with h | h
      · rwa [Ideal.Quotient.eq_zero_iff_mem] at h
      · exfalso
        exact inv_ne_zero (by
          rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
          exact s.2) h
    · intro h
      left
      rwa [Ideal.Quotient.eq_zero_iff_mem]
  have hmax : z ∈ IsLocalRing.maximalIdeal
        ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓0) ↔ a ∈ 𝔓 := by
    rw [BSD_C2_mem_maximalIdeal_valuationSubringAt 𝔓 h𝔓0, hval,
      Valuation.map_div,
      BSD_C2_valuation_algebraMap_eq_one 𝔓 h𝔓0 s.2, div_one,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_dvd,
      BSD_C2_heightOneSpectrum_asIdeal, Ideal.dvd_iff_le,
      Ideal.span_singleton_le_iff_mem]
  rw [hρ]
  exact hfrac.trans hmax.symm


/-- **C2d §7 — restriction by `σ⁻¹` undoes restriction by
`σ`** on `𝓞 L`. -/
theorem BSD_C2d_restrict_inv_restrict (σ : L ≃ₐ[K] L) (x : 𝓞 L) :
    BSD_C2_restrictRingEquiv σ⁻¹ (BSD_C2_restrictRingEquiv σ x) = x := by
  apply Subtype.ext
  show σ.symm (σ (x : L)) = (x : L)
  exact AlgEquiv.symm_apply_apply σ (x : L)

omit [𝔓.IsMaximal] in
/-- **C2d §7 — the comap form of fixing `𝔓`:** for
`σ ∈ D`, `𝔓.comap (restrict σ) = 𝔓`. -/
theorem BSD_C2d_comap_restrict (σ : L ≃ₐ[K] L)
    (hσ : σ ∈ BSD_C2_decompositionGroup (K := K) 𝔓) :
    𝔓.comap (BSD_C2_restrictRingEquiv σ) = 𝔓 := by
  have hσD : Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓 = 𝔓 :=
    (BSD_C2_mem_decompositionGroup σ 𝔓).mp hσ
  have hσi : σ⁻¹ ∈ BSD_C2_decompositionGroup (K := K) 𝔓 := inv_mem hσ
  have hσiD : Ideal.map (BSD_C2_restrictRingEquiv σ⁻¹) 𝔓 = 𝔓 :=
    (BSD_C2_mem_decompositionGroup σ⁻¹ 𝔓).mp hσi
  ext x
  simp only [Ideal.mem_comap]
  constructor
  · intro hx
    have h2 : BSD_C2_restrictRingEquiv σ⁻¹
        (BSD_C2_restrictRingEquiv σ x) ∈ 𝔓 ^ 1 :=
      BSD_C2_restrict_mem_pow_of_map_eq hσiD 1 (by rwa [pow_one])
    rwa [BSD_C2d_restrict_inv_restrict, pow_one] at h2
  · intro hx
    have h2 : BSD_C2_restrictRingEquiv σ x ∈ 𝔓 ^ 1 :=
      BSD_C2_restrict_mem_pow_of_map_eq hσD 1 (by rwa [pow_one])
    rwa [pow_one] at h2

omit [𝔓.IsMaximal] in
/-- **C2d §7 — the count characterisation of prime-power
divisibility:** for `x ≠ 0`, `k ≤ count_𝔓 (span {x})` iff
`𝔓 ^ k ∣ span {x}`, where `count_𝔓` is the Associates count
appearing in `intValuationDef`. -/
theorem BSD_C2d_count_le_iff (h𝔓0 : 𝔓 ≠ ⊥) (x : 𝓞 L) (hx : x ≠ 0)
    (k : ℕ) :
    k ≤ (Associates.mk 𝔓).count
        (Associates.mk (Ideal.span {x})).factors
      ↔ 𝔓 ^ k ∣ Ideal.span {x} := by
  have hspan0 : Ideal.span {x} ≠ ⊥ :=
    fun h => hx (Ideal.span_singleton_eq_bot.mp h)
  have h1 : Associates.mk (Ideal.span {x}) ≠ 0 :=
    Associates.mk_ne_zero.mpr
      (by simpa only [Ideal.zero_eq_bot] using hspan0)
  have h2 : Irreducible (Associates.mk 𝔓) :=
    Associates.irreducible_mk.mpr
      (UniqueFactorizationMonoid.irreducible_iff_prime.mpr
        (Ideal.prime_of_isPrime h𝔓0 inferInstance))
  rw [← Associates.prime_pow_dvd_iff_le h1 h2, ← Associates.mk_pow,
    Associates.mk_le_mk_iff_dvd]

omit [𝔓.IsMaximal] in
/-- **C2d §7 — the `𝔓`-adic valuation is invariant under
restriction by `σ ∈ D`, on `𝓞 L`:** the Associates count of
`span {σa}` at `𝔓` equals that of `span {a}`, since
`σ` preserves every `𝔓 ^ k` (C2c §0) and so does `σ⁻¹`. -/
theorem BSD_C2d_intValuationDef_restrict (h𝔓0 : 𝔓 ≠ ⊥)
    {σ : L ≃ₐ[K] L} (hσ : σ ∈ BSD_C2_decompositionGroup (K := K) 𝔓)
    (a : 𝓞 L) :
    (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).intValuationDef
        (BSD_C2_restrictRingEquiv σ a)
      = (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).intValuationDef a := by
  have hσD : Ideal.map (BSD_C2_restrictRingEquiv σ) 𝔓 = 𝔓 :=
    (BSD_C2_mem_decompositionGroup σ 𝔓).mp hσ
  have hσi : σ⁻¹ ∈ BSD_C2_decompositionGroup (K := K) 𝔓 := inv_mem hσ
  have hσiD : Ideal.map (BSD_C2_restrictRingEquiv σ⁻¹) 𝔓 = 𝔓 :=
    (BSD_C2_mem_decompositionGroup σ⁻¹ 𝔓).mp hσi
  by_cases ha : a = 0
  · simp [ha]
  · have hσa : BSD_C2_restrictRingEquiv σ a ≠ 0 :=
      fun h => ha ((BSD_C2_restrictRingEquiv σ).injective
        (by rw [h, map_zero]))
    have hcount : ∀ k : ℕ,
        k ≤ (Associates.mk 𝔓).count
            (Associates.mk (Ideal.span
              {BSD_C2_restrictRingEquiv σ a})).factors
          ↔ k ≤ (Associates.mk 𝔓).count
            (Associates.mk (Ideal.span {a})).factors := by
      intro k
      rw [BSD_C2d_count_le_iff h𝔓0 _ hσa k,
        BSD_C2d_count_le_iff h𝔓0 _ ha k, Ideal.dvd_iff_le,
        Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem,
        Ideal.span_singleton_le_iff_mem]
      constructor
      · intro h
        have h2 : BSD_C2_restrictRingEquiv σ⁻¹
            (BSD_C2_restrictRingEquiv σ a) ∈ 𝔓 ^ k :=
          BSD_C2_restrict_mem_pow_of_map_eq hσiD k h
        rwa [BSD_C2d_restrict_inv_restrict] at h2
      · intro h
        exact BSD_C2_restrict_mem_pow_of_map_eq hσD k h
    have hceq : (Associates.mk 𝔓).count
          (Associates.mk (Ideal.span
            {BSD_C2_restrictRingEquiv σ a})).factors
        = (Associates.mk 𝔓).count
          (Associates.mk (Ideal.span {a})).factors :=
      le_antisymm ((hcount _).mp le_rfl) ((hcount _).mpr le_rfl)
    rw [IsDedekindDomain.HeightOneSpectrum.intValuationDef_if_neg
        (v := BSD_C2_heightOneSpectrum 𝔓 h𝔓0) hσa,
      IsDedekindDomain.HeightOneSpectrum.intValuationDef_if_neg
        (v := BSD_C2_heightOneSpectrum 𝔓 h𝔓0) ha,
      BSD_C2_heightOneSpectrum_asIdeal, hceq]

omit [𝔓.IsMaximal] in
/-- **C2d §7 — the `𝔓`-adic valuation on `L` is invariant
under `σ ∈ D`:** write `x = a / b` with `a, b ∈ 𝓞 L` and use
the invariance on `𝓞 L`. -/
theorem BSD_C2d_valuation_restrict (h𝔓0 : 𝔓 ≠ ⊥)
    {σ : L ≃ₐ[K] L} (hσ : σ ∈ BSD_C2_decompositionGroup (K := K) 𝔓)
    (x : L) :
    (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).valuation L (σ x)
      = (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).valuation L x := by
  rcases eq_or_ne x 0 with rfl | _hx0
  · simp
  · obtain ⟨⟨a, b⟩, hb⟩ := IsLocalization.surj
      (nonZeroDivisors (𝓞 L)) x
    have hb0 : (b : 𝓞 L) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
    have hbL0 : algebraMap (𝓞 L) L (b : 𝓞 L) ≠ 0 :=
      fun h => hb0 ((IsFractionRing.injective (𝓞 L) L)
        h)
    have hσb0 : algebraMap (𝓞 L) L
        (BSD_C2_restrictRingEquiv σ (b : 𝓞 L)) ≠ 0 := by
      show ((BSD_C2_restrictRingEquiv σ (b : 𝓞 L) : 𝓞 L) : L) ≠ 0
      rw [BSD_C2_restrictRingEquiv_coe]
      exact fun h => hbL0 ((EquivLike.injective σ)
        (h.trans (map_zero σ).symm))
    have hx_eq : x = algebraMap (𝓞 L) L a
        / algebraMap (𝓞 L) L (b : 𝓞 L) :=
      (eq_div_iff_mul_eq hbL0).mpr hb
    have hσx : σ x = algebraMap (𝓞 L) L
          (BSD_C2_restrictRingEquiv σ a)
        / algebraMap (𝓞 L) L (BSD_C2_restrictRingEquiv σ (b : 𝓞 L)) := by
      apply (eq_div_iff_mul_eq hσb0).mpr
      have h3 : σ (x * algebraMap (𝓞 L) L (b : 𝓞 L))
          = σ (algebraMap (𝓞 L) L a) := congrArg σ hb
      rw [map_mul] at h3
      have h3' : σ x * algebraMap (𝓞 L) L
            (BSD_C2_restrictRingEquiv σ (b : 𝓞 L))
          = algebraMap (𝓞 L) L (BSD_C2_restrictRingEquiv σ a) := h3
      exact h3'
    rw [hσx, hx_eq, Valuation.map_div, Valuation.map_div,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.intValuation_apply,
      IsDedekindDomain.HeightOneSpectrum.intValuation_apply,
      BSD_C2d_intValuationDef_restrict h𝔓0 hσ a,
      BSD_C2d_intValuationDef_restrict h𝔓0 hσ (b : 𝓞 L),
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.intValuation_apply,
      IsDedekindDomain.HeightOneSpectrum.intValuation_apply]

/-- **C2d §7 — the action of `σ ∈ D` on `A_𝔓`:** `σ`
preserves the valuation, hence the valuation subring. -/
noncomputable def BSD_C2d_restrictValuationSubring (h𝔓0 : 𝔓 ≠ ⊥)
    {σ : L ≃ₐ[K] L} (hσ : σ ∈ BSD_C2_decompositionGroup (K := K) 𝔓) :
    ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓0) →+*
      ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓0) where
  toFun z := ⟨σ (z : L), by
    rw [BSD_C2_mem_valuationSubringAt_iff,
      BSD_C2d_valuation_restrict h𝔓0 hσ]
    exact (BSD_C2_mem_valuationSubringAt_iff 𝔓 h𝔓0 (z : L)).mp z.2⟩
  map_one' := Subtype.ext (map_one σ)
  map_mul' _ _ := Subtype.ext (map_mul σ _ _)
  map_zero' := Subtype.ext (map_zero σ)
  map_add' _ _ := Subtype.ext (map_add σ _ _)

omit [𝔓.IsMaximal] in
/-- **C2d §7 — the action on `A_𝔓` is `σ` on underlying
elements of `L`.** -/
theorem BSD_C2d_restrictValuationSubring_coe (h𝔓0 : 𝔓 ≠ ⊥)
    {σ : L ≃ₐ[K] L} (hσ : σ ∈ BSD_C2_decompositionGroup (K := K) 𝔓)
    (z : ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓0)) :
    ((BSD_C2d_restrictValuationSubring h𝔓0 hσ z
      : ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓0)) : L) = σ (z : L) :=
  rfl

omit [𝔓.IsMaximal] in
/-- **C2d §7 — a uniformizer has `intValuationDef` exactly
`ofAdd (-1)`:** its Associates count at `𝔓` is `1` — at
least `1` since `π ∈ 𝔓`, and not `2`, since `𝔓² ∤ (π)`
would force the factorisation of `(π)` at `𝔓` to be at
least `2` (B4 §2). -/
theorem BSD_C2d_intValuationDef_uniformizer (h𝔓0 : 𝔓 ≠ ⊥)
    {π : 𝓞 L} (hπ : factorization (Ideal.span {π}) 𝔓 = 1) :
    (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).intValuationDef π
      = Multiplicative.ofAdd (-1 : ℤ) := by
  have hπ0 : π ≠ 0 := BSD_B4_ne_zero_of_factorization_span_eq_one hπ
  have hspan0 : Ideal.span {π} ≠ ⊥ :=
    fun h => hπ0 (Ideal.span_singleton_eq_bot.mp h)
  have hle : Ideal.span {π} ≤ 𝔓 :=
    BSD_B4_le_of_factorization_ne_zero hspan0 (by rw [hπ]; exact one_ne_zero)
  have hc1 : 1 ≤ (Associates.mk 𝔓).count
      (Associates.mk (Ideal.span {π})).factors := by
    rw [BSD_C2d_count_le_iff h𝔓0 π hπ0 1, pow_one, Ideal.dvd_iff_le]
    exact hle
  have hc2 : ¬ 2 ≤ (Associates.mk 𝔓).count
      (Associates.mk (Ideal.span {π})).factors := by
    intro h
    rw [BSD_C2d_count_le_iff h𝔓0 π hπ0 2] at h
    have hle2 := BSD_B4_factorization_le_of_dvd
      (BSD_B4_pow_ne_bot h𝔓0 2) hspan0 h 𝔓
    rw [BSD_B4_factorization_pow_apply,
      BSD_B4_factorization_self inferInstance h𝔓0, hπ] at hle2
    norm_num at hle2
  have hc : (Associates.mk 𝔓).count
      (Associates.mk (Ideal.span {π})).factors = 1 := by omega
  rw [IsDedekindDomain.HeightOneSpectrum.intValuationDef_if_neg
      (v := BSD_C2_heightOneSpectrum 𝔓 h𝔓0) hπ0,
    BSD_C2_heightOneSpectrum_asIdeal, hc]
  exact WithZero.exp_eq_coe_ofAdd _

omit [𝔓.IsMaximal] in
/-- **C2d §7 — the uniformizer comparison:** for
`y ∈ 𝓞 L` and `n : ℕ`,
`intValuationDef y < intValuationDef (π ^ n)` iff
`y ∈ 𝔓 ^ (n + 1)`. Both sides are the Associates count
comparison `n < count_𝔓 (span {y})`. -/
theorem BSD_C2d_intValuationDef_lt_pow (h𝔓0 : 𝔓 ≠ ⊥)
    {π : 𝓞 L} (hπ : factorization (Ideal.span {π}) 𝔓 = 1)
    (y : 𝓞 L) (n : ℕ) :
    (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).intValuationDef y
        < (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).intValuationDef (π ^ n)
      ↔ y ∈ 𝔓 ^ (n + 1) := by
  have hofAdd : ∀ m : ℕ,
      (Multiplicative.ofAdd (-1 : ℤ)) ^ m
        = Multiplicative.ofAdd (-(m : ℤ)) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih]
      show Multiplicative.ofAdd (-(k : ℤ) + -1)
        = Multiplicative.ofAdd (-(((k + 1 : ℕ) : ℤ)))
      congr 1
      push_cast
      ring
  have hpow : (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).intValuationDef (π ^ n)
      = ((Multiplicative.ofAdd (-(n : ℤ)) : Multiplicative ℤ)
        : WithZero (Multiplicative ℤ)) := by
    have h1 : (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).intValuationDef (π ^ n)
        = ((BSD_C2_heightOneSpectrum 𝔓 h𝔓0).intValuationDef π) ^ n := by
      rw [← IsDedekindDomain.HeightOneSpectrum.intValuation_apply,
        ← IsDedekindDomain.HeightOneSpectrum.intValuation_apply]
      exact Valuation.map_pow
        (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).intValuation π n
    rw [h1, BSD_C2d_intValuationDef_uniformizer h𝔓0 hπ,
      ← WithZero.coe_pow, hofAdd n]
  rw [hpow]
  by_cases hy : y = 0
  · have h1 : (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).intValuationDef y
        = 0 := by
      rw [hy]
      exact IsDedekindDomain.HeightOneSpectrum.intValuationDef_zero _
    rw [h1, hy]
    constructor
    · intro _
      exact Ideal.zero_mem _
    · intro _
      exact WithZero.zero_lt_coe _
  · have hcy : (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).intValuationDef y
        = ((Multiplicative.ofAdd
            (-(((Associates.mk 𝔓).count
              (Associates.mk (Ideal.span {y})).factors : ℕ) : ℤ))
            : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
      rw [IsDedekindDomain.HeightOneSpectrum.intValuationDef_if_neg
          (v := BSD_C2_heightOneSpectrum 𝔓 h𝔓0) hy,
        BSD_C2_heightOneSpectrum_asIdeal]
      exact WithZero.exp_eq_coe_ofAdd _
    rw [hcy, WithZero.coe_lt_coe]
    show (-(((Associates.mk 𝔓).count
          (Associates.mk (Ideal.span {y})).factors : ℕ) : ℤ)
        < (-(n : ℤ))) ↔ y ∈ 𝔓 ^ (n + 1)
    constructor
    · intro h
      have h2 : n + 1 ≤ (Associates.mk 𝔓).count
          (Associates.mk (Ideal.span {y})).factors := by
        have h3 : (n : ℤ) < ((Associates.mk 𝔓).count
            (Associates.mk (Ideal.span {y})).factors : ℤ) := by omega
        exact_mod_cast h3
      rwa [BSD_C2d_count_le_iff h𝔓0 y hy (n + 1), Ideal.dvd_iff_le,
        Ideal.span_singleton_le_iff_mem] at h2
    · intro h
      have h2 : n + 1 ≤ (Associates.mk 𝔓).count
          (Associates.mk (Ideal.span {y})).factors := by
        rw [BSD_C2d_count_le_iff h𝔓0 y hy (n + 1), Ideal.dvd_iff_le,
          Ideal.span_singleton_le_iff_mem]
        exact h
      have h3 : (n : ℤ) < ((Associates.mk 𝔓).count
          (Associates.mk (Ideal.span {y})).factors : ℤ) := by
        exact_mod_cast (Nat.lt_of_succ_le h2)
      exact neg_lt_neg h3


/-- **C2d §7 — `G₀` acts trivially on the residue field
through `A_𝔓`:** for `σ ∈ G₀` and `z ∈ A_𝔓`,
`ρ (σ_A z) = ρ z`. Write `z = a / s`; the numerator of
`σ_A z - z` is `(σa - a) · s + a · (s - σs) ∈ 𝔓` by the
`i = 0` case of the (D4) membership condition, and the
denominator has valuation `1`. -/
theorem BSD_C2d_residueMap_restrict (h𝔓0 : 𝔓 ≠ ⊥)
    {σ : L ≃ₐ[K] L} (hσD : σ ∈ BSD_C2_decompositionGroup (K := K) 𝔓)
    (hσ0 : σ ∈ BSD_C2_ramificationGroup (K := K) 𝔓 0)
    (z : ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓0)) :
    BSD_C2d_residueMap 𝔓 h𝔓0
        (BSD_C2d_restrictValuationSubring h𝔓0 hσD z)
      = BSD_C2d_residueMap 𝔓 h𝔓0 z := by
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.mk'_surjective 𝔓.primeCompl
    ((BSD_C2d_localizationEquiv 𝔓 h𝔓0).symm z)
  have hzw : (BSD_C2d_localizationEquiv 𝔓 h𝔓0)
      (IsLocalization.mk' (Localization.AtPrime 𝔓) a s) = z := by
    rw [show IsLocalization.mk' (Localization.AtPrime 𝔓) a s
        = (BSD_C2d_localizationEquiv 𝔓 h𝔓0).symm z from hs]
    exact (BSD_C2d_localizationEquiv 𝔓 h𝔓0).apply_symm_apply z
  have hzeq : (z : L) = algebraMap (𝓞 L) L a
      / algebraMap (𝓞 L) L (s : 𝓞 L) := by
    have h1 : (z : L) = BSD_C2_localizationToField 𝔓
        (IsLocalization.mk' (Localization.AtPrime 𝔓) a s) := by
      rw [← hzw]
      rfl
    rw [h1, BSD_C2_localizationToField_mk']
  have hsP : (s : 𝓞 L) ∉ 𝔓 := s.2
  have hs1 : (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).valuation L
      (algebraMap (𝓞 L) L (s : 𝓞 L)) = 1 :=
    BSD_C2_valuation_algebraMap_eq_one 𝔓 h𝔓0 hsP
  have hσsP : BSD_C2_restrictRingEquiv σ (s : 𝓞 L) ∉ 𝔓 := by
    intro hmem
    have hmem' : BSD_C2_restrictRingEquiv σ (s : 𝓞 L)
        ∈ 𝔓 ^ 1 := by rwa [pow_one]
    have h2 := BSD_C2_restrict_mem_pow_of_map_eq
      ((BSD_C2_mem_decompositionGroup σ⁻¹ 𝔓).mp (inv_mem hσD))
      1 hmem'
    rw [BSD_C2d_restrict_inv_restrict, pow_one] at h2
    exact hsP h2
  have hnum : BSD_C2_restrictRingEquiv σ a * (s : 𝓞 L)
      - a * BSD_C2_restrictRingEquiv σ (s : 𝓞 L) ∈ 𝔓 := by
    have e1 : BSD_C2_restrictRingEquiv σ a - a ∈ 𝔓 ^ (0 + 1) :=
      (BSD_C2_mem_ramificationGroup σ 𝔓 0).mp hσ0 a
    have e2 : BSD_C2_restrictRingEquiv σ (s : 𝓞 L) - (s : 𝓞 L)
        ∈ 𝔓 ^ (0 + 1) :=
      (BSD_C2_mem_ramificationGroup σ 𝔓 0).mp hσ0 (s : 𝓞 L)
    rw [zero_add, pow_one] at e1 e2
    have hcalc : BSD_C2_restrictRingEquiv σ a * (s : 𝓞 L)
        - a * BSD_C2_restrictRingEquiv σ (s : 𝓞 L)
        = (BSD_C2_restrictRingEquiv σ a - a) * (s : 𝓞 L)
          - a * (BSD_C2_restrictRingEquiv σ (s : 𝓞 L)
            - (s : 𝓞 L)) := by ring
    rw [hcalc]
    exact sub_mem (𝔓.mul_mem_right _ e1)
      (𝔓.mul_mem_left _ e2)
  have hdiff : BSD_C2d_residueMap 𝔓 h𝔓0
        (BSD_C2d_restrictValuationSubring h𝔓0 hσD z)
      - BSD_C2d_residueMap 𝔓 h𝔓0 z = 0 := by
    rw [← RingHom.map_sub]
    rw [BSD_C2d_residueMap_eq_zero_iff]
    rw [BSD_C2_mem_maximalIdeal_valuationSubringAt]
    have hcoe : ((BSD_C2d_restrictValuationSubring h𝔓0 hσD z
        - z : ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓0)) : L)
        = (algebraMap (𝓞 L) L
            (BSD_C2_restrictRingEquiv σ a
              * (s : 𝓞 L) - a
                * BSD_C2_restrictRingEquiv σ (s : 𝓞 L)))
          / (algebraMap (𝓞 L) L
            (BSD_C2_restrictRingEquiv σ (s : 𝓞 L)
              * (s : 𝓞 L))) := by
      have hd2 : algebraMap (𝓞 L) L (s : 𝓞 L) ≠ 0 := by
        intro h
        rw [h] at hs1
        simp at hs1
      have hd1 : algebraMap (𝓞 L) L
          (BSD_C2_restrictRingEquiv σ (s : 𝓞 L)) ≠ 0 := by
        intro h
        have h4 : σ (algebraMap (𝓞 L) L (s : 𝓞 L)) = 0 := h
        have h6 : algebraMap (𝓞 L) L (s : 𝓞 L) = 0 :=
          (EquivLike.injective σ) (h4.trans (map_zero σ).symm)
        exact hd2 h6
      have hσzeq : ((BSD_C2d_restrictValuationSubring h𝔓0 hσD z
          : ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓0)) : L)
          = algebraMap (𝓞 L) L (BSD_C2_restrictRingEquiv σ a)
            / algebraMap (𝓞 L) L
              (BSD_C2_restrictRingEquiv σ (s : 𝓞 L)) := by
        have e1 : σ (algebraMap (𝓞 L) L a)
            = algebraMap (𝓞 L) L (BSD_C2_restrictRingEquiv σ a) :=
          rfl
        have e2 : σ (algebraMap (𝓞 L) L (s : 𝓞 L))
            = algebraMap (𝓞 L) L
              (BSD_C2_restrictRingEquiv σ (s : 𝓞 L)) := rfl
        rw [BSD_C2d_restrictValuationSubring_coe, hzeq,
          eq_div_iff hd1, ← e2, ← map_mul,
          div_mul_cancel₀ _ hd2]
        exact e1
      show ((BSD_C2d_restrictValuationSubring h𝔓0 hσD z
          : ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓0)) : L) - (z : L)
        = _
      rw [hσzeq, hzeq, div_sub_div _ _ hd1 hd2]
      congr 1
      rw [← map_mul, ← map_mul, ← map_sub,
        mul_comm a (BSD_C2_restrictRingEquiv σ (s : 𝓞 L))]
    rw [hcoe, Valuation.map_div]
    have hNv : (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).valuation L
        (algebraMap (𝓞 L) L
          (BSD_C2_restrictRingEquiv σ a * (s : 𝓞 L)
            - a * BSD_C2_restrictRingEquiv σ (s : 𝓞 L))) < 1 := by
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.intValuation_apply]
      by_cases hN0 : BSD_C2_restrictRingEquiv σ a * (s : 𝓞 L)
          - a * BSD_C2_restrictRingEquiv σ (s : 𝓞 L) = 0
      · rw [hN0]
        simp
      · have hle : (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).intValuationDef
            (BSD_C2_restrictRingEquiv σ a * (s : 𝓞 L)
              - a * BSD_C2_restrictRingEquiv σ (s : 𝓞 L))
            ≤ ((Multiplicative.ofAdd (-((1 : ℕ) : ℤ))
              : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
          rw [← WithZero.exp_eq_coe_ofAdd,
            ← IsDedekindDomain.HeightOneSpectrum.intValuation_apply,
            IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_dvd]
          rw [BSD_C2_heightOneSpectrum_asIdeal]
          exact Ideal.dvd_iff_le.mpr
            ((Ideal.span_singleton_le_iff_mem (𝔓 ^ 1)).mpr
              (show BSD_C2_restrictRingEquiv σ a * (s : 𝓞 L)
                  - a * BSD_C2_restrictRingEquiv σ (s : 𝓞 L)
                  ∈ 𝔓 ^ 1 by rwa [pow_one]))
        refine lt_of_le_of_lt hle ?_
        rw [show ((1 : WithZero (Multiplicative ℤ))) = ((Multiplicative.ofAdd (0 : ℤ)
          : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) by simp]
        refine WithZero.coe_lt_coe.mpr ?_
        show (-((1 : ℕ) : ℤ)) < (0 : ℤ)
        norm_num
    have hDv : (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).valuation L
        (algebraMap (𝓞 L) L
          (BSD_C2_restrictRingEquiv σ (s : 𝓞 L) * (s : 𝓞 L)))
        = 1 := by
      rw [map_mul, Valuation.map_mul, hs1]
      have hσs1 : (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).valuation L
          (algebraMap (𝓞 L) L
            (BSD_C2_restrictRingEquiv σ (s : 𝓞 L))) = 1 := by
        have h2 : algebraMap (𝓞 L) L
            (BSD_C2_restrictRingEquiv σ (s : 𝓞 L))
            = σ (algebraMap (𝓞 L) L (s : 𝓞 L)) := rfl
        rw [h2, BSD_C2d_valuation_restrict h𝔓0 hσD]
        exact hs1
      rw [hσs1, mul_one]
    rw [hDv, div_one]
    exact hNv
  exact sub_eq_zero.mp hdiff


/-- **C2d §7 — division by a coerced group element:**
for `X : WithZero (Multiplicative ℤ)` and `c : ℤ`, `X / ↑(ofAdd c) < 1` iff
`X < ↑(ofAdd c)`. -/
theorem BSD_C2d_div_coe_ofAdd_lt_one (X : WithZero (Multiplicative ℤ)) (c : ℤ) :
    X / ((Multiplicative.ofAdd c : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) < 1
      ↔ X < ((Multiplicative.ofAdd c : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
  have hY : (0 : WithZero (Multiplicative ℤ))
      < ((Multiplicative.ofAdd c : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) :=
    WithZero.zero_lt_coe _
  rw [lt_iff_not_ge, one_le_div₀ hY, not_le]

omit [𝔓.IsMaximal] in
/-- **C2d §7 — the uniformizer ratio lies in `A_𝔓`:**
`σπ / π` has valuation `1`, since the valuation is
`σ`-invariant (C2d §7) and `π` is a uniformizer. -/
theorem BSD_C2d_uniformizerRatio_mem (h𝔓0 : 𝔓 ≠ ⊥) {π : 𝓞 L}
    (hπ : factorization (Ideal.span {π}) 𝔓 = 1)
    (σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0)) :
    σ.1 (π : L) / (π : L) ∈ BSD_C2_valuationSubringAt 𝔓 h𝔓0 := by
  have hπL : (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).valuation L (π : L)
      = ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ)
        : WithZero (Multiplicative ℤ)) := by
    show (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).valuation L
      (algebraMap (𝓞 L) L π) = _
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.intValuation_apply,
      BSD_C2d_intValuationDef_uniformizer h𝔓0 hπ]
  have hne : ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ)
      : WithZero (Multiplicative ℤ)) ≠ 0 := by simp
  have hvr : (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).valuation L
        (σ.1 (π : L))
      = (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).valuation L (π : L) :=
    BSD_C2d_valuation_restrict h𝔓0
      (BSD_C2_ramificationGroup_le_decompositionGroup 𝔓 0 σ.2)
      (π : L)
  rw [BSD_C2_mem_valuationSubringAt_iff, Valuation.map_div, hvr,
    hπL]
  exact le_of_eq (div_self hne)

omit [𝔓.IsMaximal] in
/-- **C2d §7 — the inverse uniformizer ratio lies in
`A_𝔓`.** -/
theorem BSD_C2d_uniformizerRatioInv_mem (h𝔓0 : 𝔓 ≠ ⊥) {π : 𝓞 L}
    (hπ : factorization (Ideal.span {π}) 𝔓 = 1)
    (σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0)) :
    (π : L) / σ.1 (π : L) ∈ BSD_C2_valuationSubringAt 𝔓 h𝔓0 := by
  have hπL : (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).valuation L (π : L)
      = ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ)
        : WithZero (Multiplicative ℤ)) := by
    show (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).valuation L
      (algebraMap (𝓞 L) L π) = _
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.intValuation_apply,
      BSD_C2d_intValuationDef_uniformizer h𝔓0 hπ]
  have hne : ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ)
      : WithZero (Multiplicative ℤ)) ≠ 0 := by simp
  have hvr : (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).valuation L
        (σ.1 (π : L))
      = (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).valuation L (π : L) :=
    BSD_C2d_valuation_restrict h𝔓0
      (BSD_C2_ramificationGroup_le_decompositionGroup 𝔓 0 σ.2)
      (π : L)
  rw [BSD_C2_mem_valuationSubringAt_iff, Valuation.map_div, ← hvr,
    hvr, hπL]
  exact le_of_eq (div_self hne)

/-- **C2d §7 — Serre's unit (L8, first quotient):** for
`σ ∈ G₀`, the ratio `σπ / π` is a unit of `A_𝔓`. -/
noncomputable def BSD_C2d_uniformizerUnit (h𝔓0 : 𝔓 ≠ ⊥) {π : 𝓞 L}
    (hπ : factorization (Ideal.span {π}) 𝔓 = 1)
    (σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0)) :
    (↥(BSD_C2_valuationSubringAt 𝔓 h𝔓0))ˣ :=
  Units.mk ⟨σ.1 (π : L) / (π : L),
      BSD_C2d_uniformizerRatio_mem h𝔓0 hπ σ⟩
    ⟨(π : L) / σ.1 (π : L),
      BSD_C2d_uniformizerRatioInv_mem h𝔓0 hπ σ⟩
    (by
      have hπ0 : π ≠ 0 :=
        BSD_B4_ne_zero_of_factorization_span_eq_one hπ
      have hπL0 : (π : L) ≠ 0 :=
        fun h => hπ0 ((IsFractionRing.injective (𝓞 L) L)
          h)
      have hσπL0 : σ.1 (π : L) ≠ 0 :=
        fun h => hπL0 ((EquivLike.injective σ.1)
          (h.trans (map_zero σ.1).symm))
      apply Subtype.ext
      show (σ.1 (π : L) / (π : L)) * ((π : L) / σ.1 (π : L)) = 1
      rw [div_mul_div_comm, mul_comm (π : L) (σ.1 (π : L)),
        div_self (mul_ne_zero hσπL0 hπL0)])
    (by
      have hπ0 : π ≠ 0 :=
        BSD_B4_ne_zero_of_factorization_span_eq_one hπ
      have hπL0 : (π : L) ≠ 0 :=
        fun h => hπ0 ((IsFractionRing.injective (𝓞 L) L)
          h)
      have hσπL0 : σ.1 (π : L) ≠ 0 :=
        fun h => hπL0 ((EquivLike.injective σ.1)
          (h.trans (map_zero σ.1).symm))
      apply Subtype.ext
      show ((π : L) / σ.1 (π : L)) * (σ.1 (π : L) / (π : L)) = 1
      rw [div_mul_div_comm, mul_comm (σ.1 (π : L)) (π : L),
        div_self (mul_ne_zero hπL0 hσπL0)])

omit [𝔓.IsMaximal] in
/-- **C2d §7 — the underlying element of Serre's unit** is
the ratio `σπ / π`. -/
theorem BSD_C2d_uniformizerUnit_coe (h𝔓0 : 𝔓 ≠ ⊥) {π : 𝓞 L}
    (hπ : factorization (Ideal.span {π}) 𝔓 = 1)
    (σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0)) :
    ((BSD_C2d_uniformizerUnit h𝔓0 hπ σ
      : ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓0)) : L)
      = σ.1 (π : L) / (π : L) :=
  rfl

/-- **C2d §7 — (K1): the kernel of Serre's map at level
zero.** `ρ (σπ / π) = 1` in the residue field iff
`σ ∈ G₁`: the residue of the unit is `1` iff
`(σπ - π) / π` lies in the maximal ideal of `A_𝔓`, iff
`σπ - π ∈ 𝔓²` (the uniformizer comparison), iff
`σ ∈ G₁` by (L6′). -/
theorem BSD_C2d_residueMap_uniformizerUnit_eq_one (h𝔓0 : 𝔓 ≠ ⊥)
    {π : 𝓞 L} (hπ : factorization (Ideal.span {π}) 𝔓 = 1)
    (σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0)) :
    BSD_C2d_residueMap 𝔓 h𝔓0
        (BSD_C2d_uniformizerUnit h𝔓0 hπ σ
          : ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓0)) = 1
      ↔ (σ : L ≃ₐ[K] L) ∈ BSD_C2_ramificationGroup (K := K) 𝔓 1 := by
  have hπ0 : π ≠ 0 :=
    BSD_B4_ne_zero_of_factorization_span_eq_one hπ
  have hπL0 : (π : L) ≠ 0 :=
    fun h => hπ0 ((IsFractionRing.injective (𝓞 L) L)
      h)
  have step1 : BSD_C2d_residueMap 𝔓 h𝔓0
        (BSD_C2d_uniformizerUnit h𝔓0 hπ σ
          : ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓0)) = 1
      ↔ BSD_C2d_residueMap 𝔓 h𝔓0
        (BSD_C2d_uniformizerUnit h𝔓0 hπ σ
          - 1) = 0 := by
    rw [RingHom.map_sub, map_one, sub_eq_zero]
  have step2 : BSD_C2d_residueMap 𝔓 h𝔓0
        (BSD_C2d_uniformizerUnit h𝔓0 hπ σ - 1) = 0
      ↔ (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).valuation L
          ((BSD_C2d_uniformizerUnit h𝔓0 hπ σ - 1
            : ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓0)) : L) < 1 :=
    (BSD_C2d_residueMap_eq_zero_iff h𝔓0 _).trans
      (BSD_C2_mem_maximalIdeal_valuationSubringAt 𝔓 h𝔓0 _)
  have hcoe : ((BSD_C2d_uniformizerUnit h𝔓0 hπ σ - 1
        : ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓0)) : L)
      = (σ.1 (π : L) - (π : L)) / (π : L) := by
    show ((BSD_C2d_uniformizerUnit h𝔓0 hπ σ
        : ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓0)) : L) - 1 = _
    rw [BSD_C2d_uniformizerUnit_coe, ← div_self hπL0, ← sub_div]
  have hval : (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).valuation L
        ((σ.1 (π : L) - (π : L)) / (π : L))
      = (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).intValuationDef
          (BSD_C2_restrictRingEquiv σ.1 π - π)
        / (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).intValuationDef π := by
    rw [Valuation.map_div]
    congr 1
    · show (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).valuation L
        (algebraMap (𝓞 L) L (BSD_C2_restrictRingEquiv σ.1 π - π)) = _
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.intValuation_apply]
    · show (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).valuation L
        (algebraMap (𝓞 L) L π) = _
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.intValuation_apply]
  have hπ1 : (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).intValuationDef (π ^ 1)
      = (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).intValuationDef π := by
    rw [pow_one]
  rw [step1, step2, hcoe, hval,
    BSD_C2d_intValuationDef_uniformizer h𝔓0 hπ,
    BSD_C2d_div_coe_ofAdd_lt_one,
    ← BSD_C2d_intValuationDef_uniformizer h𝔓0 hπ, ← hπ1,
    BSD_C2d_intValuationDef_lt_pow h𝔓0 hπ _ 1]
  exact (BSD_C2_mem_ramificationGroup_iff_uniformizer_sub_mem
    𝔓 h𝔓0 hπ σ.2).symm


omit [𝔓.IsMaximal] in
/-- **C2d §7 — normality of the filtration steps in each
other:** `G_{i+1}` is normal in `G_i`, transported from
C2c §4's normality in `D` (conjugation by an element of
`G_i` is conjugation in `D`). -/
instance BSD_C2d_ramificationGroup_subgroupOf_normal (i : ℕ) :
    ((BSD_C2_ramificationGroup (K := K) 𝔓 (i + 1)).subgroupOf
      (BSD_C2_ramificationGroup (K := K) 𝔓 i)).Normal := by
  have hND : ((BSD_C2_ramificationGroup (K := K) 𝔓 (i + 1)).subgroupOf
      (BSD_C2_decompositionGroup 𝔓)).Normal :=
    BSD_C2_ramificationGroup_subgroupOf_normal 𝔓 (i + 1)
  constructor
  intro τ hτ σ
  have hτ1 : (τ : L ≃ₐ[K] L)
      ∈ BSD_C2_ramificationGroup (K := K) 𝔓 (i + 1) := hτ
  have hσD : (σ : L ≃ₐ[K] L)
      ∈ BSD_C2_decompositionGroup (K := K) 𝔓 :=
    BSD_C2_ramificationGroup_le_decompositionGroup 𝔓 i σ.2
  have hτD : (τ : L ≃ₐ[K] L)
      ∈ BSD_C2_decompositionGroup (K := K) 𝔓 :=
    BSD_C2_ramificationGroup_le_decompositionGroup 𝔓 (i + 1) hτ1
  have hconj := hND.conj_mem
    ⟨(τ : L ≃ₐ[K] L), hτD⟩ (by exact hτ1)
    ⟨(σ : L ≃ₐ[K] L), hσD⟩
  simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_mul,
    Subgroup.coe_inv] using hconj

omit [𝔓.IsMaximal] in
/-- **C2d §7 — the twisted multiplicativity of Serre's
unit:** `u_{στ} = σ_A (u_τ) · u_σ` in `A_𝔓ˣ`, from
`στπ / π = σ(τπ / π) · (σπ / π)` in `L`. -/
theorem BSD_C2d_uniformizerUnit_mul (h𝔓0 : 𝔓 ≠ ⊥) {π : 𝓞 L}
    (hπ : factorization (Ideal.span {π}) 𝔓 = 1)
    (σ τ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0)) :
    BSD_C2d_uniformizerUnit h𝔓0 hπ (σ * τ)
      = Units.map (BSD_C2d_restrictValuationSubring h𝔓0
          (BSD_C2_ramificationGroup_le_decompositionGroup 𝔓 0
            σ.2)).toMonoidHom
          (BSD_C2d_uniformizerUnit h𝔓0 hπ τ)
        * BSD_C2d_uniformizerUnit h𝔓0 hπ σ := by
  have hπ0 : π ≠ 0 :=
    BSD_B4_ne_zero_of_factorization_span_eq_one hπ
  have hπL0 : (π : L) ≠ 0 :=
    fun h => hπ0 ((IsFractionRing.injective (𝓞 L) L) h)
  have hσπL0 : σ.1 (π : L) ≠ 0 :=
    fun h => hπL0 ((EquivLike.injective σ.1)
      (h.trans (map_zero σ.1).symm))
  have hσdiv : σ.1 (τ.1 (π : L) / (π : L))
      = σ.1 (τ.1 (π : L)) / σ.1 (π : L) := by
    rw [eq_div_iff hσπL0, ← map_mul, div_mul_cancel₀ _ hπL0]
  have hidentL : σ.1 (τ.1 (π : L)) / (π : L)
      = σ.1 (τ.1 (π : L) / (π : L))
        * (σ.1 (π : L) / (π : L)) := by
    rw [hσdiv, div_mul_div_comm,
      mul_comm (σ.1 (τ.1 (π : L))) (σ.1 (π : L)),
      mul_div_mul_left _ _ hσπL0]
  apply Units.ext
  apply Subtype.ext
  show σ.1 (τ.1 (π : L)) / (π : L)
    = σ.1 (τ.1 (π : L) / (π : L)) * (σ.1 (π : L) / (π : L))
  exact hidentL

/-- **C2d §7 — Serre's homomorphism at level zero:**
`σ ↦ ρ (σπ / π)`, a group homomorphism `G₀ → (𝓞 L ⧸ 𝔓)ˣ`;
multiplicativity is the twisted identity for `u_σ`
together with the triviality of the `G₀`-action on the
residue field. -/
noncomputable def BSD_C2d_serreHomZero (h𝔓0 : 𝔓 ≠ ⊥) {π : 𝓞 L}
    (hπ : factorization (Ideal.span {π}) 𝔓 = 1) :
    ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0) →* (𝓞 L ⧸ 𝔓)ˣ where
  toFun σ := Units.map (BSD_C2d_residueMap 𝔓 h𝔓0).toMonoidHom
    (BSD_C2d_uniformizerUnit h𝔓0 hπ σ)
  map_one' := by
    have hπ0 : π ≠ 0 :=
      BSD_B4_ne_zero_of_factorization_span_eq_one hπ
    have hπL0 : (π : L) ≠ 0 :=
      fun h => hπ0 ((IsFractionRing.injective (𝓞 L) L) h)
    have hu1 : BSD_C2d_uniformizerUnit h𝔓0 hπ
        (1 : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0)) = 1 := by
      apply Units.ext
      apply Subtype.ext
      show (π : L) / (π : L) = 1
      exact div_self hπL0
    show Units.map (BSD_C2d_residueMap 𝔓 h𝔓0).toMonoidHom
      (BSD_C2d_uniformizerUnit h𝔓0 hπ 1) = 1
    rw [hu1]
    exact map_one _
  map_mul' σ τ := by
    have hσD : (σ : L ≃ₐ[K] L)
        ∈ BSD_C2_decompositionGroup (K := K) 𝔓 :=
      BSD_C2_ramificationGroup_le_decompositionGroup 𝔓 0 σ.2
    have hcomp : (BSD_C2d_residueMap 𝔓 h𝔓0).toMonoidHom.comp
        (BSD_C2d_restrictValuationSubring h𝔓0 hσD).toMonoidHom
        = (BSD_C2d_residueMap 𝔓 h𝔓0).toMonoidHom :=
      MonoidHom.ext fun z =>
        BSD_C2d_residueMap_restrict h𝔓0 hσD σ.2 z
    show Units.map (BSD_C2d_residueMap 𝔓 h𝔓0).toMonoidHom
        (BSD_C2d_uniformizerUnit h𝔓0 hπ (σ * τ)) = _
    rw [BSD_C2d_uniformizerUnit_mul h𝔓0 hπ σ τ,
      map_mul (Units.map (BSD_C2d_residueMap 𝔓 h𝔓0).toMonoidHom)]
    show Units.map (BSD_C2d_residueMap 𝔓 h𝔓0).toMonoidHom
          (Units.map
            (BSD_C2d_restrictValuationSubring h𝔓0 hσD).toMonoidHom
            (BSD_C2d_uniformizerUnit h𝔓0 hπ τ))
        * Units.map (BSD_C2d_residueMap 𝔓 h𝔓0).toMonoidHom
          (BSD_C2d_uniformizerUnit h𝔓0 hπ σ) = _
    show Units.map ((BSD_C2d_residueMap 𝔓 h𝔓0).toMonoidHom.comp
          (BSD_C2d_restrictValuationSubring h𝔓0 hσD).toMonoidHom)
          (BSD_C2d_uniformizerUnit h𝔓0 hπ τ)
        * Units.map (BSD_C2d_residueMap 𝔓 h𝔓0).toMonoidHom
          (BSD_C2d_uniformizerUnit h𝔓0 hπ σ) = _
    rw [hcomp]
    exact mul_comm _ _

/-- **C2d §7 — (L8), first quotient: Serre's injective
homomorphism** `G₀ ⧸ G₁ ↪ (𝓞 L ⧸ 𝔓)ˣ`, descended from
`θ̃` along (K1). -/
noncomputable def BSD_C2d_serreQuotientZero (h𝔓0 : 𝔓 ≠ ⊥)
    {π : 𝓞 L} (hπ : factorization (Ideal.span {π}) 𝔓 = 1) :
    ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0)
      ⧸ ((BSD_C2_ramificationGroup (K := K) 𝔓 1).subgroupOf
        (BSD_C2_ramificationGroup (K := K) 𝔓 0))
      →* (𝓞 L ⧸ 𝔓)ˣ :=
  QuotientGroup.lift _
    (BSD_C2d_serreHomZero h𝔓0 hπ)
    (by
      intro σ hσ
      rw [MonoidHom.mem_ker]
      have h1 : (σ : L ≃ₐ[K] L)
          ∈ BSD_C2_ramificationGroup (K := K) 𝔓 1 := hσ
      apply Units.ext
      show BSD_C2d_residueMap 𝔓 h𝔓0
        (BSD_C2d_uniformizerUnit h𝔓0 hπ σ
          : ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓0)) = 1
      exact (BSD_C2d_residueMap_uniformizerUnit_eq_one
        h𝔓0 hπ σ).mpr h1)

/-- **C2d §7 — Serre's descended map on representatives**
is `θ̃`. -/
theorem BSD_C2d_serreQuotientZero_mk' (h𝔓0 : 𝔓 ≠ ⊥)
    {π : 𝓞 L} (hπ : factorization (Ideal.span {π}) 𝔓 = 1)
    (σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 0)) :
    BSD_C2d_serreQuotientZero (K := K) h𝔓0 hπ
        (QuotientGroup.mk' _ σ)
      = BSD_C2d_serreHomZero (K := K) h𝔓0 hπ σ :=
  rfl

/-- **C2d §7 — (L8), first quotient: injectivity** of
Serre's homomorphism `G₀ ⧸ G₁ ↪ (𝓞 L ⧸ 𝔓)ˣ`. -/
theorem BSD_C2d_serreQuotientZero_injective (h𝔓0 : 𝔓 ≠ ⊥)
    {π : 𝓞 L} (hπ : factorization (Ideal.span {π}) 𝔓 = 1) :
    Function.Injective (BSD_C2d_serreQuotientZero (K := K) h𝔓0 hπ) := by
  intro x y hxy
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk'_surjective
    ((BSD_C2_ramificationGroup (K := K) 𝔓 1).subgroupOf
      (BSD_C2_ramificationGroup (K := K) 𝔓 0)) x
  obtain ⟨τ, rfl⟩ := QuotientGroup.mk'_surjective
    ((BSD_C2_ramificationGroup (K := K) 𝔓 1).subgroupOf
      (BSD_C2_ramificationGroup (K := K) 𝔓 0)) y
  rw [BSD_C2d_serreQuotientZero_mk', BSD_C2d_serreQuotientZero_mk']
    at hxy
  have hker : BSD_C2d_serreHomZero (K := K) h𝔓0 hπ (σ⁻¹ * τ) = 1 := by
    rw [map_mul, map_inv, hxy, inv_mul_cancel]
  have hmem : σ⁻¹ * τ
      ∈ (BSD_C2_ramificationGroup (K := K) 𝔓 1).subgroupOf
        (BSD_C2_ramificationGroup (K := K) 𝔓 0) := by
    have h2 : BSD_C2d_residueMap 𝔓 h𝔓0
        (BSD_C2d_uniformizerUnit h𝔓0 hπ (σ⁻¹ * τ)
          : ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓0)) = 1 := by
      have h3 := congrArg (fun u : (𝓞 L ⧸ 𝔓)ˣ => (u : 𝓞 L ⧸ 𝔓))
        hker
      exact h3
    exact (BSD_C2d_residueMap_uniformizerUnit_eq_one
      h𝔓0 hπ (σ⁻¹ * τ)).mp h2
  have h4 : (QuotientGroup.mk' _ (σ⁻¹ * τ)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hmem
  rw [map_mul, map_inv] at h4
  exact inv_mul_eq_one.mp h4


omit [𝔓.IsMaximal] in
/-- **C2d §8 — powers of the uniformizer under
`intValuationDef`:** `intValuationDef (π ^ n) = ↑(ofAdd (-n))`. -/
theorem BSD_C2d_intValuationDef_uniformizer_pow (h𝔓0 : 𝔓 ≠ ⊥)
    {π : 𝓞 L} (hπ : factorization (Ideal.span {π}) 𝔓 = 1) (n : ℕ) :
    (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).intValuationDef (π ^ n)
      = ((Multiplicative.ofAdd (-(n : ℤ)) : Multiplicative ℤ)
        : WithZero (Multiplicative ℤ)) := by
  have hofAdd : ∀ m : ℕ,
      (Multiplicative.ofAdd (-1 : ℤ)) ^ m
        = Multiplicative.ofAdd (-(m : ℤ)) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih]
      show Multiplicative.ofAdd (-(k : ℤ) + -1)
        = Multiplicative.ofAdd (-(((k + 1 : ℕ) : ℤ)))
      congr 1
      push_cast
      ring
  have h1 : (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).intValuationDef (π ^ n)
      = ((BSD_C2_heightOneSpectrum 𝔓 h𝔓0).intValuationDef π) ^ n := by
    rw [← IsDedekindDomain.HeightOneSpectrum.intValuation_apply,
      ← IsDedekindDomain.HeightOneSpectrum.intValuation_apply]
    exact Valuation.map_pow
      (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).intValuation π n
  rw [h1, BSD_C2d_intValuationDef_uniformizer h𝔓0 hπ,
    ← WithZero.coe_pow, hofAdd n]

/-- **C2d §8 — Serre's value at level `i`:** for `σ ∈ G_i`,
the element `(σπ - π) / π^{i+1}` of `A_𝔓`. Membership is
the (D4) condition at the uniformizer together with the
uniformizer comparison. -/
noncomputable def BSD_C2d_ramificationValue (h𝔓0 : 𝔓 ≠ ⊥)
    {π : 𝓞 L} (hπ : factorization (Ideal.span {π}) 𝔓 = 1) (i : ℕ)
    (σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 i)) :
    ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓0) :=
  ⟨(σ.1 (π : L) - (π : L)) / (π : L) ^ (i + 1), by
    have hmem : BSD_C2_restrictRingEquiv σ.1 π - π
        ∈ 𝔓 ^ (i + 1) :=
      BSD_C2_uniformizer_sub_mem_of_mem_ramificationGroup 𝔓 σ.2 π
    have hle : (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).intValuationDef
          (BSD_C2_restrictRingEquiv σ.1 π - π)
        ≤ (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).intValuationDef
          (π ^ (i + 1)) := by
      rw [BSD_C2d_intValuationDef_uniformizer_pow h𝔓0 hπ,
        ← WithZero.exp_eq_coe_ofAdd,
        ← IsDedekindDomain.HeightOneSpectrum.intValuation_apply,
        IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_dvd,
        BSD_C2_heightOneSpectrum_asIdeal, Ideal.dvd_iff_le,
        Ideal.span_singleton_le_iff_mem]
      exact hmem
    rw [BSD_C2_mem_valuationSubringAt_iff, Valuation.map_div]
    have hnum : (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).valuation L
          (σ.1 (π : L) - (π : L))
        = (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).intValuationDef
          (BSD_C2_restrictRingEquiv σ.1 π - π) := by
      show (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).valuation L
        (algebraMap (𝓞 L) L (BSD_C2_restrictRingEquiv σ.1 π - π))
        = _
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.intValuation_apply]
    have hden : (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).valuation L
          ((π : L) ^ (i + 1))
        = (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).intValuationDef
          (π ^ (i + 1)) := by
      show (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).valuation L
        (algebraMap (𝓞 L) L (π ^ (i + 1))) = _
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.intValuation_apply]
    rw [hnum, hden]
    have hpos : (0 : WithZero (Multiplicative ℤ))
        < (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).intValuationDef
          (π ^ (i + 1)) := by
      rw [BSD_C2d_intValuationDef_uniformizer_pow h𝔓0 hπ]
      exact WithZero.zero_lt_coe _
    rwa [div_le_one₀ hpos]⟩

omit [𝔓.IsMaximal] in
omit [𝔓.IsMaximal] in
/-- **C2d §8 — the underlying element of Serre's value**
is `(σπ - π) / π^{i+1}`. -/
theorem BSD_C2d_ramificationValue_coe (h𝔓0 : 𝔓 ≠ ⊥) {π : 𝓞 L}
    (hπ : factorization (Ideal.span {π}) 𝔓 = 1) (i : ℕ)
    (σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 i)) :
    ((BSD_C2d_ramificationValue h𝔓0 hπ i σ
      : ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓0)) : L)
      = (σ.1 (π : L) - (π : L)) / (π : L) ^ (i + 1) :=
  rfl

/-- **C2d §8 — (K2): the kernel of Serre's map at level
`i`.** `ρ ((σπ - π) / π^{i+1}) = 0` iff `σ ∈ G_{i+1}`:
the value lies in the maximal ideal of `A_𝔓` iff
`σπ - π ∈ 𝔓^{i+2}` (the uniformizer comparison), iff
`σ ∈ G_{i+1}` by (L6′). -/
theorem BSD_C2d_residueMap_ramificationValue_eq_zero (h𝔓0 : 𝔓 ≠ ⊥)
    {π : 𝓞 L} (hπ : factorization (Ideal.span {π}) 𝔓 = 1) (i : ℕ)
    (σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 i)) :
    BSD_C2d_residueMap 𝔓 h𝔓0
        (BSD_C2d_ramificationValue h𝔓0 hπ i σ) = 0
      ↔ (σ : L ≃ₐ[K] L)
        ∈ BSD_C2_ramificationGroup (K := K) 𝔓 (i + 1) := by
  have hσ0 : (σ : L ≃ₐ[K] L)
      ∈ BSD_C2_ramificationGroup (K := K) 𝔓 0 :=
    BSD_C2_ramificationGroup_antitone 𝔓 (Nat.zero_le i) σ.2
  have hval : (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).valuation L
        ((BSD_C2d_ramificationValue h𝔓0 hπ i σ
          : ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓0)) : L)
      = (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).intValuationDef
          (BSD_C2_restrictRingEquiv σ.1 π - π)
        / (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).intValuationDef
          (π ^ (i + 1)) := by
    rw [BSD_C2d_ramificationValue_coe, Valuation.map_div]
    congr 1
    · show (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).valuation L
        (algebraMap (𝓞 L) L (BSD_C2_restrictRingEquiv σ.1 π - π))
        = _
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.intValuation_apply]
    · show (BSD_C2_heightOneSpectrum 𝔓 h𝔓0).valuation L
        (algebraMap (𝓞 L) L (π ^ (i + 1))) = _
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.intValuation_apply]
  rw [BSD_C2d_residueMap_eq_zero_iff,
    BSD_C2_mem_maximalIdeal_valuationSubringAt, hval,
    BSD_C2d_intValuationDef_uniformizer_pow h𝔓0 hπ,
    BSD_C2d_div_coe_ofAdd_lt_one,
    ← BSD_C2d_intValuationDef_uniformizer_pow h𝔓0 hπ,
    BSD_C2d_intValuationDef_lt_pow h𝔓0 hπ _ (i + 1)]
  exact (BSD_C2_mem_ramificationGroup_iff_uniformizer_sub_mem
    𝔓 h𝔓0 hπ hσ0).symm


/-- **C2d §8 — additivity of Serre's value (for `i ≥ 1`):**
`ρ (v_{στ}) = ρ (v_σ) + ρ (v_τ)`. In `A_𝔓` one has
`v_{στ} = σ_A (v_τ) · u_σ^{i+1} + v_σ`; the residue map
kills the twist (`G₀` acts trivially) and
`ρ (u_σ) = 1` since `σ ∈ G₁` by (K1). -/
theorem BSD_C2d_residueMap_ramificationValue_add (h𝔓0 : 𝔓 ≠ ⊥)
    {π : 𝓞 L} (hπ : factorization (Ideal.span {π}) 𝔓 = 1) {i : ℕ}
    (hi : 1 ≤ i)
    (σ τ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 i)) :
    BSD_C2d_residueMap 𝔓 h𝔓0
        (BSD_C2d_ramificationValue h𝔓0 hπ i (σ * τ))
      = BSD_C2d_residueMap 𝔓 h𝔓0
          (BSD_C2d_ramificationValue h𝔓0 hπ i σ)
        + BSD_C2d_residueMap 𝔓 h𝔓0
          (BSD_C2d_ramificationValue h𝔓0 hπ i τ) := by
  have hπ0 : π ≠ 0 :=
    BSD_B4_ne_zero_of_factorization_span_eq_one hπ
  have hπL0 : (π : L) ≠ 0 :=
    fun h => hπ0 ((IsFractionRing.injective (𝓞 L) L) h)
  have hσπL0 : σ.1 (π : L) ≠ 0 :=
    fun h => hπL0 ((EquivLike.injective σ.1)
      (h.trans (map_zero σ.1).symm))
  have hσ0 : (σ : L ≃ₐ[K] L)
      ∈ BSD_C2_ramificationGroup (K := K) 𝔓 0 :=
    BSD_C2_ramificationGroup_antitone 𝔓 (Nat.zero_le i) σ.2
  have hσD : (σ : L ≃ₐ[K] L)
      ∈ BSD_C2_decompositionGroup (K := K) 𝔓 :=
    BSD_C2_ramificationGroup_le_decompositionGroup 𝔓 i σ.2
  have hσ1 : (σ : L ≃ₐ[K] L)
      ∈ BSD_C2_ramificationGroup (K := K) 𝔓 1 :=
    BSD_C2_ramificationGroup_antitone 𝔓 hi σ.2
  have hρu : BSD_C2d_residueMap 𝔓 h𝔓0
      (BSD_C2d_uniformizerUnit h𝔓0 hπ ⟨σ.1, hσ0⟩
        : ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓0)) = 1 :=
    (BSD_C2d_residueMap_uniformizerUnit_eq_one h𝔓0 hπ
      ⟨σ.1, hσ0⟩).mpr hσ1
  have hpow : σ.1 ((π : L) ^ (i + 1)) = (σ.1 (π : L)) ^ (i + 1) :=
    map_pow _ _ _
  have hsub : σ.1 (τ.1 (π : L) - (π : L))
      = σ.1 (τ.1 (π : L)) - σ.1 (π : L) :=
    map_sub _ _ _
  have hσdiv : σ.1 ((τ.1 (π : L) - (π : L)) / (π : L) ^ (i + 1))
      = (σ.1 (τ.1 (π : L)) - σ.1 (π : L))
        / (σ.1 (π : L)) ^ (i + 1) := by
    rw [eq_div_iff (pow_ne_zero _ hσπL0), ← hpow, ← map_mul,
      div_mul_cancel₀ _ (pow_ne_zero _ hπL0)]
    exact hsub
  have hid : BSD_C2d_ramificationValue h𝔓0 hπ i (σ * τ)
      = BSD_C2d_restrictValuationSubring h𝔓0 hσD
          (BSD_C2d_ramificationValue h𝔓0 hπ i τ)
        * (BSD_C2d_uniformizerUnit h𝔓0 hπ ⟨σ.1, hσ0⟩
          : ↥(BSD_C2_valuationSubringAt 𝔓 h𝔓0)) ^ (i + 1)
        + BSD_C2d_ramificationValue h𝔓0 hπ i σ := by
    apply Subtype.ext
    show (σ.1 (τ.1 (π : L)) - (π : L)) / (π : L) ^ (i + 1)
      = σ.1 ((τ.1 (π : L) - (π : L)) / (π : L) ^ (i + 1))
          * (σ.1 (π : L) / (π : L)) ^ (i + 1)
        + (σ.1 (π : L) - (π : L)) / (π : L) ^ (i + 1)
    rw [hσdiv, div_pow]
    field_simp
    ring
  rw [hid, RingHom.map_add, RingHom.map_mul,
    BSD_C2d_residueMap_restrict h𝔓0 hσD hσ0, RingHom.map_pow,
    hρu, one_pow, mul_one]
  exact add_comm _ _

/-- **C2d §8 — Serre's homomorphism at level `i ≥ 1`:**
`σ ↦ ρ ((σπ - π) / π^{i+1})`, packaged as a homomorphism
to the multiplicative tag of the residue field. -/
noncomputable def BSD_C2d_serreHomHigher (h𝔓0 : 𝔓 ≠ ⊥)
    {π : 𝓞 L} (hπ : factorization (Ideal.span {π}) 𝔓 = 1)
    (i : ℕ) (hi : 1 ≤ i) :
    ↥(BSD_C2_ramificationGroup (K := K) 𝔓 i)
      →* Multiplicative (𝓞 L ⧸ 𝔓) where
  toFun σ := Multiplicative.ofAdd (BSD_C2d_residueMap 𝔓 h𝔓0
    (BSD_C2d_ramificationValue h𝔓0 hπ i σ))
  map_one' := by
    have h1 : BSD_C2d_ramificationValue h𝔓0 hπ i
        (1 : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 i)) = 0 := by
      apply Subtype.ext
      show ((1 : L ≃ₐ[K] L) (π : L) - (π : L))
        / (π : L) ^ (i + 1) = 0
      rw [show ((1 : L ≃ₐ[K] L) (π : L)) = (π : L) from rfl,
        sub_self, zero_div]
    show Multiplicative.ofAdd (BSD_C2d_residueMap 𝔓 h𝔓0
      (BSD_C2d_ramificationValue h𝔓0 hπ i 1)) = 1
    rw [h1, map_zero, ofAdd_zero]
  map_mul' σ τ := by
    show Multiplicative.ofAdd (BSD_C2d_residueMap 𝔓 h𝔓0
      (BSD_C2d_ramificationValue h𝔓0 hπ i (σ * τ))) = _
    rw [BSD_C2d_residueMap_ramificationValue_add h𝔓0 hπ hi σ τ,
      ofAdd_add]

/-- **C2d §8 — (L8), higher quotients: Serre's injective
homomorphism (multiplicative form)**
`G_i ⧸ G_{i+1} ↪ (𝓞 L ⧸ 𝔓)` for `i ≥ 1`, descended from
`θ̃_i` along (K2). -/
noncomputable def BSD_C2d_serreQuotientHigherMul (h𝔓0 : 𝔓 ≠ ⊥)
    {π : 𝓞 L} (hπ : factorization (Ideal.span {π}) 𝔓 = 1)
    (i : ℕ) (hi : 1 ≤ i) :
    ↥(BSD_C2_ramificationGroup (K := K) 𝔓 i)
      ⧸ ((BSD_C2_ramificationGroup (K := K) 𝔓 (i + 1)).subgroupOf
        (BSD_C2_ramificationGroup (K := K) 𝔓 i))
      →* Multiplicative (𝓞 L ⧸ 𝔓) :=
  QuotientGroup.lift _
    (BSD_C2d_serreHomHigher h𝔓0 hπ i hi)
    (by
      intro σ hσ
      rw [MonoidHom.mem_ker]
      have h1 : (σ : L ≃ₐ[K] L)
          ∈ BSD_C2_ramificationGroup (K := K) 𝔓 (i + 1) := hσ
      have h2 : BSD_C2d_residueMap 𝔓 h𝔓0
          (BSD_C2d_ramificationValue h𝔓0 hπ i σ) = 0 :=
        (BSD_C2d_residueMap_ramificationValue_eq_zero
          h𝔓0 hπ i σ).mpr h1
      show Multiplicative.ofAdd (BSD_C2d_residueMap 𝔓 h𝔓0
        (BSD_C2d_ramificationValue h𝔓0 hπ i σ)) = 1
      rw [h2, ofAdd_zero])

/-- **C2d §8 — Serre's descended map (multiplicative form)
on representatives** is `θ̃_i`. -/
theorem BSD_C2d_serreQuotientHigherMul_mk' (h𝔓0 : 𝔓 ≠ ⊥)
    {π : 𝓞 L} (hπ : factorization (Ideal.span {π}) 𝔓 = 1)
    (i : ℕ) (hi : 1 ≤ i)
    (σ : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 i)) :
    BSD_C2d_serreQuotientHigherMul (K := K) h𝔓0 hπ i hi
        (QuotientGroup.mk' _ σ)
      = BSD_C2d_serreHomHigher (K := K) h𝔓0 hπ i hi σ :=
  rfl

/-- **C2d §8 — injectivity of Serre's homomorphism
(multiplicative form)** `G_i ⧸ G_{i+1} ↪ (𝓞 L ⧸ 𝔓)`. -/
theorem BSD_C2d_serreQuotientHigherMul_injective (h𝔓0 : 𝔓 ≠ ⊥)
    {π : 𝓞 L} (hπ : factorization (Ideal.span {π}) 𝔓 = 1)
    (i : ℕ) (hi : 1 ≤ i) :
    Function.Injective
      (BSD_C2d_serreQuotientHigherMul (K := K) h𝔓0 hπ i hi) := by
  intro x y hxy
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk'_surjective
    ((BSD_C2_ramificationGroup (K := K) 𝔓 (i + 1)).subgroupOf
      (BSD_C2_ramificationGroup (K := K) 𝔓 i)) x
  obtain ⟨τ, rfl⟩ := QuotientGroup.mk'_surjective
    ((BSD_C2_ramificationGroup (K := K) 𝔓 (i + 1)).subgroupOf
      (BSD_C2_ramificationGroup (K := K) 𝔓 i)) y
  rw [BSD_C2d_serreQuotientHigherMul_mk',
    BSD_C2d_serreQuotientHigherMul_mk'] at hxy
  have hker : BSD_C2d_serreHomHigher (K := K) h𝔓0 hπ i hi
      (σ⁻¹ * τ) = 1 := by
    rw [map_mul, map_inv, hxy, inv_mul_cancel]
  have hmem : σ⁻¹ * τ
      ∈ (BSD_C2_ramificationGroup (K := K) 𝔓 (i + 1)).subgroupOf
        (BSD_C2_ramificationGroup (K := K) 𝔓 i) := by
    have h2 : BSD_C2d_residueMap 𝔓 h𝔓0
        (BSD_C2d_ramificationValue h𝔓0 hπ i (σ⁻¹ * τ)) = 0 := by
      have h3 := congrArg Multiplicative.toAdd hker
      exact h3
    exact (BSD_C2d_residueMap_ramificationValue_eq_zero
      h𝔓0 hπ i (σ⁻¹ * τ)).mp h2
  have h4 : (QuotientGroup.mk' _ (σ⁻¹ * τ)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hmem
  rw [map_mul, map_inv] at h4
  exact inv_mul_eq_one.mp h4

/-- **C2d §8 — (L8), higher quotients: Serre's injective
homomorphism** `G_i ⧸ G_{i+1} ↪ (𝓞 L ⧸ 𝔓)⁺` for `i ≥ 1`,
the additive form of the multiplicative descent. -/
noncomputable def BSD_C2d_serreQuotientHigher (h𝔓0 : 𝔓 ≠ ⊥)
    {π : 𝓞 L} (hπ : factorization (Ideal.span {π}) 𝔓 = 1)
    (i : ℕ) (hi : 1 ≤ i) :
    Additive (↥(BSD_C2_ramificationGroup (K := K) 𝔓 i)
      ⧸ ((BSD_C2_ramificationGroup (K := K) 𝔓 (i + 1)).subgroupOf
        (BSD_C2_ramificationGroup (K := K) 𝔓 i)))
      →+ (𝓞 L ⧸ 𝔓) where
  toFun x := Multiplicative.toAdd
    (BSD_C2d_serreQuotientHigherMul h𝔓0 hπ i hi (Additive.toMul x))
  map_zero' := by
    show Multiplicative.toAdd
      (BSD_C2d_serreQuotientHigherMul h𝔓0 hπ i hi
        (Additive.toMul (0 : Additive _))) = 0
    rw [show Additive.toMul (0 : Additive
        (↥(BSD_C2_ramificationGroup (K := K) 𝔓 i)
          ⧸ ((BSD_C2_ramificationGroup (K := K) 𝔓 (i + 1)).subgroupOf
            (BSD_C2_ramificationGroup (K := K) 𝔓 i))))
        = 1 from rfl, map_one, toAdd_one]
  map_add' x y := by
    show Multiplicative.toAdd
        (BSD_C2d_serreQuotientHigherMul h𝔓0 hπ i hi
          (Additive.toMul (x + y)))
      = Multiplicative.toAdd
          (BSD_C2d_serreQuotientHigherMul h𝔓0 hπ i hi
            (Additive.toMul x))
        + Multiplicative.toAdd
          (BSD_C2d_serreQuotientHigherMul h𝔓0 hπ i hi
            (Additive.toMul y))
    show Multiplicative.toAdd
        (BSD_C2d_serreQuotientHigherMul h𝔓0 hπ i hi
          (Additive.toMul x * Additive.toMul y)) = _
    rw [map_mul, toAdd_mul]

/-- **C2d §8 — (L8), higher quotients: injectivity** of
Serre's homomorphism `G_i ⧸ G_{i+1} ↪ (𝓞 L ⧸ 𝔓)⁺`. -/
theorem BSD_C2d_serreQuotientHigher_injective (h𝔓0 : 𝔓 ≠ ⊥)
    {π : 𝓞 L} (hπ : factorization (Ideal.span {π}) 𝔓 = 1)
    (i : ℕ) (hi : 1 ≤ i) :
    Function.Injective
      (BSD_C2d_serreQuotientHigher (K := K) h𝔓0 hπ i hi) := by
  intro x y hxy
  have h2 : BSD_C2d_serreQuotientHigherMul (K := K) h𝔓0 hπ i hi
        (Additive.toMul x)
      = BSD_C2d_serreQuotientHigherMul (K := K) h𝔓0 hπ i hi
        (Additive.toMul y) := by
    have h3 := congrArg Multiplicative.ofAdd hxy
    exact h3
  have h4 := BSD_C2d_serreQuotientHigherMul_injective
    (K := K) h𝔓0 hπ i hi h2
  exact congrArg Additive.ofMul h4

end SerreResidue

end Towers.BSD
