/- BSD_HMW_BC_TAIL5 — (TAIL) discharged by the Route 4 step; the (c)
   bound stands.

Provenance: TAIL-5 of the (TAIL) sub-programme of Hermite (c)
(`TAIL-SCOPING-2026-12-16.md`), first fired 2026-12-16 and STOPPED
at the honest-stop gate: the scoped finrank induction steps at the
pair (K, ↥F), F the fixed field of an order-p element σ ∈ G₁, and
`IsGalois K ↥F` is not available — ⟨σ⟩ need not be normal in
Gal(L/K) (`STOPPED-TAIL5-RECORD-2026-12-16.md`). The repair was
scoped (`TAIL5-REPAIR-SCOPING-2026-12-16.md`) and RULED by David
2026-12-16 (`RULING-ROUTE4-2026-12-16.md`): Route 4 — the step
shape is the inertia chain K ⊆ L^{G₀} ⊆ L^{G₁} ⊆ ↥F ⊆ L with a
CENTRAL σ ∈ Z(G₁) of order p; the bottom legs close by Galois-free
C4-tame content, and the sole recursion sits at the Galois pair
(L^{G₁}, ↥F), where centrality (⟨σ⟩ ⊲ G₁) makes the pair Galois.
The repair bricks R4-1..R4-5 landed (commits 70ffd804…,
3e289c9c…, b2f4f6d4…, 31d7f438…, 959b1b94…); this module is the
TAIL-5 RE-FIRE on David's word 2026-12-16: statements verbatim,
step by Route 4. The ruled-out (K, ↥F) recursion is NOT taken.

Content (§1 a uniformizer at 𝔓; §2 the bound when G₁ = ⊥, directly
from C3 + (L7); §3 the bound at an arbitrary Galois pair in a
single universe, by finrank induction whose step is R4-5's
`BSD_R45_step`; §4 `BSD_TAIL_bound` at the ambient pair — one
Route 4 step on top of §3; §5 `BSD_TAIL_inequality`, (TAIL) split
back out of the bound by C3 + (L7)):

* `BSD_TAIL_bound` — the frozen (c) bound
  `factorization (differentIdeal (𝓞 K) (𝓞 L)) 𝔓
    ≤ (e − 1) + factorization (Ideal.span {(e : 𝓞 L)}) 𝔓`,
  e = Ideal.ramificationIdx' 𝔭 𝔓.
* `BSD_TAIL_inequality` — (TAIL) verbatim, in the C4-wild draft's
  hypothesis form: for every N with
  `BSD_C2_ramificationGroup 𝔓 N = ⊥`,
  `∑ i ∈ Finset.Ico 1 N, (Nat.card ↥(BSD_C2_ramificationGroup 𝔓 i) − 1)
    ≤ factorization (Ideal.span {(e : 𝓞 L)}) 𝔓`.

Claim line: (TAIL) STANDS DISCHARGED and the (c) BOUND STANDS as
`BSD_TAIL_bound`. (c) as a programme item completes at C5's
assembly, on David's word. This module does not fire the C4-wild
re-fire and makes no C5 claim.

Route note (per the scoping): the induction never builds
(L8)-p-power compatibility; the p-power input enters only through
TAIL-3's jump estimate, consumed inside `BSD_R45_step`.

## Caveats carried forward (printed, not absorbed)

* The instance-binder caveat from L1/T4/B4 stands: the localised
  A→B algebra package is carried through instance binders and the
  A2 local instances below; L3 still owes the A3-basis package.
  This module consumes the package in the landed R4-1/R4-4 form
  (`BSD_R41_algebra`, `BSD_R44_differentIdeal_subPair`); the two
  carrier identifications used at the R4-5 joint
  (`BSD_R44_differentIdeal_subPair h = differentIdeal (𝓞 ↥E) (𝓞 ↥F)`
  and `algebraMap (𝓞 ↥E) (𝓞 ↥F) = BSD_R42_ringOfIntegersMap h`)
  are definitional (`rfl` at this pin, probe-verified).
* Universe note: the recursion of §3 lives at sub-pairs of the top
  field, so §3 is stated for pairs in a single universe; §4's step
  consumes it by application. The two frozen statements are in the
  common context, unchanged.
* Budget (T2 precedent): the `set_option` pairs
  `synthInstance.maxHeartbeats 400000` /
  `maxHeartbeats 1600000` stand before §3 and §4 only.
PORT NOTE (Route 1 S14, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim
except the pin's renamed-definition name forms in (1)–(3)
(same content, R45/C3 precedent). Repairs: (1)
`FiniteDimensional.finrank` -> `Module.finrank` (18 sites,
statements included), `FiniteDimensional.finrank_pos` ->
`Module.finrank_pos` (4 sites), `FiniteDimensional.finrank_mul_finrank`
-> `Module.finrank_mul_finrank` (2 sites); (2) ambient
`Ideal.ramificationIdx (algebraMap (𝓞 K) (𝓞 L)) 𝔭 𝔓` ->
`Ideal.ramificationIdx' 𝔭 𝔓` (8 sites, statements and the
header summary included) and the generic-pair form
`Ideal.ramificationIdx (algebraMap (𝓞 A) (𝓞 B)) 𝔭A 𝔓B` ->
`Ideal.ramificationIdx' 𝔭A 𝔓B` (2 sites, statement of
`BSD_TAIL_bound_aux` included); (3) sub-pair sites
`Ideal.ramificationIdx (BSD_R42_ringOfIntegersMap
(BSD_R41_chain_zpowers hσ)) X Y` -> `@Ideal.ramificationIdx'
_ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _
(BSD_R41_algebra (BSD_R41_chain_zpowers hσ))) X Y` (4 sites,
the two `hIH` statements included) — the pin's
`ramificationIdx'` under the ring-of-integers algebra of
R4-1's inclusion algebra; (4) the two `hIH` conversions
`rw [h1eq, ← h2eq]` -> `rw [h1eq]` (R45 precedent: at the
pin the map sits inside the instance and `hIHamb` is
definitionally the goal under the proof's `letI`); (5) §3's
`e1`: the v4.12 `rw [Nat.card_eq_fintype_card]` before
`(IsGalois.card_aut_eq_finrank _ _).symm` is dropped — at
the pin `card_aut_eq_finrank` is stated with `Nat.card`, so
the `symm` closes `e1` directly.
-/

import Mathlib
import Towers.BSD.BSD_HMW_BC_R45
import Towers.BSD.BSD_HMW_BC_R43
import Towers.BSD.BSD_HMW_BC_TAIL4

namespace Towers.BSD

open scoped NumberField nonZeroDivisors Pointwise Classical

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L] [IsGalois K L]
variable {𝔭 : Ideal (𝓞 K)} [𝔭.IsMaximal] {𝔓 : Ideal (𝓞 L)} [𝔓.IsPrime]

-- The A2 local instances (B4/B5/C3 precedent) and the local field
-- instance (C2d/C3 precedent): the sub-pair algebra package at
-- (𝓞 ↥E, 𝓞 ↥F) synthesises only with these in scope.
attribute [local instance] Ideal.Quotient.field
attribute [local instance] BSD_A2_isScalarTower_ringOfIntegers
attribute [local instance] BSD_A2_noZeroSMulDivisors_ringOfIntegers
attribute [local instance] BSD_A2_isIntegralClosure_ringOfIntegers

/-! ## §1. A uniformizer at 𝔓 -/

/-- There is `π : 𝓞 L` with `factorization (Ideal.span {π}) 𝔓 = 1`:
`𝔓 ≠ 𝔓 ^ 2` since the self-factorization is `1` (R4-2 §0) while
the square's is `2` (B4), so some `π ∈ 𝔓 ∖ 𝔓 ^ 2` exists, and
membership in `𝔓 ^ n` is the factorization bound (C3 §0). -/
theorem BSD_TAIL5_exists_uniformizer (h𝔓0 : 𝔓 ≠ ⊥) :
    ∃ π : 𝓞 L, factorization (Ideal.span {π}) 𝔓 = 1 := by
  classical
  have h1 : factorization 𝔓 𝔓 = 1 := BSD_R42_factorization_self h𝔓0
  have h2 : factorization (𝔓 ^ 2) 𝔓 = 2 := by
    rw [BSD_B4_factorization_pow_apply, h1]
  have hne : 𝔓 ≠ 𝔓 ^ 2 := by
    intro hcon
    rw [← hcon] at h2
    rw [h1] at h2
    exact (by decide : (1 : ℕ) ≠ 2) h2
  obtain ⟨π, hπ1, hπ2⟩ : ∃ π ∈ 𝔓, π ∉ 𝔓 ^ 2 := by
    by_contra hcon
    push_neg at hcon
    exact hne (le_antisymm (fun x hx => hcon x hx)
      (by rw [pow_two]; exact Ideal.mul_le_left))
  have hπ0 : π ≠ 0 := by
    intro hπ0
    apply hπ2
    rw [hπ0]
    exact Ideal.zero_mem _
  refine ⟨π, ?_⟩
  have hm1 : π ∈ 𝔓 ^ 1 := by rwa [pow_one]
  have hge : 1 ≤ factorization (Ideal.span {π}) 𝔓 :=
    (BSD_C3_mem_pow_iff_factorization h𝔓0 hπ0 1).mp hm1
  have hlt : ¬ 2 ≤ factorization (Ideal.span {π}) 𝔓 := by
    intro hle
    exact hπ2 ((BSD_C3_mem_pow_iff_factorization h𝔓0 hπ0 2).mpr hle)
  omega

/-! ## §2. The bound when `G₁ = ⊥` -/

/-- The (c) bound in the base case `G₁ = ⊥`: some `N` has
`G_N = ⊥` (C2c); the C3 formula's tail vanishes termwise (every
`G_i`, `i ≥ 1`, is `⊥` by antitonicity, of card `1`), and the
`i = 0` term is `e − 1` by (L7). -/
theorem BSD_TAIL5_bound_of_inertia_eq_bot (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    (hG1 : BSD_C2_ramificationGroup (K := K) 𝔓 1 = ⊥) :
    factorization (differentIdeal (𝓞 K) (𝓞 L)) 𝔓
      ≤ (Ideal.ramificationIdx' 𝔭 𝔓 - 1)
        + factorization (Ideal.span
            {(Ideal.ramificationIdx' 𝔭 𝔓
              : 𝓞 L)}) 𝔓 := by
  classical
  obtain ⟨N, hN⟩ := BSD_C2_exists_ramificationGroup_eq_bot (K := K) 𝔓 h𝔓0
  rw [BSD_C3_hilbert_different_formula h𝔭0 h𝔓0 h𝔓𝔭 hN]
  rcases Nat.eq_zero_or_pos N with hN0 | hN0
  · subst hN0
    simp only [Finset.sum_range_zero]
    exact Nat.zero_le _
  · have hsplit := Finset.sum_range_add_sum_Ico
      (fun i => Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 i) - 1) hN0
    rw [← hsplit]
    have htail : ∑ i ∈ Finset.Ico 1 N,
        (Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 i) - 1) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      have hGi : BSD_C2_ramificationGroup (K := K) 𝔓 i = ⊥ := by
        apply le_antisymm _ bot_le
        rw [← hG1]
        exact BSD_C2_ramificationGroup_antitone 𝔓 hi1
      have hcard : Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 i) = 1 := by
        rw [hGi]
        exact (Nat.card_eq_one_iff_unique).mpr
          ⟨⟨fun σ τ => Subtype.ext ((Subgroup.mem_bot.mp σ.2).trans
            (Subgroup.mem_bot.mp τ.2).symm)⟩, ⟨⟨1, Subgroup.one_mem _⟩⟩⟩
      omega
    have h0 : ∑ i ∈ Finset.range 1,
        (Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 i) - 1)
        = Ideal.ramificationIdx' 𝔭 𝔓 - 1 := by
      rw [Finset.sum_range_one,
        BSD_C2_card_ramificationGroup_zero h𝔭0 h𝔓0 h𝔓𝔭]
    rw [h0, htail, add_zero]
    exact Nat.le_add_right _ _

/-! ## §3. The single-universe induction -/

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- The (c) bound at an arbitrary Galois pair in a single
universe, by induction on a bound for the finrank. The step is
Route 4: at `G₁ ≠ ⊥` a central order-`p` element exists (R4-3),
and `BSD_R45_step` closes the bound at the pair from the bound at
the Galois sub-pair `(L^{G₁}, ↥F)` — which is a pair in the same
universe, at strictly smaller finrank: the drop is
`finrank ↥E₁ ↥F ∣ finrank K ↥F` and `finrank ↥F L = p ≥ 2`. -/
theorem BSD_TAIL_bound_aux.{u} :
    ∀ n : ℕ, ∀ {A B : Type u}
      [Field A] [Field B] [NumberField A] [NumberField B] [Algebra A B]
      [IsScalarTower ℚ A B] [FiniteDimensional A B] [IsGalois A B]
      {𝔭A : Ideal (𝓞 A)} [𝔭A.IsMaximal] {𝔓B : Ideal (𝓞 B)} [𝔓B.IsPrime],
      Module.finrank A B ≤ n →
      𝔭A ≠ ⊥ → 𝔓B ≠ ⊥ →
      𝔓B.comap (algebraMap (𝓞 A) (𝓞 B)) = 𝔭A →
      factorization (differentIdeal (𝓞 A) (𝓞 B)) 𝔓B
        ≤ (Ideal.ramificationIdx' 𝔭A 𝔓B - 1)
          + factorization (Ideal.span
              {(Ideal.ramificationIdx' 𝔭A 𝔓B
                : 𝓞 B)}) 𝔓B := by
  intro n
  induction n with
  | zero =>
      intro A B _ _ _ _ _ _ _ _ 𝔭A _ 𝔓B _ hle _ _ _
      have hpos : 0 < Module.finrank A B :=
        Module.finrank_pos
      omega
  | succ n ih =>
      intro A B _ _ _ _ _ _ _ _ 𝔭A _ 𝔓B _ hfin h𝔭0 h𝔓0 h𝔓𝔭
      by_cases hG1 : BSD_C2_ramificationGroup (K := A) 𝔓B 1 = ⊥
      · exact BSD_TAIL5_bound_of_inertia_eq_bot h𝔭0 h𝔓0 h𝔓𝔭 hG1
      · obtain ⟨σ, hσ, hσord, hσZ⟩ :=
          BSD_R43_exists_central_orderOf_eq h𝔭0 h𝔓0 h𝔓𝔭 hG1
        obtain ⟨π, hπ⟩ := BSD_TAIL5_exists_uniformizer h𝔓0
        -- The inertia chain's fields, as number fields (C3 pattern).
        haveI : NumberField ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := A) 𝔓B 0)) :=
          { to_charZero := inferInstance,
            to_finiteDimensional := FiniteDimensional.trans ℚ A _ }
        haveI : NumberField ↥(BSD_C2Gen_fixedField
            (BSD_C2_ramificationGroup (K := A) 𝔓B 1)) :=
          { to_charZero := inferInstance,
            to_finiteDimensional := FiniteDimensional.trans ℚ A _ }
        haveI : NumberField ↥(BSD_C2Gen_fixedField
            (Subgroup.zpowers σ)) :=
          { to_charZero := inferInstance,
            to_finiteDimensional := FiniteDimensional.trans ℚ A _ }
        -- The Galois sub-pair (E₁, ↥F), E₁ = B^{G₁}, F = fixedField ⟨σ⟩.
        letI := BSD_R41_algebra (BSD_R41_chain_zpowers hσ)
        letI : IsScalarTower ℚ
            ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := A) 𝔓B 1))
            ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)) :=
          IsScalarTower.of_algebraMap_eq
            (BSD_R41_algebraMap_ℚ (BSD_R41_chain_zpowers hσ))
        letI : IsScalarTower A
            ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := A) 𝔓B 1))
            ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)) :=
          IsScalarTower.of_algebraMap_eq
            (BSD_R41_algebraMap_K (BSD_R41_chain_zpowers hσ))
        haveI : FiniteDimensional
            ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := A) 𝔓B 1))
            ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)) := inferInstance
        haveI : IsGalois
            ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := A) 𝔓B 1))
            ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)) :=
          BSD_R41_isGalois_wild_pair hσ hσZ
        -- The sub-pair's primes.
        have h𝔓₁0 : 𝔓B.comap (algebraMap
            (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := A) 𝔓B 1)))
            (𝓞 B)) ≠ ⊥ :=
          BSD_TAIL4_comap_ne_bot h𝔓0
        have h𝔓F0 : 𝔓B.comap (algebraMap
            (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
            (𝓞 B)) ≠ ⊥ :=
          BSD_TAIL4_comap_ne_bot h𝔓0
        haveI : (𝔓B.comap (algebraMap
            (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := A) 𝔓B 1)))
            (𝓞 B))).IsMaximal :=
          (inferInstance : (𝔓B.comap (algebraMap
            (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := A) 𝔓B 1)))
            (𝓞 B))).IsPrime).isMaximal h𝔓₁0
        -- The carrier identifications at the joint (definitional).
        have h1eq : BSD_R44_differentIdeal_subPair (BSD_R41_chain_zpowers hσ)
            = differentIdeal
              (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := A) 𝔓B 1)))
              (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) := rfl
        have h2eq : algebraMap
              (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := A) 𝔓B 1)))
              (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
            = BSD_R42_ringOfIntegersMap (BSD_R41_chain_zpowers hσ) := rfl
        have hcomap : (𝔓B.comap (algebraMap
              (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
              (𝓞 B))).comap (algebraMap
              (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := A) 𝔓B 1)))
              (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))))
            = 𝔓B.comap (algebraMap
              (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := A) 𝔓B 1)))
              (𝓞 B)) := by
          rw [h2eq]
          exact BSD_R42_comap_ringOfIntegersMap (BSD_R41_chain_zpowers hσ)
        -- The finrank drop at the sub-pair.
        have e1 : Module.finrank
              ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)) B
            = Nat.card
              (B ≃ₐ[↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))] B) := by
          exact (IsGalois.card_aut_eq_finrank _ _).symm
        have hfix := IntermediateField.fixingSubgroup_fixedField
          (H := Subgroup.zpowers σ)
        have e2 : Nat.card
              (B ≃ₐ[↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))] B)
            = Nat.card ↥(Subgroup.zpowers σ) := by
          conv_rhs => rw [← hfix]
          exact (Nat.card_congr (IntermediateField.fixingSubgroupEquiv
            (BSD_C2Gen_fixedField (Subgroup.zpowers σ))).toEquiv).symm
        have hfinFL : Module.finrank
              ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)) B
            = ringChar (𝓞 B ⧸ 𝔓B) := by
          rw [e1, e2, Nat.card_zpowers, hσord]
        have ht1 : Module.finrank A
              ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := A) 𝔓B 1))
            * Module.finrank
              ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := A) 𝔓B 1))
              ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))
            = Module.finrank A
              ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)) :=
          Module.finrank_mul_finrank A _ _
        have ht2 : Module.finrank A
              ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))
            * Module.finrank
              ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)) B
            = Module.finrank A B :=
          Module.finrank_mul_finrank A _ _
        have hp2 : 2 ≤ ringChar (𝓞 B ⧸ 𝔓B) :=
          (BSD_TAIL2_residue_char_prime h𝔓0).two_le
        have hle : Module.finrank
              ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := A) 𝔓B 1))
              ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)) ≤ n := by
          have hfinE1 : 0 < Module.finrank A
              ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := A) 𝔓B 1)) :=
            Module.finrank_pos
          have hfinKF : 0 < Module.finrank A
              ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)) :=
            Module.finrank_pos
          have hle1 : Module.finrank
                ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := A) 𝔓B 1))
                ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))
              ≤ Module.finrank A
                ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)) := by
            rw [← ht1]
            exact Nat.le_mul_of_pos_left _ hfinE1
          have hlt : Module.finrank A
                ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))
              < Module.finrank A B := by
            rw [← ht2, hfinFL]
            exact lt_mul_of_one_lt_right Module.finrank_pos
              (by omega : 1 < ringChar (𝓞 B ⧸ 𝔓B))
          exact le_trans hle1 (by omega)
        -- The induction hypothesis at the sub-pair, converted to
        -- the carrier form `BSD_R45_step` consumes.
        have hIHamb := ih
          (A := ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := A) 𝔓B 1)))
          (B := ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
          hle h𝔓₁0 h𝔓F0 hcomap
        have hIH : factorization (BSD_R44_differentIdeal_subPair
              (BSD_R41_chain_zpowers hσ))
              (𝔓B.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 B)))
            ≤ (@Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra (BSD_R41_chain_zpowers hσ)))
                (𝔓B.comap (algebraMap
                  (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := A) 𝔓B 1)))
                  (𝓞 B)))
                (𝔓B.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 B))) - 1)
              + factorization (Ideal.span
                  {(@Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra (BSD_R41_chain_zpowers hσ)))
                      (𝔓B.comap (algebraMap
                        (𝓞 ↥(BSD_C2Gen_fixedField
                          (BSD_C2_ramificationGroup (K := A) 𝔓B 1))) (𝓞 B)))
                      (𝔓B.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 B)))
                    : 𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))})
                  (𝔓B.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 B))) := by
          rw [h1eq]
          exact hIHamb
        exact BSD_R45_step h𝔭0 h𝔓0 h𝔓𝔭 hσ hσord hπ hIH

/-! ## §4. The bound -/

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **The (c) bound (frozen form).** For a prime `𝔓` of `𝓞 L`
above `𝔭`, with `e` the ramification index:
`v_𝔓(𝔇_{L/K}) ≤ (e − 1) + v_𝔓(e)`. One Route 4 step at the
ambient pair on top of §3: at `G₁ = ⊥` this is §2; else
`BSD_R45_step` closes it from §3's bound at the Galois sub-pair
`(L^{G₁}, ↥F)` (same universe, no finrank comparison needed —
§3 is applied at that pair's own finrank). -/
theorem BSD_TAIL_bound (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) :
    factorization (differentIdeal (𝓞 K) (𝓞 L)) 𝔓
      ≤ (Ideal.ramificationIdx' 𝔭 𝔓 - 1)
        + factorization (Ideal.span
            {(Ideal.ramificationIdx' 𝔭 𝔓
              : 𝓞 L)}) 𝔓 := by
  classical
  by_cases hG1 : BSD_C2_ramificationGroup (K := K) 𝔓 1 = ⊥
  · exact BSD_TAIL5_bound_of_inertia_eq_bot h𝔭0 h𝔓0 h𝔓𝔭 hG1
  · obtain ⟨σ, hσ, hσord, hσZ⟩ :=
      BSD_R43_exists_central_orderOf_eq h𝔭0 h𝔓0 h𝔓𝔭 hG1
    obtain ⟨π, hπ⟩ := BSD_TAIL5_exists_uniformizer h𝔓0
    haveI : NumberField ↥(BSD_C2Gen_fixedField
        (BSD_C2_ramificationGroup (K := K) 𝔓 0)) :=
      { to_charZero := inferInstance,
        to_finiteDimensional := FiniteDimensional.trans ℚ K _ }
    haveI : NumberField ↥(BSD_C2Gen_fixedField
        (BSD_C2_ramificationGroup (K := K) 𝔓 1)) :=
      { to_charZero := inferInstance,
        to_finiteDimensional := FiniteDimensional.trans ℚ K _ }
    haveI : NumberField ↥(BSD_C2Gen_fixedField
        (Subgroup.zpowers σ)) :=
      { to_charZero := inferInstance,
        to_finiteDimensional := FiniteDimensional.trans ℚ K _ }
    letI := BSD_R41_algebra (BSD_R41_chain_zpowers hσ)
    letI : IsScalarTower ℚ
        ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))
        ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)) :=
      IsScalarTower.of_algebraMap_eq
        (BSD_R41_algebraMap_ℚ (BSD_R41_chain_zpowers hσ))
    letI : IsScalarTower K
        ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))
        ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)) :=
      IsScalarTower.of_algebraMap_eq
        (BSD_R41_algebraMap_K (BSD_R41_chain_zpowers hσ))
    haveI : FiniteDimensional
        ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))
        ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)) := inferInstance
    haveI : IsGalois
        ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))
        ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)) :=
      BSD_R41_isGalois_wild_pair hσ hσZ
    have h𝔓₁0 : 𝔓.comap (algebraMap
        (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1)))
        (𝓞 L)) ≠ ⊥ :=
      BSD_TAIL4_comap_ne_bot h𝔓0
    have h𝔓F0 : 𝔓.comap (algebraMap
        (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
        (𝓞 L)) ≠ ⊥ :=
      BSD_TAIL4_comap_ne_bot h𝔓0
    haveI : (𝔓.comap (algebraMap
        (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1)))
        (𝓞 L))).IsMaximal :=
      (inferInstance : (𝔓.comap (algebraMap
        (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1)))
        (𝓞 L))).IsPrime).isMaximal h𝔓₁0
    have h1eq : BSD_R44_differentIdeal_subPair (BSD_R41_chain_zpowers hσ)
        = differentIdeal
          (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1)))
          (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) := rfl
    have h2eq : algebraMap
          (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1)))
          (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
        = BSD_R42_ringOfIntegersMap (BSD_R41_chain_zpowers hσ) := rfl
    have hcomap : (𝔓.comap (algebraMap
          (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
          (𝓞 L))).comap (algebraMap
          (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1)))
          (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))))
        = 𝔓.comap (algebraMap
          (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1)))
          (𝓞 L)) := by
      rw [h2eq]
      exact BSD_R42_comap_ringOfIntegersMap (BSD_R41_chain_zpowers hσ)
    have hIHamb := BSD_TAIL_bound_aux
      (Module.finrank
        ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1))
        ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
      le_rfl h𝔓₁0 h𝔓F0 hcomap
    have hIH : factorization (BSD_R44_differentIdeal_subPair
          (BSD_R41_chain_zpowers hσ))
          (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L)))
        ≤ (@Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra (BSD_R41_chain_zpowers hσ)))
            (𝔓.comap (algebraMap
              (𝓞 ↥(BSD_C2Gen_fixedField (BSD_C2_ramificationGroup (K := K) 𝔓 1)))
              (𝓞 L)))
            (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L))) - 1)
          + factorization (Ideal.span
              {(@Ideal.ramificationIdx' _ _ _ _ (@NumberField.inst_ringOfIntegersAlgebra _ _ _ _ (BSD_R41_algebra (BSD_R41_chain_zpowers hσ)))
                  (𝔓.comap (algebraMap
                    (𝓞 ↥(BSD_C2Gen_fixedField
                      (BSD_C2_ramificationGroup (K := K) 𝔓 1))) (𝓞 L)))
                  (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L)))
                : 𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))})
              (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L))) := by
      rw [h1eq]
      exact hIHamb
    exact BSD_R45_step h𝔭0 h𝔓0 h𝔓𝔭 hσ hσord hπ hIH

/-! ## §5. (TAIL) -/

/-- **(TAIL), verbatim** (the C4-wild draft's hypothesis form):
for every `N` with `BSD_C2_ramificationGroup 𝔓 N = ⊥`, the wild
tail of the Hilbert sum is bounded by `v_𝔓(e)`. Split back out
of `BSD_TAIL_bound` by C3's formula and (L7) at `i = 0` — the
draft's own split, run backwards. -/
theorem BSD_TAIL_inequality (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    {N : ℕ} (hN : BSD_C2_ramificationGroup (K := K) 𝔓 N = ⊥) :
    ∑ i ∈ Finset.Ico 1 N, (Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 i) - 1)
      ≤ factorization (Ideal.span
          {(Ideal.ramificationIdx' 𝔭 𝔓
            : 𝓞 L)}) 𝔓 := by
  classical
  have hb := BSD_TAIL_bound h𝔭0 h𝔓0 h𝔓𝔭
  rw [BSD_C3_hilbert_different_formula h𝔭0 h𝔓0 h𝔓𝔭 hN] at hb
  rcases Nat.eq_zero_or_pos N with hN0 | hN0
  · subst hN0
    simp
  · have hsplit := Finset.sum_range_add_sum_Ico
      (fun i => Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 i) - 1) hN0
    have hS : (∑ i ∈ Finset.range N,
          (Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 i) - 1))
        = (Ideal.ramificationIdx' 𝔭 𝔓 - 1)
          + ∑ i ∈ Finset.Ico 1 N,
            (Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 i) - 1) := by
      rw [← hsplit, Finset.sum_range_one,
        BSD_C2_card_ramificationGroup_zero h𝔭0 h𝔓0 h𝔓𝔭]
    rw [hS] at hb
    omega

end Towers.BSD
