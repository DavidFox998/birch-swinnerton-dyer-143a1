import Mathlib
import Towers.BSD.BSD_HMW_BC_C3
import Towers.BSD.BSD_HMW_BC_TAIL3

/-!
# BSD_HMW_BC_TAIL4 — (TAIL) sub-programme, brick TAIL-4 of 5:
# the sub-pair bridges

Fired by David's word 2026-12-16 14:13 PST. Contents are
exactly the frozen TAIL-4 deliverable of
`TAIL-SCOPING-2026-12-16.md` §2, (4a) + (4b): for
`σ ∈ BSD_C2_ramificationGroup 𝔓 1` of order
`p := ringChar (𝓞 L ⧸ 𝔓)`, a uniformizer `π` at `𝔓`,
`i(σ) := factorization (Ideal.span {BSD_C2_restrictRingEquiv σ π − π}) 𝔓`, and
`F := BSD_C2Gen_fixedField (Subgroup.zpowers σ)` with
`𝔓₀F := 𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))`:

* (4a) (§2) the `(↥F, L)` Hilbert sum collapses to the
  step: `factorization (differentIdeal (𝓞 ↥F) (𝓞 L)) 𝔓
  = (p − 1) * i(σ)` — C3's formula at the pair `(↥F, L)`,
  whose ramification groups are `⊤` below depth `i(σ)`
  (§1) and `⊥` from `i(σ)` on (§1).
* (4b) (§3, §4) tower + `s`-arithmetic: C1's identity at
  `(K, ↥F, L)` read at `𝔓` (via landed C3 §2) gives
  `factorization (differentIdeal (𝓞 K) (𝓞 L)) 𝔓
   = factorization (differentIdeal (𝓞 ↥F) (𝓞 L)) 𝔓
     + p * factorization (differentIdeal (𝓞 K) (𝓞 ↥F)) 𝔓₀F`,
  and, with `e`, `e'` the ramification indices of `𝔓`
  over `𝔭` and of `𝔓₀F` over `𝔭`,
  `factorization (Ideal.span {(e : 𝓞 L)}) 𝔓
   = factorization (Ideal.span {(p : 𝓞 L)}) 𝔓
     + p * factorization (Ideal.span {(e' : 𝓞 ↥F)}) 𝔓₀F`
  — via the tower multiplicativity `e = p * e'` (§4, from
  C2d's factorisation-of-extension at the three pairs)
  and (3c) at the principal ideal `span {e'}`.

These are exactly the forms TAIL-5's induction consumes.

PIN: build-head tree, Lean / Mathlib **v4.12.0**.

## Caveats carried forward (printed, not absorbed)

* The instance-binder caveat from L1/T4/B4 stands: L3
  still owes the A3-basis localised algebra package.
  The sub-pair packages at `(↥F, L)` are supplied
  locally in the proofs below (the `NumberField ↥F`
  instance is installed by hand, TAIL-3 §3/C2d §6's
  pattern; the remaining instances are the pin's own).
  No statement depends on the owed package.
* Budget `set_option` lines: disclosed at their sites if
  any are needed (T2 precedent); they raise only
  elaboration budgets, no statement is altered. None are
  used in this module.

No (TAIL)-level or (c)-level claim is made: this is
brick 4 of 5 of the (TAIL) sub-programme. TAIL-5 waits
for David's separate word.
PORT NOTE (Route 1 S12, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim
except the pin's renamed-definition name form in (1)
(same content, B4/C2d precedent). Repairs: (1)
`Ideal.ramificationIdx (algebraMap R S) p P` ->
`Ideal.ramificationIdx' p P` (16 sites, statements included)
and `Ideal.IsDedekindDomain.ramificationIdx_ne_zero` ->
`Ideal.IsDedekindDomain.ramificationIdx'_ne_zero` (one site);
(2) twelve multiline singleton `Ideal.span {…}` terms
joined onto one line each (the pin's parser rejects the
multiline form, TAIL3 precedent). Original header above
carried verbatim.
-/

open scoped NumberField nonZeroDivisors Pointwise Classical

namespace Towers.BSD

/-! ### §0. Infrastructure -/

/-- **TAIL-4 §0 — the ring-of-integers algebra map is
injective:** for number fields `A ⊆ B`, `algebraMap
(𝓞 A) (𝓞 B)` is the restriction of the field embedding
(its values coerce to `algebraMap A B` on `A`, by
definition of the `Algebra (𝓞 A) (𝓞 B)` instance), and
field embeddings are injective. -/
theorem BSD_TAIL4_algebraMap_injective
    {A B : Type*} [Field A] [Field B] [NumberField A]
    [NumberField B] [Algebra A B] :
    Function.Injective (algebraMap (𝓞 A) (𝓞 B)) := by
  intro x y h
  apply NumberField.RingOfIntegers.ext
  have h2 : algebraMap A B (x : A) = algebraMap A B (y : A) :=
    congrArg (fun z : 𝓞 B => (z : B)) h
  exact (algebraMap A B).injective h2

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L] [IsGalois K L]
variable {𝔭 : Ideal (𝓞 K)} [𝔭.IsMaximal] {𝔓 : Ideal (𝓞 L)} [𝔓.IsPrime]

/-- **TAIL-4 §0 — the prime below `𝔓` in an intermediate
field is nonzero:** if `𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L))`
were `⊥`, the residue characteristic `p` — which lies in
`𝔓` since it vanishes in `𝓞 L ⧸ 𝔓` — would pull back to
`(p : 𝓞 ↥F) = 0`, against characteristic zero. (TAIL-3
§6's discharge, at a general intermediate field.) -/
theorem BSD_TAIL4_comap_ne_bot {F : IntermediateField K L}
    (h𝔓0 : 𝔓 ≠ ⊥) :
    𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L)) ≠ ⊥ := by
  have hp0 : 0 < ringChar (𝓞 L ⧸ 𝔓) :=
    (BSD_TAIL2_residue_char_prime h𝔓0).pos
  intro hbot
  have hpmem : (ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L) ∈ 𝔓 := by
    have h0 : (Ideal.Quotient.mk 𝔓)
        ((ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L)) = 0 := by
      rw [map_natCast]
      exact CharP.cast_eq_zero (𝓞 L ⧸ 𝔓)
        (ringChar (𝓞 L ⧸ 𝔓))
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  have hmem : (ringChar (𝓞 L ⧸ 𝔓) : 𝓞 ↥F)
      ∈ 𝔓.comap (algebraMap (𝓞 ↥F) (𝓞 L)) := by
    rw [Ideal.mem_comap, map_natCast]
    exact hpmem
  rw [hbot, Ideal.mem_bot] at hmem
  exact (Nat.cast_ne_zero.mpr hp0.ne') hmem

/-- **TAIL-4 §0 — the Galois group of `L` over the
order-`p` fixed field has cardinal `p`:** transported
along `IntermediateField.fixingSubgroupEquiv`, using
`fixingSubgroup (fixedField ⟨σ⟩) = ⟨σ⟩` and
`Nat.card_zpowers`. (TAIL-3 §4's computation.) -/
theorem BSD_TAIL4_card_algEquiv {σ : L ≃ₐ[K] L}
    (hσord : orderOf σ = ringChar (𝓞 L ⧸ 𝔓)) :
    Nat.card (L ≃ₐ[↥(BSD_C2Gen_fixedField
        (Subgroup.zpowers σ))] L)
      = ringChar (𝓞 L ⧸ 𝔓) := by
  have e1 : Nat.card ↥(IntermediateField.fixingSubgroup
        (BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
      = Nat.card (L ≃ₐ[↥(BSD_C2Gen_fixedField
          (Subgroup.zpowers σ))] L) :=
    Nat.card_congr (IntermediateField.fixingSubgroupEquiv
      (BSD_C2Gen_fixedField (Subgroup.zpowers σ))).toEquiv
  have e2 : IntermediateField.fixingSubgroup
        (BSD_C2Gen_fixedField (Subgroup.zpowers σ))
      = Subgroup.zpowers σ := by
    show IntermediateField.fixingSubgroup
      (IntermediateField.fixedField (Subgroup.zpowers σ)) = _
    exact IntermediateField.fixingSubgroup_fixedField _
  rw [← e1, e2, Nat.card_zpowers]
  exact hσord

/-- **TAIL-4 §0 — the restrict bridge:** over `↥F` and
over `K`, the restrictions of `fixingSubgroupEquiv F
⟨τ₀, h⟩` and of `τ₀` agree on `𝓞 L`, since the two
automorphisms agree on `L`. (TAIL-3 §4's bridge.) -/
theorem BSD_TAIL4_restrict_fixingSubgroupEquiv
    {F : IntermediateField K L} [NumberField ↥F] {τ₀ : L ≃ₐ[K] L}
    (hfix : τ₀ ∈ IntermediateField.fixingSubgroup F)
    (x : 𝓞 L) :
    BSD_C2_restrictRingEquiv
        (IntermediateField.fixingSubgroupEquiv F ⟨τ₀, hfix⟩) x
      = BSD_C2_restrictRingEquiv τ₀ x := by
  apply NumberField.RingOfIntegers.ext
  rw [BSD_C2_restrictRingEquiv_coe,
    BSD_C2_restrictRingEquiv_coe]
  rfl

/-- **TAIL-4 §0 — a nontrivial element of `G₁` moves the
uniformizer:** if `BSD_C2_restrictRingEquiv σ π − π`
were `0`, (L6′) would put `σ` in every ramification
group, against eventual triviality (L5) — `σ ≠ 1` since
its order is the prime `p ≥ 2`. -/
theorem BSD_TAIL4_sub_ne_zero (h𝔓0 : 𝔓 ≠ ⊥)
    {σ : L ≃ₐ[K] L} (hσ : σ ∈ BSD_C2_ramificationGroup 𝔓 1)
    (hσord : orderOf σ = ringChar (𝓞 L ⧸ 𝔓))
    {π : 𝓞 L} (hπ : factorization (Ideal.span {π}) 𝔓 = 1) :
    BSD_C2_restrictRingEquiv σ π - π ≠ 0 := by
  intro hD
  have hp : (ringChar (𝓞 L ⧸ 𝔓)).Prime :=
    BSD_TAIL2_residue_char_prime h𝔓0
  have hσ0 : σ ∈ BSD_C2_ramificationGroup (K := K) 𝔓 0 :=
    BSD_C2_ramificationGroup_antitone (K := K) 𝔓 (Nat.zero_le 1) hσ
  obtain ⟨N, hN⟩ : ∃ N : ℕ, BSD_C2_ramificationGroup (K := K) 𝔓 N = ⊥ :=
    BSD_C2_exists_ramificationGroup_eq_bot 𝔓 h𝔓0
  have hσN : σ ∈ BSD_C2_ramificationGroup (K := K) 𝔓 N :=
    BSD_C2_mem_ramificationGroup_of_uniformizer_sub_mem 𝔓 h𝔓0
      hπ hσ0 (by rw [hD]; exact Ideal.zero_mem _)
  rw [hN] at hσN
  exact hp.ne_one (hσord.symm.trans
    (orderOf_eq_one_iff.mpr (Subgroup.mem_bot.mp hσN)))

/-! ### §1. The ramification groups at the sub-pair `(↥F, L)` -/

/-- **TAIL-4 §1 — below depth `i(σ)`, the `(↥F, L)`
ramification group is everything:** every `τ : L ≃ₐ[↥F] L`
transports through `fixingSubgroupEquiv` to an element of
`⟨σ⟩ ≤ Gᵢ` over `K` (the last step is (L6′): `σ ∈ Gᵢ`
since `σ π − π ∈ 𝔓 ^ (i + 1)`), and the (D4) carriers of
`τ` and of its transport agree on `𝓞 L` by the §0
bridge. -/
theorem BSD_TAIL4_ramificationGroup_eq_top (h𝔓0 : 𝔓 ≠ ⊥)
    {σ : L ≃ₐ[K] L}
    [NumberField ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))]
    (hσ : σ ∈ BSD_C2_ramificationGroup 𝔓 1)
    (hσord : orderOf σ = ringChar (𝓞 L ⧸ 𝔓))
    {π : 𝓞 L} (hπ : factorization (Ideal.span {π}) 𝔓 = 1)
    {i : ℕ} (hi : i < factorization
      (Ideal.span {BSD_C2_restrictRingEquiv σ π - π}) 𝔓) :
    BSD_C2_ramificationGroup
        (K := ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) 𝔓 i
      = ⊤ := by
  classical
  haveI : NumberField ↥(BSD_C2Gen_fixedField
      (Subgroup.zpowers σ)) :=
    { to_charZero := inferInstance,
      to_finiteDimensional := FiniteDimensional.trans ℚ K _ }
  have hDπ := BSD_TAIL4_sub_ne_zero h𝔓0 hσ hσord hπ
  have hσ0 : σ ∈ BSD_C2_ramificationGroup (K := K) 𝔓 0 :=
    BSD_C2_ramificationGroup_antitone (K := K) 𝔓 (Nat.zero_le 1) hσ
  have hσi : σ ∈ BSD_C2_ramificationGroup (K := K) 𝔓 i :=
    BSD_C2_mem_ramificationGroup_of_uniformizer_sub_mem 𝔓 h𝔓0
      hπ hσ0 (BSD_TAIL3_mem_pow_of_le_factorization h𝔓0 hDπ
        (show i + 1 ≤ factorization
          (Ideal.span {BSD_C2_restrictRingEquiv σ π - π}) 𝔓
          by omega))
  rw [eq_top_iff]
  intro τ _
  obtain ⟨⟨τ₀, hfix⟩, hτ⟩ :=
    (IntermediateField.fixingSubgroupEquiv
      (BSD_C2Gen_fixedField (Subgroup.zpowers σ))).toEquiv.surjective τ
  have hτ₀z : τ₀ ∈ Subgroup.zpowers σ := by
    have h := hfix
    rw [show IntermediateField.fixingSubgroup
          (BSD_C2Gen_fixedField (Subgroup.zpowers σ))
        = Subgroup.zpowers σ from by
          show IntermediateField.fixingSubgroup
            (IntermediateField.fixedField (Subgroup.zpowers σ)) = _
          exact IntermediateField.fixingSubgroup_fixedField _] at h
    exact h
  have hτ₀i : τ₀ ∈ BSD_C2_ramificationGroup (K := K) 𝔓 i :=
    (Subgroup.zpowers_le.mpr hσi) hτ₀z
  rw [BSD_C2_mem_ramificationGroup]
  intro x
  have hb := (BSD_C2_mem_ramificationGroup τ₀ 𝔓 i).mp hτ₀i x
  have hbridge : BSD_C2_restrictRingEquiv τ x
      = BSD_C2_restrictRingEquiv τ₀ x := by
    rw [← hτ]
    exact BSD_TAIL4_restrict_fixingSubgroupEquiv hfix x
  rw [hbridge]
  exact hb

/-- **TAIL-4 §1 — from depth `i(σ)` on, the `(↥F, L)`
ramification group is trivial:** it is a subgroup of the
prime-cardinal group `L ≃ₐ[↥F] L`, so it is `⊥` or `⊤`;
if it were `⊤`, the transport of `σ` would lie in it,
forcing `σ π − π ∈ 𝔓 ^ (i(σ) + 1)` by the §0 bridge —
one more than its own factorisation allows. -/
theorem BSD_TAIL4_ramificationGroup_eq_bot (h𝔓0 : 𝔓 ≠ ⊥)
    {σ : L ≃ₐ[K] L}
    [NumberField ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))]
    (hσ : σ ∈ BSD_C2_ramificationGroup 𝔓 1)
    (hσord : orderOf σ = ringChar (𝓞 L ⧸ 𝔓))
    {π : 𝓞 L} (hπ : factorization (Ideal.span {π}) 𝔓 = 1) :
    BSD_C2_ramificationGroup
        (K := ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) 𝔓
        (factorization
          (Ideal.span {BSD_C2_restrictRingEquiv σ π - π}) 𝔓)
      = ⊥ := by
  classical
  haveI : NumberField ↥(BSD_C2Gen_fixedField
      (Subgroup.zpowers σ)) :=
    { to_charZero := inferInstance,
      to_finiteDimensional := FiniteDimensional.trans ℚ K _ }
  have hp : (ringChar (𝓞 L ⧸ 𝔓)).Prime :=
    BSD_TAIL2_residue_char_prime h𝔓0
  have hDπ := BSD_TAIL4_sub_ne_zero h𝔓0 hσ hσord hπ
  have hcardF := BSD_TAIL4_card_algEquiv hσord
  have hdvd : Nat.card ↥(BSD_C2_ramificationGroup
        (K := ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) 𝔓
        (factorization
          (Ideal.span {BSD_C2_restrictRingEquiv σ π - π}) 𝔓))
      ∣ ringChar (𝓞 L ⧸ 𝔓) := by
    have h := Subgroup.card_subgroup_dvd_card
      (BSD_C2_ramificationGroup
        (K := ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) 𝔓
        (factorization
          (Ideal.span {BSD_C2_restrictRingEquiv σ π - π}) 𝔓))
    rwa [hcardF] at h
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | h1
  · apply (Subgroup.eq_bot_iff_forall _).mpr
    intro τ hτ
    have hsub : Subsingleton ↥(BSD_C2_ramificationGroup
        (K := ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) 𝔓
        (factorization
          (Ideal.span {BSD_C2_restrictRingEquiv σ π - π}) 𝔓)) :=
      (Nat.card_eq_one_iff_unique.mp h1).1
    have hEq : (⟨τ, hτ⟩ : ↥(BSD_C2_ramificationGroup
          (K := ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) 𝔓
          (factorization
            (Ideal.span {BSD_C2_restrictRingEquiv σ π - π}) 𝔓)))
        = ⟨1, Subgroup.one_mem _⟩ :=
      Subsingleton.elim _ _
    exact congrArg (fun s : ↥(BSD_C2_ramificationGroup
        (K := ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) 𝔓
        (factorization
          (Ideal.span {BSD_C2_restrictRingEquiv σ π - π}) 𝔓)) =>
        (s : L ≃ₐ[↥(BSD_C2Gen_fixedField
          (Subgroup.zpowers σ))] L)) hEq
  · exfalso
    have htop : BSD_C2_ramificationGroup
          (K := ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) 𝔓
          (factorization
            (Ideal.span {BSD_C2_restrictRingEquiv σ π - π}) 𝔓)
        = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (h1.trans hcardF.symm)
    have hfixσ : σ ∈ IntermediateField.fixingSubgroup
        (BSD_C2Gen_fixedField (Subgroup.zpowers σ)) := by
      show σ ∈ IntermediateField.fixingSubgroup
        (IntermediateField.fixedField (Subgroup.zpowers σ))
      rw [IntermediateField.fixingSubgroup_fixedField]
      exact Subgroup.mem_zpowers σ
    have hσFmem : IntermediateField.fixingSubgroupEquiv
          (BSD_C2Gen_fixedField (Subgroup.zpowers σ)) ⟨σ, hfixσ⟩
        ∈ BSD_C2_ramificationGroup
          (K := ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) 𝔓
          (factorization
            (Ideal.span {BSD_C2_restrictRingEquiv σ π - π}) 𝔓) := by
      rw [htop]
      exact Subgroup.mem_top _
    have hmem : BSD_C2_restrictRingEquiv σ π - π
        ∈ 𝔓 ^ (factorization
            (Ideal.span {BSD_C2_restrictRingEquiv σ π - π}) 𝔓
          + 1) := by
      have h := (BSD_C2_mem_ramificationGroup
        (IntermediateField.fixingSubgroupEquiv
          (BSD_C2Gen_fixedField (Subgroup.zpowers σ)) ⟨σ, hfixσ⟩)
        𝔓 _).mp hσFmem π
      rwa [BSD_TAIL4_restrict_fixingSubgroupEquiv hfixσ π] at h
    have hle := BSD_TAIL3_le_factorization_of_mem_pow h𝔓0 hDπ hmem
    omega

-- Disclosure (B4/C2d precedent): at this pin
-- `Ideal.Quotient.field` is not a global instance; installed
-- here as a local instance only, from this point of the
-- file on.
attribute [local instance] Ideal.Quotient.field

-- Disclosure (A2/B4/C1/C3 precedent): A2's ring-of-integers
-- plumbing theorems, installed as local instances of this
-- file only, from this point on, so that the AKLB packages
-- over intermediate fields synthesise in §§2–4.
attribute [local instance] BSD_A2_isScalarTower_ringOfIntegers
attribute [local instance] BSD_A2_noZeroSMulDivisors_ringOfIntegers
attribute [local instance] BSD_A2_isIntegralClosure_ringOfIntegers

/-! ### §2. (4a) — the sub-pair Hilbert sum -/

/-- **TAIL-4 §2 (4a) — the `(↥F, L)` Hilbert sum
collapses to the step:** C3's formula at the pair
`(↥F, L)` with `N = i(σ)`: by §1 every group below depth
`i(σ)` is `⊤`, of cardinal `p` (§0), and the group at
`i(σ)` is `⊥`, so the sum is `i(σ)` copies of `p − 1`. -/
theorem BSD_TAIL4_different_factorization_fixedField
    (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    {σ : L ≃ₐ[K] L}
    [NumberField ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))]
    (hσ : σ ∈ BSD_C2_ramificationGroup 𝔓 1)
    (hσord : orderOf σ = ringChar (𝓞 L ⧸ 𝔓))
    {π : 𝓞 L} (hπ : factorization (Ideal.span {π}) 𝔓 = 1) :
    factorization (differentIdeal
        (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
        (𝓞 L)) 𝔓
      = (ringChar (𝓞 L ⧸ 𝔓) - 1)
        * factorization
            (Ideal.span {BSD_C2_restrictRingEquiv σ π - π}) 𝔓 := by
  classical
  haveI : NumberField ↥(BSD_C2Gen_fixedField
      (Subgroup.zpowers σ)) :=
    { to_charZero := inferInstance,
      to_finiteDimensional := FiniteDimensional.trans ℚ K _ }
  have h𝔓₀F := BSD_TAIL4_comap_ne_bot
    (F := BSD_C2Gen_fixedField (Subgroup.zpowers σ)) h𝔓0
  haveI : (𝔓.comap (algebraMap
      (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
      (𝓞 L))).IsMaximal :=
    (inferInstance : (𝔓.comap (algebraMap
      (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
      (𝓞 L))).IsPrime).isMaximal h𝔓₀F
  have hcard := BSD_TAIL4_card_algEquiv hσord
  calc factorization (differentIdeal
          (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
          (𝓞 L)) 𝔓
      = ∑ i ∈ Finset.range (factorization
            (Ideal.span {BSD_C2_restrictRingEquiv σ π - π}) 𝔓),
          (Nat.card ↥(BSD_C2_ramificationGroup
            (K := ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
            𝔓 i) - 1) :=
        BSD_C3_hilbert_different_formula h𝔓₀F h𝔓0 rfl
          (BSD_TAIL4_ramificationGroup_eq_bot h𝔓0 hσ hσord hπ)
    _ = ∑ i ∈ Finset.range (factorization
            (Ideal.span {BSD_C2_restrictRingEquiv σ π - π}) 𝔓),
          (ringChar (𝓞 L ⧸ 𝔓) - 1) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        rw [BSD_TAIL4_ramificationGroup_eq_top h𝔓0 hσ hσord
          hπ hi, Nat.card_congr Subgroup.topEquiv.toEquiv,
          hcard]
    _ = (ringChar (𝓞 L ⧸ 𝔓) - 1)
          * factorization
              (Ideal.span {BSD_C2_restrictRingEquiv σ π - π})
              𝔓 := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul,
          mul_comm]

/-! ### §3. (4b), first half — the tower identity at `𝔓` -/

/-- **TAIL-4 §3 (4b-i) — the tower identity read at
`𝔓`:** C3 §2's factorisation form of C1's identity at
`(K, ↥F, L)`, with the middle ramification index
evaluated to `p` by TAIL-3 (3b). -/
theorem BSD_TAIL4_different_factorization_tower
    (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    {σ : L ≃ₐ[K] L}
    [NumberField ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))]
    (hσ : σ ∈ BSD_C2_ramificationGroup 𝔓 1)
    (hσord : orderOf σ = ringChar (𝓞 L ⧸ 𝔓)) :
    factorization (differentIdeal (𝓞 K) (𝓞 L)) 𝔓
      = factorization (differentIdeal
          (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
          (𝓞 L)) 𝔓
        + ringChar (𝓞 L ⧸ 𝔓)
          * factorization (differentIdeal (𝓞 K)
              (𝓞 ↥(BSD_C2Gen_fixedField
                (Subgroup.zpowers σ))))
              (𝔓.comap (algebraMap
                (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
                (𝓞 L))) := by
  haveI : NumberField ↥(BSD_C2Gen_fixedField
      (Subgroup.zpowers σ)) :=
    { to_charZero := inferInstance,
      to_finiteDimensional := FiniteDimensional.trans ℚ K _ }
  have h𝔓₀F := BSD_TAIL4_comap_ne_bot
    (F := BSD_C2Gen_fixedField (Subgroup.zpowers σ)) h𝔓0
  have h := BSD_C3_factorization_different_tower
    (F := BSD_C2Gen_fixedField (Subgroup.zpowers σ)) h𝔓0 h𝔓₀F
  rwa [BSD_TAIL3_ramificationIdx_fixedField_eq h𝔓0 hσ hσord
    h𝔓₀F] at h

/-! ### §4. (4b), second half — the `s`-arithmetic -/

/-- **TAIL-4 §4 — factorisation of a prime at itself**
(B4 §2.1's proof, at `𝔭`): a prime ideal's factorisation
at itself is `1`. -/
theorem BSD_TAIL4_factorization_self (h𝔭0 : 𝔭 ≠ ⊥) :
    factorization 𝔭 𝔭 = 1 := by
  rw [factorization_eq_count,
    UniqueFactorizationMonoid.normalizedFactors_irreducible
      (UniqueFactorizationMonoid.irreducible_iff_prime.mpr
        (Ideal.prime_of_isPrime h𝔭0 inferInstance)),
    normalize_eq, Multiset.count_singleton_self]

/-- **TAIL-4 §4 — the extension of `𝔭` to an intermediate
field is nonzero:** a nonzero `a ∈ 𝔭` maps to a nonzero
element (§0 injectivity) of the extended ideal. -/
theorem BSD_TAIL4_map_prime_ne_bot (h𝔭0 : 𝔭 ≠ ⊥)
    {F : IntermediateField K L} [NumberField ↥F] :
    𝔭.map (algebraMap (𝓞 K) (𝓞 ↥F)) ≠ ⊥ := by
  obtain ⟨a, ha𝔭, ha0⟩ : ∃ a ∈ 𝔭, a ≠ 0 := by
    by_contra h
    push_neg at h
    exact h𝔭0 ((Submodule.eq_bot_iff _).mpr h)
  intro hmap
  have hmem : algebraMap (𝓞 K) (𝓞 ↥F) a
      ∈ 𝔭.map (algebraMap (𝓞 K) (𝓞 ↥F)) :=
    Ideal.mem_map_of_mem _ ha𝔭
  rw [hmap, Ideal.mem_bot] at hmem
  have h0 : algebraMap (𝓞 K) (𝓞 ↥F) a
      = algebraMap (𝓞 K) (𝓞 ↥F) 0 := by
    rw [hmem, map_zero]
  exact ha0 (BSD_TAIL4_algebraMap_injective h0)

/-- **TAIL-4 §4 — the prime of `𝓞 K` below `𝔓₀F` is
`𝔭`:** comaps compose along the scalar tower
`(𝓞 K) → (𝓞 ↥F) → (𝓞 L)`. -/
theorem BSD_TAIL4_comap_fixedField
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    {σ : L ≃ₐ[K] L}
    [NumberField ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))] :
    (𝔓.comap (algebraMap
        (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
        (𝓞 L))).comap (algebraMap (𝓞 K)
          (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))))
      = 𝔭 := by
  rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq
    (𝓞 K) (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
    (𝓞 L)]
  exact h𝔓𝔭

/-- **TAIL-4 §4 — tower multiplicativity of the
ramification index at the order-`p` step:** `e = p * e'`,
from C2d's factorisation-of-extension at the three
pairs: at `(K, L)` and at `(K, ↥F)` the factorisation of
the extended `𝔭` collapses (factorisation of `𝔭` at
itself is `1`) to the index itself, and at `(↥F, L)` it
splits off TAIL-3 (3b)'s value `p`. -/
theorem BSD_TAIL4_ramificationIdx_tower
    (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    {σ : L ≃ₐ[K] L}
    [NumberField ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))]
    (hσ : σ ∈ BSD_C2_ramificationGroup 𝔓 1)
    (hσord : orderOf σ = ringChar (𝓞 L ⧸ 𝔓)) :
    Ideal.ramificationIdx' 𝔭 𝔓
      = ringChar (𝓞 L ⧸ 𝔓)
        * Ideal.ramificationIdx' 𝔭 (𝔓.comap (algebraMap
              (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
              (𝓞 L))) := by
  classical
  haveI : NumberField ↥(BSD_C2Gen_fixedField
      (Subgroup.zpowers σ)) :=
    { to_charZero := inferInstance,
      to_finiteDimensional := FiniteDimensional.trans ℚ K _ }
  have h𝔓₀F := BSD_TAIL4_comap_ne_bot
    (F := BSD_C2Gen_fixedField (Subgroup.zpowers σ)) h𝔓0
  have hcomap := BSD_TAIL4_comap_fixedField h𝔓𝔭 (σ := σ)
  have hmap := BSD_TAIL4_map_prime_ne_bot h𝔭0
    (F := BSD_C2Gen_fixedField (Subgroup.zpowers σ))
  have step1 : factorization (𝔭.map (algebraMap (𝓞 K) (𝓞 L))) 𝔓
      = Ideal.ramificationIdx' 𝔭 𝔓 := by
    have h := BSD_C2d_factorization_map (K' := K) (L' := L)
      (I := 𝔭) h𝔭0 inferInstance h𝔓0
      (by rw [h𝔓𝔭]; exact h𝔭0)
    rwa [h𝔓𝔭, BSD_TAIL4_factorization_self h𝔭0, mul_one] at h
  have step3 : factorization (𝔭.map (algebraMap (𝓞 K)
        (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))))
        (𝔓.comap (algebraMap
          (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
          (𝓞 L)))
      = Ideal.ramificationIdx' 𝔭 (𝔓.comap (algebraMap
            (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
            (𝓞 L))) := by
    have h := BSD_C2d_factorization_map (K' := K)
      (L' := ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
      (I := 𝔭) h𝔭0 inferInstance h𝔓₀F
      (by rw [hcomap]; exact h𝔭0)
    rwa [hcomap, BSD_TAIL4_factorization_self h𝔭0, mul_one] at h
  have step2 : factorization ((𝔭.map (algebraMap (𝓞 K)
        (𝓞 ↥(BSD_C2Gen_fixedField
          (Subgroup.zpowers σ))))).map
        (algebraMap
          (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
          (𝓞 L))) 𝔓
      = ringChar (𝓞 L ⧸ 𝔓)
        * factorization (𝔭.map (algebraMap (𝓞 K)
            (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))))
            (𝔓.comap (algebraMap
              (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
              (𝓞 L))) := by
    have h := BSD_C2d_factorization_map
      (K' := ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
      (L' := L)
      (I := 𝔭.map (algebraMap (𝓞 K)
        (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))))
      hmap inferInstance h𝔓0 h𝔓₀F
    rwa [BSD_TAIL3_ramificationIdx_fixedField_eq h𝔓0 hσ hσord
      h𝔓₀F] at h
  have hmapmap : (𝔭.map (algebraMap (𝓞 K)
        (𝓞 ↥(BSD_C2Gen_fixedField
          (Subgroup.zpowers σ))))).map
        (algebraMap
          (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
          (𝓞 L))
      = 𝔭.map (algebraMap (𝓞 K) (𝓞 L)) := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq
      (𝓞 K) (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
      (𝓞 L)]
  rw [← step1, ← hmapmap, step2, step3]

/-- **TAIL-4 §4 (4b-ii) — the `s`-arithmetic:** the
factorisation at `𝔓` of the principal ideal generated by
the index `e`, split along `e = p * e'`: the `p`-part
stays at `𝔓`, and the `e'`-part — read through (3c) at
the principal ideal `span {e'}` — contributes `p` times
its factorisation at `𝔓₀F`. -/
theorem BSD_TAIL4_factorization_span_ramificationIdx
    (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    {σ : L ≃ₐ[K] L}
    [NumberField ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))]
    (hσ : σ ∈ BSD_C2_ramificationGroup 𝔓 1)
    (hσord : orderOf σ = ringChar (𝓞 L ⧸ 𝔓)) :
    factorization (Ideal.span {(Ideal.ramificationIdx' 𝔭 𝔓 : 𝓞 L)}) 𝔓
      = factorization (Ideal.span {(ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L)}) 𝔓
          + ringChar (𝓞 L ⧸ 𝔓)
            * factorization (Ideal.span {(Ideal.ramificationIdx' 𝔭 (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L))) : 𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))})
                (𝔓.comap (algebraMap
                  (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
                  (𝓞 L))) := by
  classical
  haveI : NumberField ↥(BSD_C2Gen_fixedField
      (Subgroup.zpowers σ)) :=
    { to_charZero := inferInstance,
      to_finiteDimensional := FiniteDimensional.trans ℚ K _ }
  have h𝔓₀F := BSD_TAIL4_comap_ne_bot
    (F := BSD_C2Gen_fixedField (Subgroup.zpowers σ)) h𝔓0
  have hp : (ringChar (𝓞 L ⧸ 𝔓)).Prime :=
    BSD_TAIL2_residue_char_prime h𝔓0
  have he' : Ideal.ramificationIdx' 𝔭 (𝔓.comap (algebraMap
          (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
          (𝓞 L))) ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero
      (BSD_TAIL4_map_prime_ne_bot h𝔭0) inferInstance
      (Ideal.map_le_iff_le_comap.mpr (by
        rw [BSD_TAIL4_comap_fixedField h𝔓𝔭]))
  have hA : Ideal.span {(ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hp.pos.ne'
  have hB : Ideal.span {algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L) (Ideal.ramificationIdx' 𝔭 (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L))) : 𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    intro h
    have h0 : (Ideal.ramificationIdx' 𝔭 (𝔓.comap (algebraMap
            (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
            (𝓞 L)))
          : 𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
        = 0 :=
      BSD_TAIL4_algebraMap_injective
        (show algebraMap
            (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
            (𝓞 L)
            (Ideal.ramificationIdx' 𝔭 (𝔓.comap (algebraMap
                (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
                (𝓞 L)))
              : 𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
          = algebraMap
              (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
              (𝓞 L) 0 by rw [h, map_zero])
    exact Nat.cast_ne_zero.mpr he' h0
  calc factorization (Ideal.span {(Ideal.ramificationIdx' 𝔭 𝔓 : 𝓞 L)}) 𝔓
      = factorization (Ideal.span {(ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L)}
            * Ideal.span {algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L) (Ideal.ramificationIdx' 𝔭 (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L))) : 𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))}) 𝔓 := by
        rw [BSD_TAIL4_ramificationIdx_tower h𝔭0 h𝔓0 h𝔓𝔭 hσ
          hσord, Nat.cast_mul,
          ← map_natCast (algebraMap
              (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
              (𝓞 L))
            (Ideal.ramificationIdx' 𝔭 (𝔓.comap (algebraMap
                (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
                (𝓞 L)))),
          ← Ideal.span_singleton_mul_span_singleton]
    _ = factorization (Ideal.span {(ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L)}) 𝔓
          + factorization (Ideal.span {algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L) (Ideal.ramificationIdx' 𝔭 (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L))) : 𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))}) 𝔓 := by
        rw [factorization_mul hA hB, Finsupp.add_apply]
    _ = factorization (Ideal.span {(ringChar (𝓞 L ⧸ 𝔓) : 𝓞 L)}) 𝔓
          + ringChar (𝓞 L ⧸ 𝔓)
            * factorization (Ideal.span {(Ideal.ramificationIdx' 𝔭 (𝔓.comap (algebraMap (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))) (𝓞 L))) : 𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))})
                (𝔓.comap (algebraMap
                  (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
                  (𝓞 L))) := by
        rw [BSD_TAIL3_factorization_map_fixedField h𝔓0 h𝔓₀F
          (Ideal.ramificationIdx' 𝔭 (𝔓.comap (algebraMap
              (𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ)))
              (𝓞 L)))
            : 𝓞 ↥(BSD_C2Gen_fixedField (Subgroup.zpowers σ))),
          BSD_TAIL3_ramificationIdx_fixedField_eq h𝔓0 hσ hσord
            h𝔓₀F]

end Towers.BSD
