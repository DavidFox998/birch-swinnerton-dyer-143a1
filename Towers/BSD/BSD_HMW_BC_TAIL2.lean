import Mathlib
import Towers.BSD.BSD_HMW_BC_B4
import Towers.BSD.BSD_HMW_BC_C2d
import Towers.BSD.BSD_HMW_BC_TAIL1

/-!
# BSD_HMW_BC_TAIL2 — (TAIL) sub-programme, brick TAIL-2 of 5:
# `G₁` is a `p`-group, with an order-`p` element

Fired by David's word 2026-12-16 12:50 PST. Contents are
exactly the frozen TAIL-2 deliverable of
`TAIL-SCOPING-2026-12-16.md` §2: writing
`p := ringChar (𝓞 L ⧸ 𝔓)`,

* `∃ a : ℕ, Nat.card ↥(BSD_C2_ramificationGroup 𝔓 1) = p ^ a`;
* if `BSD_C2_ramificationGroup 𝔓 1 ≠ ⊥` then there is
  `σ ∈ BSD_C2_ramificationGroup 𝔓 1` with `orderOf σ = p`
  (σ read in `L ≃ₐ[K] L` via the subgroup's coercion).

Proof. The residue characteristic `p` is prime (§1, the
L2 pattern: the residue ring at a nonzero prime of a
number ring is finite). For every `i ≥ 1`, Serre's higher
quotient injection (L8),
`G_i ⧸ G_{i+1} ↪ Multiplicative (𝓞 L ⧸ 𝔓)`, lands in a
group of exponent `p` (the additive group of a
characteristic-`p` ring is killed by `p`), so every class
in `G_i ⧸ G_{i+1}` has `p`-th power `1` (§2). Iterating
along the filtration (§3): `x ∈ G₁` gives
`x ^ (p ^ i) ∈ G_{i+1}` for all `i`; at the step `N` with
`G_N = ⊥` (L5), `x ^ (p ^ N) = 1`, so `orderOf x ∣ p ^ N`
and `orderOf x` is a power of `p` — `G₁` is a `p`-group,
and `IsPGroup.iff_card` gives the cardinal form (§4).
The order-`p` element is Cauchy's theorem at the pin
(`exists_prime_orderOf_dvd_card`) once `p ∣ |G₁|`, which
the cardinal form gives as soon as `G₁ ≠ ⊥` (§5). (L7)'s
cardinal for `G₀` is not needed: the filtration steps
themselves carry the count.

PIN: build-head tree, Lean / Mathlib **v4.12.0**.

## Caveats carried forward (printed, not absorbed)

* The instance-binder caveat from L1/T4/B4 stands: L3
  still owes the A3-basis localised algebra package.
  This module does not consume it: it works over the
  pair `(K, L)` itself, and no localised algebra package
  is needed.
* Budget `set_option` lines: disclosed at their sites if
  any are needed (T2 precedent); they raise only
  elaboration budgets, no statement is altered. None are
  used in this module.

No (TAIL)-level or (c)-level claim is made: this is
brick 2 of 5 of the (TAIL) sub-programme. TAIL-3 waits
for David's separate word.
PORT NOTE (Route 1 S9, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim.
Repairs: none — the file compiles at the new pin as extracted.
Original header above carried verbatim.
-/

open scoped NumberField nonZeroDivisors Pointwise Classical

namespace Towers.BSD

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L] [IsGalois K L]
variable {𝔭 : Ideal (𝓞 K)} [𝔭.IsMaximal] {𝔓 : Ideal (𝓞 L)} [𝔓.IsPrime]

/-- **TAIL-2 §1 — the residue characteristic is prime.**
`ringChar (𝓞 L ⧸ 𝔓)` is prime for a nonzero prime `𝔓` of
a number ring: the residue ring is finite (its absolute
norm is nonzero), hence a nontrivial finite ring, and
`CharP.char_is_prime` applies (the L2 pattern). -/
theorem BSD_TAIL2_residue_char_prime (h𝔓0 : 𝔓 ≠ ⊥) :
    (ringChar (𝓞 L ⧸ 𝔓)).Prime := by
  have hfin : Finite (𝓞 L ⧸ 𝔓) := by
    have hnorm : Ideal.absNorm 𝔓 ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact h𝔓0
    exact (Ideal.absNorm_ne_zero_iff 𝔓).mp hnorm
  haveI := hfin
  haveI := Fintype.ofFinite (𝓞 L ⧸ 𝔓)
  have h10 : (1 : 𝓞 L ⧸ 𝔓) ≠ 0 := by
    intro h01
    have h1 : (Ideal.Quotient.mk 𝔓) (1 : 𝓞 L) = 0 := h01
    rw [Ideal.Quotient.eq_zero_iff_mem] at h1
    exact (inferInstance : 𝔓.IsPrime).ne_top
      (Ideal.eq_top_of_isUnit_mem 𝔓 h1 isUnit_one)
  haveI : Nontrivial (𝓞 L ⧸ 𝔓) := ⟨⟨1, 0, h10⟩⟩
  exact CharP.char_is_prime (𝓞 L ⧸ 𝔓) _

/-- **TAIL-2 §2 — every higher Serre quotient has
exponent `p`.** For `i ≥ 1` and `y : G_i`, the class of
`y` in `G_i ⧸ G_{i+1}` raised to `p = ringChar (𝓞 L ⧸ 𝔓)`
is `1`: the class maps under (L8)'s injective
`BSD_C2d_serreQuotientHigherMul` to
`Multiplicative (𝓞 L ⧸ 𝔓)`, whose elements satisfy
`z ^ p = 1` because `p • z.toAdd = 0` in characteristic
`p`. -/
theorem BSD_TAIL2_quotient_pow_eq_one [𝔓.IsMaximal] (h𝔓0 : 𝔓 ≠ ⊥) {π : 𝓞 L}
    (hπ : factorization (Ideal.span {π}) 𝔓 = 1) {i : ℕ} (hi : 1 ≤ i)
    (y : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 i)) :
    (QuotientGroup.mk'
      ((BSD_C2_ramificationGroup (K := K) 𝔓 (i + 1)).subgroupOf
        (BSD_C2_ramificationGroup (K := K) 𝔓 i)) y)
      ^ (ringChar (𝓞 L ⧸ 𝔓)) = 1 := by
  haveI : CharP (𝓞 L ⧸ 𝔓) (ringChar (𝓞 L ⧸ 𝔓)) := ringChar.charP _
  have hinj := BSD_C2d_serreQuotientHigherMul_injective
    (K := K) h𝔓0 hπ i hi
  apply hinj
  rw [map_pow, map_one]
  set z := Multiplicative.toAdd
    (BSD_C2d_serreQuotientHigherMul (K := K) h𝔓0 hπ i hi
      (QuotientGroup.mk'
        ((BSD_C2_ramificationGroup (K := K) 𝔓 (i + 1)).subgroupOf
          (BSD_C2_ramificationGroup (K := K) 𝔓 i)) y))
  have h2 : BSD_C2d_serreQuotientHigherMul (K := K) h𝔓0 hπ i hi
        (QuotientGroup.mk'
          ((BSD_C2_ramificationGroup (K := K) 𝔓 (i + 1)).subgroupOf
            (BSD_C2_ramificationGroup (K := K) 𝔓 i)) y)
      = Multiplicative.ofAdd z := (ofAdd_toAdd _).symm
  rw [h2, ← ofAdd_nsmul]
  have h3 : (ringChar (𝓞 L ⧸ 𝔓)) • z = 0 := by
    rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  rw [h3, ofAdd_zero]

/-- **TAIL-2 §3 — iteration along the filtration.** If
`x ∈ G₁` then `x ^ (p ^ i) ∈ G_{i+1}` for every `i`,
where `p = ringChar (𝓞 L ⧸ 𝔓)`: at each step, §2 applied
to the element `x ^ (p ^ i) ∈ G_{i+1}` (note `i + 1 ≥ 1`)
puts its `p`-th power, which is `x ^ (p ^ (i + 1))`, in
`G_{i+2}`. -/
theorem BSD_TAIL2_pow_mem [𝔓.IsMaximal] (h𝔓0 : 𝔓 ≠ ⊥) {π : 𝓞 L}
    (hπ : factorization (Ideal.span {π}) 𝔓 = 1)
    {x : L ≃ₐ[K] L} (hx : x ∈ BSD_C2_ramificationGroup (K := K) 𝔓 1) :
    ∀ i : ℕ, x ^ ((ringChar (𝓞 L ⧸ 𝔓)) ^ i)
      ∈ BSD_C2_ramificationGroup (K := K) 𝔓 (i + 1) := by
  intro i
  induction i with
  | zero =>
    simpa using hx
  | succ i ih =>
    -- The element `y = x ^ (p ^ i)` of `G_{i+1}`; §2 at level `i + 1`.
    set y : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 (i + 1)) :=
      ⟨x ^ ((ringChar (𝓞 L ⧸ 𝔓)) ^ i), ih⟩
    have hclass := BSD_TAIL2_quotient_pow_eq_one (K := K) h𝔓0 hπ
      (show 1 ≤ i + 1 by omega) y
    rw [← map_pow] at hclass
    have hmem : y ^ (ringChar (𝓞 L ⧸ 𝔓))
        ∈ (BSD_C2_ramificationGroup (K := K) 𝔓 (i + 1 + 1)).subgroupOf
          (BSD_C2_ramificationGroup (K := K) 𝔓 (i + 1)) :=
      (QuotientGroup.eq_one_iff _).mp hclass
    have hmem2 : ((y ^ (ringChar (𝓞 L ⧸ 𝔓)) :
        ↥(BSD_C2_ramificationGroup (K := K) 𝔓 (i + 1))) : L ≃ₐ[K] L)
        ∈ BSD_C2_ramificationGroup (K := K) 𝔓 (i + 1 + 1) :=
      Subgroup.mem_subgroupOf.mp hmem
    have hval : ((y ^ (ringChar (𝓞 L ⧸ 𝔓)) :
        ↥(BSD_C2_ramificationGroup (K := K) 𝔓 (i + 1))) : L ≃ₐ[K] L)
        = x ^ ((ringChar (𝓞 L ⧸ 𝔓)) ^ (i + 1)) := by
      show (x ^ ((ringChar (𝓞 L ⧸ 𝔓)) ^ i)) ^ (ringChar (𝓞 L ⧸ 𝔓))
        = x ^ ((ringChar (𝓞 L ⧸ 𝔓)) ^ (i + 1))
      rw [pow_succ, pow_mul]
    rw [hval] at hmem2
    exact hmem2

/-- **TAIL-2 §4 — `G₁` is a `p`-group**, for
`p = ringChar (𝓞 L ⧸ 𝔓)`: every element's order divides
`p ^ N` (with `G_N = ⊥` from (L5), via §3 and
antitonicity), hence is a power of `p`. -/
theorem BSD_TAIL2_isPGroup (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) :
    IsPGroup (ringChar (𝓞 L ⧸ 𝔓))
      ↥(BSD_C2_ramificationGroup (K := K) 𝔓 1) := by
  have hp : (ringChar (𝓞 L ⧸ 𝔓)).Prime :=
    BSD_TAIL2_residue_char_prime h𝔓0
  haveI : Fact (ringChar (𝓞 L ⧸ 𝔓)).Prime := ⟨hp⟩
  have hmemP : 𝔓 ∈ BSD_T1_primesAbove 𝔭 :=
    (BSD_T1_mem_primesAbove (𝔭 := 𝔭) (𝔓 := 𝔓) inferInstance h𝔭0).mpr
      ⟨inferInstance, h𝔓0, h𝔓𝔭⟩
  haveI : 𝔓.IsMaximal :=
    BSD_T1_isMaximal_of_mem_primesAbove (𝔭 := 𝔭) inferInstance h𝔭0 hmemP
  obtain ⟨π, -, hπ⟩ := BSD_B4_exists_uniformiser (𝔓 := 𝔓) inferInstance h𝔓0
  obtain ⟨N, hN⟩ := BSD_C2_exists_ramificationGroup_eq_bot (K := K) 𝔓 h𝔓0
  rw [IsPGroup.iff_orderOf]
  intro g
  have hmem : (g : L ≃ₐ[K] L) ^ ((ringChar (𝓞 L ⧸ 𝔓)) ^ N)
      ∈ BSD_C2_ramificationGroup (K := K) 𝔓 (N + 1) :=
    BSD_TAIL2_pow_mem (K := K) h𝔓0 hπ g.2 N
  have hle : BSD_C2_ramificationGroup (K := K) 𝔓 (N + 1)
      ≤ BSD_C2_ramificationGroup (K := K) 𝔓 N :=
    BSD_C2_ramificationGroup_antitone 𝔓 (Nat.le_succ N)
  have h1 : (g : L ≃ₐ[K] L) ^ ((ringChar (𝓞 L ⧸ 𝔓)) ^ N) = 1 := by
    have h2 := hle hmem
    rw [hN] at h2
    exact h2
  have hdvd : orderOf g ∣ (ringChar (𝓞 L ⧸ 𝔓)) ^ N := by
    rw [orderOf_dvd_iff_pow_eq_one]
    apply Subtype.ext
    show ((g ^ ((ringChar (𝓞 L ⧸ 𝔓)) ^ N) :
        ↥(BSD_C2_ramificationGroup (K := K) 𝔓 1)) : L ≃ₐ[K] L)
      = ((1 : ↥(BSD_C2_ramificationGroup (K := K) 𝔓 1)) : L ≃ₐ[K] L)
    rw [Subgroup.coe_pow, Subgroup.coe_one]
    exact h1
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  exact ⟨k, hk⟩

/-- **TAIL-2, first frozen deliverable — the cardinal
form.** `∃ a : ℕ, Nat.card ↥(BSD_C2_ramificationGroup 𝔓 1)
= p ^ a` for `p = ringChar (𝓞 L ⧸ 𝔓)`, from §4 by
`IsPGroup.iff_card`. -/
theorem BSD_TAIL2_card_eq_pow (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) :
    ∃ a : ℕ, Nat.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 1)
      = (ringChar (𝓞 L ⧸ 𝔓)) ^ a := by
  have hp : (ringChar (𝓞 L ⧸ 𝔓)).Prime :=
    BSD_TAIL2_residue_char_prime h𝔓0
  haveI : Fact (ringChar (𝓞 L ⧸ 𝔓)).Prime := ⟨hp⟩
  exact IsPGroup.iff_card.mp
    (BSD_TAIL2_isPGroup (K := K) h𝔭0 h𝔓0 h𝔓𝔭)

/-- **TAIL-2, second frozen deliverable — an element of
order exactly `p`.** If `G₁ ≠ ⊥`, its cardinal is
`p ^ a` with `a ≥ 1` (§4's cardinal form), so `p ∣ |G₁|`
and Cauchy's theorem at the pin
(`exists_prime_orderOf_dvd_card`) supplies the element;
its order in the ambient group agrees with its order in
the subgroup by injectivity of the subtype map. -/
theorem BSD_TAIL2_exists_orderOf_eq (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    (hG1 : BSD_C2_ramificationGroup (K := K) 𝔓 1 ≠ ⊥) :
    ∃ σ ∈ BSD_C2_ramificationGroup (K := K) 𝔓 1,
      orderOf σ = ringChar (𝓞 L ⧸ 𝔓) := by
  have hp : (ringChar (𝓞 L ⧸ 𝔓)).Prime :=
    BSD_TAIL2_residue_char_prime h𝔓0
  haveI : Fact (ringChar (𝓞 L ⧸ 𝔓)).Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := BSD_TAIL2_card_eq_pow (K := K) h𝔭0 h𝔓0 h𝔓𝔭
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [pow_zero] at ha
    exact hG1 (Subgroup.eq_bot_of_card_eq _ ha)
  haveI : Fintype ↥(BSD_C2_ramificationGroup (K := K) 𝔓 1) :=
    Fintype.ofFinite _
  have hdvd : ringChar (𝓞 L ⧸ 𝔓)
      ∣ Fintype.card ↥(BSD_C2_ramificationGroup (K := K) 𝔓 1) := by
    rw [← Nat.card_eq_fintype_card, ha]
    exact dvd_pow_self _ ha0
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card
    (ringChar (𝓞 L ⧸ 𝔓)) hdvd
  refine ⟨(σ : L ≃ₐ[K] L), σ.2, ?_⟩
  have hinj := orderOf_injective
    (BSD_C2_ramificationGroup (K := K) 𝔓 1).subtype
    (fun a b h => Subtype.ext h) σ
  rw [hσ] at hinj
  show orderOf ((BSD_C2_ramificationGroup (K := K) 𝔓 1).subtype σ)
    = ringChar (𝓞 L ⧸ 𝔓)
  exact hinj

end Towers.BSD
