import Mathlib
import Towers.BSD.BSD_HMW_BC_C2c

/-!
# BSD_HMW_BC_TAIL1 — (TAIL) sub-programme, brick TAIL-1 of 5:
# the operator estimate

Fired by David's word 2026-12-16 12:43 PST. Contents are
exactly the frozen TAIL-1 deliverable of
`TAIL-SCOPING-2026-12-16.md` §2: for
`σ ∈ BSD_C2_ramificationGroup 𝔓 i`, every `j : ℕ` and every
`x ∈ 𝔓 ^ j`,

    `BSD_C2_restrictRingEquiv σ x - x ∈ 𝔓 ^ (j + i)`.

At `j = 0` this is one weaker than (D4)'s `𝔓 ^ (i + 1)`
congruence; it is the iteration form the jump estimate
(TAIL-3) consumes: `(σ - 1)^p π ∈ 𝔓 ^ (1 + p * i)` for
`σ ∈ Gᵢ`.

Proof: induction on `j`. The step reads `𝔓 ^ (j + 1)` as
`𝔓 ^ j • 𝔓` (ideal multiplication at this pin is submodule
smul) and applies `Ideal.smul_induction_on`; on a product
`r * n` the two-term identity

    `σ(r * n) - r * n = (σ r - r) * σ n + r * (σ n - n)`

closes by the induction hypothesis on `r`, by (D4) on `n`,
and by `σ n ∈ 𝔓` (from (D4) at `n` and `𝔓 ^ (i + 1) ≤ 𝔓`).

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
brick 1 of 5 of the (TAIL) sub-programme. TAIL-2 waits
for David's separate word.
PORT NOTE (Route 1 S8, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim.
Repairs: none — the file compiles at the new pin as extracted.
Original header above carried verbatim.
-/

open scoped NumberField nonZeroDivisors Pointwise Classical

namespace Towers.BSD

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L] [IsGalois K L]
variable {𝔭 : Ideal (𝓞 K)} [𝔭.IsMaximal] {𝔓 : Ideal (𝓞 L)} [𝔓.IsPrime]

/-- **TAIL-1 — the operator estimate.** For
`σ ∈ BSD_C2_ramificationGroup 𝔓 i`, every `j : ℕ` and
every `x ∈ 𝔓 ^ j`:
`BSD_C2_restrictRingEquiv σ x - x ∈ 𝔓 ^ (j + i)`.
Frozen in `TAIL-SCOPING-2026-12-16.md` §2, in the
sub-programme's common context. -/
theorem BSD_TAIL1_operator_estimate (h𝔭0 : 𝔭 ≠ ⊥) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓𝔭 : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    (σ : L ≃ₐ[K] L) {i : ℕ} (hσ : σ ∈ BSD_C2_ramificationGroup 𝔓 i)
    (j : ℕ) (x : 𝓞 L) (hx : x ∈ 𝔓 ^ j) :
    BSD_C2_restrictRingEquiv σ x - x ∈ 𝔓 ^ (j + i) := by
  have hD4 : ∀ y : 𝓞 L, BSD_C2_restrictRingEquiv σ y - y ∈ 𝔓 ^ (i + 1) :=
    (BSD_C2_mem_ramificationGroup σ 𝔓 i).mp hσ
  have key : ∀ (j : ℕ) (x : 𝓞 L), x ∈ 𝔓 ^ j →
      BSD_C2_restrictRingEquiv σ x - x ∈ 𝔓 ^ (j + i) := by
    intro j
    induction j with
    | zero =>
      intro x _
      have h := hD4 x
      have hle : 𝔓 ^ (i + 1) ≤ 𝔓 ^ i :=
        Ideal.pow_le_pow_right (Nat.le_succ i)
      simpa using hle h
    | succ j ih =>
      intro x hx
      rw [pow_succ] at hx
      refine Submodule.smul_induction_on
        (p := fun y => BSD_C2_restrictRingEquiv σ y - y ∈ 𝔓 ^ (j + 1 + i))
        hx ?_ ?_
      · intro r hr n hn
        rw [smul_eq_mul]
        have hσn : BSD_C2_restrictRingEquiv σ n ∈ 𝔓 := by
          have h1 : BSD_C2_restrictRingEquiv σ n - n ∈ 𝔓 := by
            have hle : 𝔓 ^ (i + 1) ≤ 𝔓 ^ 1 :=
              Ideal.pow_le_pow_right (by omega)
            have := hle (hD4 n)
            rwa [pow_one] at this
          have h2 : BSD_C2_restrictRingEquiv σ n
              = (BSD_C2_restrictRingEquiv σ n - n) + n := (sub_add_cancel _ _).symm
          rw [h2]
          exact add_mem h1 hn
        have hterm1 : (BSD_C2_restrictRingEquiv σ r - r)
            * BSD_C2_restrictRingEquiv σ n ∈ 𝔓 ^ (j + 1 + i) := by
          have hmem : (BSD_C2_restrictRingEquiv σ r - r)
              * BSD_C2_restrictRingEquiv σ n ∈ 𝔓 ^ (j + i) * 𝔓 :=
            Ideal.mul_mem_mul (ih r hr) hσn
          rwa [← pow_succ, show j + i + 1 = j + 1 + i by omega] at hmem
        have hterm2 : r * (BSD_C2_restrictRingEquiv σ n - n)
            ∈ 𝔓 ^ (j + 1 + i) := by
          have hmem : r * (BSD_C2_restrictRingEquiv σ n - n)
              ∈ 𝔓 ^ j * 𝔓 ^ (i + 1) :=
            Ideal.mul_mem_mul hr (hD4 n)
          rwa [← pow_add, show j + (i + 1) = j + 1 + i by omega] at hmem
        have hid : BSD_C2_restrictRingEquiv σ (r * n) - r * n
            = (BSD_C2_restrictRingEquiv σ r - r)
              * BSD_C2_restrictRingEquiv σ n
              + r * (BSD_C2_restrictRingEquiv σ n - n) := by
          rw [map_mul]
          ring
        rw [hid]
        exact add_mem hterm1 hterm2
      · intro a b ha hb
        have hid : BSD_C2_restrictRingEquiv σ (a + b) - (a + b)
            = (BSD_C2_restrictRingEquiv σ a - a)
              + (BSD_C2_restrictRingEquiv σ b - b) := by
          rw [map_add]
          ring
        rw [hid]
        exact add_mem ha hb
  exact key j x hx

end Towers.BSD
