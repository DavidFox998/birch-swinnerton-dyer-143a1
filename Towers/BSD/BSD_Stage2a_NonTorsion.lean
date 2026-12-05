/-
# Stage 2a, second certificate: `y_K` is not torsion in `E(K)`.

The `y_K ≠ torsion` link of the Stage 2a gate-8 chain, proved
in-Lean from the Stage 1 certificates plus the Stage 2a
`3`-torsion certificate — no citation anywhere in the argument.

Suppose `n • y_K = 0` for some `n ≥ 1`, and let `n₀` be the least
such positive integer (the order of `y_K`).

* If `2 ∣ n₀`, then `T = (n₀/2) • y_K` satisfies `2 • T = 0`, so
  `T = 0` by Stage 1's `E2_trivial` — contradicting the minimality
  of `n₀`, since `0 < n₀/2 < n₀`.
* If `3 ∣ n₀`, then `T = (n₀/3) • y_K` satisfies `3 • T = 0`, so
  `T = 0` by Stage 2a's `E3_trivial` — same contradiction.
* Otherwise `gcd(3, n₀) = 1`, so Bézout over `ℤ` gives
  `3A + n₀B = 1`, hence `y_K = 3 • (A • y_K) + B • (n₀ • y_K)
  = 3 • (A • y_K)`: that is, `y_K ∈ 3E(K)` — contradicting
  Stage 1's `K6`.

So no positive period exists: `y_K` has infinite order.  This is
exactly the non-torsion input that the Néron–Tate positivity
step of the height chain consumes (the direction
`ĥ(P) = 0 ⟹ P` torsion is *not* asserted here — it belongs to
the height theory itself; see the Stage 2a report for the named
status of that link).

No `native_decide`, no axioms beyond the classical trio.
-/

import Mathlib
import Towers.BSD.BSD_Stage1_K6
import Towers.BSD.BSD_Stage1_Halving
import Towers.BSD.BSD_Stage2a_E3

namespace Towers.BSD

/-- **y_K has infinite order in E(K)**: no positive multiple of
`y_K = (2, 0)` vanishes.  Proved from `E2_trivial` (Stage 1),
`E3_trivial` (Stage 2a) and `K6` (Stage 1) by the least-period
argument in the file header. -/
theorem yK_not_torsion : ∀ n : ℕ, n • yK = 0 → n = 0 := by
  intro n hn
  by_contra hn0
  have hex : ∃ m : ℕ, 0 < m ∧ m • yK = 0 := ⟨n, Nat.pos_of_ne_zero hn0, hn⟩
  obtain ⟨n₀, hn₀mem, hn₀min⟩ :
      ∃ n₀ : ℕ, (0 < n₀ ∧ n₀ • yK = 0)
        ∧ ∀ m : ℕ, 0 < m → m • yK = 0 → n₀ ≤ m := by
    classical
    exact ⟨Nat.find hex, Nat.find_spec hex,
      fun m hm0 hm => Nat.find_min' hex ⟨hm0, hm⟩⟩
  obtain ⟨hn₀pos, hn₀per⟩ := hn₀mem
  have hlt : ∀ d : ℕ, 0 < d → d < n₀ → d • yK ≠ 0 := by
    intro d hd0 hdlt hd
    exact absurd (hn₀min d hd0 hd) (not_le_of_gt hdlt)
  by_cases h2 : 2 ∣ n₀
  · obtain ⟨k, hk⟩ := h2
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h, mul_zero] at hk; omega
      · exact h
    have hklt : k < n₀ := by rw [hk]; omega
    have h2T : (2 : ℕ) • (k • yK) = 0 := by
      rw [← mul_nsmul, mul_comm k 2, ← hk]; exact hn₀per
    exact hlt k hk0 hklt (E2_trivial (k • yK) h2T)
  by_cases h3 : 3 ∣ n₀
  · obtain ⟨k, hk⟩ := h3
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h, mul_zero] at hk; omega
      · exact h
    have hklt : k < n₀ := by rw [hk]; omega
    have h3T : (3 : ℕ) • (k • yK) = 0 := by
      rw [← mul_nsmul, mul_comm k 3, ← hk]; exact hn₀per
    exact hlt k hk0 hklt (E3_trivial (k • yK) h3T)
  -- Bézout case: `gcd(3, n₀) = 1`, so `y_K ∈ 3E(K)`, against `K6`.
  have hcop : Nat.Coprime 3 n₀ :=
    (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 3)).mpr h3
  obtain ⟨A, B, hBez⟩ :
      ∃ A B : ℤ, ((3 : ℕ) : ℤ) * A + ((n₀ : ℕ) : ℤ) * B = 1 := by
    refine ⟨Int.gcdA 3 n₀, Int.gcdB 3 n₀, ?_⟩
    have hgcd : Int.gcd (3 : ℤ) ((n₀ : ℕ) : ℤ) = 1 := by
      show Int.gcd ((3 : ℕ) : ℤ) ((n₀ : ℕ) : ℤ) = 1
      rw [Int.gcd_natCast_natCast]
      exact hcop
    have h := Int.gcd_eq_gcd_ab (x := 3) (y := ((n₀ : ℕ) : ℤ))
    rw [hgcd] at h
    simpa using h.symm
  have hQ : ∃ Q : E143KPoints, (3 : ℕ) • Q = yK := by
    refine ⟨A • yK, ?_⟩
    have h1 : (((3 : ℕ) : ℤ) * A + ((n₀ : ℕ) : ℤ) * B) • yK = yK := by
      rw [hBez]
      exact one_zsmul yK
    have hdistrib : (((3 : ℕ) : ℤ) * A + ((n₀ : ℕ) : ℤ) * B) • yK
        = (((3 : ℕ) : ℤ) * A) • yK + (((n₀ : ℕ) : ℤ) * B) • yK :=
      add_zsmul yK _ _
    rw [hdistrib] at h1
    -- The vanishing `b • 0 = 0` for the point group, proved by
    -- integer induction (the generic `smul_zero`/`zsmul_zero`
    -- lemmas do not rewrite-match this type's native `zsmul`
    -- instance and `OfNat` zero; this route uses only `zsmul`-
    -- native lemmas).
    have zsmul_zero_point : ∀ b : ℤ, b • (0 : E143KPoints) = 0 := by
      intro b
      induction b using Int.induction_on with
      | zero => exact zero_zsmul _
      | succ b ih =>
          rw [add_zsmul, ih, one_zsmul]
          exact add_zero (0 : E143KPoints)
      | pred b ih =>
          rw [sub_zsmul, ih, one_zsmul]
          exact add_zero (0 : E143KPoints)
    have hB : (((n₀ : ℕ) : ℤ) * B) • yK = 0 := by
      have h := mul_zsmul yK B (((n₀ : ℕ) : ℤ))
      rw [natCast_zsmul, hn₀per] at h
      have hcomm : (((n₀ : ℕ) : ℤ) * B) • yK
          = (B * ((n₀ : ℕ) : ℤ)) • yK := by
        rw [mul_comm]
      rw [hcomm, h]
      exact zsmul_zero_point B
    have h2 : (((3 : ℕ) : ℤ) * A) • yK = (3 : ℕ) • (A • yK) := by
      have h := mul_zsmul yK (((3 : ℕ) : ℤ)) A
      rwa [natCast_zsmul] at h
    rw [hB] at h1
    have hX : (((3 : ℕ) : ℤ) * A) • yK = yK := by
      have hz := add_zero ((((3 : ℕ) : ℤ) * A) • yK)
      exact hz.symm.trans h1
    rw [h2] at hX
    exact hX
  exact K6 hQ

/-- The same fact in `addOrderOf` vocabulary: `addOrderOf yK = 0`,
i.e. `y_K` is not of finite additive order. -/
theorem yK_addOrderOf : addOrderOf yK = 0 := by
  by_contra hd
  have hdvd : addOrderOf yK ∣ addOrderOf yK := dvd_refl _
  rw [addOrderOf_dvd_iff_nsmul_eq_zero] at hdvd
  exact hd (yK_not_torsion _ hdvd)

end Towers.BSD
