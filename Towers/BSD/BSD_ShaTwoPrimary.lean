import Towers.BSD.BSD_KolyvaginGrounding

/-!
# C-DEFLEMMA: the 2-primary predicate on `BSD_Sha_Q`, and the powering bridge

Brick C of the finiteness grounding
(SCOPING-FINITENESS-GROUNDING-2026-12-19). VACUOUS until B-ANTECEDENT
supplies the group-form antecedent
`∀ x : ↥BSD_Sha_Q, 2 • x = 0 → x = 0`: no such theorem is proved or
claimed here, and no finiteness claim is made. Finiteness of Ш(E/ℚ)
remains CONDITIONAL until B-ANTECEDENT lands.
-/

namespace Towers.BSD

/-- A 2-primary element of the grounded Sha group: some `2 ^ n` kills it. -/
def BSD_Sha_143_twoPrimary (x : ↥BSD_Sha_Q) : Prop :=
  ∃ n : ℕ, (2 ^ n) • x = 0

/-- The powering bridge, abstractly: in any abelian group, if doubling
kills only `0`, then every 2-primary element is `0` — an element killed
by `2 ^ (k + 1)` halves to one killed by `2 ^ k`, and induction closes. -/
theorem BSD_twoPrimary_bridge {G : Type} [AddCommGroup G]
    (h2 : ∀ x : G, 2 • x = 0 → x = 0) (x : G)
    (hx : ∃ n : ℕ, (2 ^ n) • x = 0) : x = 0 := by
  obtain ⟨n, hn⟩ := hx
  induction n with
  | zero => simpa using hn
  | succ k ih =>
    have h : (2 ^ k) • x = 0 := by
      apply h2
      have h2k : (2 : ℕ) • ((2 ^ k) • x) = (2 ^ (k + 1)) • x := by
        rw [two_nsmul, ← add_nsmul, ← two_mul, ← pow_succ']
      rw [h2k]; exact hn
    exact ih h

/-- The bridge instantiated at `BSD_Sha_Q`, conditional on
B-ANTECEDENT's group-form antecedent. -/
theorem BSD_Sha_143_twoPrimary_eq_zero
    (h2 : ∀ x : ↥BSD_Sha_Q, 2 • x = 0 → x = 0) :
    ∀ x : ↥BSD_Sha_Q, BSD_Sha_143_twoPrimary x → x = 0 :=
  fun x hx => BSD_twoPrimary_bridge h2 x hx

end Towers.BSD
