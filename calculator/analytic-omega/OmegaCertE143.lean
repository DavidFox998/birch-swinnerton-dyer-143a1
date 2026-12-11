import Mathlib

set_option maxRecDepth 16384

/-!
# OmegaCertE143 — Real period of 143a1, Layer 4 completion certificate

Computes a certified rational interval for the real period Ω of the
elliptic curve 143a1, [0, -1, 1, -1, -2], completing the Analytic
layer (Layer 4) of the BSD calculator suite: Stage 2 produced the
L'(E,1) interval but never computed Ω, although the spec's PASS
criterion named it.

## Claim type: COMPUTED (certified interval), identification cited.

Certified in Lean (classical trio only — no `native_decide`):
* the exact rational short-form change (u = 1): the map
  (x, y) ↦ (x - 1/3, y + 1/2) sends y² + y = x³ - x² - x - 2 to
  Y² = X³ - (4/3)X - 233/108, and 2y + a₁x + a₃ = 2y + 1 = 2Y, so the
  invariant differential dx/(2y + a₁x + a₃) equals dX/(2Y) exactly;
* Δ = -1859 = -(11 · 13²) for the model;
* root isolation: the short-form cubic F has a unique real root e,
  bracketed in a rational interval of width 10⁻⁴³ (IVT plus the
  factorisation F = (X - e)(X² + eX + e² - 4/3), whose quadratic
  factor has no real root since 3e²/4 - 4/3 > 0) — one real
  component;
* rational interval traps, by exact rational arithmetic, for
  q = √F'(e), p = 3e/2, m = (q - p)/(2q), r = √q;
* the AGM iteration for M = AGM(1, √(1 - m)): the real iteration is
  trapped between explicit rational interval sequences (eight steps,
  trap width below 10⁻⁴²);
* π, trapped by the tan half-angle iteration (66 steps, final width
  below 10⁻³⁹): π ∈ (2⁶⁸ sin θ, 2⁶⁸ tan θ) for θ = π/2⁶⁸ by
  `Real.sin_lt` and `Real.lt_tan`, the iterates trapped by exact
  rational arithmetic;
* assembly: the value π/(M·r) trapped in an interval of width
  below 10⁻³⁷.

Cited, not proved (the layer's analytic identification, in the same
typing as Stage 1's Nagell–Lutz citation and E1 Rung 1's Stieltjes
citation): for a one-component curve whose short-form cubic has
real root e and complex pair α ± iβ,
  Ω = 2K(k)/√q,  k² = m = (q - p)/(2q),  p = e - α = 3e/2,
  q² = (e - α)² + β² = F'(e),
and K(k) = π/(2·AGM(1, √(1 - k²)))  (DLMF §19.8, §19.12).
The Lean theorems below are statements about the expression
`Real.pi / (agmLimit * rReal)` built from the certified quantities;
the citation above is what identifies that expression with the
period integral.

Cross-checks (never inputs): the Python prototype's three methods
(quadrature, elliptic-K closed form, AGM) agree to ~10⁻⁴¹ and
contain the published LMFDB value Ω ≈ 1.9699231645720704030216848381
inside its rounding — see `omega-gate-transcript.txt` in this
directory.

No blocked inputs are used: this file does not consume the Branch 1
hGate1 (∀p Hasse) hypothesis and does not use `a_prime_pow` at bad
primes. Sha remains UNMEASURED — it is the residual, and its
blocking reason is "R missing" until Stage 3 (heights) lands.
-/

namespace OmegaCert

open Real

/-- If `y² ≤ x` and `y ≥ 0` then `y ≤ √x`. -/
theorem le_sqrt_of_sq_le {x y : ℝ} (hy : 0 ≤ y) (h : y ^ 2 ≤ x) : y ≤ Real.sqrt x :=
  (Real.le_sqrt hy (le_trans (sq_nonneg y) h)).mpr h

/-- If `x ≤ y²` and `y ≥ 0` then `√x ≤ y`. -/
theorem sqrt_le_of_le_sq {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y ^ 2) : Real.sqrt x ≤ y := by
  calc Real.sqrt x ≤ Real.sqrt (y ^ 2) := Real.sqrt_le_sqrt h
  _ = y := Real.sqrt_sq hy

section ShortForm

/-- The short-form change of variables is an exact polynomial
identity: with X = x - 1/3 and Y = y + 1/2, the two curve equations
differ by this identity, hence define the same curve. -/
theorem short_form_identity (x y : ℚ) :
    (y + 1 / 2) ^ 2 - ((x - 1 / 3) ^ 3 - (4 / 3) * (x - 1 / 3) - 233 / 108)
      = (y ^ 2 + y) - (x ^ 3 - x ^ 2 - x - 2) := by ring

theorem short_form_iff (x y : ℚ) :
    (y + 1 / 2) ^ 2 = (x - 1 / 3) ^ 3 - (4 / 3) * (x - 1 / 3) - 233 / 108
      ↔ y ^ 2 + y = x ^ 3 - x ^ 2 - x - 2 := by
  have h := short_form_identity x y
  constructor <;> intro hh <;> linarith

/-- The invariant differential is preserved exactly (u = 1):
2y + a₁x + a₃ = 2y + 1 = 2Y for Y = y + 1/2, and dX = dx since
X = x - 1/3. -/
theorem differential_preserved (y : ℚ) : 2 * y + 1 = 2 * (y + 1 / 2) := by ring

/-- c₄, c₆ of the model and the resulting short-form coefficients. -/
theorem c_vals : (-4 : ℚ) ^ 2 - 24 * (-2) = 64
    ∧ -(-4 : ℚ) ^ 3 + 36 * (-4) * (-2) - 216 * (-7) = 1864
    ∧ (-64 : ℚ) / 48 = -4 / 3 ∧ (-1864 : ℚ) / 864 = -233 / 108 := by norm_num

/-- Δ of the model, from the b-invariants b₂=-4, b₄=-2, b₆=-7,
b₈=6. -/
theorem disc_val :
    -((-4 : ℚ) ^ 2 * 6) - 8 * (-2) ^ 3 - 27 * (-7) ^ 2 + 9 * (-4) * (-2) * (-7)
      = -1859 := by norm_num

theorem disc_factored : (-1859 : ℚ) = -(11 * 13 ^ 2) := by norm_num

end ShortForm

section Root

/-- The short-form cubic over ℝ: F(X) = X³ - (4/3)X - 233/108. -/
noncomputable def F : ℝ → ℝ := fun x => x ^ 3 - (4 / 3) * x - 233 / 108

/-- Rational bracket for the unique real root, width 10⁻⁴³. -/
def eLo : ℚ := 16299990569658235945134489207950579534039593 / 10000000000000000000000000000000000000000000

def eHi : ℚ := eLo + 1 / 10 ^ 43

theorem eLo_pos : (0 : ℝ) < (eLo : ℝ) := by
  have h : (0 : ℚ) < eLo := by norm_num [eLo, eHi]
  exact_mod_cast h

theorem F_eLo_neg : F (eLo : ℝ) < 0 := by
  have h : (eLo ^ 3 - (4 / 3) * eLo - 233 / 108 : ℚ) < 0 := by norm_num [eLo, eHi]
  have h2 : F (eLo : ℝ) = ((eLo ^ 3 - (4 / 3) * eLo - 233 / 108 : ℚ) : ℝ) := by
    unfold F; push_cast; ring
  rw [h2]; exact_mod_cast h

theorem F_eHi_pos : 0 < F (eHi : ℝ) := by
  have h : (0 : ℚ) < eHi ^ 3 - (4 / 3) * eHi - 233 / 108 := by norm_num [eLo, eHi]
  have h2 : F (eHi : ℝ) = ((eHi ^ 3 - (4 / 3) * eHi - 233 / 108 : ℚ) : ℝ) := by
    unfold F; push_cast; ring
  rw [h2]; exact_mod_cast h

theorem F_root_exists : ∃ e : ℝ, e ∈ Set.Icc (eLo : ℝ) (eHi : ℝ) ∧ F e = 0 := by
  have hcont : ContinuousOn F (Set.Icc (eLo : ℝ) (eHi : ℝ)) := by
    have : Continuous F := by unfold F; fun_prop
    exact this.continuousOn
  have hle : (eLo : ℝ) ≤ (eHi : ℝ) := by
    have h : eLo ≤ eHi := by
      rw [eHi]; simp [le_add_iff_nonneg_right]
    exact_mod_cast h
  have hmem : (0 : ℝ) ∈ Set.Icc (F (eLo : ℝ)) (F (eHi : ℝ)) :=
    ⟨le_of_lt F_eLo_neg, le_of_lt F_eHi_pos⟩
  have hIV := intermediate_value_Icc hle hcont hmem
  obtain ⟨e, heI, he0⟩ := hIV
  exact ⟨e, heI, he0⟩

/-- The unique real root of F, chosen classically from the bracket. -/
noncomputable def eRoot : ℝ := Classical.choose F_root_exists

theorem eRoot_mem : eRoot ∈ Set.Icc (eLo : ℝ) (eHi : ℝ) :=
  (Classical.choose_spec F_root_exists).1

theorem eRoot_eq : F eRoot = 0 := (Classical.choose_spec F_root_exists).2

/-- Factorisation over the root: F(X) = (X - e)(X² + eX + e² - 4/3). -/
theorem F_factor (x : ℝ) :
    F x = (x - eRoot) * (x ^ 2 + eRoot * x + (eRoot ^ 2 - 4 / 3)) := by
  have he := eRoot_eq
  unfold F at he ⊢
  linear_combination he

/-- The quadratic factor's discriminant term is positive:
3e²/4 - 4/3 > 0, so the quadratic factor has no real root. -/
theorem beta_sq_pos : (0 : ℝ) < 3 * eRoot ^ 2 / 4 - 4 / 3 := by
  have h1 : (eLo : ℝ) ≤ eRoot := eRoot_mem.1
  have h3 : (eLo : ℝ) ^ 2 ≤ eRoot ^ 2 := pow_le_pow_left₀ eLo_pos.le h1 2
  have h4 : (16 : ℝ) / 9 < (eLo : ℝ) ^ 2 := by
    have h : (16 : ℚ) / 9 < eLo ^ 2 := by norm_num [eLo, eHi]
    have h2 : ((16 / 9 : ℚ) : ℝ) < ((eLo ^ 2 : ℚ) : ℝ) := by exact_mod_cast h
    have e1 : ((16 / 9 : ℚ) : ℝ) = (16 : ℝ) / 9 := by push_cast; ring
    have e2 : ((eLo ^ 2 : ℚ) : ℝ) = (eLo : ℝ) ^ 2 := by push_cast; ring
    rwa [e1, e2] at h2
  nlinarith

/-- Uniqueness: F has exactly one real root. Together with the
factorisation this is the one-real-component certificate. -/
theorem F_unique {x : ℝ} (hx : F x = 0) : x = eRoot := by
  by_contra hne
  have hfac := F_factor x
  rw [hx] at hfac
  have hq : x ^ 2 + eRoot * x + (eRoot ^ 2 - 4 / 3) = 0 := by
    have h0 : (x - eRoot) * (x ^ 2 + eRoot * x + (eRoot ^ 2 - 4 / 3)) = 0 :=
      hfac.symm
    rcases mul_eq_zero.mp h0 with h | h
    · exact (hne (sub_eq_zero.mp h)).elim
    · exact h
  have key : (x + eRoot / 2) ^ 2
      = (x ^ 2 + eRoot * x + (eRoot ^ 2 - 4 / 3)) - (3 * eRoot ^ 2 / 4 - 4 / 3) := by
    ring
  rw [hq] at key
  have hnn := sq_nonneg (x + eRoot / 2)
  linarith [beta_sq_pos]

end Root

section Derived

/-- q = √F'(e) = √(3e² - 4/3): the modulus denominator. -/
noncomputable def qReal : ℝ := Real.sqrt (3 * eRoot ^ 2 - 4 / 3)

/-- m = (q - 3e/2)/(2q): the elliptic parameter, k². -/
noncomputable def mReal : ℝ := (qReal - 3 * eRoot / 2) / (2 * qReal)

/-- r = √q = F'(e)^{1/4}. -/
noncomputable def rReal : ℝ := Real.sqrt qReal

def fpLo : ℚ := 3 * eLo ^ 2 - 4 / 3

def fpHi : ℚ := 3 * eHi ^ 2 - 4 / 3

def qLo : ℚ := 16101918368574772965916651351833739258975003/6250000000000000000000000000000000000000000

def qHi : ℚ := 64407673474299091863666605407334957035900017/25000000000000000000000000000000000000000000

def mLo : ℚ := 1274191668866374435414482114066617554360789/50000000000000000000000000000000000000000000

def mHi : ℚ := 1274191668866374435414482114066617554360793/50000000000000000000000000000000000000000000

def rLo : ℚ := 10031798931577144157059559768150863498164601/6250000000000000000000000000000000000000000

def rHi : ℚ := 160508782905234306512952956290413815970633623/100000000000000000000000000000000000000000000

theorem fp_mem : (fpLo : ℝ) ≤ 3 * eRoot ^ 2 - 4 / 3
    ∧ 3 * eRoot ^ 2 - 4 / 3 ≤ (fpHi : ℝ) := by
  have h1 : (eLo : ℝ) ≤ eRoot := eRoot_mem.1
  have h2 : eRoot ≤ (eHi : ℝ) := eRoot_mem.2
  have h3 : (eLo : ℝ) ^ 2 ≤ eRoot ^ 2 := pow_le_pow_left₀ eLo_pos.le h1 2
  have h4 : eRoot ^ 2 ≤ (eHi : ℝ) ^ 2 :=
    pow_le_pow_left₀ (le_trans eLo_pos.le h1) h2 2
  have e1 : ((fpLo : ℚ) : ℝ) = 3 * (eLo : ℝ) ^ 2 - 4 / 3 := by
    simp only [fpLo]; push_cast; ring
  have e2 : ((fpHi : ℚ) : ℝ) = 3 * (eHi : ℝ) ^ 2 - 4 / 3 := by
    simp only [fpHi]; push_cast; ring
  constructor
  · rw [e1]; linarith
  · rw [e2]; linarith

theorem qLo_le : (qLo : ℝ) ≤ qReal := by
  apply le_sqrt_of_sq_le (y := (qLo : ℝ))
  · have h : (0 : ℚ) ≤ qLo := by norm_num [eLo, eHi, qLo, qHi, fpLo, fpHi, mLo, mHi, rLo, rHi]
    exact_mod_cast h
  · calc (qLo : ℝ) ^ 2 = ((qLo ^ 2 : ℚ) : ℝ) := by push_cast; ring
    _ ≤ (fpLo : ℝ) := by
        have h : qLo ^ 2 ≤ fpLo := by norm_num [eLo, eHi, qLo, qHi, fpLo, fpHi, mLo, mHi, rLo, rHi]
        exact_mod_cast h
    _ ≤ 3 * eRoot ^ 2 - 4 / 3 := fp_mem.1

theorem q_le_qHi : qReal ≤ (qHi : ℝ) := by
  apply sqrt_le_of_le_sq (y := (qHi : ℝ))
  · have h : (0 : ℚ) ≤ qHi := by norm_num [eLo, eHi, qLo, qHi, fpLo, fpHi, mLo, mHi, rLo, rHi]
    exact_mod_cast h
  · calc 3 * eRoot ^ 2 - 4 / 3 ≤ (fpHi : ℝ) := fp_mem.2
    _ ≤ ((qHi ^ 2 : ℚ) : ℝ) := by
        have h : fpHi ≤ qHi ^ 2 := by norm_num [eLo, eHi, qLo, qHi, fpLo, fpHi, mLo, mHi, rLo, rHi]
        exact_mod_cast h
    _ = (qHi : ℝ) ^ 2 := by push_cast; ring

theorem p_mem : 3 * (eLo : ℝ) / 2 ≤ 3 * eRoot / 2
    ∧ 3 * eRoot / 2 ≤ 3 * (eHi : ℝ) / 2 := by
  constructor <;> linarith [eRoot_mem.1, eRoot_mem.2]

theorem mLo_le : (mLo : ℝ) ≤ mReal := by
  have hq0 : (0 : ℝ) < qReal :=
    lt_of_lt_of_le (by
      have h : (0 : ℚ) < qLo := by norm_num [eLo, eHi, qLo, qHi, fpLo, fpHi, mLo, mHi, rLo, rHi]
      exact_mod_cast h) qLo_le
  have hnum_lo : (qLo : ℝ) - 3 * (eHi : ℝ) / 2 ≤ qReal - 3 * eRoot / 2 := by
    linarith [qLo_le, p_mem.2]
  have hnum_pos : (0 : ℝ) < (qLo : ℝ) - 3 * (eHi : ℝ) / 2 := by
    have h : (0 : ℚ) < qLo - 3 * eHi / 2 := by norm_num [eLo, eHi, qLo, qHi, fpLo, fpHi, mLo, mHi, rLo, rHi]
    have h2 : ((qLo - 3 * eHi / 2 : ℚ) : ℝ)
        = (qLo : ℝ) - 3 * (eHi : ℝ) / 2 := by push_cast; ring
    rw [← h2]; exact_mod_cast h
  have hstep : ((qLo : ℝ) - 3 * (eHi : ℝ) / 2) / (2 * (qHi : ℝ))
      ≤ (qReal - 3 * eRoot / 2) / (2 * qReal) :=
    div_le_div₀ (by linarith [hnum_pos, hnum_lo]) hnum_lo (by linarith [hq0])
      (by linarith [q_le_qHi])
  refine le_trans ?_ (le_trans hstep (le_of_eq ?_))
  · have h : mLo ≤ (qLo - 3 * eHi / 2) / (2 * qHi) := by norm_num [eLo, eHi, qLo, qHi, fpLo, fpHi, mLo, mHi, rLo, rHi]
    have h2 : (((qLo - 3 * eHi / 2) / (2 * qHi) : ℚ) : ℝ)
        = ((qLo : ℝ) - 3 * (eHi : ℝ) / 2) / (2 * (qHi : ℝ)) := by
      push_cast; ring
    rw [← h2]; exact_mod_cast h
  · rfl

theorem m_le_mHi : mReal ≤ (mHi : ℝ) := by
  have hqLo0 : (0 : ℝ) < (qLo : ℝ) := by
    have h : (0 : ℚ) < qLo := by norm_num [eLo, eHi, qLo, qHi, fpLo, fpHi, mLo, mHi, rLo, rHi]
    exact_mod_cast h
  have hnum_hi : qReal - 3 * eRoot / 2 ≤ (qHi : ℝ) - 3 * (eLo : ℝ) / 2 := by
    linarith [q_le_qHi, p_mem.1]
  have hnum_pos : (0 : ℝ) ≤ qReal - 3 * eRoot / 2 := by
    have h1 : (qLo : ℝ) - 3 * (eHi : ℝ) / 2 ≤ qReal - 3 * eRoot / 2 := by
      linarith [qLo_le, p_mem.2]
    have h2 : (0 : ℝ) < (qLo : ℝ) - 3 * (eHi : ℝ) / 2 := by
      have h : (0 : ℚ) < qLo - 3 * eHi / 2 := by norm_num [eLo, eHi, qLo, qHi, fpLo, fpHi, mLo, mHi, rLo, rHi]
      have h3 : ((qLo - 3 * eHi / 2 : ℚ) : ℝ)
          = (qLo : ℝ) - 3 * (eHi : ℝ) / 2 := by push_cast; ring
      rw [← h3]; exact_mod_cast h
    linarith
  have hstep : (qReal - 3 * eRoot / 2) / (2 * qReal)
      ≤ ((qHi : ℝ) - 3 * (eLo : ℝ) / 2) / (2 * (qLo : ℝ)) :=
    div_le_div₀ (by linarith [hnum_pos, hnum_hi]) hnum_hi (by linarith [hqLo0])
      (by linarith [qLo_le])
  refine le_trans (le_trans (le_of_eq ?_) hstep) ?_
  · rfl
  · have h : (qHi - 3 * eLo / 2) / (2 * qLo) ≤ mHi := by norm_num [eLo, eHi, qLo, qHi, fpLo, fpHi, mLo, mHi, rLo, rHi]
    have h2 : (((qHi - 3 * eLo / 2) / (2 * qLo) : ℚ) : ℝ)
        = ((qHi : ℝ) - 3 * (eLo : ℝ) / 2) / (2 * (qLo : ℝ)) := by
      push_cast; ring
    rw [← h2]; exact_mod_cast h

theorem mReal_pos : 0 < mReal :=
  lt_of_lt_of_le (by
    have h : (0 : ℚ) < mLo := by norm_num [eLo, eHi, qLo, qHi, fpLo, fpHi, mLo, mHi, rLo, rHi]
    exact_mod_cast h) mLo_le

theorem mReal_lt_one : mReal < 1 :=
  lt_of_le_of_lt m_le_mHi (by
    have h : mHi < (1 : ℚ) := by norm_num [eLo, eHi, qLo, qHi, fpLo, fpHi, mLo, mHi, rLo, rHi]
    have h2 : ((mHi : ℚ) : ℝ) < ((1 : ℚ) : ℝ) := by exact_mod_cast h
    simpa using h2)

theorem r_trap : (rLo : ℝ) ≤ rReal ∧ rReal ≤ (rHi : ℝ) := by
  constructor
  · apply le_sqrt_of_sq_le (y := (rLo : ℝ))
    · have h : (0 : ℚ) ≤ rLo := by norm_num [eLo, eHi, qLo, qHi, fpLo, fpHi, mLo, mHi, rLo, rHi]
      exact_mod_cast h
    · calc (rLo : ℝ) ^ 2 = ((rLo ^ 2 : ℚ) : ℝ) := by push_cast; ring
      _ ≤ (qLo : ℝ) := by
          have h : rLo ^ 2 ≤ qLo := by norm_num [eLo, eHi, qLo, qHi, fpLo, fpHi, mLo, mHi, rLo, rHi]
          exact_mod_cast h
      _ ≤ qReal := qLo_le
  · apply sqrt_le_of_le_sq (y := (rHi : ℝ))
    · have h : (0 : ℚ) ≤ rHi := by norm_num [eLo, eHi, qLo, qHi, fpLo, fpHi, mLo, mHi, rLo, rHi]
      exact_mod_cast h
    · calc qReal ≤ (qHi : ℝ) := q_le_qHi
      _ ≤ ((rHi ^ 2 : ℚ) : ℝ) := by
          have h : qHi ≤ rHi ^ 2 := by norm_num [eLo, eHi, qLo, qHi, fpLo, fpHi, mLo, mHi, rLo, rHi]
          exact_mod_cast h
      _ = (rHi : ℝ) ^ 2 := by push_cast; ring

end Derived

section AGM

/-- The real AGM iteration for M = AGM(1, √(1 - m)), defined by
primitive recursion so the unfolding lemmas hold by `rfl`. -/
noncomputable def agmPair : ℕ → ℝ × ℝ :=
  fun n => Nat.rec (motive := fun _ => ℝ × ℝ) (1, Real.sqrt (1 - mReal))
    (fun _ p => ((p.1 + p.2) / 2, Real.sqrt (p.1 * p.2))) n

theorem agmPair_zero : agmPair 0 = (1, Real.sqrt (1 - mReal)) := rfl

theorem agmPair_succ (n : ℕ) :
    agmPair (n + 1) = (((agmPair n).1 + (agmPair n).2) / 2,
      Real.sqrt ((agmPair n).1 * (agmPair n).2)) := rfl

theorem agmPair_succ_fst (n : ℕ) :
    (agmPair (n + 1)).1 = ((agmPair n).1 + (agmPair n).2) / 2 := rfl

theorem agmPair_succ_snd (n : ℕ) :
    (agmPair (n + 1)).2 = Real.sqrt ((agmPair n).1 * (agmPair n).2) := rfl

theorem agm_pos : ∀ n, 0 < (agmPair n).2 ∧ (agmPair n).2 ≤ (agmPair n).1
    ∧ (agmPair n).1 ≤ 1 := by
  intro n
  induction n with
  | zero =>
    rw [agmPair_zero]
    refine ⟨?_, ?_, le_refl 1⟩
    · exact Real.sqrt_pos_of_pos (by linarith [mReal_pos, mReal_lt_one])
    · apply sqrt_le_of_le_sq (by norm_num : (0 : ℝ) ≤ 1)
      simp only [one_pow]
      linarith [mReal_pos]
  | succ n ih =>
    rw [agmPair_succ]
    obtain ⟨hb0, hba, ha1⟩ := ih
    have ha0 : 0 < (agmPair n).1 := lt_of_lt_of_le hb0 hba
    refine ⟨?_, ?_, ?_⟩
    · exact Real.sqrt_pos_of_pos (mul_pos ha0 hb0)
    · have h := sq_nonneg (Real.sqrt (agmPair n).1 - Real.sqrt (agmPair n).2)
      rw [sub_sq, Real.sq_sqrt ha0.le, Real.sq_sqrt hb0.le] at h
      have h2 : Real.sqrt ((agmPair n).1 * (agmPair n).2)
          = Real.sqrt (agmPair n).1 * Real.sqrt (agmPair n).2 :=
        Real.sqrt_mul ha0.le _
      show Real.sqrt ((agmPair n).1 * (agmPair n).2)
        ≤ ((agmPair n).1 + (agmPair n).2) / 2
      rw [h2]
      linarith [h]
    · show ((agmPair n).1 + (agmPair n).2) / 2 ≤ 1
      linarith

theorem agm_b_mono : ∀ n, (agmPair n).2 ≤ (agmPair (n + 1)).2 := by
  intro n
  rw [agmPair_succ]
  apply le_sqrt_of_sq_le (agm_pos n).1.le
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (agm_pos n).2.1 (agm_pos n).1.le

theorem agm_a_anti : ∀ n, (agmPair (n + 1)).1 ≤ (agmPair n).1 := by
  intro n
  rw [agmPair_succ]
  have h := (agm_pos n).2.1
  show ((agmPair n).1 + (agmPair n).2) / 2 ≤ (agmPair n).1
  linarith

/-- The AGM limit, as the supremum of the increasing b-sequence. -/
noncomputable def agmLimit : ℝ := ⨆ n, (agmPair n).2

theorem agm_bdd : BddAbove (Set.range fun n => (agmPair n).2) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact le_trans (agm_pos n).2.1 (agm_pos n).2.2

theorem agm_b_le_limit (n : ℕ) : (agmPair n).2 ≤ agmLimit :=
  le_ciSup agm_bdd n

theorem agm_limit_le_a (n : ℕ) : agmLimit ≤ (agmPair n).1 := by
  apply ciSup_le
  intro k
  rcases le_or_gt k n with h | h
  · exact le_trans ((monotone_nat_of_le_succ agm_b_mono) h) (agm_pos n).2.1
  · exact le_trans (agm_pos k).2.1 ((antitone_nat_of_succ_le (f := fun n => (agmPair n).1) agm_a_anti) h.le)

/-- One AGM step, trapped: if the real pair (a, b) lies in the
rational box, the next pair lies in the next rational box, provided
the four rational side conditions (averages and squared products)
hold. -/
theorem agm_trap_step {a b alo ahi blo bhi alo' ahi' blo' bhi' : ℝ}
    (ha : alo ≤ a ∧ a ≤ ahi) (hb : blo ≤ b ∧ b ≤ bhi)
    (hpos : 0 ≤ alo ∧ 0 ≤ blo)
    (havg_lo : alo' ≤ (alo + blo) / 2) (havg_hi : (ahi + bhi) / 2 ≤ ahi')
    (hsq_lo : blo' ^ 2 ≤ alo * blo) (hsq_hi : ahi * bhi ≤ bhi' ^ 2)
    (hblo' : 0 ≤ blo') (hbhi' : 0 ≤ bhi') :
    alo' ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ ahi'
      ∧ blo' ≤ Real.sqrt (a * b) ∧ Real.sqrt (a * b) ≤ bhi' := by
  refine ⟨le_trans havg_lo (by linarith [ha.1, hb.1]),
    le_trans (by linarith [ha.2, hb.2]) havg_hi, ?_, ?_⟩
  · apply le_sqrt_of_sq_le hblo'
    exact le_trans hsq_lo (mul_le_mul ha.1 hb.1 hpos.2 (le_trans hpos.1 ha.1))
  · apply sqrt_le_of_le_sq hbhi'
    exact le_trans (mul_le_mul ha.2 hb.2 (le_trans hpos.2 hb.1)
      (le_trans hpos.1 (le_trans ha.1 ha.2))) hsq_hi

end AGM
theorem agm_trap0 : (1 : ℝ) ≤ (agmPair 0).1 ∧ (agmPair 0).1 ≤ 1
    ∧ ((49358792697519266594856582220144888852824643 / 50000000000000000000000000000000000000000000 : ℚ) : ℝ)
      ≤ (agmPair 0).2
    ∧ (agmPair 0).2
      ≤ ((98717585395038533189713164440289777705649291 / 100000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  rw [agmPair_zero]
  refine ⟨le_refl 1, le_refl 1, ?_, ?_⟩
  · show ((49358792697519266594856582220144888852824643 / 50000000000000000000000000000000000000000000 : ℚ) : ℝ)
      ≤ Real.sqrt (1 - mReal)
    apply le_sqrt_of_sq_le
      (y := ((49358792697519266594856582220144888852824643 / 50000000000000000000000000000000000000000000 : ℚ) : ℝ))
    · have h : (0 : ℚ)
          ≤ 49358792697519266594856582220144888852824643 / 50000000000000000000000000000000000000000000 := by
        norm_num
      exact_mod_cast h
    · have h1 : ((49358792697519266594856582220144888852824643 / 50000000000000000000000000000000000000000000 : ℚ) : ℝ) ^ 2
          = ((49358792697519266594856582220144888852824643 / 50000000000000000000000000000000000000000000 : ℚ) ^ 2 : ℝ) := by
        push_cast; ring
      have h2 : (49358792697519266594856582220144888852824643 / 50000000000000000000000000000000000000000000 : ℚ) ^ 2
          ≤ 1 - mHi := by norm_num [mHi]
      have h3 : ((49358792697519266594856582220144888852824643 / 50000000000000000000000000000000000000000000 : ℚ) ^ 2 : ℝ)
          ≤ 1 - (mHi : ℝ) := by exact_mod_cast h2
      rw [h1]
      exact le_trans h3 (by linarith [m_le_mHi])
  · show Real.sqrt (1 - mReal)
      ≤ ((98717585395038533189713164440289777705649291 / 100000000000000000000000000000000000000000000 : ℚ) : ℝ)
    apply sqrt_le_of_le_sq
      (y := ((98717585395038533189713164440289777705649291 / 100000000000000000000000000000000000000000000 : ℚ) : ℝ))
    · have h : (0 : ℚ)
          ≤ 98717585395038533189713164440289777705649291 / 100000000000000000000000000000000000000000000 := by
        norm_num
      exact_mod_cast h
    · have h2 : (1 : ℚ) - mLo
          ≤ (98717585395038533189713164440289777705649291 / 100000000000000000000000000000000000000000000 : ℚ) ^ 2 := by
        norm_num [mLo]
      have h3 : (1 : ℝ) - (mLo : ℝ)
          ≤ ((98717585395038533189713164440289777705649291 / 100000000000000000000000000000000000000000000 : ℚ) ^ 2 : ℝ) := by
        exact_mod_cast h2
      have h4 : ((98717585395038533189713164440289777705649291 / 100000000000000000000000000000000000000000000 : ℚ) ^ 2 : ℝ)
          = ((98717585395038533189713164440289777705649291 / 100000000000000000000000000000000000000000000 : ℚ) : ℝ) ^ 2 := by
        push_cast; ring
      rw [h4]
      exact le_trans (by linarith [mLo_le]) h3
theorem agm_trap1 : ((99358792697519266594856582220144888852824643/100000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 1).1 ∧ (agmPair 1).1 ≤ ((198717585395038533189713164440289777705649291/200000000000000000000000000000000000000000000 : ℚ) : ℝ) ∧
    ((19871344735074023992162581195583677365565271/20000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 1).2 ∧ (agmPair 1).2 ≤ ((49678361837685059980406452988959193413913179/50000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h := agm_trap_step (a := (agmPair 0).1) (b := (agmPair 0).2)
    (alo := (1 : ℝ)) (ahi := (1 : ℝ)) (blo := ((49358792697519266594856582220144888852824643/50000000000000000000000000000000000000000000 : ℚ) : ℝ)) (bhi := ((98717585395038533189713164440289777705649291/100000000000000000000000000000000000000000000 : ℚ) : ℝ))
    (alo' := ((99358792697519266594856582220144888852824643/100000000000000000000000000000000000000000000 : ℚ) : ℝ)) (ahi' := ((198717585395038533189713164440289777705649291/200000000000000000000000000000000000000000000 : ℚ) : ℝ)) (blo' := ((19871344735074023992162581195583677365565271/20000000000000000000000000000000000000000000 : ℚ) : ℝ)) (bhi' := ((49678361837685059980406452988959193413913179/50000000000000000000000000000000000000000000 : ℚ) : ℝ))
    ⟨agm_trap0.1, agm_trap0.2.1⟩ ⟨agm_trap0.2.2.1, agm_trap0.2.2.2⟩
    ⟨(by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1)), (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 49358792697519266594856582220144888852824643/50000000000000000000000000000000000000000000))⟩
    (by exact_mod_cast (by norm_num : (99358792697519266594856582220144888852824643/100000000000000000000000000000000000000000000 : ℚ) ≤ (1 + 49358792697519266594856582220144888852824643/50000000000000000000000000000000000000000000) / 2))
    (by exact_mod_cast (by norm_num : (1 + 98717585395038533189713164440289777705649291/100000000000000000000000000000000000000000000) / 2 ≤ (198717585395038533189713164440289777705649291/200000000000000000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (19871344735074023992162581195583677365565271/20000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1 : ℚ) * (49358792697519266594856582220144888852824643/50000000000000000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (1 : ℚ) * (98717585395038533189713164440289777705649291/100000000000000000000000000000000000000000000 : ℚ) ≤ (49678361837685059980406452988959193413913179/50000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 19871344735074023992162581195583677365565271/20000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 49678361837685059980406452988959193413913179/50000000000000000000000000000000000000000000))
  rw [show (agmPair 1).1 = ((agmPair 0).1 + (agmPair 0).2) / 2 from agmPair_succ_fst 0,
    show (agmPair 1).2 = Real.sqrt ((agmPair 0).1 * (agmPair 0).2) from agmPair_succ_snd 0]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem agm_trap2 : ((99357758186444693277834744099031637840325499/100000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 2).1 ∧ (agmPair 2).1 ≤ ((397431032745778773111338976396126551361302007/400000000000000000000000000000000000000000000 : ℚ) : ℝ) ∧
    ((99357758181059038533916353369555357991141031/100000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 2).2 ∧ (agmPair 2).2 ≤ ((49678879090529519266958176684777678995570517/50000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h := agm_trap_step (a := (agmPair 1).1) (b := (agmPair 1).2)
    (alo := ((99358792697519266594856582220144888852824643/100000000000000000000000000000000000000000000 : ℚ) : ℝ)) (ahi := ((198717585395038533189713164440289777705649291/200000000000000000000000000000000000000000000 : ℚ) : ℝ)) (blo := ((19871344735074023992162581195583677365565271/20000000000000000000000000000000000000000000 : ℚ) : ℝ)) (bhi := ((49678361837685059980406452988959193413913179/50000000000000000000000000000000000000000000 : ℚ) : ℝ))
    (alo' := ((99357758186444693277834744099031637840325499/100000000000000000000000000000000000000000000 : ℚ) : ℝ)) (ahi' := ((397431032745778773111338976396126551361302007/400000000000000000000000000000000000000000000 : ℚ) : ℝ)) (blo' := ((99357758181059038533916353369555357991141031/100000000000000000000000000000000000000000000 : ℚ) : ℝ)) (bhi' := ((49678879090529519266958176684777678995570517/50000000000000000000000000000000000000000000 : ℚ) : ℝ))
    ⟨agm_trap1.1, agm_trap1.2.1⟩ ⟨agm_trap1.2.2.1, agm_trap1.2.2.2⟩
    ⟨(by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 99358792697519266594856582220144888852824643/100000000000000000000000000000000000000000000)), (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 19871344735074023992162581195583677365565271/20000000000000000000000000000000000000000000))⟩
    (by exact_mod_cast (by norm_num : (99357758186444693277834744099031637840325499/100000000000000000000000000000000000000000000 : ℚ) ≤ (99358792697519266594856582220144888852824643/100000000000000000000000000000000000000000000 + 19871344735074023992162581195583677365565271/20000000000000000000000000000000000000000000) / 2))
    (by exact_mod_cast (by norm_num : (198717585395038533189713164440289777705649291/200000000000000000000000000000000000000000000 + 49678361837685059980406452988959193413913179/50000000000000000000000000000000000000000000) / 2 ≤ (397431032745778773111338976396126551361302007/400000000000000000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (99357758181059038533916353369555357991141031/100000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (99358792697519266594856582220144888852824643/100000000000000000000000000000000000000000000 : ℚ) * (19871344735074023992162581195583677365565271/20000000000000000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (198717585395038533189713164440289777705649291/200000000000000000000000000000000000000000000 : ℚ) * (49678361837685059980406452988959193413913179/50000000000000000000000000000000000000000000 : ℚ) ≤ (49678879090529519266958176684777678995570517/50000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 99357758181059038533916353369555357991141031/100000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 49678879090529519266958176684777678995570517/50000000000000000000000000000000000000000000))
  rw [show (agmPair 2).1 = ((agmPair 1).1 + (agmPair 1).2) / 2 from agmPair_succ_fst 1,
    show (agmPair 2).2 = Real.sqrt ((agmPair 1).1 * (agmPair 1).2) from agmPair_succ_snd 1]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem agm_trap3 : ((19871551636750373181175109746858699583146653/20000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 3).1 ∧ (agmPair 3).1 ≤ ((794862065470014927247004389874347983325866143/800000000000000000000000000000000000000000000 : ℚ) : ℝ) ∧
    ((99357758183751865905839057777836116379250427/100000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 3).2 ∧ (agmPair 3).2 ≤ ((99357758183751865905839057777836116379250431/100000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h := agm_trap_step (a := (agmPair 2).1) (b := (agmPair 2).2)
    (alo := ((99357758186444693277834744099031637840325499/100000000000000000000000000000000000000000000 : ℚ) : ℝ)) (ahi := ((397431032745778773111338976396126551361302007/400000000000000000000000000000000000000000000 : ℚ) : ℝ)) (blo := ((99357758181059038533916353369555357991141031/100000000000000000000000000000000000000000000 : ℚ) : ℝ)) (bhi := ((49678879090529519266958176684777678995570517/50000000000000000000000000000000000000000000 : ℚ) : ℝ))
    (alo' := ((19871551636750373181175109746858699583146653/20000000000000000000000000000000000000000000 : ℚ) : ℝ)) (ahi' := ((794862065470014927247004389874347983325866143/800000000000000000000000000000000000000000000 : ℚ) : ℝ)) (blo' := ((99357758183751865905839057777836116379250427/100000000000000000000000000000000000000000000 : ℚ) : ℝ)) (bhi' := ((99357758183751865905839057777836116379250431/100000000000000000000000000000000000000000000 : ℚ) : ℝ))
    ⟨agm_trap2.1, agm_trap2.2.1⟩ ⟨agm_trap2.2.2.1, agm_trap2.2.2.2⟩
    ⟨(by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 99357758186444693277834744099031637840325499/100000000000000000000000000000000000000000000)), (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 99357758181059038533916353369555357991141031/100000000000000000000000000000000000000000000))⟩
    (by exact_mod_cast (by norm_num : (19871551636750373181175109746858699583146653/20000000000000000000000000000000000000000000 : ℚ) ≤ (99357758186444693277834744099031637840325499/100000000000000000000000000000000000000000000 + 99357758181059038533916353369555357991141031/100000000000000000000000000000000000000000000) / 2))
    (by exact_mod_cast (by norm_num : (397431032745778773111338976396126551361302007/400000000000000000000000000000000000000000000 + 49678879090529519266958176684777678995570517/50000000000000000000000000000000000000000000) / 2 ≤ (794862065470014927247004389874347983325866143/800000000000000000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (99357758183751865905839057777836116379250427/100000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (99357758186444693277834744099031637840325499/100000000000000000000000000000000000000000000 : ℚ) * (99357758181059038533916353369555357991141031/100000000000000000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (397431032745778773111338976396126551361302007/400000000000000000000000000000000000000000000 : ℚ) * (49678879090529519266958176684777678995570517/50000000000000000000000000000000000000000000 : ℚ) ≤ (99357758183751865905839057777836116379250431/100000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 99357758183751865905839057777836116379250427/100000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 99357758183751865905839057777836116379250431/100000000000000000000000000000000000000000000))
  rw [show (agmPair 3).1 = ((agmPair 2).1 + (agmPair 2).2) / 2 from agmPair_succ_fst 2,
    show (agmPair 3).2 = Real.sqrt ((agmPair 2).1 * (agmPair 2).2) from agmPair_succ_snd 2]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem agm_trap4 : ((49678879091875932952928651628032403573745923/50000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 4).1 ∧ (agmPair 4).1 ≤ ((1589724130940029854493716852097036914359869591/1600000000000000000000000000000000000000000000 : ℚ) : ℝ) ∧
    ((24839439545937966476464325814016201786872961/25000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 4).2 ∧ (agmPair 4).2 ≤ ((12419719772968983238232162907008100893436481/12500000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h := agm_trap_step (a := (agmPair 3).1) (b := (agmPair 3).2)
    (alo := ((19871551636750373181175109746858699583146653/20000000000000000000000000000000000000000000 : ℚ) : ℝ)) (ahi := ((794862065470014927247004389874347983325866143/800000000000000000000000000000000000000000000 : ℚ) : ℝ)) (blo := ((99357758183751865905839057777836116379250427/100000000000000000000000000000000000000000000 : ℚ) : ℝ)) (bhi := ((99357758183751865905839057777836116379250431/100000000000000000000000000000000000000000000 : ℚ) : ℝ))
    (alo' := ((49678879091875932952928651628032403573745923/50000000000000000000000000000000000000000000 : ℚ) : ℝ)) (ahi' := ((1589724130940029854493716852097036914359869591/1600000000000000000000000000000000000000000000 : ℚ) : ℝ)) (blo' := ((24839439545937966476464325814016201786872961/25000000000000000000000000000000000000000000 : ℚ) : ℝ)) (bhi' := ((12419719772968983238232162907008100893436481/12500000000000000000000000000000000000000000 : ℚ) : ℝ))
    ⟨agm_trap3.1, agm_trap3.2.1⟩ ⟨agm_trap3.2.2.1, agm_trap3.2.2.2⟩
    ⟨(by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 19871551636750373181175109746858699583146653/20000000000000000000000000000000000000000000)), (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 99357758183751865905839057777836116379250427/100000000000000000000000000000000000000000000))⟩
    (by exact_mod_cast (by norm_num : (49678879091875932952928651628032403573745923/50000000000000000000000000000000000000000000 : ℚ) ≤ (19871551636750373181175109746858699583146653/20000000000000000000000000000000000000000000 + 99357758183751865905839057777836116379250427/100000000000000000000000000000000000000000000) / 2))
    (by exact_mod_cast (by norm_num : (794862065470014927247004389874347983325866143/800000000000000000000000000000000000000000000 + 99357758183751865905839057777836116379250431/100000000000000000000000000000000000000000000) / 2 ≤ (1589724130940029854493716852097036914359869591/1600000000000000000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (24839439545937966476464325814016201786872961/25000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (19871551636750373181175109746858699583146653/20000000000000000000000000000000000000000000 : ℚ) * (99357758183751865905839057777836116379250427/100000000000000000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (794862065470014927247004389874347983325866143/800000000000000000000000000000000000000000000 : ℚ) * (99357758183751865905839057777836116379250431/100000000000000000000000000000000000000000000 : ℚ) ≤ (12419719772968983238232162907008100893436481/12500000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 24839439545937966476464325814016201786872961/25000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 12419719772968983238232162907008100893436481/12500000000000000000000000000000000000000000))
  rw [show (agmPair 4).1 = ((agmPair 3).1 + (agmPair 3).2) / 2 from agmPair_succ_fst 3,
    show (agmPair 4).2 = Real.sqrt ((agmPair 3).1 * (agmPair 3).2) from agmPair_succ_snd 3]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem agm_trap5 : ((19871551636750373181171460651212961429498369/20000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 5).1 ∧ (agmPair 5).1 ≤ ((3179448261880059708987433704194073828719739159/3200000000000000000000000000000000000000000000 : ℚ) : ℝ) ∧
    ((24839439545937966476464325814016201786872961/25000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 5).2 ∧ (agmPair 5).2 ≤ ((99357758183751865905857303256064807147491849/100000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h := agm_trap_step (a := (agmPair 4).1) (b := (agmPair 4).2)
    (alo := ((49678879091875932952928651628032403573745923/50000000000000000000000000000000000000000000 : ℚ) : ℝ)) (ahi := ((1589724130940029854493716852097036914359869591/1600000000000000000000000000000000000000000000 : ℚ) : ℝ)) (blo := ((24839439545937966476464325814016201786872961/25000000000000000000000000000000000000000000 : ℚ) : ℝ)) (bhi := ((12419719772968983238232162907008100893436481/12500000000000000000000000000000000000000000 : ℚ) : ℝ))
    (alo' := ((19871551636750373181171460651212961429498369/20000000000000000000000000000000000000000000 : ℚ) : ℝ)) (ahi' := ((3179448261880059708987433704194073828719739159/3200000000000000000000000000000000000000000000 : ℚ) : ℝ)) (blo' := ((24839439545937966476464325814016201786872961/25000000000000000000000000000000000000000000 : ℚ) : ℝ)) (bhi' := ((99357758183751865905857303256064807147491849/100000000000000000000000000000000000000000000 : ℚ) : ℝ))
    ⟨agm_trap4.1, agm_trap4.2.1⟩ ⟨agm_trap4.2.2.1, agm_trap4.2.2.2⟩
    ⟨(by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 49678879091875932952928651628032403573745923/50000000000000000000000000000000000000000000)), (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 24839439545937966476464325814016201786872961/25000000000000000000000000000000000000000000))⟩
    (by exact_mod_cast (by norm_num : (19871551636750373181171460651212961429498369/20000000000000000000000000000000000000000000 : ℚ) ≤ (49678879091875932952928651628032403573745923/50000000000000000000000000000000000000000000 + 24839439545937966476464325814016201786872961/25000000000000000000000000000000000000000000) / 2))
    (by exact_mod_cast (by norm_num : (1589724130940029854493716852097036914359869591/1600000000000000000000000000000000000000000000 + 12419719772968983238232162907008100893436481/12500000000000000000000000000000000000000000) / 2 ≤ (3179448261880059708987433704194073828719739159/3200000000000000000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (24839439545937966476464325814016201786872961/25000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (49678879091875932952928651628032403573745923/50000000000000000000000000000000000000000000 : ℚ) * (24839439545937966476464325814016201786872961/25000000000000000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (1589724130940029854493716852097036914359869591/1600000000000000000000000000000000000000000000 : ℚ) * (12419719772968983238232162907008100893436481/12500000000000000000000000000000000000000000 : ℚ) ≤ (99357758183751865905857303256064807147491849/100000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 24839439545937966476464325814016201786872961/25000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 99357758183751865905857303256064807147491849/100000000000000000000000000000000000000000000))
  rw [show (agmPair 5).1 = ((agmPair 4).1 + (agmPair 4).2) / 2 from agmPair_succ_fst 4,
    show (agmPair 5).2 = Real.sqrt ((agmPair 4).1 * (agmPair 4).2) from agmPair_succ_snd 4]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem agm_trap6 : ((198715516367503731811714606512129614294983689/200000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 6).1 ∧ (agmPair 6).1 ≤ ((6358896523760119417974867408388147657439478327/6400000000000000000000000000000000000000000000 : ℚ) : ℝ) ∧
    ((24839439545937966476464325814016201786872961/25000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 6).2 ∧ (agmPair 6).2 ≤ ((99357758183751865905857303256064807147491849/100000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h := agm_trap_step (a := (agmPair 5).1) (b := (agmPair 5).2)
    (alo := ((19871551636750373181171460651212961429498369/20000000000000000000000000000000000000000000 : ℚ) : ℝ)) (ahi := ((3179448261880059708987433704194073828719739159/3200000000000000000000000000000000000000000000 : ℚ) : ℝ)) (blo := ((24839439545937966476464325814016201786872961/25000000000000000000000000000000000000000000 : ℚ) : ℝ)) (bhi := ((99357758183751865905857303256064807147491849/100000000000000000000000000000000000000000000 : ℚ) : ℝ))
    (alo' := ((198715516367503731811714606512129614294983689/200000000000000000000000000000000000000000000 : ℚ) : ℝ)) (ahi' := ((6358896523760119417974867408388147657439478327/6400000000000000000000000000000000000000000000 : ℚ) : ℝ)) (blo' := ((24839439545937966476464325814016201786872961/25000000000000000000000000000000000000000000 : ℚ) : ℝ)) (bhi' := ((99357758183751865905857303256064807147491849/100000000000000000000000000000000000000000000 : ℚ) : ℝ))
    ⟨agm_trap5.1, agm_trap5.2.1⟩ ⟨agm_trap5.2.2.1, agm_trap5.2.2.2⟩
    ⟨(by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 19871551636750373181171460651212961429498369/20000000000000000000000000000000000000000000)), (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 24839439545937966476464325814016201786872961/25000000000000000000000000000000000000000000))⟩
    (by exact_mod_cast (by norm_num : (198715516367503731811714606512129614294983689/200000000000000000000000000000000000000000000 : ℚ) ≤ (19871551636750373181171460651212961429498369/20000000000000000000000000000000000000000000 + 24839439545937966476464325814016201786872961/25000000000000000000000000000000000000000000) / 2))
    (by exact_mod_cast (by norm_num : (3179448261880059708987433704194073828719739159/3200000000000000000000000000000000000000000000 + 99357758183751865905857303256064807147491849/100000000000000000000000000000000000000000000) / 2 ≤ (6358896523760119417974867408388147657439478327/6400000000000000000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (24839439545937966476464325814016201786872961/25000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (19871551636750373181171460651212961429498369/20000000000000000000000000000000000000000000 : ℚ) * (24839439545937966476464325814016201786872961/25000000000000000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (3179448261880059708987433704194073828719739159/3200000000000000000000000000000000000000000000 : ℚ) * (99357758183751865905857303256064807147491849/100000000000000000000000000000000000000000000 : ℚ) ≤ (99357758183751865905857303256064807147491849/100000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 24839439545937966476464325814016201786872961/25000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 99357758183751865905857303256064807147491849/100000000000000000000000000000000000000000000))
  rw [show (agmPair 6).1 = ((agmPair 5).1 + (agmPair 5).2) / 2 from agmPair_succ_fst 5,
    show (agmPair 6).2 = Real.sqrt ((agmPair 5).1 * (agmPair 5).2) from agmPair_succ_snd 5]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem agm_trap7 : ((397431032735007463623429213024259228589967377/400000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 7).1 ∧ (agmPair 7).1 ≤ ((12717793047520238835949734816776295314878956663/12800000000000000000000000000000000000000000000 : ℚ) : ℝ) ∧
    ((24839439545937966476464325814016201786872961/25000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 7).2 ∧ (agmPair 7).2 ≤ ((99357758183751865905857303256064807147491849/100000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h := agm_trap_step (a := (agmPair 6).1) (b := (agmPair 6).2)
    (alo := ((198715516367503731811714606512129614294983689/200000000000000000000000000000000000000000000 : ℚ) : ℝ)) (ahi := ((6358896523760119417974867408388147657439478327/6400000000000000000000000000000000000000000000 : ℚ) : ℝ)) (blo := ((24839439545937966476464325814016201786872961/25000000000000000000000000000000000000000000 : ℚ) : ℝ)) (bhi := ((99357758183751865905857303256064807147491849/100000000000000000000000000000000000000000000 : ℚ) : ℝ))
    (alo' := ((397431032735007463623429213024259228589967377/400000000000000000000000000000000000000000000 : ℚ) : ℝ)) (ahi' := ((12717793047520238835949734816776295314878956663/12800000000000000000000000000000000000000000000 : ℚ) : ℝ)) (blo' := ((24839439545937966476464325814016201786872961/25000000000000000000000000000000000000000000 : ℚ) : ℝ)) (bhi' := ((99357758183751865905857303256064807147491849/100000000000000000000000000000000000000000000 : ℚ) : ℝ))
    ⟨agm_trap6.1, agm_trap6.2.1⟩ ⟨agm_trap6.2.2.1, agm_trap6.2.2.2⟩
    ⟨(by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 198715516367503731811714606512129614294983689/200000000000000000000000000000000000000000000)), (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 24839439545937966476464325814016201786872961/25000000000000000000000000000000000000000000))⟩
    (by exact_mod_cast (by norm_num : (397431032735007463623429213024259228589967377/400000000000000000000000000000000000000000000 : ℚ) ≤ (198715516367503731811714606512129614294983689/200000000000000000000000000000000000000000000 + 24839439545937966476464325814016201786872961/25000000000000000000000000000000000000000000) / 2))
    (by exact_mod_cast (by norm_num : (6358896523760119417974867408388147657439478327/6400000000000000000000000000000000000000000000 + 99357758183751865905857303256064807147491849/100000000000000000000000000000000000000000000) / 2 ≤ (12717793047520238835949734816776295314878956663/12800000000000000000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (24839439545937966476464325814016201786872961/25000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (198715516367503731811714606512129614294983689/200000000000000000000000000000000000000000000 : ℚ) * (24839439545937966476464325814016201786872961/25000000000000000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (6358896523760119417974867408388147657439478327/6400000000000000000000000000000000000000000000 : ℚ) * (99357758183751865905857303256064807147491849/100000000000000000000000000000000000000000000 : ℚ) ≤ (99357758183751865905857303256064807147491849/100000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 24839439545937966476464325814016201786872961/25000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 99357758183751865905857303256064807147491849/100000000000000000000000000000000000000000000))
  rw [show (agmPair 7).1 = ((agmPair 6).1 + (agmPair 6).2) / 2 from agmPair_succ_fst 6,
    show (agmPair 7).2 = Real.sqrt ((agmPair 6).1 * (agmPair 6).2) from agmPair_succ_snd 6]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem agm_trap8 : ((794862065470014927246858426048518457179934753/800000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 8).1 ∧ (agmPair 8).1 ≤ ((5087117219008095534379893926710518125951582667/5120000000000000000000000000000000000000000000 : ℚ) : ℝ) ∧
    ((24839439545937966476464325814016201786872961/25000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 8).2 ∧ (agmPair 8).2 ≤ ((99357758183751865905857303256064807147491849/100000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h := agm_trap_step (a := (agmPair 7).1) (b := (agmPair 7).2)
    (alo := ((397431032735007463623429213024259228589967377/400000000000000000000000000000000000000000000 : ℚ) : ℝ)) (ahi := ((12717793047520238835949734816776295314878956663/12800000000000000000000000000000000000000000000 : ℚ) : ℝ)) (blo := ((24839439545937966476464325814016201786872961/25000000000000000000000000000000000000000000 : ℚ) : ℝ)) (bhi := ((99357758183751865905857303256064807147491849/100000000000000000000000000000000000000000000 : ℚ) : ℝ))
    (alo' := ((794862065470014927246858426048518457179934753/800000000000000000000000000000000000000000000 : ℚ) : ℝ)) (ahi' := ((5087117219008095534379893926710518125951582667/5120000000000000000000000000000000000000000000 : ℚ) : ℝ)) (blo' := ((24839439545937966476464325814016201786872961/25000000000000000000000000000000000000000000 : ℚ) : ℝ)) (bhi' := ((99357758183751865905857303256064807147491849/100000000000000000000000000000000000000000000 : ℚ) : ℝ))
    ⟨agm_trap7.1, agm_trap7.2.1⟩ ⟨agm_trap7.2.2.1, agm_trap7.2.2.2⟩
    ⟨(by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 397431032735007463623429213024259228589967377/400000000000000000000000000000000000000000000)), (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 24839439545937966476464325814016201786872961/25000000000000000000000000000000000000000000))⟩
    (by exact_mod_cast (by norm_num : (794862065470014927246858426048518457179934753/800000000000000000000000000000000000000000000 : ℚ) ≤ (397431032735007463623429213024259228589967377/400000000000000000000000000000000000000000000 + 24839439545937966476464325814016201786872961/25000000000000000000000000000000000000000000) / 2))
    (by exact_mod_cast (by norm_num : (12717793047520238835949734816776295314878956663/12800000000000000000000000000000000000000000000 + 99357758183751865905857303256064807147491849/100000000000000000000000000000000000000000000) / 2 ≤ (5087117219008095534379893926710518125951582667/5120000000000000000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (24839439545937966476464325814016201786872961/25000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (397431032735007463623429213024259228589967377/400000000000000000000000000000000000000000000 : ℚ) * (24839439545937966476464325814016201786872961/25000000000000000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (12717793047520238835949734816776295314878956663/12800000000000000000000000000000000000000000000 : ℚ) * (99357758183751865905857303256064807147491849/100000000000000000000000000000000000000000000 : ℚ) ≤ (99357758183751865905857303256064807147491849/100000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 24839439545937966476464325814016201786872961/25000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 99357758183751865905857303256064807147491849/100000000000000000000000000000000000000000000))
  rw [show (agmPair 8).1 = ((agmPair 7).1 + (agmPair 7).2) / 2 from agmPair_succ_fst 7,
    show (agmPair 8).2 = Real.sqrt ((agmPair 7).1 * (agmPair 7).2) from agmPair_succ_snd 7]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

def MLo : ℚ := 24839439545937966476464325814016201786872961 / 25000000000000000000000000000000000000000000

def MHi : ℚ := 5087117219008095534379893926710518125951582667 / 5120000000000000000000000000000000000000000000

theorem agmLimit_trap : (MLo : ℝ) ≤ agmLimit ∧ agmLimit ≤ (MHi : ℝ) := by
  refine ⟨le_trans ?_ (agm_b_le_limit 8), le_trans (agm_limit_le_a 8) ?_⟩
  · show ((24839439545937966476464325814016201786872961 / 25000000000000000000000000000000000000000000 : ℚ) : ℝ)
      ≤ (agmPair 8).2
    exact agm_trap8.2.2.1
  · show (agmPair 8).1
      ≤ ((5087117219008095534379893926710518125951582667 / 5120000000000000000000000000000000000000000000 : ℚ) : ℝ)
    exact agm_trap8.2.1

section Pi

theorem one_add_tan_sq {θ : ℝ} (hc : Real.cos θ ≠ 0) :
    1 + Real.tan θ ^ 2 = 1 / Real.cos θ ^ 2 := by
  rw [Real.tan_eq_sin_div_cos, div_pow]
  field_simp
  exact Real.cos_sq_add_sin_sq θ

theorem sqrt_one_add_tan_sq {θ : ℝ} (hθ : θ ∈ Set.Ioo (-(π / 2)) (π / 2)) :
    Real.sqrt (1 + Real.tan θ ^ 2) = 1 / Real.cos θ := by
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
  have h2 : Real.sqrt (1 / Real.cos θ ^ 2) = Real.sqrt ((1 / Real.cos θ) ^ 2) := by
    rw [div_pow, one_pow]
  rw [one_add_tan_sq hc.ne', h2, Real.sqrt_sq (one_div_nonneg.mpr hc.le)]

/-- The tan half-angle step in the stable form:
tan(θ/2) = tan θ / (√(1 + tan²θ) + 1). -/
theorem tan_half {θ : ℝ} (hθ0 : 0 < θ) (hθ2 : θ < π / 2) :
    Real.tan (θ / 2) = Real.tan θ / (Real.sqrt (1 + Real.tan θ ^ 2) + 1) := by
  have hmem : θ ∈ Set.Ioo (-(π / 2)) (π / 2) := ⟨by linarith [Real.pi_pos], hθ2⟩
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hmem
  have hc2 : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h := Real.sin_two_mul (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at h
  have hcos : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    have h := Real.cos_two_mul (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at h
  have key : Real.sin (θ / 2) * (1 + Real.cos θ)
      = Real.cos (θ / 2) * Real.sin θ := by
    rw [hsin, hcos]; ring
  have hsqrt : Real.sqrt (1 + Real.tan θ ^ 2) = 1 / Real.cos θ :=
    sqrt_one_add_tan_sq hmem
  rw [hsqrt, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  have e1 : (Real.sin θ / Real.cos θ) / (1 / Real.cos θ + 1)
      = Real.sin θ / (1 + Real.cos θ) := by
    field_simp [hc.ne']
  rw [e1, eq_div_iff (ne_of_gt (by linarith [hc] : (0 : ℝ) < 1 + Real.cos θ)),
    div_mul_eq_mul_div, div_eq_iff hc2.ne']
  linear_combination key

/-- The real tan iterates: tanSeq n = tan(π / 2^(n+2)). -/
noncomputable def tanSeq : ℕ → ℝ := fun n => Real.tan (π / 2 ^ (n + 2))

theorem tanSeq_zero : tanSeq 0 = 1 := by
  have h : tanSeq 0 = Real.tan (π / 4) := by
    show Real.tan (π / 2 ^ (0 + 2)) = Real.tan (π / 4)
    congr 1
    norm_num
  rw [h, Real.tan_pi_div_four]

theorem tanSeq_succ (n : ℕ) :
    tanSeq (n + 1) = tanSeq n / (Real.sqrt (1 + tanSeq n ^ 2) + 1) := by
  have hθ : (π : ℝ) / 2 ^ (n + 1 + 2) = (π / 2 ^ (n + 2)) / 2 := by
    rw [show n + 1 + 2 = (n + 2) + 1 by ring, pow_succ]
    field_simp
  have hpos : (0 : ℝ) < π / 2 ^ (n + 2) :=
    div_pos Real.pi_pos (by positivity)
  have hlt : π / 2 ^ (n + 2) < π / 2 := by
    have h1 : (π : ℝ) / 2 ^ (n + 2) ≤ π / 4 := by
      rw [show n + 2 = 2 + n by ring, pow_add,
        div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 2 * 2 ^ n)
          (by norm_num : (0 : ℝ) < 4)]
      have h2 : (1 : ℝ) ≤ 2 ^ n := by
        have hh := Nat.one_le_pow n 2 (by norm_num)
        exact_mod_cast hh
      nlinarith [Real.pi_pos, h2]
    linarith [Real.pi_pos]
  show Real.tan (π / 2 ^ (n + 1 + 2)) = tanSeq n / (Real.sqrt (1 + tanSeq n ^ 2) + 1)
  rw [hθ]
  exact tan_half hpos hlt

/-- One tan step, trapped: if t lies in the rational box and the
rational u-box traps √(1 + t²) (via the squared side conditions),
then t/(√(1+t²)+1) lies in the next rational box. -/
theorem tan_trap_step {t tlo thi tlo' thi' ulo uhi : ℝ}
    (ht : tlo ≤ t ∧ t ≤ thi) (hpos : 0 < tlo)
    (hsq_lo : ulo ^ 2 ≤ 1 + tlo ^ 2) (hsq_hi : 1 + thi ^ 2 ≤ uhi ^ 2)
    (hulo : 0 ≤ ulo) (huhi : 0 ≤ uhi)
    (hlo' : tlo' ≤ tlo / (uhi + 1)) (hhi' : thi / (ulo + 1) ≤ thi') :
    tlo' ≤ t / (Real.sqrt (1 + t ^ 2) + 1)
      ∧ t / (Real.sqrt (1 + t ^ 2) + 1) ≤ thi' := by
  have hu_lo : ulo ≤ Real.sqrt (1 + t ^ 2) :=
    le_sqrt_of_sq_le hulo
      (le_trans hsq_lo (by
        have h := pow_le_pow_left₀ hpos.le ht.1 2
        linarith))
  have hu_hi : Real.sqrt (1 + t ^ 2) ≤ uhi :=
    sqrt_le_of_le_sq huhi
      (le_trans (by
        have h := pow_le_pow_left₀ (le_trans hpos.le ht.1) ht.2 2
        linarith) hsq_hi)
  have hupos : (0 : ℝ) < Real.sqrt (1 + t ^ 2) + 1 := by
    linarith [Real.sqrt_nonneg (1 + t ^ 2)]
  refine ⟨le_trans hlo' ?_, le_trans ?_ hhi'⟩
  · exact div_le_div₀ (le_trans hpos.le ht.1) ht.1 hupos (by linarith [hu_hi])
  · exact div_le_div₀ (le_trans (le_trans hpos.le ht.1) ht.2) ht.2 (by linarith [hulo])
      (by linarith [hu_lo])

def tLo66 : ℚ := 10644129937770483091672488112161170989950327 / 1000000000000000000000000000000000000000000000000000000000000000

def tHi66 : ℚ := 10644129937770483091672488112161170989950329 / 1000000000000000000000000000000000000000000000000000000000000000

def uLoF : ℚ := 250000000000000000000000000000000000000014162187766517733531705067 / 250000000000000000000000000000000000000000000000000000000000000000

def uHiF : ℚ := 1000000000000000000000000000000000000000056648751066070934126820269 / 1000000000000000000000000000000000000000000000000000000000000000000

def piLo : ℚ := 1047197551196597746154214461093167628065762588160178374840418304000 / 333333333333333333333333333333333333333352216250355356978042273423

def piHi : ℚ := 340612158008655458933519619589157471678410528 / 108420217248550443400745280086994171142578125

theorem tan_trap0 : (1 : ℝ) ≤ tanSeq 0 ∧ tanSeq 0 ≤ 1 := by
  rw [tanSeq_zero]
  exact ⟨le_refl 1, le_refl 1⟩

end Pi
theorem tan_trap1 : ((414213562373095048801688724209698078569671875376948073176679737/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 1 ∧ tanSeq 1 ≤ ((207106781186547524400844362104849039284835937688474036588339869/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 1 = tanSeq 0 / (Real.sqrt (1 + tanSeq 0 ^ 2) + 1) := tanSeq_succ 0
  rw [h2]
  exact tan_trap_step (ulo := ((141421356237309504880168872420969807856967187537694807317667973799/100000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1414213562373095048801688724209698078569671875376948073176679737991/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap0
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 1/1))
    (by exact_mod_cast (by norm_num : (141421356237309504880168872420969807856967187537694807317667973799/100000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (1/1 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (1/1 : ℚ) ^ 2 ≤ (1414213562373095048801688724209698078569671875376948073176679737991/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 141421356237309504880168872420969807856967187537694807317667973799/100000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1414213562373095048801688724209698078569671875376948073176679737991/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (414213562373095048801688724209698078569671875376948073176679737/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 1/1 / (1414213562373095048801688724209698078569671875376948073176679737991/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 1/1 / (141421356237309504880168872420969807856967187537694807317667973799/100000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (207106781186547524400844362104849039284835937688474036588339869/500000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap2 : ((39782473475931601382319524528935245719570100264318196384223399/200000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 2 ∧ tanSeq 2 ≤ ((49728091844914501727899405661169057149462625330397745480279249/250000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 2 = tanSeq 1 / (Real.sqrt (1 + tanSeq 1 ^ 2) + 1) := tanSeq_succ 1
  rw [h2]
  exact tan_trap_step (ulo := ((541196100146196984399723205366389420061072063378015444681297095463/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((108239220029239396879944641073277884012214412675603088936259419131/100000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap1
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 414213562373095048801688724209698078569671875376948073176679737/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (541196100146196984399723205366389420061072063378015444681297095463/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (414213562373095048801688724209698078569671875376948073176679737/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (207106781186547524400844362104849039284835937688474036588339869/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (108239220029239396879944641073277884012214412675603088936259419131/100000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 541196100146196984399723205366389420061072063378015444681297095463/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 108239220029239396879944641073277884012214412675603088936259419131/100000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (39782473475931601382319524528935245719570100264318196384223399/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 414213562373095048801688724209698078569671875376948073176679737/1000000000000000000000000000000000000000000000000000000000000000 / (108239220029239396879944641073277884012214412675603088936259419131/100000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 207106781186547524400844362104849039284835937688474036588339869/500000000000000000000000000000000000000000000000000000000000000 / (541196100146196984399723205366389420061072063378015444681297095463/500000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (49728091844914501727899405661169057149462625330397745480279249/250000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap3 : ((2462285083929106326929938032283185807326311267480067399522903/25000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 3 ∧ tanSeq 3 ≤ ((49245701678582126538598760645663716146526225349601347990458061/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 3 = tanSeq 2 / (Real.sqrt (1 + tanSeq 2 ^ 2) + 1) := tanSeq_succ 2
  rw [h2]
  exact tan_trap_step (ulo := ((101959115820831833788387960797568782736523698381787073945288587389/100000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((509795579104159168941939803987843913682618491908935369726442937043/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap2
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 39782473475931601382319524528935245719570100264318196384223399/200000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (101959115820831833788387960797568782736523698381787073945288587389/100000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (39782473475931601382319524528935245719570100264318196384223399/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (49728091844914501727899405661169057149462625330397745480279249/250000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (509795579104159168941939803987843913682618491908935369726442937043/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 101959115820831833788387960797568782736523698381787073945288587389/100000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 509795579104159168941939803987843913682618491908935369726442937043/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (2462285083929106326929938032283185807326311267480067399522903/25000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 39782473475931601382319524528935245719570100264318196384223399/200000000000000000000000000000000000000000000000000000000000000 / (509795579104159168941939803987843913682618491908935369726442937043/500000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 49728091844914501727899405661169057149462625330397745480279249/250000000000000000000000000000000000000000000000000000000000000 / (101959115820831833788387960797568782736523698381787073945288587389/100000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (49245701678582126538598760645663716146526225349601347990458061/500000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap4 : ((24563424884733627052671660635656808539847875776197343372197989/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 4 ∧ tanSeq 4 ≤ ((2456342488473362705267166063565680853984787577619734337219799/50000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 4 = tanSeq 3 / (Real.sqrt (1 + tanSeq 3 ^ 2) + 1) := tanSeq_succ 3
  rw [h2]
  exact tan_trap_step (ulo := ((502419286188155705511670119280120922478593371939629701004154306873/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1004838572376311411023340238560241844957186743879259402008308613943/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap3
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 2462285083929106326929938032283185807326311267480067399522903/25000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (502419286188155705511670119280120922478593371939629701004154306873/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (2462285083929106326929938032283185807326311267480067399522903/25000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (49245701678582126538598760645663716146526225349601347990458061/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1004838572376311411023340238560241844957186743879259402008308613943/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 502419286188155705511670119280120922478593371939629701004154306873/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1004838572376311411023340238560241844957186743879259402008308613943/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (24563424884733627052671660635656808539847875776197343372197989/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 2462285083929106326929938032283185807326311267480067399522903/25000000000000000000000000000000000000000000000000000000000000 / (1004838572376311411023340238560241844957186743879259402008308613943/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 49245701678582126538598760645663716146526225349601347990458061/500000000000000000000000000000000000000000000000000000000000000 / (502419286188155705511670119280120922478593371939629701004154306873/500000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (2456342488473362705267166063565680853984787577619734337219799/50000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap5 : ((1227431105446272205228987698045436059623059935846994360769221/50000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 5 ∧ tanSeq 5 ≤ ((12274311054462722052289876980454360596230599358469943607692211/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 5 = tanSeq 4 / (Real.sqrt (1 + tanSeq 4 ^ 2) + 1) := tanSeq_succ 4
  rw [h2]
  exact tan_trap_step (ulo := ((500602998235196301345504106766382396117586325995918628665374936951/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1001205996470392602691008213532764792235172651991837257330749874001/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap4
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 24563424884733627052671660635656808539847875776197343372197989/500000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (500602998235196301345504106766382396117586325995918628665374936951/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (24563424884733627052671660635656808539847875776197343372197989/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (2456342488473362705267166063565680853984787577619734337219799/50000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1001205996470392602691008213532764792235172651991837257330749874001/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500602998235196301345504106766382396117586325995918628665374936951/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1001205996470392602691008213532764792235172651991837257330749874001/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1227431105446272205228987698045436059623059935846994360769221/50000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 24563424884733627052671660635656808539847875776197343372197989/500000000000000000000000000000000000000000000000000000000000000 / (1001205996470392602691008213532764792235172651991837257330749874001/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 2456342488473362705267166063565680853984787577619734337219799/50000000000000000000000000000000000000000000000000000000000000 / (500602998235196301345504106766382396117586325995918628665374936951/500000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (12274311054462722052289876980454360596230599358469943607692211/500000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap6 : ((12272462379566275230887553234270796445267702282123372592005961/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 6 ∧ tanSeq 6 ≤ ((12272462379566275230887553234270796445267702282123372592005963/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 6 = tanSeq 5 / (Real.sqrt (1 + tanSeq 5 ^ 2) + 1) := tanSeq_succ 5
  rw [h2]
  exact tan_trap_step (ulo := ((500150636020650988214771012710976584959749130103403596773591996833/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((250075318010325494107385506355488292479874565051701798386795998429/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap5
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 1227431105446272205228987698045436059623059935846994360769221/50000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (500150636020650988214771012710976584959749130103403596773591996833/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (1227431105446272205228987698045436059623059935846994360769221/50000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (12274311054462722052289876980454360596230599358469943607692211/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (250075318010325494107385506355488292479874565051701798386795998429/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500150636020650988214771012710976584959749130103403596773591996833/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250075318010325494107385506355488292479874565051701798386795998429/250000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (12272462379566275230887553234270796445267702282123372592005961/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 1227431105446272205228987698045436059623059935846994360769221/50000000000000000000000000000000000000000000000000000000000000 / (250075318010325494107385506355488292479874565051701798386795998429/250000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 12274311054462722052289876980454360596230599358469943607692211/500000000000000000000000000000000000000000000000000000000000000 / (500150636020650988214771012710976584959749130103403596773591996833/500000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (12272462379566275230887553234270796445267702282123372592005963/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap7 : ((3068000078811700982147182800655417645602696309556067902540341/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 7 ∧ tanSeq 7 ≤ ((1534000039405850491073591400327708822801348154778033951270171/250000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 7 = tanSeq 6 / (Real.sqrt (1 + tanSeq 6 ^ 2) + 1) := tanSeq_succ 6
  rw [h2]
  exact tan_trap_step (ulo := ((1000075303831095445935562781558109856950063307966899461290019575393/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000075303831095445935562781558109856950063307966899461290019575419/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap6
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 12272462379566275230887553234270796445267702282123372592005961/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000075303831095445935562781558109856950063307966899461290019575393/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (12272462379566275230887553234270796445267702282123372592005961/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (12272462379566275230887553234270796445267702282123372592005963/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000075303831095445935562781558109856950063307966899461290019575419/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000075303831095445935562781558109856950063307966899461290019575393/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000075303831095445935562781558109856950063307966899461290019575419/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (3068000078811700982147182800655417645602696309556067902540341/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 12272462379566275230887553234270796445267702282123372592005961/1000000000000000000000000000000000000000000000000000000000000000 / (1000075303831095445935562781558109856950063307966899461290019575419/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 12272462379566275230887553234270796445267702282123372592005963/1000000000000000000000000000000000000000000000000000000000000000 / (1000075303831095445935562781558109856950063307966899461290019575393/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (1534000039405850491073591400327708822801348154778033951270171/250000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap8 : ((383496400177833123384239460265217286595736506116039621998209/125000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 8 ∧ tanSeq 8 ≤ ((1533985600711332493536957841060869146382946024464158487992837/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 8 = tanSeq 7 / (Real.sqrt (1 + tanSeq 7 ^ 2) + 1) := tanSeq_succ 7
  rw [h2]
  exact tan_trap_step (ulo := ((50000941253588775676512870469186533538523133757983106899905873743/50000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((500009412535887756765128704691865335385231337579831068999058737437/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap7
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 3068000078811700982147182800655417645602696309556067902540341/500000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (50000941253588775676512870469186533538523133757983106899905873743/50000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (3068000078811700982147182800655417645602696309556067902540341/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (1534000039405850491073591400327708822801348154778033951270171/250000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (500009412535887756765128704691865335385231337579831068999058737437/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 50000941253588775676512870469186533538523133757983106899905873743/50000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500009412535887756765128704691865335385231337579831068999058737437/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (383496400177833123384239460265217286595736506116039621998209/125000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 3068000078811700982147182800655417645602696309556067902540341/500000000000000000000000000000000000000000000000000000000000000 / (500009412535887756765128704691865335385231337579831068999058737437/500000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 1534000039405850491073591400327708822801348154778033951270171/250000000000000000000000000000000000000000000000000000000000000 / (50000941253588775676512870469186533538523133757983106899905873743/50000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (1533985600711332493536957841060869146382946024464158487992837/500000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap9 : ((1533981991088666528492720818350437473357476121075220197339827/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 9 ∧ tanSeq 9 ≤ ((1533981991088666528492720818350437473357476121075220197339829/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 9 = tanSeq 8 / (Real.sqrt (1 + tanSeq 8 ^ 2) + 1) := tanSeq_succ 8
  rw [h2]
  exact tan_trap_step (ulo := ((500002353106286080514012671712044089393262973764259429598579609923/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000004706212572161028025343424088178786525947528518859197159219853/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap8
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 383496400177833123384239460265217286595736506116039621998209/125000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (500002353106286080514012671712044089393262973764259429598579609923/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (383496400177833123384239460265217286595736506116039621998209/125000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (1533985600711332493536957841060869146382946024464158487992837/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000004706212572161028025343424088178786525947528518859197159219853/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500002353106286080514012671712044089393262973764259429598579609923/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000004706212572161028025343424088178786525947528518859197159219853/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1533981991088666528492720818350437473357476121075220197339827/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 383496400177833123384239460265217286595736506116039621998209/125000000000000000000000000000000000000000000000000000000000000 / (1000004706212572161028025343424088178786525947528518859197159219853/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 1533985600711332493536957841060869146382946024464158487992837/500000000000000000000000000000000000000000000000000000000000000 / (500002353106286080514012671712044089393262973764259429598579609923/500000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (1533981991088666528492720818350437473357476121075220197339829/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap10 : ((47936909021443287823325481976745235662177007751025050970327/62500000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 10 ∧ tanSeq 10 ≤ ((383495272171546302586603855813961885297416062008200407762617/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 10 = tanSeq 9 / (Real.sqrt (1 + tanSeq 9 ^ 2) + 1) := tanSeq_succ 9
  rw [h2]
  exact tan_trap_step (ulo := ((250000294137420589399342633654584024628903186380905527248616558331/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((62500073534355147349835658413646006157225796595226381812154139583/62500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap9
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 1533981991088666528492720818350437473357476121075220197339827/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (250000294137420589399342633654584024628903186380905527248616558331/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (1533981991088666528492720818350437473357476121075220197339827/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (1533981991088666528492720818350437473357476121075220197339829/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (62500073534355147349835658413646006157225796595226381812154139583/62500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250000294137420589399342633654584024628903186380905527248616558331/250000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 62500073534355147349835658413646006157225796595226381812154139583/62500000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (47936909021443287823325481976745235662177007751025050970327/62500000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 1533981991088666528492720818350437473357476121075220197339827/1000000000000000000000000000000000000000000000000000000000000000 / (62500073534355147349835658413646006157225796595226381812154139583/62500000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 1533981991088666528492720818350437473357476121075220197339829/1000000000000000000000000000000000000000000000000000000000000000 / (250000294137420589399342633654584024628903186380905527248616558331/250000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (383495272171546302586603855813961885297416062008200407762617/500000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap11 : ((191747607885720494172867092038609830536605651026129539754651/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 11 ∧ tanSeq 11 ≤ ((47936901971430123543216773009652457634151412756532384938663/125000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 11 = tanSeq 10 / (Real.sqrt (1 + tanSeq 10 ^ 2) + 1) := tanSeq_succ 10
  rw [h2]
  exact tan_trap_step (ulo := ((125000036767150537188659495709677995515447795233128397917147763461/125000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((100000029413720429750927596567742396412358236186502718333718210769/100000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap10
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 47936909021443287823325481976745235662177007751025050970327/62500000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (125000036767150537188659495709677995515447795233128397917147763461/125000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (47936909021443287823325481976745235662177007751025050970327/62500000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (383495272171546302586603855813961885297416062008200407762617/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (100000029413720429750927596567742396412358236186502718333718210769/100000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 125000036767150537188659495709677995515447795233128397917147763461/125000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 100000029413720429750927596567742396412358236186502718333718210769/100000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (191747607885720494172867092038609830536605651026129539754651/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 47936909021443287823325481976745235662177007751025050970327/62500000000000000000000000000000000000000000000000000000000000 / (100000029413720429750927596567742396412358236186502718333718210769/100000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 383495272171546302586603855813961885297416062008200407762617/500000000000000000000000000000000000000000000000000000000000000 / (125000036767150537188659495709677995515447795233128397917147763461/125000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (47936901971430123543216773009652457634151412756532384938663/125000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap12 : ((95873800417854442572888780431545527917038519898786899045803/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 12 ∧ tanSeq 12 ≤ ((23968450104463610643222195107886381979259629974696724761451/125000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 12 = tanSeq 11 / (Real.sqrt (1 + tanSeq 11 ^ 2) + 1) := tanSeq_succ 11
  rw [h2]
  exact tan_trap_step (ulo := ((250000018383571889036579322003215101575517454419862482268191314273/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((500000036767143778073158644006430203151034908839724964536382628547/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap11
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 191747607885720494172867092038609830536605651026129539754651/500000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (250000018383571889036579322003215101575517454419862482268191314273/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (191747607885720494172867092038609830536605651026129539754651/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (47936901971430123543216773009652457634151412756532384938663/125000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (500000036767143778073158644006430203151034908839724964536382628547/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250000018383571889036579322003215101575517454419862482268191314273/250000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000036767143778073158644006430203151034908839724964536382628547/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (95873800417854442572888780431545527917038519898786899045803/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 191747607885720494172867092038609830536605651026129539754651/500000000000000000000000000000000000000000000000000000000000000 / (500000036767143778073158644006430203151034908839724964536382628547/500000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 47936901971430123543216773009652457634151412756532384938663/125000000000000000000000000000000000000000000000000000000000000 / (250000018383571889036579322003215101575517454419862482268191314273/250000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (23968450104463610643222195107886381979259629974696724761451/125000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap13 : ((1917475990732060800922960931451461084249649283329452537939/20000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 13 ∧ tanSeq 13 ≤ ((11984224942075380005768505821571631776560308020809078362119/125000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 13 = tanSeq 12 / (Real.sqrt (1 + tanSeq 12 ^ 2) + 1) := tanSeq_succ 12
  rw [h2]
  exact tan_trap_step (ulo := ((500000009191785522073665603488534553339391125693807376177247522563/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((125000002297946380518416400872133638334847781423451844044311880641/125000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap12
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 95873800417854442572888780431545527917038519898786899045803/500000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (500000009191785522073665603488534553339391125693807376177247522563/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (95873800417854442572888780431545527917038519898786899045803/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (23968450104463610643222195107886381979259629974696724761451/125000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (125000002297946380518416400872133638334847781423451844044311880641/125000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000009191785522073665603488534553339391125693807376177247522563/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 125000002297946380518416400872133638334847781423451844044311880641/125000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1917475990732060800922960931451461084249649283329452537939/20000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 95873800417854442572888780431545527917038519898786899045803/500000000000000000000000000000000000000000000000000000000000000 / (125000002297946380518416400872133638334847781423451844044311880641/125000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 23968450104463610643222195107886381979259629974696724761451/125000000000000000000000000000000000000000000000000000000000000 / (500000009191785522073665603488534553339391125693807376177247522563/500000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (11984224942075380005768505821571631776560308020809078362119/125000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap14 : ((9587379931629019245206552620761986085101986746763672559671/200000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 14 ∧ tanSeq 14 ≤ ((47936899658145096226032763103809930425509933733818362798357/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 14 = tanSeq 13 / (Real.sqrt (1 + tanSeq 13 ^ 2) + 1) := tanSeq_succ 13
  rw [h2]
  exact tan_trap_step (ulo := ((200000000919178541646251551071627474235967689395679748433066291031/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000000004595892708231257755358137371179838446978398742165331455157/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap13
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 1917475990732060800922960931451461084249649283329452537939/20000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (200000000919178541646251551071627474235967689395679748433066291031/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (1917475990732060800922960931451461084249649283329452537939/20000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (11984224942075380005768505821571631776560308020809078362119/125000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000000004595892708231257755358137371179838446978398742165331455157/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 200000000919178541646251551071627474235967689395679748433066291031/200000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000004595892708231257755358137371179838446978398742165331455157/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (9587379931629019245206552620761986085101986746763672559671/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 1917475990732060800922960931451461084249649283329452537939/20000000000000000000000000000000000000000000000000000000000000 / (1000000004595892708231257755358137371179838446978398742165331455157/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 11984224942075380005768505821571631776560308020809078362119/125000000000000000000000000000000000000000000000000000000000000 / (200000000919178541646251551071627474235967689395679748433066291031/200000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (47936899658145096226032763103809930425509933733818362798357/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap15 : ((4793689963060599037169752988946294712257827727430504447011/200000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 15 ∧ tanSeq 15 ≤ ((23968449815302995185848764944731473561289138637152522235057/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 15 = tanSeq 14 / (Real.sqrt (1 + tanSeq 14 ^ 2) + 1) := tanSeq_succ 14
  rw [h2]
  exact tan_trap_step (ulo := ((1000000001148973173757466044702945449176245268027443302102703138211/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((250000000287243293439366511175736362294061317006860825525675784553/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap14
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 9587379931629019245206552620761986085101986746763672559671/200000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000001148973173757466044702945449176245268027443302102703138211/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (9587379931629019245206552620761986085101986746763672559671/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (47936899658145096226032763103809930425509933733818362798357/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (250000000287243293439366511175736362294061317006860825525675784553/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000001148973173757466044702945449176245268027443302102703138211/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250000000287243293439366511175736362294061317006860825525675784553/250000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (4793689963060599037169752988946294712257827727430504447011/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 9587379931629019245206552620761986085101986746763672559671/200000000000000000000000000000000000000000000000000000000000000 / (250000000287243293439366511175736362294061317006860825525675784553/250000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 47936899658145096226032763103809930425509933733818362798357/1000000000000000000000000000000000000000000000000000000000000000 / (1000000001148973173757466044702945449176245268027443302102703138211/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (23968449815302995185848764944731473561289138637152522235057/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap16 : ((1498028113241287934813954349331332664948141093003157736787/125000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 16 ∧ tanSeq 16 ≤ ((5992112452965151739255817397325330659792564372012630947149/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 16 = tanSeq 15 / (Real.sqrt (1 + tanSeq 15 ^ 2) + 1) := tanSeq_succ 15
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000287243293233094737265051799358701465575368213528081225483/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((250000000071810823308273684316262949839675366393842053382020306371/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap15
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 4793689963060599037169752988946294712257827727430504447011/200000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000287243293233094737265051799358701465575368213528081225483/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (4793689963060599037169752988946294712257827727430504447011/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (23968449815302995185848764944731473561289138637152522235057/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (250000000071810823308273684316262949839675366393842053382020306371/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000287243293233094737265051799358701465575368213528081225483/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250000000071810823308273684316262949839675366393842053382020306371/250000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1498028113241287934813954349331332664948141093003157736787/125000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 4793689963060599037169752988946294712257827727430504447011/200000000000000000000000000000000000000000000000000000000000000 / (250000000071810823308273684316262949839675366393842053382020306371/250000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 23968449815302995185848764944731473561289138637152522235057/1000000000000000000000000000000000000000000000000000000000000000 / (1000000000287243293233094737265051799358701465575368213528081225483/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (5992112452965151739255817397325330659792564372012630947149/500000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap17 : ((1198422490550000495000114815002336788252881779993804025303/200000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 17 ∧ tanSeq 17 ≤ ((5992112452750002475000574075011683941264408899969020126517/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 17 = tanSeq 16 / (Real.sqrt (1 + tanSeq 16 ^ 2) + 1) := tanSeq_succ 16
  rw [h2]
  exact tan_trap_step (ulo := ((200000000014362164659076339691627946182068084202854939335646126793/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((500000000035905411647690849229069865455170210507137348339115316983/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap16
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 1498028113241287934813954349331332664948141093003157736787/125000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (200000000014362164659076339691627946182068084202854939335646126793/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (1498028113241287934813954349331332664948141093003157736787/125000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (5992112452965151739255817397325330659792564372012630947149/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (500000000035905411647690849229069865455170210507137348339115316983/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 200000000014362164659076339691627946182068084202854939335646126793/200000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000035905411647690849229069865455170210507137348339115316983/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1198422490550000495000114815002336788252881779993804025303/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 1498028113241287934813954349331332664948141093003157736787/125000000000000000000000000000000000000000000000000000000000000 / (500000000035905411647690849229069865455170210507137348339115316983/500000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 5992112452965151739255817397325330659792564372012630947149/500000000000000000000000000000000000000000000000000000000000000 / (200000000014362164659076339691627946182068084202854939335646126793/200000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (5992112452750002475000574075011683941264408899969020126517/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap18 : ((299605622634810757946983006401007764040177333959638906421/100000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 18 ∧ tanSeq 18 ≤ ((749014056587026894867457516002519410100443334899097266053/250000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 18 = tanSeq 17 / (Real.sqrt (1 + tanSeq 17 ^ 2) + 1) := tanSeq_succ 17
  rw [h2]
  exact tan_trap_step (ulo := ((200000000003590541164607935099715741828412104310641482594897769831/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((250000000004488176455759918874644677285515130388301853243622212289/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap17
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 1198422490550000495000114815002336788252881779993804025303/200000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (200000000003590541164607935099715741828412104310641482594897769831/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (1198422490550000495000114815002336788252881779993804025303/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (5992112452750002475000574075011683941264408899969020126517/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (250000000004488176455759918874644677285515130388301853243622212289/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 200000000003590541164607935099715741828412104310641482594897769831/200000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250000000004488176455759918874644677285515130388301853243622212289/250000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (299605622634810757946983006401007764040177333959638906421/100000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 1198422490550000495000114815002336788252881779993804025303/200000000000000000000000000000000000000000000000000000000000000 / (250000000004488176455759918874644677285515130388301853243622212289/250000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 5992112452750002475000574075011683941264408899969020126517/1000000000000000000000000000000000000000000000000000000000000000 / (200000000003590541164607935099715741828412104310641482594897769831/200000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (749014056587026894867457516002519410100443334899097266053/250000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap19 : ((1498028113170692082481153174124110735909287936611276614701/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 19 ∧ tanSeq 19 ≤ ((1498028113170692082481153174124110735909287936611276614703/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 19 = tanSeq 18 / (Real.sqrt (1 + tanSeq 18 ^ 2) + 1) := tanSeq_succ 18
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000004488176455709559554900170773881068704279668253304695109/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((100000000000448817645570955955490017077388106870427966825330469511/100000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap18
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 299605622634810757946983006401007764040177333959638906421/100000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000004488176455709559554900170773881068704279668253304695109/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (299605622634810757946983006401007764040177333959638906421/100000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (749014056587026894867457516002519410100443334899097266053/250000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (100000000000448817645570955955490017077388106870427966825330469511/100000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000004488176455709559554900170773881068704279668253304695109/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 100000000000448817645570955955490017077388106870427966825330469511/100000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1498028113170692082481153174124110735909287936611276614701/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 299605622634810757946983006401007764040177333959638906421/100000000000000000000000000000000000000000000000000000000000000 / (100000000000448817645570955955490017077388106870427966825330469511/100000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 749014056587026894867457516002519410100443334899097266053/250000000000000000000000000000000000000000000000000000000000000 / (1000000000004488176455709559554900170773881068704279668253304695109/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (1498028113170692082481153174124110735909287936611276614703/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap20 : ((374507028292462913916928884660439081981602830098574316761/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 20 ∧ tanSeq 20 ≤ ((187253514146231456958464442330219540990801415049287158381/250000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 20 = tanSeq 19 / (Real.sqrt (1 + tanSeq 19 ^ 2) + 1) := tanSeq_succ 19
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000001122044113924242431241054121844092488587956387242463811/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((250000000000280511028481060607810263530461023122146989096810615953/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap19
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 1498028113170692082481153174124110735909287936611276614701/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000001122044113924242431241054121844092488587956387242463811/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (1498028113170692082481153174124110735909287936611276614701/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (1498028113170692082481153174124110735909287936611276614703/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (250000000000280511028481060607810263530461023122146989096810615953/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000001122044113924242431241054121844092488587956387242463811/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250000000000280511028481060607810263530461023122146989096810615953/250000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (374507028292462913916928884660439081981602830098574316761/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 1498028113170692082481153174124110735909287936611276614701/1000000000000000000000000000000000000000000000000000000000000000 / (250000000000280511028481060607810263530461023122146989096810615953/250000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 1498028113170692082481153174124110735909287936611276614703/1000000000000000000000000000000000000000000000000000000000000000 / (1000000000001122044113924242431241054121844092488587956387242463811/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (187253514146231456958464442330219540990801415049287158381/250000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap21 : ((14980281131696415489643563065829100761164486509300459407/40000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 21 ∧ tanSeq 21 ≤ ((374507028292410387241089076645727519029112162732511485177/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 21 = tanSeq 20 / (Real.sqrt (1 + tanSeq 20 ^ 2) + 1) := tanSeq_succ 20
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000000280511028480863891717514917942995853403546602088951161/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((500000000000140255514240431945858757458971497926701773301044475581/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap20
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 374507028292462913916928884660439081981602830098574316761/500000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000000280511028480863891717514917942995853403546602088951161/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (374507028292462913916928884660439081981602830098574316761/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (187253514146231456958464442330219540990801415049287158381/250000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (500000000000140255514240431945858757458971497926701773301044475581/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000280511028480863891717514917942995853403546602088951161/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000000140255514240431945858757458971497926701773301044475581/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (14980281131696415489643563065829100761164486509300459407/40000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 374507028292462913916928884660439081981602830098574316761/500000000000000000000000000000000000000000000000000000000000000 / (500000000000140255514240431945858757458971497926701773301044475581/500000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 187253514146231456958464442330219540990801415049287158381/250000000000000000000000000000000000000000000000000000000000000 / (1000000000000280511028480863891717514917942995853403546602088951161/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (374507028292410387241089076645727519029112162732511485177/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap22 : ((187253514146198627786064563702366551255085872908895885543/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 22 ∧ tanSeq 22 ≤ ((37450702829239725557212912740473310251017174581779177109/200000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 22 = tanSeq 21 / (Real.sqrt (1 + tanSeq 21 ^ 2) + 1) := tanSeq_succ 21
  rw [h2]
  exact tan_trap_step (ulo := ((250000000000017531939280050919543395487930564192290216216383289177/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000000000000070127757120203678173581951722256769160864865533156709/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap21
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 14980281131696415489643563065829100761164486509300459407/40000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (250000000000017531939280050919543395487930564192290216216383289177/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (14980281131696415489643563065829100761164486509300459407/40000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (374507028292410387241089076645727519029112162732511485177/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000000000000070127757120203678173581951722256769160864865533156709/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250000000000017531939280050919543395487930564192290216216383289177/250000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000070127757120203678173581951722256769160864865533156709/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (187253514146198627786064563702366551255085872908895885543/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 14980281131696415489643563065829100761164486509300459407/40000000000000000000000000000000000000000000000000000000000000 / (1000000000000070127757120203678173581951722256769160864865533156709/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 374507028292410387241089076645727519029112162732511485177/1000000000000000000000000000000000000000000000000000000000000000 / (250000000000017531939280050919543395487930564192290216216383289177/250000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (37450702829239725557212912740473310251017174581779177109/200000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap23 : ((11703344634137311645465285633348506734971779231574912833/125000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 23 ∧ tanSeq 23 ≤ ((46813378536549246581861142533394026939887116926299651333/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 23 = tanSeq 22 / (Real.sqrt (1 + tanSeq 22 ^ 2) + 1) := tanSeq_succ 22
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000000017531939280050151121158189484703500623605827639489341/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((500000000000008765969640025075560579094742351750311802913819744671/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap22
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 187253514146198627786064563702366551255085872908895885543/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000000017531939280050151121158189484703500623605827639489341/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (187253514146198627786064563702366551255085872908895885543/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (37450702829239725557212912740473310251017174581779177109/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (500000000000008765969640025075560579094742351750311802913819744671/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000017531939280050151121158189484703500623605827639489341/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000000008765969640025075560579094742351750311802913819744671/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (11703344634137311645465285633348506734971779231574912833/125000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 187253514146198627786064563702366551255085872908895885543/1000000000000000000000000000000000000000000000000000000000000000 / (500000000000008765969640025075560579094742351750311802913819744671/500000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 37450702829239725557212912740473310251017174581779177109/200000000000000000000000000000000000000000000000000000000000000 / (1000000000000017531939280050151121158189484703500623605827639489341/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (46813378536549246581861142533394026939887116926299651333/500000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap24 : ((46813378536549143990697392936693590761561737262174044169/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 24 ∧ tanSeq 24 ≤ ((46813378536549143990697392936693590761561737262174044171/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 24 = tanSeq 23 / (Real.sqrt (1 + tanSeq 23 ^ 2) + 1) := tanSeq_succ 23
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000000004382984820012489753899716220877668965335638419710203/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((250000000000001095746205003122438474929055219417241333909604927551/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap23
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 11703344634137311645465285633348506734971779231574912833/125000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000000004382984820012489753899716220877668965335638419710203/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (11703344634137311645465285633348506734971779231574912833/125000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (46813378536549246581861142533394026939887116926299651333/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (250000000000001095746205003122438474929055219417241333909604927551/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000004382984820012489753899716220877668965335638419710203/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250000000000001095746205003122438474929055219417241333909604927551/250000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (46813378536549143990697392936693590761561737262174044169/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 11703344634137311645465285633348506734971779231574912833/125000000000000000000000000000000000000000000000000000000000000 / (250000000000001095746205003122438474929055219417241333909604927551/250000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 46813378536549246581861142533394026939887116926299651333/500000000000000000000000000000000000000000000000000000000000000 / (1000000000000004382984820012489753899716220877668965335638419710203/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (46813378536549143990697392936693590761561737262174044171/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap25 : ((1170334463413727958572661388440069803143487448208272533/50000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 25 ∧ tanSeq 25 ≤ ((11703344634137279585726613884400698031434874482082725331/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 25 = tanSeq 24 / (Real.sqrt (1 + tanSeq 24 ^ 2) + 1) := tanSeq_succ 24
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000000001095746205003119436825564608365905714401626996973453/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((500000000000000547873102501559718412782304182952857200813498486727/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap24
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 46813378536549143990697392936693590761561737262174044169/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000000001095746205003119436825564608365905714401626996973453/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (46813378536549143990697392936693590761561737262174044169/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (46813378536549143990697392936693590761561737262174044171/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (500000000000000547873102501559718412782304182952857200813498486727/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000001095746205003119436825564608365905714401626996973453/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000000000547873102501559718412782304182952857200813498486727/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1170334463413727958572661388440069803143487448208272533/50000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 46813378536549143990697392936693590761561737262174044169/1000000000000000000000000000000000000000000000000000000000000000 / (500000000000000547873102501559718412782304182952857200813498486727/500000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 46813378536549143990697392936693590761561737262174044171/1000000000000000000000000000000000000000000000000000000000000000 / (1000000000000001095746205003119436825564608365905714401626996973453/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (11703344634137279585726613884400698031434874482082725331/500000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap26 : ((11703344634137277982739680296958840466832845543838123443/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 26 ∧ tanSeq 26 ≤ ((2340668926827455596547936059391768093366569108767624689/200000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 26 = tanSeq 25 / (Real.sqrt (1 + tanSeq 25 ^ 2) + 1) := tanSeq_succ 25
  rw [h2]
  exact tan_trap_step (ulo := ((200000000000000054787310250155934320661174832751786508359318768431/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((250000000000000068484137812694917900826468540939733135449148460539/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap25
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 1170334463413727958572661388440069803143487448208272533/50000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (200000000000000054787310250155934320661174832751786508359318768431/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (1170334463413727958572661388440069803143487448208272533/50000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (11703344634137279585726613884400698031434874482082725331/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (250000000000000068484137812694917900826468540939733135449148460539/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 200000000000000054787310250155934320661174832751786508359318768431/200000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250000000000000068484137812694917900826468540939733135449148460539/250000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (11703344634137277982739680296958840466832845543838123443/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 1170334463413727958572661388440069803143487448208272533/50000000000000000000000000000000000000000000000000000000000000 / (250000000000000068484137812694917900826468540939733135449148460539/250000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 11703344634137279585726613884400698031434874482082725331/500000000000000000000000000000000000000000000000000000000000000 / (200000000000000054787310250155934320661174832751786508359318768431/200000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (2340668926827455596547936059391768093366569108767624689/200000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap27 : ((2925836158534319395498236725024614602516473030740654497/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 27 ∧ tanSeq 27 ≤ ((1462918079267159697749118362512307301258236515370327249/250000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 27 = tanSeq 26 / (Real.sqrt (1 + tanSeq 26 ^ 2) + 1) := tanSeq_succ 26
  rw [h2]
  exact tan_trap_step (ulo := ((8000000000000000547873102501559249405069109363737488851120298159/8000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((250000000000000017121034453173726543908409667616796526597509317469/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap26
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 11703344634137277982739680296958840466832845543838123443/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (8000000000000000547873102501559249405069109363737488851120298159/8000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (11703344634137277982739680296958840466832845543838123443/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (2340668926827455596547936059391768093366569108767624689/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (250000000000000017121034453173726543908409667616796526597509317469/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 8000000000000000547873102501559249405069109363737488851120298159/8000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250000000000000017121034453173726543908409667616796526597509317469/250000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (2925836158534319395498236725024614602516473030740654497/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 11703344634137277982739680296958840466832845543838123443/1000000000000000000000000000000000000000000000000000000000000000 / (250000000000000017121034453173726543908409667616796526597509317469/250000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 2340668926827455596547936059391768093366569108767624689/200000000000000000000000000000000000000000000000000000000000000 / (8000000000000000547873102501559249405069109363737488851120298159/8000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (1462918079267159697749118362512307301258236515370327249/250000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap28 : ((146291807926715968522578294386042100522164073513724639/50000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 28 ∧ tanSeq 28 ≤ ((1462918079267159685225782943860421005221640735137246391/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 28 = tanSeq 27 / (Real.sqrt (1 + tanSeq 27 ^ 2) + 1) := tanSeq_succ 27
  rw [h2]
  exact tan_trap_step (ulo := ((125000000000000002140129306646715726385482225089051925899625341931/125000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000000000000000017121034453173725811083857800712415407197002735449/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap27
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 2925836158534319395498236725024614602516473030740654497/500000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (125000000000000002140129306646715726385482225089051925899625341931/125000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (2925836158534319395498236725024614602516473030740654497/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (1462918079267159697749118362512307301258236515370327249/250000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000000000000000017121034453173725811083857800712415407197002735449/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 125000000000000002140129306646715726385482225089051925899625341931/125000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000017121034453173725811083857800712415407197002735449/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (146291807926715968522578294386042100522164073513724639/50000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 2925836158534319395498236725024614602516473030740654497/500000000000000000000000000000000000000000000000000000000000000 / (1000000000000000017121034453173725811083857800712415407197002735449/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 1462918079267159697749118362512307301258236515370327249/250000000000000000000000000000000000000000000000000000000000000 / (125000000000000002140129306646715726385482225089051925899625341931/125000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (1462918079267159685225782943860421005221640735137246391/500000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap29 : ((1462918079267159682094949089197449471414827509714553899/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 29 ∧ tanSeq 29 ≤ ((1462918079267159682094949089197449471414827509714553901/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 29 = tanSeq 28 / (Real.sqrt (1 + tanSeq 28 ^ 2) + 1) := tanSeq_succ 28
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000000000004280258613293431406969429958496582423554151645413/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((500000000000000002140129306646715703484714979248291211777075822707/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap28
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 146291807926715968522578294386042100522164073513724639/50000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000000000004280258613293431406969429958496582423554151645413/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (146291807926715968522578294386042100522164073513724639/50000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (1462918079267159685225782943860421005221640735137246391/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (500000000000000002140129306646715703484714979248291211777075822707/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000004280258613293431406969429958496582423554151645413/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000000000002140129306646715703484714979248291211777075822707/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1462918079267159682094949089197449471414827509714553899/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 146291807926715968522578294386042100522164073513724639/50000000000000000000000000000000000000000000000000000000000000 / (500000000000000002140129306646715703484714979248291211777075822707/500000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 1462918079267159685225782943860421005221640735137246391/500000000000000000000000000000000000000000000000000000000000000 / (1000000000000000004280258613293431406969429958496582423554151645413/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (1462918079267159682094949089197449471414827509714553901/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap30 : ((365729519816789920328060156382926647618942546459026087/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 30 ∧ tanSeq 30 ≤ ((45716189977098740041007519547865830952367818307378261/62500000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 30 = tanSeq 29 / (Real.sqrt (1 + tanSeq 29 ^ 2) + 1) := tanSeq_succ 29
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000000000001070064653323357848879761583894050553993804106183/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((125000000000000000133758081665419731109970197986756319249225513273/125000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap29
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 1462918079267159682094949089197449471414827509714553899/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000000000001070064653323357848879761583894050553993804106183/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (1462918079267159682094949089197449471414827509714553899/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (1462918079267159682094949089197449471414827509714553901/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (125000000000000000133758081665419731109970197986756319249225513273/125000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000001070064653323357848879761583894050553993804106183/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 125000000000000000133758081665419731109970197986756319249225513273/125000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (365729519816789920328060156382926647618942546459026087/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 1462918079267159682094949089197449471414827509714553899/1000000000000000000000000000000000000000000000000000000000000000 / (125000000000000000133758081665419731109970197986756319249225513273/125000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 1462918079267159682094949089197449471414827509714553901/1000000000000000000000000000000000000000000000000000000000000000 / (1000000000000000001070064653323357848879761583894050553993804106183/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (45716189977098740041007519547865830952367818307378261/62500000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap31 : ((45716189977098740034892609675477214699938944649103701/125000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 31 ∧ tanSeq 31 ≤ ((36572951981678992027914087740381771759951155719282961/100000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 31 = tanSeq 30 / (Real.sqrt (1 + tanSeq 30 ^ 2) + 1) := tanSeq_succ 30
  rw [h2]
  exact tan_trap_step (ulo := ((500000000000000000133758081665419731020514075932690849169472776273/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000000000000000000267516163330839462041028151865381698338945552547/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap30
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 365729519816789920328060156382926647618942546459026087/500000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (500000000000000000133758081665419731020514075932690849169472776273/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (365729519816789920328060156382926647618942546459026087/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (45716189977098740041007519547865830952367818307378261/62500000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000000000000000000267516163330839462041028151865381698338945552547/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000000000000133758081665419731020514075932690849169472776273/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000267516163330839462041028151865381698338945552547/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (45716189977098740034892609675477214699938944649103701/125000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 365729519816789920328060156382926647618942546459026087/500000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000267516163330839462041028151865381698338945552547/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 45716189977098740041007519547865830952367818307378261/62500000000000000000000000000000000000000000000000000000000000 / (500000000000000000133758081665419731020514075932690849169472776273/500000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (36572951981678992027914087740381771759951155719282961/100000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap32 : ((1828647599083949601334555288295202425485537828592717/10000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 32 ∧ tanSeq 32 ≤ ((91432379954197480066727764414760121274276891429635851/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 32 = tanSeq 31 / (Real.sqrt (1 + tanSeq 31 ^ 2) + 1) := tanSeq_succ 31
  rw [h2]
  exact tan_trap_step (ulo := ((500000000000000000033439520416354932749537511354793620416945486981/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000000000000000000066879040832709865499075022709587240833890973963/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap31
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 45716189977098740034892609675477214699938944649103701/125000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (500000000000000000033439520416354932749537511354793620416945486981/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (45716189977098740034892609675477214699938944649103701/125000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (36572951981678992027914087740381771759951155719282961/100000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000000000000000000066879040832709865499075022709587240833890973963/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000000000000033439520416354932749537511354793620416945486981/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000066879040832709865499075022709587240833890973963/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1828647599083949601334555288295202425485537828592717/10000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 45716189977098740034892609675477214699938944649103701/125000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000066879040832709865499075022709587240833890973963/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 36572951981678992027914087740381771759951155719282961/100000000000000000000000000000000000000000000000000000000000000 / (500000000000000000033439520416354932749537511354793620416945486981/500000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (91432379954197480066727764414760121274276891429635851/500000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap33 : ((17857886709804195325383476695451473484944332401861/195312500000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 33 ∧ tanSeq 33 ≤ ((45716189977098740032981700340355772121457490948764161/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 33 = tanSeq 32 / (Real.sqrt (1 + tanSeq 32 ^ 2) + 1) := tanSeq_succ 32
  rw [h2]
  exact tan_trap_step (ulo := ((250000000000000000004179940052044366593517469930962355931046865643/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000000000000000000016719760208177466374069879723849423724187462573/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap32
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 1828647599083949601334555288295202425485537828592717/10000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (250000000000000000004179940052044366593517469930962355931046865643/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (1828647599083949601334555288295202425485537828592717/10000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (91432379954197480066727764414760121274276891429635851/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000000000000000000016719760208177466374069879723849423724187462573/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250000000000000000004179940052044366593517469930962355931046865643/250000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000016719760208177466374069879723849423724187462573/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (17857886709804195325383476695451473484944332401861/195312500000000000000000000000000000000000000000000000000000 : ℚ) ≤ 1828647599083949601334555288295202425485537828592717/10000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000016719760208177466374069879723849423724187462573/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 91432379954197480066727764414760121274276891429635851/500000000000000000000000000000000000000000000000000000000000000 / (250000000000000000004179940052044366593517469930962355931046865643/250000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (45716189977098740032981700340355772121457490948764161/500000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap34 : ((45716189977098740032886154873599699992538450380220573/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 34 ∧ tanSeq 34 ≤ ((1828647599083949601315446194943987999701538015208823/40000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 34 = tanSeq 33 / (Real.sqrt (1 + tanSeq 33 ^ 2) + 1) := tanSeq_succ 33
  rw [h2]
  exact tan_trap_step (ulo := ((500000000000000000002089970026022183296736895091932822137890631523/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000000000000000000004179940052044366593473790183865644275781263047/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap33
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 17857886709804195325383476695451473484944332401861/195312500000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (500000000000000000002089970026022183296736895091932822137890631523/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (17857886709804195325383476695451473484944332401861/195312500000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (45716189977098740032981700340355772121457490948764161/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000000000000000000004179940052044366593473790183865644275781263047/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000000000000002089970026022183296736895091932822137890631523/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000004179940052044366593473790183865644275781263047/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (45716189977098740032886154873599699992538450380220573/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 17857886709804195325383476695451473484944332401861/195312500000000000000000000000000000000000000000000000000000 / (1000000000000000000004179940052044366593473790183865644275781263047/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 45716189977098740032981700340355772121457490948764161/500000000000000000000000000000000000000000000000000000000000000 / (500000000000000000002089970026022183296736895091932822137890631523/500000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (1828647599083949601315446194943987999701538015208823/40000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap35 : ((11429047494274685008215567126727670490077191280192573/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 35 ∧ tanSeq 35 ≤ ((5714523747137342504107783563363835245038595640096287/250000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 35 = tanSeq 34 / (Real.sqrt (1 + tanSeq 34 ^ 2) + 1) := tanSeq_succ 34
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000000000000001044985013011091648365717561772866590491250403/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((250000000000000000000261246253252772912091429390443216647622812601/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap34
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 45716189977098740032886154873599699992538450380220573/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000000000000001044985013011091648365717561772866590491250403/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (45716189977098740032886154873599699992538450380220573/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (1828647599083949601315446194943987999701538015208823/40000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (250000000000000000000261246253252772912091429390443216647622812601/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000001044985013011091648365717561772866590491250403/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250000000000000000000261246253252772912091429390443216647622812601/250000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (11429047494274685008215567126727670490077191280192573/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 45716189977098740032886154873599699992538450380220573/1000000000000000000000000000000000000000000000000000000000000000 / (250000000000000000000261246253252772912091429390443216647622812601/250000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 1828647599083949601315446194943987999701538015208823/40000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000001044985013011091648365717561772866590491250403/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (5714523747137342504107783563363835245038595640096287/250000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap36 : ((11429047494274685008214074228809606863062837121518893/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 36 ∧ tanSeq 36 ≤ ((2285809498854937001642814845761921372612567424303779/200000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 36 = tanSeq 35 / (Real.sqrt (1 + tanSeq 35 ^ 2) + 1) := tanSeq_succ 35
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000000000000000261246253252772912091258766431120117719434059/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((50000000000000000000013062312662638645604562938321556005885971703/50000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap35
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 11429047494274685008215567126727670490077191280192573/500000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000000000000000261246253252772912091258766431120117719434059/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (11429047494274685008215567126727670490077191280192573/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (5714523747137342504107783563363835245038595640096287/250000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (50000000000000000000013062312662638645604562938321556005885971703/50000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000261246253252772912091258766431120117719434059/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 50000000000000000000013062312662638645604562938321556005885971703/50000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (11429047494274685008214074228809606863062837121518893/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 11429047494274685008215567126727670490077191280192573/500000000000000000000000000000000000000000000000000000000000000 / (50000000000000000000013062312662638645604562938321556005885971703/50000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 5714523747137342504107783563363835245038595640096287/250000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000261246253252772912091258766431120117719434059/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (2285809498854937001642814845761921372612567424303779/200000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap37 : ((5714523747137342504106850502165045478154624327489047/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 37 ∧ tanSeq 37 ≤ ((5714523747137342504106850502165045478154624327489049/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 37 = tanSeq 36 / (Real.sqrt (1 + tanSeq 36 ^ 2) + 1) := tanSeq_succ 36
  rw [h2]
  exact tan_trap_step (ulo := ((250000000000000000000016327890828298307005701006901755999077724341/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((200000000000000000000013062312662638645604560805521404799262179473/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap36
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 11429047494274685008214074228809606863062837121518893/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (250000000000000000000016327890828298307005701006901755999077724341/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (11429047494274685008214074228809606863062837121518893/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (2285809498854937001642814845761921372612567424303779/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (200000000000000000000013062312662638645604560805521404799262179473/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250000000000000000000016327890828298307005701006901755999077724341/250000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 200000000000000000000013062312662638645604560805521404799262179473/200000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (5714523747137342504106850502165045478154624327489047/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 11429047494274685008214074228809606863062837121518893/1000000000000000000000000000000000000000000000000000000000000000 / (200000000000000000000013062312662638645604560805521404799262179473/200000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 2285809498854937001642814845761921372612567424303779/200000000000000000000000000000000000000000000000000000000000000 / (250000000000000000000016327890828298307005701006901755999077724341/250000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (5714523747137342504106850502165045478154624327489049/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap38 : ((1428630936784335626026700962276276497452606442864171/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 38 ∧ tanSeq 38 ≤ ((357157734196083906506675240569069124363151610716043/125000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 38 = tanSeq 37 / (Real.sqrt (1 + tanSeq 37 ^ 2) + 1) := tanSeq_succ 37
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000000000000000016327890828298307005700340401708747007789269/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((100000000000000000000001632789082829830700570034040170874700778927/100000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap37
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 5714523747137342504106850502165045478154624327489047/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000000000000000016327890828298307005700340401708747007789269/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (5714523747137342504106850502165045478154624327489047/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (5714523747137342504106850502165045478154624327489049/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (100000000000000000000001632789082829830700570034040170874700778927/100000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000016327890828298307005700340401708747007789269/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 100000000000000000000001632789082829830700570034040170874700778927/100000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1428630936784335626026700962276276497452606442864171/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 5714523747137342504106850502165045478154624327489047/1000000000000000000000000000000000000000000000000000000000000000 / (100000000000000000000001632789082829830700570034040170874700778927/100000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 5714523747137342504106850502165045478154624327489049/1000000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000016327890828298307005700340401708747007789269/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (357157734196083906506675240569069124363151610716043/125000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap39 : ((285726187356867125205339609292006055886218806629571/200000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 39 ∧ tanSeq 39 ≤ ((1428630936784335626026698046460030279431094033147857/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 39 = tanSeq 38 / (Real.sqrt (1 + tanSeq 38 ^ 2) + 1) := tanSeq_succ 38
  rw [h2]
  exact tan_trap_step (ulo := ((8000000000000000000000032655781656596614011400347553393867980611/8000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((125000000000000000000000510246588384322093928130430521779187197047/125000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap38
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 1428630936784335626026700962276276497452606442864171/500000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (8000000000000000000000032655781656596614011400347553393867980611/8000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (1428630936784335626026700962276276497452606442864171/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (357157734196083906506675240569069124363151610716043/125000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (125000000000000000000000510246588384322093928130430521779187197047/125000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 8000000000000000000000032655781656596614011400347553393867980611/8000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 125000000000000000000000510246588384322093928130430521779187197047/125000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (285726187356867125205339609292006055886218806629571/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 1428630936784335626026700962276276497452606442864171/500000000000000000000000000000000000000000000000000000000000000 / (125000000000000000000000510246588384322093928130430521779187197047/125000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 357157734196083906506675240569069124363151610716043/125000000000000000000000000000000000000000000000000000000000000 / (8000000000000000000000032655781656596614011400347553393867980611/8000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (1428630936784335626026698046460030279431094033147857/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap40 : ((714315468392167813013348658752984362462857965360503/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 40 ∧ tanSeq 40 ≤ ((142863093678433562602669731750596872492571593072101/200000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 40 = tanSeq 39 / (Real.sqrt (1 + tanSeq 39 ^ 2) + 1) := tanSeq_succ 39
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000000000000000001020493176768644187856258257527748795995909/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((100000000000000000000000102049317676864418785625825752774879599591/100000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap39
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 285726187356867125205339609292006055886218806629571/200000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000000000000000001020493176768644187856258257527748795995909/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (285726187356867125205339609292006055886218806629571/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (1428630936784335626026698046460030279431094033147857/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (100000000000000000000000102049317676864418785625825752774879599591/100000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000001020493176768644187856258257527748795995909/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 100000000000000000000000102049317676864418785625825752774879599591/100000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (714315468392167813013348658752984362462857965360503/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 285726187356867125205339609292006055886218806629571/200000000000000000000000000000000000000000000000000000000000000 / (100000000000000000000000102049317676864418785625825752774879599591/100000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 1428630936784335626026698046460030279431094033147857/1000000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000001020493176768644187856258257527748795995909/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (142863093678433562602669731750596872492571593072101/200000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap41 : ((22322358387255244156667142738553958379677678204913/62500000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 41 ∧ tanSeq 41 ≤ ((35715773419608390650667428381686333407484285127861/100000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 41 = tanSeq 40 / (Real.sqrt (1 + tanSeq 40 ^ 2) + 1) := tanSeq_succ 40
  rw [h2]
  exact tan_trap_step (ulo := ((100000000000000000000000025512329419216104696406440166219910034909/100000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000000000000000000000000255123294192161046964064401662199100349091/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap40
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 714315468392167813013348658752984362462857965360503/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (100000000000000000000000025512329419216104696406440166219910034909/100000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (714315468392167813013348658752984362462857965360503/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (142863093678433562602669731750596872492571593072101/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000000000000000000000000255123294192161046964064401662199100349091/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 100000000000000000000000025512329419216104696406440166219910034909/100000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000000255123294192161046964064401662199100349091/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (22322358387255244156667142738553958379677678204913/62500000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 714315468392167813013348658752984362462857965360503/1000000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000000255123294192161046964064401662199100349091/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 142863093678433562602669731750596872492571593072101/200000000000000000000000000000000000000000000000000000000000000 / (100000000000000000000000025512329419216104696406440166219910034909/100000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (35715773419608390650667428381686333407484285127861/100000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap42 : ((178578867098041953253337136213478061142848159214099/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 42 ∧ tanSeq 42 ≤ ((178578867098041953253337136213478061142848159214101/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 42 = tanSeq 41 / (Real.sqrt (1 + tanSeq 41 ^ 2) + 1) := tanSeq_succ 41
  rw [h2]
  exact tan_trap_step (ulo := ((500000000000000000000000031890411774020130870508045122783071960827/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((200000000000000000000000012756164709608052348203218049113228784331/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap41
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 22322358387255244156667142738553958379677678204913/62500000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (500000000000000000000000031890411774020130870508045122783071960827/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (22322358387255244156667142738553958379677678204913/62500000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (35715773419608390650667428381686333407484285127861/100000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (200000000000000000000000012756164709608052348203218049113228784331/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000000000000000000031890411774020130870508045122783071960827/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 200000000000000000000000012756164709608052348203218049113228784331/200000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (178578867098041953253337136213478061142848159214099/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 22322358387255244156667142738553958379677678204913/62500000000000000000000000000000000000000000000000000000000000 / (200000000000000000000000012756164709608052348203218049113228784331/200000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 35715773419608390650667428381686333407484285127861/100000000000000000000000000000000000000000000000000000000000000 / (500000000000000000000000031890411774020130870508045122783071960827/500000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (178578867098041953253337136213478061142848159214101/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap43 : ((44644716774510488313334283697434914917301210651949/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 43 ∧ tanSeq 43 ≤ ((892894335490209766266685673948698298346024213039/10000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 43 = tanSeq 42 / (Real.sqrt (1 + tanSeq 42 ^ 2) + 1) := tanSeq_succ 42
  rw [h2]
  exact tan_trap_step (ulo := ((500000000000000000000000007972602943505032717627010962883779516281/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000000000000000000000000015945205887010065435254021925767559032563/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap42
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 178578867098041953253337136213478061142848159214099/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (500000000000000000000000007972602943505032717627010962883779516281/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (178578867098041953253337136213478061142848159214099/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (178578867098041953253337136213478061142848159214101/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000000000000000000000000015945205887010065435254021925767559032563/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000000000000000000007972602943505032717627010962883779516281/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000000015945205887010065435254021925767559032563/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (44644716774510488313334283697434914917301210651949/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 178578867098041953253337136213478061142848159214099/1000000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000000015945205887010065435254021925767559032563/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 178578867098041953253337136213478061142848159214101/1000000000000000000000000000000000000000000000000000000000000000 / (500000000000000000000000007972602943505032717627010962883779516281/500000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (892894335490209766266685673948698298346024213039/10000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap44 : ((8928943354902097662666856721690252965039700672811/200000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 44 ∧ tanSeq 44 ≤ ((44644716774510488313334283608451264825198503364057/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 44 = tanSeq 43 / (Real.sqrt (1 + tanSeq 43 ^ 2) + 1) := tanSeq_succ 43
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000000000000000000003986301471752516358813505441715391198899/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((10000000000000000000000000039863014717525163588135054417153911989/10000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap43
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 44644716774510488313334283697434914917301210651949/500000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000000000000000000003986301471752516358813505441715391198899/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (44644716774510488313334283697434914917301210651949/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (892894335490209766266685673948698298346024213039/10000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (10000000000000000000000000039863014717525163588135054417153911989/10000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000000003986301471752516358813505441715391198899/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 10000000000000000000000000039863014717525163588135054417153911989/10000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (8928943354902097662666856721690252965039700672811/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 44644716774510488313334283697434914917301210651949/500000000000000000000000000000000000000000000000000000000000000 / (10000000000000000000000000039863014717525163588135054417153911989/10000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 892894335490209766266685673948698298346024213039/10000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000000003986301471752516358813505441715391198899/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (44644716774510488313334283608451264825198503364057/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap45 : ((1089958905627697468587262782866341608939766273/48828125000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 45 ∧ tanSeq 45 ≤ ((11161179193627622078333570896551338075543206635521/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 45 = tanSeq 44 / (Real.sqrt (1 + tanSeq 44 ^ 2) + 1) := tanSeq_succ 44
  rw [h2]
  exact tan_trap_step (ulo := ((250000000000000000000000000249143841984532272425844089486485409943/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000000000000000000000000000996575367938129089703376357945941639773/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap44
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 8928943354902097662666856721690252965039700672811/200000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (250000000000000000000000000249143841984532272425844089486485409943/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (8928943354902097662666856721690252965039700672811/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (44644716774510488313334283608451264825198503364057/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000000000000000000000000000996575367938129089703376357945941639773/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250000000000000000000000000249143841984532272425844089486485409943/250000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000000000996575367938129089703376357945941639773/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1089958905627697468587262782866341608939766273/48828125000000000000000000000000000000000000000000000000000 : ℚ) ≤ 8928943354902097662666856721690252965039700672811/200000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000000000996575367938129089703376357945941639773/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 44644716774510488313334283608451264825198503364057/1000000000000000000000000000000000000000000000000000000000000000 / (250000000000000000000000000249143841984532272425844089486485409943/250000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (11161179193627622078333570896551338075543206635521/500000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap46 : ((5580589596813811039166785447580484271427050917073/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 46 ∧ tanSeq 46 ≤ ((2790294798406905519583392723790242135713525458537/250000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 46 = tanSeq 45 / (Real.sqrt (1 + tanSeq 45 ^ 2) + 1) := tanSeq_succ 45
  rw [h2]
  exact tan_trap_step (ulo := ((500000000000000000000000000124571920992266136212922044665651887473/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000000000000000000000000000249143841984532272425844089331303774947/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap45
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 1089958905627697468587262782866341608939766273/48828125000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (500000000000000000000000000124571920992266136212922044665651887473/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (1089958905627697468587262782866341608939766273/48828125000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (11161179193627622078333570896551338075543206635521/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000000000000000000000000000249143841984532272425844089331303774947/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000000000000000000000124571920992266136212922044665651887473/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000000000249143841984532272425844089331303774947/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (5580589596813811039166785447580484271427050917073/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 1089958905627697468587262782866341608939766273/48828125000000000000000000000000000000000000000000000000000 / (1000000000000000000000000000249143841984532272425844089331303774947/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 11161179193627622078333570896551338075543206635521/500000000000000000000000000000000000000000000000000000000000000 / (500000000000000000000000000124571920992266136212922044665651887473/500000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (2790294798406905519583392723790242135713525458537/250000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap47 : ((5580589596813811039166785447406688079840912816901/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 47 ∧ tanSeq 47 ≤ ((5580589596813811039166785447406688079840912816903/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 47 = tanSeq 46 / (Real.sqrt (1 + tanSeq 46 ^ 2) + 1) := tanSeq_succ 46
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000000000000000000000062285960496133068106461022323127091549/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((20000000000000000000000000001245719209922661362129220446462541831/20000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap46
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 5580589596813811039166785447580484271427050917073/500000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000000000000000000000062285960496133068106461022323127091549/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (5580589596813811039166785447580484271427050917073/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (2790294798406905519583392723790242135713525458537/250000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (20000000000000000000000000001245719209922661362129220446462541831/20000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000000000062285960496133068106461022323127091549/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 20000000000000000000000000001245719209922661362129220446462541831/20000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (5580589596813811039166785447406688079840912816901/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 5580589596813811039166785447580484271427050917073/500000000000000000000000000000000000000000000000000000000000000 / (20000000000000000000000000001245719209922661362129220446462541831/20000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 2790294798406905519583392723790242135713525458537/250000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000000000062285960496133068106461022323127091549/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (5580589596813811039166785447406688079840912816903/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap48 : ((2790294798406905519583392723681619515972189145929/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 48 ∧ tanSeq 48 ≤ ((2790294798406905519583392723681619515972189145931/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 48 = tanSeq 47 / (Real.sqrt (1 + tanSeq 47 ^ 2) + 1) := tanSeq_succ 47
  rw [h2]
  exact tan_trap_step (ulo := ((8000000000000000000000000000124571920992266136212922044641404757/8000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((500000000000000000000000000007785745062016633513307627790087797313/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap47
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 5580589596813811039166785447406688079840912816901/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (8000000000000000000000000000124571920992266136212922044641404757/8000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (5580589596813811039166785447406688079840912816901/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (5580589596813811039166785447406688079840912816903/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (500000000000000000000000000007785745062016633513307627790087797313/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 8000000000000000000000000000124571920992266136212922044641404757/8000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000000000000000000000007785745062016633513307627790087797313/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (2790294798406905519583392723681619515972189145929/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 5580589596813811039166785447406688079840912816901/1000000000000000000000000000000000000000000000000000000000000000 / (500000000000000000000000000007785745062016633513307627790087797313/500000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 5580589596813811039166785447406688079840912816903/1000000000000000000000000000000000000000000000000000000000000000 / (8000000000000000000000000000124571920992266136212922044641404757/8000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (2790294798406905519583392723681619515972189145931/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap49 : ((1395147399203452759791696361838094192492561165149/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 49 ∧ tanSeq 49 ≤ ((1395147399203452759791696361838094192492561165151/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 49 = tanSeq 48 / (Real.sqrt (1 + tanSeq 48 ^ 2) + 1) := tanSeq_succ 48
  rw [h2]
  exact tan_trap_step (ulo := ((200000000000000000000000000000778574506201663351330762779001202503/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((250000000000000000000000000000973218132752079189163453473751503129/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap48
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 2790294798406905519583392723681619515972189145929/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (200000000000000000000000000000778574506201663351330762779001202503/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (2790294798406905519583392723681619515972189145929/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (2790294798406905519583392723681619515972189145931/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (250000000000000000000000000000973218132752079189163453473751503129/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 200000000000000000000000000000778574506201663351330762779001202503/200000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250000000000000000000000000000973218132752079189163453473751503129/250000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1395147399203452759791696361838094192492561165149/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 2790294798406905519583392723681619515972189145929/1000000000000000000000000000000000000000000000000000000000000000 / (250000000000000000000000000000973218132752079189163453473751503129/250000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 2790294798406905519583392723681619515972189145931/1000000000000000000000000000000000000000000000000000000000000000 / (200000000000000000000000000000778574506201663351330762779001202503/200000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (1395147399203452759791696361838094192492561165151/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap50 : ((697573699601726379895848180918707650559588906597/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 50 ∧ tanSeq 50 ≤ ((697573699601726379895848180918707650559588906599/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 50 = tanSeq 49 / (Real.sqrt (1 + tanSeq 49 ^ 2) + 1) := tanSeq_succ 49
  rw [h2]
  exact tan_trap_step (ulo := ((250000000000000000000000000000243304533188019797290863368437283811/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((200000000000000000000000000000194643626550415837832690694749827049/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap49
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 1395147399203452759791696361838094192492561165149/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (250000000000000000000000000000243304533188019797290863368437283811/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (1395147399203452759791696361838094192492561165149/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (1395147399203452759791696361838094192492561165151/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (200000000000000000000000000000194643626550415837832690694749827049/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250000000000000000000000000000243304533188019797290863368437283811/250000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 200000000000000000000000000000194643626550415837832690694749827049/200000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (697573699601726379895848180918707650559588906597/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 1395147399203452759791696361838094192492561165149/1000000000000000000000000000000000000000000000000000000000000000 / (200000000000000000000000000000194643626550415837832690694749827049/200000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 1395147399203452759791696361838094192492561165151/1000000000000000000000000000000000000000000000000000000000000000 / (250000000000000000000000000000243304533188019797290863368437283811/250000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (697573699601726379895848180918707650559588906599/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap51 : ((348786849800863189947924090459311394568957993801/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 51 ∧ tanSeq 51 ≤ ((348786849800863189947924090459311394568957993803/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 51 = tanSeq 50 / (Real.sqrt (1 + tanSeq 50 ^ 2) + 1) := tanSeq_succ 50
  rw [h2]
  exact tan_trap_step (ulo := ((500000000000000000000000000000121652266594009898645431684218567909/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000000000000000000000000000000243304533188019797290863368437135819/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap50
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 697573699601726379895848180918707650559588906597/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (500000000000000000000000000000121652266594009898645431684218567909/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (697573699601726379895848180918707650559588906597/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (697573699601726379895848180918707650559588906599/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000000000000000000000000000000243304533188019797290863368437135819/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000000000000000000000000121652266594009898645431684218567909/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000000000000243304533188019797290863368437135819/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (348786849800863189947924090459311394568957993801/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 697573699601726379895848180918707650559588906597/1000000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000000000000243304533188019797290863368437135819/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 697573699601726379895848180918707650559588906599/1000000000000000000000000000000000000000000000000000000000000000 / (500000000000000000000000000000121652266594009898645431684218567909/500000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (348786849800863189947924090459311394568957993803/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap52 : ((174393424900431594973962045229650393445624439463/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 52 ∧ tanSeq 52 ≤ ((34878684980086318994792409045930078689124887893/200000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 52 = tanSeq 51 / (Real.sqrt (1 + tanSeq 51 ^ 2) + 1) := tanSeq_succ 51
  rw [h2]
  exact tan_trap_step (ulo := ((200000000000000000000000000000012165226659400989864543168421854941/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((500000000000000000000000000000030413066648502474661357921054637353/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap51
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 348786849800863189947924090459311394568957993801/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (200000000000000000000000000000012165226659400989864543168421854941/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (348786849800863189947924090459311394568957993801/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (348786849800863189947924090459311394568957993803/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (500000000000000000000000000000030413066648502474661357921054637353/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 200000000000000000000000000000012165226659400989864543168421854941/200000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000000000000000000000000030413066648502474661357921054637353/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (174393424900431594973962045229650393445624439463/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 348786849800863189947924090459311394568957993801/1000000000000000000000000000000000000000000000000000000000000000 / (500000000000000000000000000000030413066648502474661357921054637353/500000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 348786849800863189947924090459311394568957993803/1000000000000000000000000000000000000000000000000000000000000000 / (200000000000000000000000000000012165226659400989864543168421854941/200000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (34878684980086318994792409045930078689124887893/200000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap53 : ((87196712450215797486981022614824533742955400051/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 53 ∧ tanSeq 53 ≤ ((87196712450215797486981022614824533742955400053/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 53 = tanSeq 52 / (Real.sqrt (1 + tanSeq 52 ^ 2) + 1) := tanSeq_succ 52
  rw [h2]
  exact tan_trap_step (ulo := ((500000000000000000000000000000007603266662125618665339480263659049/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000000000000000000000000000000015206533324251237330678960527318099/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap52
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 174393424900431594973962045229650393445624439463/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (500000000000000000000000000000007603266662125618665339480263659049/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (174393424900431594973962045229650393445624439463/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (34878684980086318994792409045930078689124887893/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000000000000000000000000000000015206533324251237330678960527318099/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000000000000000000000000007603266662125618665339480263659049/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000000000000015206533324251237330678960527318099/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (87196712450215797486981022614824533742955400051/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 174393424900431594973962045229650393445624439463/1000000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000000000000015206533324251237330678960527318099/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 34878684980086318994792409045930078689124887893/200000000000000000000000000000000000000000000000000000000000000 / (500000000000000000000000000000007603266662125618665339480263659049/500000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (87196712450215797486981022614824533742955400053/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap54 : ((8719671245021579748698102261482436799799119513/200000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 54 ∧ tanSeq 54 ≤ ((43598356225107898743490511307412183998995597567/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 54 = tanSeq 53 / (Real.sqrt (1 + tanSeq 53 ^ 2) + 1) := tanSeq_succ 53
  rw [h2]
  exact tan_trap_step (ulo := ((62500000000000000000000000000000237602083191425583291858758239343/62500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000000000000000000000000000000003801633331062809332669740131829489/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap53
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 87196712450215797486981022614824533742955400051/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (62500000000000000000000000000000237602083191425583291858758239343/62500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (87196712450215797486981022614824533742955400051/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (87196712450215797486981022614824533742955400053/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000000000000000000000000000000003801633331062809332669740131829489/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 62500000000000000000000000000000237602083191425583291858758239343/62500000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000000000000003801633331062809332669740131829489/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (8719671245021579748698102261482436799799119513/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 87196712450215797486981022614824533742955400051/1000000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000000000000003801633331062809332669740131829489/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 87196712450215797486981022614824533742955400053/1000000000000000000000000000000000000000000000000000000000000000 / (62500000000000000000000000000000237602083191425583291858758239343/62500000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (43598356225107898743490511307412183998995597567/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap55 : ((871967124502157974869810226148243265617501439/40000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 55 ∧ tanSeq 55 ≤ ((21799178112553949371745255653706081640437535977/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 55 = tanSeq 54 / (Real.sqrt (1 + tanSeq 54 ^ 2) + 1) := tanSeq_succ 54
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000000000000000000000000000950408332765702333167435032957369/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((100000000000000000000000000000000095040833276570233316743503295737/100000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap54
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 8719671245021579748698102261482436799799119513/200000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000000000000000000000000000950408332765702333167435032957369/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (8719671245021579748698102261482436799799119513/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (43598356225107898743490511307412183998995597567/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (100000000000000000000000000000000095040833276570233316743503295737/100000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000000000000000950408332765702333167435032957369/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 100000000000000000000000000000000095040833276570233316743503295737/100000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (871967124502157974869810226148243265617501439/40000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 8719671245021579748698102261482436799799119513/200000000000000000000000000000000000000000000000000000000000000 / (100000000000000000000000000000000095040833276570233316743503295737/100000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 43598356225107898743490511307412183998995597567/1000000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000000000000000950408332765702333167435032957369/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (21799178112553949371745255653706081640437535977/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap56 : ((85153039502163864733379904897289371291689337/7812500000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 56 ∧ tanSeq 56 ≤ ((5449794528138487342936313913426519762668117569/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 56 = tanSeq 55 / (Real.sqrt (1 + tanSeq 55 ^ 2) + 1) := tanSeq_succ 55
  rw [h2]
  exact tan_trap_step (ulo := ((500000000000000000000000000000000118801041595712791645929379119671/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000000000000000000000000000000000237602083191425583291858758239343/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap55
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 871967124502157974869810226148243265617501439/40000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (500000000000000000000000000000000118801041595712791645929379119671/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (871967124502157974869810226148243265617501439/40000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (21799178112553949371745255653706081640437535977/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000000000000000000000000000000000237602083191425583291858758239343/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000000000000000000000000000118801041595712791645929379119671/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000000000000000237602083191425583291858758239343/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (85153039502163864733379904897289371291689337/7812500000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 871967124502157974869810226148243265617501439/40000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000000000000000237602083191425583291858758239343/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 21799178112553949371745255653706081640437535977/1000000000000000000000000000000000000000000000000000000000000000 / (500000000000000000000000000000000118801041595712791645929379119671/500000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (5449794528138487342936313913426519762668117569/500000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap57 : ((5449794528138487342936313913426519600807800961/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 57 ∧ tanSeq 57 ≤ ((5449794528138487342936313913426519600807800963/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 57 = tanSeq 56 / (Real.sqrt (1 + tanSeq 56 ^ 2) + 1) := tanSeq_succ 56
  rw [h2]
  exact tan_trap_step (ulo := ((200000000000000000000000000000000011880104159571279164592937911967/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((250000000000000000000000000000000014850130199464098955741172389959/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap56
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 85153039502163864733379904897289371291689337/7812500000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (200000000000000000000000000000000011880104159571279164592937911967/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (85153039502163864733379904897289371291689337/7812500000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (5449794528138487342936313913426519762668117569/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (250000000000000000000000000000000014850130199464098955741172389959/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 200000000000000000000000000000000011880104159571279164592937911967/200000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250000000000000000000000000000000014850130199464098955741172389959/250000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (5449794528138487342936313913426519600807800961/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 85153039502163864733379904897289371291689337/7812500000000000000000000000000000000000000000000000000000000 / (250000000000000000000000000000000014850130199464098955741172389959/250000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 5449794528138487342936313913426519762668117569/500000000000000000000000000000000000000000000000000000000000000 / (200000000000000000000000000000000011880104159571279164592937911967/200000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (5449794528138487342936313913426519600807800963/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap58 : ((340612158008655458933519619589157472521420113/125000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 58 ∧ tanSeq 58 ≤ ((1362448632034621835734078478356629890085680453/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 58 = tanSeq 57 / (Real.sqrt (1 + tanSeq 57 ^ 2) + 1) := tanSeq_succ 57
  rw [h2]
  exact tan_trap_step (ulo := ((500000000000000000000000000000000007425065099732049477870586194979/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000000000000000000000000000000000014850130199464098955741172389959/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap57
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 5449794528138487342936313913426519600807800961/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (500000000000000000000000000000000007425065099732049477870586194979/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (5449794528138487342936313913426519600807800961/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (5449794528138487342936313913426519600807800963/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000000000000000000000000000000000014850130199464098955741172389959/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000000000000000000000000000007425065099732049477870586194979/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000000000000000014850130199464098955741172389959/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (340612158008655458933519619589157472521420113/125000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 5449794528138487342936313913426519600807800961/1000000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000000000000000014850130199464098955741172389959/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 5449794528138487342936313913426519600807800963/1000000000000000000000000000000000000000000000000000000000000000 / (500000000000000000000000000000000007425065099732049477870586194979/500000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (1362448632034621835734078478356629890085680453/500000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap59 : ((272489726406924367146815695671325977511322601/200000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 59 ∧ tanSeq 59 ≤ ((1362448632034621835734078478356629887556613007/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 59 = tanSeq 58 / (Real.sqrt (1 + tanSeq 58 ^ 2) + 1) := tanSeq_succ 58
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000000000000000000000000000003712532549866024738935293097489/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((100000000000000000000000000000000000371253254986602473893529309749/100000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap58
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 340612158008655458933519619589157472521420113/125000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000000000000000000000000000003712532549866024738935293097489/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (340612158008655458933519619589157472521420113/125000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (1362448632034621835734078478356629890085680453/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (100000000000000000000000000000000000371253254986602473893529309749/100000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000000000000000003712532549866024738935293097489/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 100000000000000000000000000000000000371253254986602473893529309749/100000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (272489726406924367146815695671325977511322601/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 340612158008655458933519619589157472521420113/125000000000000000000000000000000000000000000000000000000000000 / (100000000000000000000000000000000000371253254986602473893529309749/100000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 1362448632034621835734078478356629890085680453/500000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000000000000000003712532549866024738935293097489/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (1362448632034621835734078478356629887556613007/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap60 : ((681224316017310917867039239178314943462173071/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 60 ∧ tanSeq 60 ≤ ((681224316017310917867039239178314943462173073/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 60 = tanSeq 59 / (Real.sqrt (1 + tanSeq 59 ^ 2) + 1) := tanSeq_succ 59
  rw [h2]
  exact tan_trap_step (ulo := ((250000000000000000000000000000000000232033284366626546183455818593/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000000000000000000000000000000000000928133137466506184733823274373/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap59
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 272489726406924367146815695671325977511322601/200000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (250000000000000000000000000000000000232033284366626546183455818593/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (272489726406924367146815695671325977511322601/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (1362448632034621835734078478356629887556613007/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000000000000000000000000000000000000928133137466506184733823274373/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250000000000000000000000000000000000232033284366626546183455818593/250000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000000000000000000928133137466506184733823274373/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (681224316017310917867039239178314943462173071/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 272489726406924367146815695671325977511322601/200000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000000000000000000928133137466506184733823274373/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 1362448632034621835734078478356629887556613007/1000000000000000000000000000000000000000000000000000000000000000 / (250000000000000000000000000000000000232033284366626546183455818593/250000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (681224316017310917867039239178314943462173073/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap61 : ((5322064968885241545836244056080585495180779/15625000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 61 ∧ tanSeq 61 ≤ ((170306079004327729466759809794578735845784929/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 61 = tanSeq 60 / (Real.sqrt (1 + tanSeq 60 ^ 2) + 1) := tanSeq_succ 60
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000000000000000000000000000000232033284366626546183455818593/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((500000000000000000000000000000000000116016642183313273091727909297/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap60
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 681224316017310917867039239178314943462173071/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000000000000000000000000000000232033284366626546183455818593/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (681224316017310917867039239178314943462173071/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (681224316017310917867039239178314943462173073/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (500000000000000000000000000000000000116016642183313273091727909297/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000000000000000000232033284366626546183455818593/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000000000000000000000000000000116016642183313273091727909297/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (5322064968885241545836244056080585495180779/15625000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 681224316017310917867039239178314943462173071/1000000000000000000000000000000000000000000000000000000000000000 / (500000000000000000000000000000000000116016642183313273091727909297/500000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 681224316017310917867039239178314943462173073/1000000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000000000000000000232033284366626546183455818593/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (170306079004327729466759809794578735845784929/500000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap62 : ((170306079004327729466759809794578735840845343/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 62 ∧ tanSeq 62 ≤ ((34061215800865545893351961958915747168169069/200000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 62 = tanSeq 61 / (Real.sqrt (1 + tanSeq 61 ^ 2) + 1) := tanSeq_succ 61
  rw [h2]
  exact tan_trap_step (ulo := ((125000000000000000000000000000000000007251040136457079568232994331/125000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000000000000000000000000000000000000058008321091656636545863954649/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap61
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 5322064968885241545836244056080585495180779/15625000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (125000000000000000000000000000000000007251040136457079568232994331/125000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (5322064968885241545836244056080585495180779/15625000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (170306079004327729466759809794578735845784929/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000000000000000000000000000000000000058008321091656636545863954649/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 125000000000000000000000000000000000007251040136457079568232994331/125000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000000000000000000058008321091656636545863954649/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (170306079004327729466759809794578735840845343/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 5322064968885241545836244056080585495180779/15625000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000000000000000000058008321091656636545863954649/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 170306079004327729466759809794578735845784929/500000000000000000000000000000000000000000000000000000000000000 / (125000000000000000000000000000000000007251040136457079568232994331/125000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (34061215800865545893351961958915747168169069/200000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap63 : ((85153039502163864733379904897289367919805223/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 63 ∧ tanSeq 63 ≤ ((3406121580086554589335196195891574716792209/40000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 63 = tanSeq 62 / (Real.sqrt (1 + tanSeq 62 ^ 2) + 1) := tanSeq_succ 62
  rw [h2]
  exact tan_trap_step (ulo := ((500000000000000000000000000000000000007251040136457079568232994331/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000000000000000000000000000000000000014502080272914159136465988663/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap62
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 170306079004327729466759809794578735840845343/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (500000000000000000000000000000000000007251040136457079568232994331/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (170306079004327729466759809794578735840845343/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (34061215800865545893351961958915747168169069/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000000000000000000000000000000000000014502080272914159136465988663/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000000000000000000000000000000007251040136457079568232994331/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000000000000000000014502080272914159136465988663/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (85153039502163864733379904897289367919805223/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 170306079004327729466759809794578735840845343/1000000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000000000000000000014502080272914159136465988663/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 34061215800865545893351961958915747168169069/200000000000000000000000000000000000000000000000000000000000000 / (500000000000000000000000000000000000007251040136457079568232994331/500000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (3406121580086554589335196195891574716792209/40000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap64 : ((4257651975108193236668995244864468395982543/100000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 64 ∧ tanSeq 64 ≤ ((5322064968885241545836244056080585494978179/125000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 64 = tanSeq 63 / (Real.sqrt (1 + tanSeq 63 ^ 2) + 1) := tanSeq_succ 63
  rw [h2]
  exact tan_trap_step (ulo := ((200000000000000000000000000000000000000725104013645707956823299433/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((500000000000000000000000000000000000001812760034114269892058248583/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap63
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 85153039502163864733379904897289367919805223/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (200000000000000000000000000000000000000725104013645707956823299433/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (85153039502163864733379904897289367919805223/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (3406121580086554589335196195891574716792209/40000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (500000000000000000000000000000000000001812760034114269892058248583/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 200000000000000000000000000000000000000725104013645707956823299433/200000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000000000000000000000000000000001812760034114269892058248583/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (4257651975108193236668995244864468395982543/100000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 85153039502163864733379904897289367919805223/1000000000000000000000000000000000000000000000000000000000000000 / (500000000000000000000000000000000000001812760034114269892058248583/500000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 3406121580086554589335196195891574716792209/40000000000000000000000000000000000000000000000000000000000000 / (200000000000000000000000000000000000000725104013645707956823299433/200000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (5322064968885241545836244056080585494978179/125000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap65 : ((21288259875540966183344976224322341979903067/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 65 ∧ tanSeq 65 ≤ ((21288259875540966183344976224322341979903069/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 65 = tanSeq 64 / (Real.sqrt (1 + tanSeq 64 ^ 2) + 1) := tanSeq_succ 64
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000000000000000000000000000000000906380017057134946029124291/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((250000000000000000000000000000000000000226595004264283736507281073/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap64
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 4257651975108193236668995244864468395982543/100000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000000000000000000000000000000000906380017057134946029124291/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (4257651975108193236668995244864468395982543/100000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (5322064968885241545836244056080585494978179/125000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (250000000000000000000000000000000000000226595004264283736507281073/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000000000000000000000906380017057134946029124291/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250000000000000000000000000000000000000226595004264283736507281073/250000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (21288259875540966183344976224322341979903067/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 4257651975108193236668995244864468395982543/100000000000000000000000000000000000000000000000000000000000000 / (250000000000000000000000000000000000000226595004264283736507281073/250000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 5322064968885241545836244056080585494978179/125000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000000000000000000000906380017057134946029124291/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (21288259875540966183344976224322341979903069/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap66 : ((tLo66 : ℚ) : ℝ) ≤ tanSeq 66 ∧ tanSeq 66 ≤ ((tHi66 : ℚ) : ℝ) := by
  have h2 : tanSeq 66 = tanSeq 65 / (Real.sqrt (1 + tanSeq 65 ^ 2) + 1) := tanSeq_succ 65
  rw [h2]
  exact tan_trap_step (ulo := ((62500000000000000000000000000000000000014162187766517733531705067/62500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000000000000000000000000000000000000000226595004264283736507281073/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap65
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 21288259875540966183344976224322341979903067/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (62500000000000000000000000000000000000014162187766517733531705067/62500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (21288259875540966183344976224322341979903067/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (21288259875540966183344976224322341979903069/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000000000000000000000000000000000000000226595004264283736507281073/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 62500000000000000000000000000000000000014162187766517733531705067/62500000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000000000000000000000226595004264283736507281073/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (10644129937770483091672488112161170989950327/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 21288259875540966183344976224322341979903067/1000000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000000000000000000000226595004264283736507281073/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 21288259875540966183344976224322341979903069/1000000000000000000000000000000000000000000000000000000000000000 / (62500000000000000000000000000000000000014162187766517733531705067/62500000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (10644129937770483091672488112161170989950329/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem pi_trap : (piLo : ℝ) ≤ π ∧ π ≤ (piHi : ℝ) := by
  have ht := tan_trap66
  have hθpos : (0 : ℝ) < π / 2 ^ (66 + 2) :=
    div_pos Real.pi_pos (by positivity)
  have hθlt : π / 2 ^ (66 + 2) < π / 2 := by
    have h1 : (π : ℝ) / 2 ^ (66 + 2) ≤ π / 4 := by
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (66 + 2))
        (by norm_num : (0 : ℝ) < 4)]
      have h4 : (4 : ℝ) ≤ 2 ^ (66 + 2) := by norm_num [pow_succ]
      nlinarith [Real.pi_pos, h4]
    linarith [Real.pi_pos]
  have hcos : 0 < Real.cos (π / 2 ^ (66 + 2)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθlt⟩
  have hsin : Real.sin (π / 2 ^ (66 + 2))
      = tanSeq 66 / Real.sqrt (1 + tanSeq 66 ^ 2) := by
    have h1 : tanSeq 66 = Real.tan (π / 2 ^ (66 + 2)) := rfl
    rw [h1, sqrt_one_add_tan_sq (θ := π / 2 ^ (66 + 2))
      ⟨by linarith [Real.pi_pos], hθlt⟩, Real.tan_eq_sin_div_cos]
    field_simp [hcos.ne']
  have huF : Real.sqrt (1 + tanSeq 66 ^ 2) ≤ (uHiF : ℝ) := by
    apply sqrt_le_of_le_sq (y := (uHiF : ℝ))
    · have h : (0 : ℚ) ≤ uHiF := by norm_num [tLo66, tHi66, uHiF, piLo, piHi, MLo, MHi, rLo, rHi]
      exact_mod_cast h
    · have hnn : (0 : ℝ) ≤ tanSeq 66 := le_trans (by
        have h : (0 : ℚ) ≤ tLo66 := by norm_num [tLo66, tHi66, uHiF, piLo, piHi, MLo, MHi, rLo, rHi]
        exact_mod_cast h) ht.1
      have hsq : 1 + tanSeq 66 ^ 2 ≤ 1 + (tHi66 : ℝ) ^ 2 := by
        have h := pow_le_pow_left₀ hnn ht.2 2
        linarith
      have h2 : ((1 + tHi66 ^ 2 : ℚ) : ℝ) = 1 + (tHi66 : ℝ) ^ 2 := by push_cast; ring
      have h3 : (1 : ℚ) + tHi66 ^ 2 ≤ uHiF ^ 2 := by
        norm_num [tLo66, tHi66, uHiF, piLo, piHi, MLo, MHi, rLo, rHi]
      have h4 : ((1 + tHi66 ^ 2 : ℚ) : ℝ) ≤ ((uHiF ^ 2 : ℚ) : ℝ) := by exact_mod_cast h3
      have h5 : ((uHiF ^ 2 : ℚ) : ℝ) = (uHiF : ℝ) ^ 2 := by push_cast; ring
      exact le_trans hsq (le_trans (le_of_eq h2.symm) (le_trans h4 (le_of_eq h5)))
  have hsin_lo : ((tLo66 : ℚ) : ℝ) / ((uHiF : ℚ) : ℝ)
      ≤ Real.sin (π / 2 ^ (66 + 2)) := by
    rw [hsin]
    exact div_le_div₀ (le_trans (by
      have h : (0 : ℚ) ≤ tLo66 := by norm_num [tLo66, tHi66, uHiF, piLo, piHi, MLo, MHi, rLo, rHi]
      exact_mod_cast h) ht.1) ht.1
      (Real.sqrt_pos_of_pos (by linarith [sq_nonneg (tanSeq 66)])) huF
  have hpi_eq : (2 : ℝ) ^ (66 + 2) * (π / 2 ^ (66 + 2)) = π := by
    field_simp
  constructor
  · have e1 : (piLo : ℝ)
        = (2 : ℝ) ^ (66 + 2) * (((tLo66 : ℚ) : ℝ) / ((uHiF : ℚ) : ℝ)) := by
      have h : piLo = 2 ^ (66 + 2) * (tLo66 / uHiF) := by norm_num [tLo66, tHi66, uHiF, piLo, piHi, MLo, MHi, rLo, rHi]
      have h2 : ((piLo : ℚ) : ℝ)
          = ((2 ^ (66 + 2) * (tLo66 / uHiF) : ℚ) : ℝ) := by rw [h]
      rw [h2]; push_cast; ring
    have s1 : (2 : ℝ) ^ (66 + 2) * (((tLo66 : ℚ) : ℝ) / ((uHiF : ℚ) : ℝ))
        ≤ (2 : ℝ) ^ (66 + 2) * Real.sin (π / 2 ^ (66 + 2)) :=
      mul_le_mul_of_nonneg_left hsin_lo (by positivity)
    have s2 : (2 : ℝ) ^ (66 + 2) * Real.sin (π / 2 ^ (66 + 2))
        ≤ (2 : ℝ) ^ (66 + 2) * (π / 2 ^ (66 + 2)) :=
      mul_le_mul_of_nonneg_left (le_of_lt (Real.sin_lt hθpos)) (by positivity)
    exact le_trans (le_of_eq e1) (le_trans s1 (le_trans s2 (le_of_eq hpi_eq)))
  · have e2 : (piHi : ℝ)
        = (2 : ℝ) ^ (66 + 2) * ((tHi66 : ℚ) : ℝ) := by
      have h : piHi = 2 ^ (66 + 2) * tHi66 := by norm_num [tLo66, tHi66, uHiF, piLo, piHi, MLo, MHi, rLo, rHi]
      have h2 : ((piHi : ℚ) : ℝ)
          = ((2 ^ (66 + 2) * tHi66 : ℚ) : ℝ) := by rw [h]
      rw [h2]; push_cast; ring
    have s1 : (2 : ℝ) ^ (66 + 2) * (π / 2 ^ (66 + 2))
        ≤ (2 : ℝ) ^ (66 + 2) * tanSeq 66 :=
      mul_le_mul_of_nonneg_left (le_of_lt (Real.lt_tan hθpos hθlt)) (by positivity)
    have s2 : (2 : ℝ) ^ (66 + 2) * tanSeq 66
        ≤ (2 : ℝ) ^ (66 + 2) * ((tHi66 : ℚ) : ℝ) :=
      mul_le_mul_of_nonneg_left ht.2 (by positivity)
    exact le_trans (le_of_eq hpi_eq.symm)
      (le_trans s1 (le_trans s2 (le_of_eq e2.symm)))

section Assembly

def omLoDec : ℚ := 196992316457207040302168483807010583021 / 100000000000000000000000000000000000000

def omHiDec : ℚ := 98496158228603520151084241903505291511 / 50000000000000000000000000000000000000

/-- The period expression built from the certified quantities:
Ω = π / (M · r) with M = agmLimit and r = rReal. The identification
of this expression with the period integral is the header citation
(DLMF §19.8, §19.12). -/
noncomputable def omegaExpr : ℝ := π / (agmLimit * rReal)

theorem omega_trap : (omLoDec : ℝ) ≤ omegaExpr ∧ omegaExpr ≤ (omHiDec : ℝ) := by
  obtain ⟨hMlo, hMhi⟩ := agmLimit_trap
  obtain ⟨hplo, hphi⟩ := pi_trap
  obtain ⟨hrlo, hrhi⟩ := r_trap
  have hMlo0 : (0 : ℝ) < (MLo : ℝ) := by
    have h : (0 : ℚ) < MLo := by norm_num [tLo66, tHi66, uHiF, piLo, piHi, MLo, MHi, rLo, rHi, omLoDec, omHiDec]
    exact_mod_cast h
  have hrlo0 : (0 : ℝ) < (rLo : ℝ) := by
    have h : (0 : ℚ) < rLo := by norm_num [tLo66, tHi66, uHiF, piLo, piHi, MLo, MHi, rLo, rHi, omLoDec, omHiDec]
    exact_mod_cast h
  have hMpos : 0 < agmLimit := lt_of_lt_of_le hMlo0 hMlo
  have hrpos : 0 < rReal := lt_of_lt_of_le hrlo0 hrlo
  have hpiHi0 : (0 : ℝ) ≤ (piHi : ℝ) := by
    have h : (0 : ℚ) ≤ piHi := by norm_num [tLo66, tHi66, uHiF, piLo, piHi, MLo, MHi, rLo, rHi, omLoDec, omHiDec]
    exact_mod_cast h
  have h1 : ((piLo : ℚ) : ℝ) / ((MHi : ℝ) * (rHi : ℝ)) ≤ omegaExpr := by
    unfold omegaExpr
    exact div_le_div₀ Real.pi_pos.le hplo (mul_pos hMpos hrpos)
      (mul_le_mul hMhi hrhi hrpos.le (le_trans hMlo0.le (le_trans hMlo hMhi)))
  have h2 : omegaExpr ≤ ((piHi : ℚ) : ℝ) / ((MLo : ℝ) * (rLo : ℝ)) := by
    unfold omegaExpr
    exact div_le_div₀ hpiHi0 hphi (mul_pos hMlo0 hrlo0)
      (mul_le_mul hMlo hrlo hrlo0.le hMpos.le)
  refine ⟨le_trans ?_ h1, le_trans h2 ?_⟩
  · have h : omLoDec ≤ piLo / (MHi * rHi) := by norm_num [tLo66, tHi66, uHiF, piLo, piHi, MLo, MHi, rLo, rHi, omLoDec, omHiDec]
    exact_mod_cast h
  · have h : piHi / (MLo * rLo) ≤ omHiDec := by norm_num [tLo66, tHi66, uHiF, piLo, piHi, MLo, MHi, rLo, rHi, omLoDec, omHiDec]
    exact_mod_cast h

/-- The certified interval has width below 10⁻³⁷ — tighter than the
Stage 2 L'(E,1) interval width (2.8·10⁻²²), so the tolerance target
is met, not widened. -/
theorem omega_width : (omHiDec : ℝ) - (omLoDec : ℝ) ≤ 1 / 10 ^ 37 := by
  have h : omHiDec - omLoDec ≤ (1 : ℚ) / 10 ^ 37 := by norm_num [tLo66, tHi66, uHiF, piLo, piHi, MLo, MHi, rLo, rHi, omLoDec, omHiDec]
  have h2 : ((omHiDec - omLoDec : ℚ) : ℝ) ≤ ((1 / 10 ^ 37 : ℚ) : ℝ) := by
    exact_mod_cast h
  push_cast at h2
  exact h2

end Assembly

end OmegaCert

#print axioms OmegaCert.omega_trap
#print axioms OmegaCert.agmLimit_trap
#print axioms OmegaCert.pi_trap
