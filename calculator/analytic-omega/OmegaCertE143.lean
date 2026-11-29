import Mathlib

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
  bracketed in a rational interval of width 10⁻²⁸ (IVT plus the
  factorisation F = (X - e)(X² + eX + e² - 4/3), whose quadratic
  factor has no real root since 3e²/4 - 4/3 > 0) — one real
  component;
* rational interval traps, by exact rational arithmetic, for
  q = √F'(e), p = 3e/2, m = (q - p)/(2q), r = √q;
* the AGM iteration for M = AGM(1, √(1 - m)): the real iteration is
  trapped between explicit rational interval sequences (six steps,
  trap width below 2·10⁻²⁹);
* π, trapped by the tan half-angle iteration (42 steps, final width
  below 10⁻²⁴): π ∈ (2⁴⁴ sin θ, 2⁴⁴ tan θ) for θ = π/2⁴⁴ by
  `Real.sin_lt` and `Real.lt_tan`, the iterates trapped by exact
  rational arithmetic;
* assembly: the value π/(M·r) trapped in an interval of width
  below 10⁻²⁴.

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

/-- Rational bracket for the unique real root, width 10⁻²⁸. -/
def eLo : ℚ := 16299990569658235945134489207 / 10000000000000000000000000000

def eHi : ℚ := eLo + 1 / 10 ^ 28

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
  have h3 : (eLo : ℝ) ^ 2 ≤ eRoot ^ 2 := pow_le_pow_left eLo_pos.le h1 2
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

def qLo : ℚ := 25763069389719636745466642161129721/10000000000000000000000000000000000

def qHi : ℚ := 25763069389719636745466642163027787/10000000000000000000000000000000000

def mLo : ℚ := 1313083535232282827764908349129721/51526138779439273490933284326055574

def mHi : ℚ := 45278742594216649233272701811303/1776763406187561154859768424905498

def rLo : ℚ := 16050878290523430651295295628479337/10000000000000000000000000000000000

def rHi : ℚ := 16050878290523430651295295629070603/10000000000000000000000000000000000

theorem fp_mem : (fpLo : ℝ) ≤ 3 * eRoot ^ 2 - 4 / 3
    ∧ 3 * eRoot ^ 2 - 4 / 3 ≤ (fpHi : ℝ) := by
  have h1 : (eLo : ℝ) ≤ eRoot := eRoot_mem.1
  have h2 : eRoot ≤ (eHi : ℝ) := eRoot_mem.2
  have h3 : (eLo : ℝ) ^ 2 ≤ eRoot ^ 2 := pow_le_pow_left eLo_pos.le h1 2
  have h4 : eRoot ^ 2 ≤ (eHi : ℝ) ^ 2 :=
    pow_le_pow_left (le_trans eLo_pos.le h1) h2 2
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
    div_le_div (by linarith [hnum_pos, hnum_lo]) hnum_lo (by linarith [hq0])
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
    div_le_div (by linarith [hnum_pos, hnum_hi]) hnum_hi (by linarith [hqLo0])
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
  rcases le_or_lt k n with h | h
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
    ∧ ((2467939634875963329742829110967639 / 2500000000000000000000000000000000 : ℚ) : ℝ)
      ≤ (agmPair 0).2
    ∧ (agmPair 0).2
      ≤ ((2467939634875963329742829111053523 / 2500000000000000000000000000000000 : ℚ) : ℝ) := by
  rw [agmPair_zero]
  refine ⟨le_refl 1, le_refl 1, ?_, ?_⟩
  · show ((2467939634875963329742829110967639 / 2500000000000000000000000000000000 : ℚ) : ℝ)
      ≤ Real.sqrt (1 - mReal)
    apply le_sqrt_of_sq_le
      (y := ((2467939634875963329742829110967639 / 2500000000000000000000000000000000 : ℚ) : ℝ))
    · have h : (0 : ℚ)
          ≤ 2467939634875963329742829110967639 / 2500000000000000000000000000000000 := by
        norm_num
      exact_mod_cast h
    · have h1 : ((2467939634875963329742829110967639 / 2500000000000000000000000000000000 : ℚ) : ℝ) ^ 2
          = ((2467939634875963329742829110967639 / 2500000000000000000000000000000000 : ℚ) ^ 2 : ℝ) := by
        push_cast; ring
      have h2 : (2467939634875963329742829110967639 / 2500000000000000000000000000000000 : ℚ) ^ 2
          ≤ 1 - mHi := by norm_num [mHi]
      have h3 : ((2467939634875963329742829110967639 / 2500000000000000000000000000000000 : ℚ) ^ 2 : ℝ)
          ≤ 1 - (mHi : ℝ) := by exact_mod_cast h2
      rw [h1]
      exact le_trans h3 (by linarith [m_le_mHi])
  · show Real.sqrt (1 - mReal)
      ≤ ((2467939634875963329742829111053523 / 2500000000000000000000000000000000 : ℚ) : ℝ)
    apply sqrt_le_of_le_sq
      (y := ((2467939634875963329742829111053523 / 2500000000000000000000000000000000 : ℚ) : ℝ))
    · have h : (0 : ℚ)
          ≤ 2467939634875963329742829111053523 / 2500000000000000000000000000000000 := by
        norm_num
      exact_mod_cast h
    · have h2 : (1 : ℚ) - mLo
          ≤ (2467939634875963329742829111053523 / 2500000000000000000000000000000000 : ℚ) ^ 2 := by
        norm_num [mLo]
      have h3 : (1 : ℝ) - (mLo : ℝ)
          ≤ ((2467939634875963329742829111053523 / 2500000000000000000000000000000000 : ℚ) ^ 2 : ℝ) := by
        exact_mod_cast h2
      have h4 : ((2467939634875963329742829111053523 / 2500000000000000000000000000000000 : ℚ) ^ 2 : ℝ)
          = ((2467939634875963329742829111053523 / 2500000000000000000000000000000000 : ℚ) : ℝ) ^ 2 := by
        push_cast; ring
      rw [h4]
      exact le_trans (by linarith [mLo_le]) h3
theorem agm_trap1 : ((4967939634875963329742829110967639/5000000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 1).1 ∧ (agmPair 1).1 ≤ ((4967939634875963329742829111053523/5000000000000000000000000000000000 : ℚ) : ℝ) ∧
    ((4967836183768505998040645298856057/5000000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 1).2 ∧ (agmPair 1).2 ≤ ((2483918091884252999020322649471249/2500000000000000000000000000000000 : ℚ) : ℝ) := by
  have h := agm_trap_step (a := (agmPair 0).1) (b := (agmPair 0).2)
    (alo := (1 : ℝ)) (ahi := (1 : ℝ)) (blo := ((2467939634875963329742829110967639/2500000000000000000000000000000000 : ℚ) : ℝ)) (bhi := ((2467939634875963329742829111053523/2500000000000000000000000000000000 : ℚ) : ℝ))
    (alo' := ((4967939634875963329742829110967639/5000000000000000000000000000000000 : ℚ) : ℝ)) (ahi' := ((4967939634875963329742829111053523/5000000000000000000000000000000000 : ℚ) : ℝ)) (blo' := ((4967836183768505998040645298856057/5000000000000000000000000000000000 : ℚ) : ℝ)) (bhi' := ((2483918091884252999020322649471249/2500000000000000000000000000000000 : ℚ) : ℝ))
    ⟨agm_trap0.1, agm_trap0.2.1⟩ ⟨agm_trap0.2.2.1, agm_trap0.2.2.2⟩
    ⟨(by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1)), (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 2467939634875963329742829110967639/2500000000000000000000000000000000))⟩
    (by exact_mod_cast (by norm_num : (4967939634875963329742829110967639/5000000000000000000000000000000000 : ℚ) ≤ (1 + 2467939634875963329742829110967639/2500000000000000000000000000000000) / 2))
    (by exact_mod_cast (by norm_num : (1 + 2467939634875963329742829111053523/2500000000000000000000000000000000) / 2 ≤ (4967939634875963329742829111053523/5000000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (4967836183768505998040645298856057/5000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1 : ℚ) * (2467939634875963329742829110967639/2500000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (1 : ℚ) * (2467939634875963329742829111053523/2500000000000000000000000000000000 : ℚ) ≤ (2483918091884252999020322649471249/2500000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 4967836183768505998040645298856057/5000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 2483918091884252999020322649471249/2500000000000000000000000000000000))
  rw [show (agmPair 1).1 = ((agmPair 0).1 + (agmPair 0).2) / 2 from agmPair_succ_fst 0,
    show (agmPair 1).2 = Real.sqrt ((agmPair 0).1 * (agmPair 0).2) from agmPair_succ_snd 0]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem agm_trap2 : ((620985988665279332986467150613981/625000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 2).1 ∧ (agmPair 2).1 ≤ ((9935775818644469327783474409996021/10000000000000000000000000000000000 : ℚ) : ℝ) ∧
    ((2483943954526475963347908834219017/2500000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 2).2 ∧ (agmPair 2).2 ≤ ((4967887909052951926695817668524197/5000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h := agm_trap_step (a := (agmPair 1).1) (b := (agmPair 1).2)
    (alo := ((4967939634875963329742829110967639/5000000000000000000000000000000000 : ℚ) : ℝ)) (ahi := ((4967939634875963329742829111053523/5000000000000000000000000000000000 : ℚ) : ℝ)) (blo := ((4967836183768505998040645298856057/5000000000000000000000000000000000 : ℚ) : ℝ)) (bhi := ((2483918091884252999020322649471249/2500000000000000000000000000000000 : ℚ) : ℝ))
    (alo' := ((620985988665279332986467150613981/625000000000000000000000000000000 : ℚ) : ℝ)) (ahi' := ((9935775818644469327783474409996021/10000000000000000000000000000000000 : ℚ) : ℝ)) (blo' := ((2483943954526475963347908834219017/2500000000000000000000000000000000 : ℚ) : ℝ)) (bhi' := ((4967887909052951926695817668524197/5000000000000000000000000000000000 : ℚ) : ℝ))
    ⟨agm_trap1.1, agm_trap1.2.1⟩ ⟨agm_trap1.2.2.1, agm_trap1.2.2.2⟩
    ⟨(by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 4967939634875963329742829110967639/5000000000000000000000000000000000)), (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 4967836183768505998040645298856057/5000000000000000000000000000000000))⟩
    (by exact_mod_cast (by norm_num : (620985988665279332986467150613981/625000000000000000000000000000000 : ℚ) ≤ (4967939634875963329742829110967639/5000000000000000000000000000000000 + 4967836183768505998040645298856057/5000000000000000000000000000000000) / 2))
    (by exact_mod_cast (by norm_num : (4967939634875963329742829111053523/5000000000000000000000000000000000 + 2483918091884252999020322649471249/2500000000000000000000000000000000) / 2 ≤ (9935775818644469327783474409996021/10000000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (2483943954526475963347908834219017/2500000000000000000000000000000000 : ℚ) ^ 2 ≤ (4967939634875963329742829110967639/5000000000000000000000000000000000 : ℚ) * (4967836183768505998040645298856057/5000000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (4967939634875963329742829111053523/5000000000000000000000000000000000 : ℚ) * (2483918091884252999020322649471249/2500000000000000000000000000000000 : ℚ) ≤ (4967887909052951926695817668524197/5000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 2483943954526475963347908834219017/2500000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 4967887909052951926695817668524197/5000000000000000000000000000000000))
  rw [show (agmPair 2).1 = ((agmPair 1).1 + (agmPair 1).2) / 2 from agmPair_succ_fst 1,
    show (agmPair 2).2 = Real.sqrt ((agmPair 1).1 * (agmPair 1).2) from agmPair_succ_snd 1]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem agm_trap3 : ((4967887909187593295293777436674941/5000000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 3).1 ∧ (agmPair 3).1 ≤ ((3974310327350074636235021949408883/4000000000000000000000000000000000 : ℚ) : ℝ) ∧
    ((9935775818375186590583905777704143/10000000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 3).2 ∧ (agmPair 3).2 ≤ ((993577581837518659058390577787647/1000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h := agm_trap_step (a := (agmPair 2).1) (b := (agmPair 2).2)
    (alo := ((620985988665279332986467150613981/625000000000000000000000000000000 : ℚ) : ℝ)) (ahi := ((9935775818644469327783474409996021/10000000000000000000000000000000000 : ℚ) : ℝ)) (blo := ((2483943954526475963347908834219017/2500000000000000000000000000000000 : ℚ) : ℝ)) (bhi := ((4967887909052951926695817668524197/5000000000000000000000000000000000 : ℚ) : ℝ))
    (alo' := ((4967887909187593295293777436674941/5000000000000000000000000000000000 : ℚ) : ℝ)) (ahi' := ((3974310327350074636235021949408883/4000000000000000000000000000000000 : ℚ) : ℝ)) (blo' := ((9935775818375186590583905777704143/10000000000000000000000000000000000 : ℚ) : ℝ)) (bhi' := ((993577581837518659058390577787647/1000000000000000000000000000000000 : ℚ) : ℝ))
    ⟨agm_trap2.1, agm_trap2.2.1⟩ ⟨agm_trap2.2.2.1, agm_trap2.2.2.2⟩
    ⟨(by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 620985988665279332986467150613981/625000000000000000000000000000000)), (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 2483943954526475963347908834219017/2500000000000000000000000000000000))⟩
    (by exact_mod_cast (by norm_num : (4967887909187593295293777436674941/5000000000000000000000000000000000 : ℚ) ≤ (620985988665279332986467150613981/625000000000000000000000000000000 + 2483943954526475963347908834219017/2500000000000000000000000000000000) / 2))
    (by exact_mod_cast (by norm_num : (9935775818644469327783474409996021/10000000000000000000000000000000000 + 4967887909052951926695817668524197/5000000000000000000000000000000000) / 2 ≤ (3974310327350074636235021949408883/4000000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (9935775818375186590583905777704143/10000000000000000000000000000000000 : ℚ) ^ 2 ≤ (620985988665279332986467150613981/625000000000000000000000000000000 : ℚ) * (2483943954526475963347908834219017/2500000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (9935775818644469327783474409996021/10000000000000000000000000000000000 : ℚ) * (4967887909052951926695817668524197/5000000000000000000000000000000000 : ℚ) ≤ (993577581837518659058390577787647/1000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 9935775818375186590583905777704143/10000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 993577581837518659058390577787647/1000000000000000000000000000000000))
  rw [show (agmPair 3).1 = ((agmPair 2).1 + (agmPair 2).2) / 2 from agmPair_succ_fst 2,
    show (agmPair 3).2 = Real.sqrt ((agmPair 2).1 * (agmPair 2).2) from agmPair_succ_snd 2]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem agm_trap4 : ((794862065470014927246858426042161/800000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 4).1 ∧ (agmPair 4).1 ≤ ((7948620654700149272468584260559471/8000000000000000000000000000000000 : ℚ) : ℝ) ∧
    ((2483943954593796647646432581381753/2500000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 4).2 ∧ (agmPair 4).2 ≤ ((9935775818375186590585730325699339/10000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h := agm_trap_step (a := (agmPair 3).1) (b := (agmPair 3).2)
    (alo := ((4967887909187593295293777436674941/5000000000000000000000000000000000 : ℚ) : ℝ)) (ahi := ((3974310327350074636235021949408883/4000000000000000000000000000000000 : ℚ) : ℝ)) (blo := ((9935775818375186590583905777704143/10000000000000000000000000000000000 : ℚ) : ℝ)) (bhi := ((993577581837518659058390577787647/1000000000000000000000000000000000 : ℚ) : ℝ))
    (alo' := ((794862065470014927246858426042161/800000000000000000000000000000000 : ℚ) : ℝ)) (ahi' := ((7948620654700149272468584260559471/8000000000000000000000000000000000 : ℚ) : ℝ)) (blo' := ((2483943954593796647646432581381753/2500000000000000000000000000000000 : ℚ) : ℝ)) (bhi' := ((9935775818375186590585730325699339/10000000000000000000000000000000000 : ℚ) : ℝ))
    ⟨agm_trap3.1, agm_trap3.2.1⟩ ⟨agm_trap3.2.2.1, agm_trap3.2.2.2⟩
    ⟨(by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 4967887909187593295293777436674941/5000000000000000000000000000000000)), (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 9935775818375186590583905777704143/10000000000000000000000000000000000))⟩
    (by exact_mod_cast (by norm_num : (794862065470014927246858426042161/800000000000000000000000000000000 : ℚ) ≤ (4967887909187593295293777436674941/5000000000000000000000000000000000 + 9935775818375186590583905777704143/10000000000000000000000000000000000) / 2))
    (by exact_mod_cast (by norm_num : (3974310327350074636235021949408883/4000000000000000000000000000000000 + 993577581837518659058390577787647/1000000000000000000000000000000000) / 2 ≤ (7948620654700149272468584260559471/8000000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (2483943954593796647646432581381753/2500000000000000000000000000000000 : ℚ) ^ 2 ≤ (4967887909187593295293777436674941/5000000000000000000000000000000000 : ℚ) * (9935775818375186590583905777704143/10000000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (3974310327350074636235021949408883/4000000000000000000000000000000000 : ℚ) * (993577581837518659058390577787647/1000000000000000000000000000000000 : ℚ) ≤ (9935775818375186590585730325699339/10000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 2483943954593796647646432581381753/2500000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 9935775818375186590585730325699339/10000000000000000000000000000000000))
  rw [show (agmPair 4).1 = ((agmPair 3).1 + (agmPair 3).2) / 2 from agmPair_succ_fst 3,
    show (agmPair 4).2 = Real.sqrt ((agmPair 3).1 * (agmPair 3).2) from agmPair_succ_snd 3]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem agm_trap5 : ((39743103273500746362342921302108049/40000000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 5).1 ∧ (agmPair 5).1 ≤ ((79486206547001492724685842605594711/80000000000000000000000000000000000 : ℚ) : ℝ) ∧
    ((2483943954593796647646432581381753/2500000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 5).2 ∧ (agmPair 5).2 ≤ ((9935775818375186590585730325699339/10000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h := agm_trap_step (a := (agmPair 4).1) (b := (agmPair 4).2)
    (alo := ((794862065470014927246858426042161/800000000000000000000000000000000 : ℚ) : ℝ)) (ahi := ((7948620654700149272468584260559471/8000000000000000000000000000000000 : ℚ) : ℝ)) (blo := ((2483943954593796647646432581381753/2500000000000000000000000000000000 : ℚ) : ℝ)) (bhi := ((9935775818375186590585730325699339/10000000000000000000000000000000000 : ℚ) : ℝ))
    (alo' := ((39743103273500746362342921302108049/40000000000000000000000000000000000 : ℚ) : ℝ)) (ahi' := ((79486206547001492724685842605594711/80000000000000000000000000000000000 : ℚ) : ℝ)) (blo' := ((2483943954593796647646432581381753/2500000000000000000000000000000000 : ℚ) : ℝ)) (bhi' := ((9935775818375186590585730325699339/10000000000000000000000000000000000 : ℚ) : ℝ))
    ⟨agm_trap4.1, agm_trap4.2.1⟩ ⟨agm_trap4.2.2.1, agm_trap4.2.2.2⟩
    ⟨(by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 794862065470014927246858426042161/800000000000000000000000000000000)), (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 2483943954593796647646432581381753/2500000000000000000000000000000000))⟩
    (by exact_mod_cast (by norm_num : (39743103273500746362342921302108049/40000000000000000000000000000000000 : ℚ) ≤ (794862065470014927246858426042161/800000000000000000000000000000000 + 2483943954593796647646432581381753/2500000000000000000000000000000000) / 2))
    (by exact_mod_cast (by norm_num : (7948620654700149272468584260559471/8000000000000000000000000000000000 + 9935775818375186590585730325699339/10000000000000000000000000000000000) / 2 ≤ (79486206547001492724685842605594711/80000000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (2483943954593796647646432581381753/2500000000000000000000000000000000 : ℚ) ^ 2 ≤ (794862065470014927246858426042161/800000000000000000000000000000000 : ℚ) * (2483943954593796647646432581381753/2500000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (7948620654700149272468584260559471/8000000000000000000000000000000000 : ℚ) * (9935775818375186590585730325699339/10000000000000000000000000000000000 : ℚ) ≤ (9935775818375186590585730325699339/10000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 2483943954593796647646432581381753/2500000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 9935775818375186590585730325699339/10000000000000000000000000000000000))
  rw [show (agmPair 5).1 = ((agmPair 4).1 + (agmPair 4).2) / 2 from agmPair_succ_fst 4,
    show (agmPair 5).2 = Real.sqrt ((agmPair 4).1 * (agmPair 4).2) from agmPair_succ_snd 4]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem agm_trap6 : ((79486206547001492724685842604216097/80000000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 6).1 ∧ (agmPair 6).1 ≤ ((158972413094002985449371685211189423/160000000000000000000000000000000000 : ℚ) : ℝ) ∧
    ((2483943954593796647646432581381753/2500000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 6).2 ∧ (agmPair 6).2 ≤ ((9935775818375186590585730325699339/10000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h := agm_trap_step (a := (agmPair 5).1) (b := (agmPair 5).2)
    (alo := ((39743103273500746362342921302108049/40000000000000000000000000000000000 : ℚ) : ℝ)) (ahi := ((79486206547001492724685842605594711/80000000000000000000000000000000000 : ℚ) : ℝ)) (blo := ((2483943954593796647646432581381753/2500000000000000000000000000000000 : ℚ) : ℝ)) (bhi := ((9935775818375186590585730325699339/10000000000000000000000000000000000 : ℚ) : ℝ))
    (alo' := ((79486206547001492724685842604216097/80000000000000000000000000000000000 : ℚ) : ℝ)) (ahi' := ((158972413094002985449371685211189423/160000000000000000000000000000000000 : ℚ) : ℝ)) (blo' := ((2483943954593796647646432581381753/2500000000000000000000000000000000 : ℚ) : ℝ)) (bhi' := ((9935775818375186590585730325699339/10000000000000000000000000000000000 : ℚ) : ℝ))
    ⟨agm_trap5.1, agm_trap5.2.1⟩ ⟨agm_trap5.2.2.1, agm_trap5.2.2.2⟩
    ⟨(by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 39743103273500746362342921302108049/40000000000000000000000000000000000)), (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 2483943954593796647646432581381753/2500000000000000000000000000000000))⟩
    (by exact_mod_cast (by norm_num : (79486206547001492724685842604216097/80000000000000000000000000000000000 : ℚ) ≤ (39743103273500746362342921302108049/40000000000000000000000000000000000 + 2483943954593796647646432581381753/2500000000000000000000000000000000) / 2))
    (by exact_mod_cast (by norm_num : (79486206547001492724685842605594711/80000000000000000000000000000000000 + 9935775818375186590585730325699339/10000000000000000000000000000000000) / 2 ≤ (158972413094002985449371685211189423/160000000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (2483943954593796647646432581381753/2500000000000000000000000000000000 : ℚ) ^ 2 ≤ (39743103273500746362342921302108049/40000000000000000000000000000000000 : ℚ) * (2483943954593796647646432581381753/2500000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (79486206547001492724685842605594711/80000000000000000000000000000000000 : ℚ) * (9935775818375186590585730325699339/10000000000000000000000000000000000 : ℚ) ≤ (9935775818375186590585730325699339/10000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 2483943954593796647646432581381753/2500000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 9935775818375186590585730325699339/10000000000000000000000000000000000))
  rw [show (agmPair 6).1 = ((agmPair 5).1 + (agmPair 5).2) / 2 from agmPair_succ_fst 5,
    show (agmPair 6).2 = Real.sqrt ((agmPair 5).1 * (agmPair 5).2) from agmPair_succ_snd 5]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

def MLo : ℚ := 2483943954593796647646432581381753 / 2500000000000000000000000000000000

def MHi : ℚ := 158972413094002985449371685211189423 / 160000000000000000000000000000000000

theorem agmLimit_trap : (MLo : ℝ) ≤ agmLimit ∧ agmLimit ≤ (MHi : ℝ) := by
  refine ⟨le_trans ?_ (agm_b_le_limit 6), le_trans (agm_limit_le_a 6) ?_⟩
  · show ((2483943954593796647646432581381753 / 2500000000000000000000000000000000 : ℚ) : ℝ)
      ≤ (agmPair 6).2
    exact agm_trap6.2.2.1
  · show (agmPair 6).1
      ≤ ((158972413094002985449371685211189423 / 160000000000000000000000000000000000 : ℚ) : ℝ)
    exact agm_trap6.2.1

section Pi

theorem one_add_tan_sq {θ : ℝ} (hc : Real.cos θ ≠ 0) :
    1 + Real.tan θ ^ 2 = 1 / Real.cos θ ^ 2 := by
  rw [Real.tan_eq_sin_div_cos, div_pow]
  field_simp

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
        div_le_div_iff (by positivity : (0 : ℝ) < 2 ^ 2 * 2 ^ n)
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
        have h := pow_le_pow_left hpos.le ht.1 2
        linarith))
  have hu_hi : Real.sqrt (1 + t ^ 2) ≤ uhi :=
    sqrt_le_of_le_sq huhi
      (le_trans (by
        have h := pow_le_pow_left (le_trans hpos.le ht.1) ht.2 2
        linarith) hsq_hi)
  have hupos : (0 : ℝ) < Real.sqrt (1 + t ^ 2) + 1 := by
    linarith [Real.sqrt_nonneg (1 + t ^ 2)]
  refine ⟨le_trans hlo' ?_, le_trans ?_ hhi'⟩
  · exact div_le_div (le_trans hpos.le ht.1) ht.1 hupos (by linarith [hu_hi])
  · exact div_le_div (le_trans (le_trans hpos.le ht.1) ht.2) ht.2 (by linarith [hulo])
      (by linarith [hu_lo])

def tLo42 : ℚ := 892894335490209766266685681067390305713 / 5000000000000000000000000000000000000000000000000000

def tHi42 : ℚ := 1785788670980419532533371362134780611431 / 10000000000000000000000000000000000000000000000000000

def uLoF : ℚ := 100000000000000000000000001594520588701 / 100000000000000000000000000000000000000

def uHiF : ℚ := 10000000000000000000000000159452058870101 / 10000000000000000000000000000000000000000

def piLo : ℚ := 2556634646476068716196812676330618490069851308032 / 813802083333333333333333346309575103361083984375

def piHi : ℚ := 1785788670980419532533371362134780611431 / 568434188608080148696899414062500000000

theorem tan_trap0 : (1 : ℝ) ≤ tanSeq 0 ∧ tanSeq 0 ≤ 1 := by
  rw [tanSeq_zero]
  exact ⟨le_refl 1, le_refl 1⟩

end Pi
theorem tan_trap1 : ((129441738241592202750527726315530649553020953110783/312500000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 1 ∧ tanSeq 1 ≤ ((4142135623730950488016887242096980785696842072420311/10000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 1 = tanSeq 0 / (Real.sqrt (1 + tanSeq 0 ^ 2) + 1) := tanSeq_succ 0
  rw [h2]
  exact tan_trap_step (ulo := ((441941738241592202750527726315530649553/312500000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((14142135623730950488016887242096980785697/10000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap0
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 1/1))
    (by exact_mod_cast (by norm_num : (441941738241592202750527726315530649553/312500000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (1/1 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (1/1 : ℚ) ^ 2 ≤ (14142135623730950488016887242096980785697/10000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 441941738241592202750527726315530649553/312500000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 14142135623730950488016887242096980785697/10000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (129441738241592202750527726315530649553020953110783/312500000000000000000000000000000000000000000000000 : ℚ) ≤ 1/1 / (14142135623730950488016887242096980785697/10000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 1/1 / (441941738241592202750527726315530649553/312500000000000000000000000000000000000 + 1) ≤ (4142135623730950488016887242096980785696842072420311/10000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap2 : ((248640459224572508639497028305845285747303558748743/1250000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 2 ∧ tanSeq 2 ≤ ((397824734759316013823195245289352457195721276655529/2000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 2 = tanSeq 1 / (Real.sqrt (1 + tanSeq 1 ^ 2) + 1) := tanSeq_succ 1
  rw [h2]
  exact tan_trap_step (ulo := ((10823922002923939687994464107327788401221/10000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((5411961001461969843997232053663894200611/5000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap1
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 129441738241592202750527726315530649553020953110783/312500000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (10823922002923939687994464107327788401221/10000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (129441738241592202750527726315530649553020953110783/312500000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (4142135623730950488016887242096980785696842072420311/10000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (5411961001461969843997232053663894200611/5000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 10823922002923939687994464107327788401221/10000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 5411961001461969843997232053663894200611/5000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (248640459224572508639497028305845285747303558748743/1250000000000000000000000000000000000000000000000000 : ℚ) ≤ 129441738241592202750527726315530649553020953110783/312500000000000000000000000000000000000000000000000 / (5411961001461969843997232053663894200611/5000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 4142135623730950488016887242096980785696842072420311/10000000000000000000000000000000000000000000000000000 / (10823922002923939687994464107327788401221/10000000000000000000000000000000000000000 + 1) ≤ (397824734759316013823195245289352457195721276655529/2000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap3 : ((984914033571642530771975212913274322930455874908981/10000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 3 ∧ tanSeq 3 ≤ ((196982806714328506154395042582654864586118547322969/2000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 3 = tanSeq 2 / (Real.sqrt (1 + tanSeq 2 ^ 2) + 1) := tanSeq_succ 2
  rw [h2]
  exact tan_trap_step (ulo := ((2548977895520795844709699019939219568413/2500000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((10195911582083183378838796079756878273653/10000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap2
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 248640459224572508639497028305845285747303558748743/1250000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (2548977895520795844709699019939219568413/2500000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (248640459224572508639497028305845285747303558748743/1250000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (397824734759316013823195245289352457195721276655529/2000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (10195911582083183378838796079756878273653/10000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 2548977895520795844709699019939219568413/2500000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 10195911582083183378838796079756878273653/10000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (984914033571642530771975212913274322930455874908981/10000000000000000000000000000000000000000000000000000 : ℚ) ≤ 248640459224572508639497028305845285747303558748743/1250000000000000000000000000000000000000000000000000 / (10195911582083183378838796079756878273653/10000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 397824734759316013823195245289352457195721276655529/2000000000000000000000000000000000000000000000000000 / (2548977895520795844709699019939219568413/2500000000000000000000000000000000000000 + 1) ≤ (196982806714328506154395042582654864586118547322969/2000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap4 : ((491268497694672541053433212713136170796920034003687/10000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 4 ∧ tanSeq 4 ≤ ((49126849769467254105343321271313617079701280384471/1000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 4 = tanSeq 3 / (Real.sqrt (1 + tanSeq 3 ^ 2) + 1) := tanSeq_succ 3
  rw [h2]
  exact tan_trap_step (ulo := ((10048385723763114110233402385602418449571/10000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((2512096430940778527558350596400604612393/2500000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap3
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 984914033571642530771975212913274322930455874908981/10000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (10048385723763114110233402385602418449571/10000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (984914033571642530771975212913274322930455874908981/10000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (196982806714328506154395042582654864586118547322969/2000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (2512096430940778527558350596400604612393/2500000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 10048385723763114110233402385602418449571/10000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 2512096430940778527558350596400604612393/2500000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (491268497694672541053433212713136170796920034003687/10000000000000000000000000000000000000000000000000000 : ℚ) ≤ 984914033571642530771975212913274322930455874908981/10000000000000000000000000000000000000000000000000000 / (2512096430940778527558350596400604612393/2500000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 196982806714328506154395042582654864586118547322969/2000000000000000000000000000000000000000000000000000 / (10048385723763114110233402385602418449571/10000000000000000000000000000000000000000 + 1) ≤ (49126849769467254105343321271313617079701280384471/1000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap5 : ((245486221089254441045797539609087211924589902946427/10000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 5 ∧ tanSeq 5 ≤ ((245486221089254441045797539609087211924648526827897/10000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 5 = tanSeq 4 / (Real.sqrt (1 + tanSeq 4 ^ 2) + 1) := tanSeq_succ 4
  rw [h2]
  exact tan_trap_step (ulo := ((10012059964703926026910082135327647922351/10000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((625753747793995376681880133457977995147/625000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap4
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 491268497694672541053433212713136170796920034003687/10000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (10012059964703926026910082135327647922351/10000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (491268497694672541053433212713136170796920034003687/10000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (49126849769467254105343321271313617079701280384471/1000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (625753747793995376681880133457977995147/625000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 10012059964703926026910082135327647922351/10000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 625753747793995376681880133457977995147/625000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (245486221089254441045797539609087211924589902946427/10000000000000000000000000000000000000000000000000000 : ℚ) ≤ 491268497694672541053433212713136170796920034003687/10000000000000000000000000000000000000000000000000000 / (625753747793995376681880133457977995147/625000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 49126849769467254105343321271313617079701280384471/1000000000000000000000000000000000000000000000000000 / (10012059964703926026910082135327647922351/10000000000000000000000000000000000000000 + 1) ≤ (245486221089254441045797539609087211924648526827897/10000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap6 : ((122724623795662752308875532342707964452665875631183/10000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 6 ∧ tanSeq 6 ≤ ((61362311897831376154437766171353982226350659232071/5000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 6 = tanSeq 5 / (Real.sqrt (1 + tanSeq 5 ^ 2) + 1) := tanSeq_succ 5
  rw [h2]
  exact tan_trap_step (ulo := ((5001506360206509882147710127109765849597/5000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((2000602544082603952859084050843906339839/2000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap5
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 245486221089254441045797539609087211924589902946427/10000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (5001506360206509882147710127109765849597/5000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (245486221089254441045797539609087211924589902946427/10000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (245486221089254441045797539609087211924648526827897/10000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (2000602544082603952859084050843906339839/2000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 5001506360206509882147710127109765849597/5000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 2000602544082603952859084050843906339839/2000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (122724623795662752308875532342707964452665875631183/10000000000000000000000000000000000000000000000000000 : ℚ) ≤ 245486221089254441045797539609087211924589902946427/10000000000000000000000000000000000000000000000000000 / (2000602544082603952859084050843906339839/2000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 245486221089254441045797539609087211924648526827897/10000000000000000000000000000000000000000000000000000 / (5001506360206509882147710127109765849597/5000000000000000000000000000000000000000 + 1) ≤ (61362311897831376154437766171353982226350659232071/5000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap7 : ((61360001576234019642943656013108352912047227136723/10000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 7 ∧ tanSeq 7 ≤ ((61360001576234019642943656013108352912068015770551/10000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 7 = tanSeq 6 / (Real.sqrt (1 + tanSeq 6 ^ 2) + 1) := tanSeq_succ 6
  rw [h2]
  exact tan_trap_step (ulo := ((20001506076621908918711255631162197139/20000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((10000753038310954459355627815581098569501/10000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap6
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 122724623795662752308875532342707964452665875631183/10000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (20001506076621908918711255631162197139/20000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (122724623795662752308875532342707964452665875631183/10000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (61362311897831376154437766171353982226350659232071/5000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (10000753038310954459355627815581098569501/10000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 20001506076621908918711255631162197139/20000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 10000753038310954459355627815581098569501/10000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (61360001576234019642943656013108352912047227136723/10000000000000000000000000000000000000000000000000000 : ℚ) ≤ 122724623795662752308875532342707964452665875631183/10000000000000000000000000000000000000000000000000000 / (10000753038310954459355627815581098569501/10000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 61362311897831376154437766171353982226350659232071/5000000000000000000000000000000000000000000000000000 / (20001506076621908918711255631162197139/20000000000000000000000000000000000000 + 1) ≤ (61360001576234019642943656013108352912068015770551/10000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap8 : ((7669928003556662467684789205304345731913749610331/2500000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 8 ∧ tanSeq 8 ≤ ((6135942402845329974147831364243476585533385326313/2000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 8 = tanSeq 7 / (Real.sqrt (1 + tanSeq 7 ^ 2) + 1) := tanSeq_succ 7
  rw [h2]
  exact tan_trap_step (ulo := ((1250023531339719391912821761729663338463/1250000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((2000037650143551027060514818767461341541/2000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap7
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 61360001576234019642943656013108352912047227136723/10000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1250023531339719391912821761729663338463/1250000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (61360001576234019642943656013108352912047227136723/10000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (61360001576234019642943656013108352912068015770551/10000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (2000037650143551027060514818767461341541/2000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1250023531339719391912821761729663338463/1250000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 2000037650143551027060514818767461341541/2000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (7669928003556662467684789205304345731913749610331/2500000000000000000000000000000000000000000000000000 : ℚ) ≤ 61360001576234019642943656013108352912047227136723/10000000000000000000000000000000000000000000000000000 / (2000037650143551027060514818767461341541/2000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 61360001576234019642943656013108352912068015770551/10000000000000000000000000000000000000000000000000000 / (1250023531339719391912821761729663338463/1250000000000000000000000000000000000000 + 1) ≤ (6135942402845329974147831364243476585533385326313/2000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap9 : ((3067963982177333056985441636700874946714446443387/2000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 9 ∧ tanSeq 9 ≤ ((15339819910886665284927208183504374733578963287213/10000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 9 = tanSeq 8 / (Real.sqrt (1 + tanSeq 8 ^ 2) + 1) := tanSeq_succ 8
  rw [h2]
  exact tan_trap_step (ulo := ((2000009412425144322056050686848176357573/2000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((5000023531062860805140126717120440893933/5000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap8
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 7669928003556662467684789205304345731913749610331/2500000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (2000009412425144322056050686848176357573/2000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (7669928003556662467684789205304345731913749610331/2500000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (6135942402845329974147831364243476585533385326313/2000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (5000023531062860805140126717120440893933/5000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 2000009412425144322056050686848176357573/2000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 5000023531062860805140126717120440893933/5000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (3067963982177333056985441636700874946714446443387/2000000000000000000000000000000000000000000000000000 : ℚ) ≤ 7669928003556662467684789205304345731913749610331/2500000000000000000000000000000000000000000000000000 / (5000023531062860805140126717120440893933/5000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 6135942402845329974147831364243476585533385326313/2000000000000000000000000000000000000000000000000000 / (2000009412425144322056050686848176357573/2000000000000000000000000000000000000000 + 1) ≤ (15339819910886665284927208183504374733578963287213/10000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap10 : ((1917476360857731512933019279069809426486680531851/2500000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 10 ∧ tanSeq 10 ≤ ((7669905443430926051732077116279237705950471155611/10000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 10 = tanSeq 9 / (Real.sqrt (1 + tanSeq 9 ^ 2) + 1) := tanSeq_succ 9
  rw [h2]
  exact tan_trap_step (ulo := ((2500002941374205893993426336545840246289/2500000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((10000011765496823575973705346183360985157/10000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap9
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 3067963982177333056985441636700874946714446443387/2000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (2500002941374205893993426336545840246289/2500000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (3067963982177333056985441636700874946714446443387/2000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (15339819910886665284927208183504374733578963287213/10000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (10000011765496823575973705346183360985157/10000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 2500002941374205893993426336545840246289/2500000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 10000011765496823575973705346183360985157/10000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1917476360857731512933019279069809426486680531851/2500000000000000000000000000000000000000000000000000 : ℚ) ≤ 3067963982177333056985441636700874946714446443387/2000000000000000000000000000000000000000000000000000 / (10000011765496823575973705346183360985157/10000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 15339819910886665284927208183504374733578963287213/10000000000000000000000000000000000000000000000000000 / (2500002941374205893993426336545840246289/2500000000000000000000000000000000000000 + 1) ≤ (7669905443430926051732077116279237705950471155611/10000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap11 : ((3834952157714409883457341840772196610731279643563/10000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 11 ∧ tanSeq 11 ≤ ((3834952157714409883457341840772196610733345904971/10000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 11 = tanSeq 10 / (Real.sqrt (1 + tanSeq 10 ^ 2) + 1) := tanSeq_succ 10
  rw [h2]
  exact tan_trap_step (ulo := ((2000000588274408595018551931354847928247/2000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((2500000735343010743773189914193559910309/2500000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap10
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 1917476360857731512933019279069809426486680531851/2500000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (2000000588274408595018551931354847928247/2000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (1917476360857731512933019279069809426486680531851/2500000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (7669905443430926051732077116279237705950471155611/10000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (2500000735343010743773189914193559910309/2500000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 2000000588274408595018551931354847928247/2000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 2500000735343010743773189914193559910309/2500000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (3834952157714409883457341840772196610731279643563/10000000000000000000000000000000000000000000000000000 : ℚ) ≤ 1917476360857731512933019279069809426486680531851/2500000000000000000000000000000000000000000000000000 / (2500000735343010743773189914193559910309/2500000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 7669905443430926051732077116279237705950471155611/10000000000000000000000000000000000000000000000000000 / (2000000588274408595018551931354847928247/2000000000000000000000000000000000000000 + 1) ≤ (3834952157714409883457341840772196610733345904971/10000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap12 : ((958738004178544425728887804315455279170162386287/5000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 12 ∧ tanSeq 12 ≤ ((958738004178544425728887804315455279170726888519/5000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 12 = tanSeq 11 / (Real.sqrt (1 + tanSeq 11 ^ 2) + 1) := tanSeq_succ 11
  rw [h2]
  exact tan_trap_step (ulo := ((500000036767143778073158644006430203151/500000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((10000000735342875561463172880128604063021/10000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap11
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 3834952157714409883457341840772196610731279643563/10000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (500000036767143778073158644006430203151/500000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (3834952157714409883457341840772196610731279643563/10000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (3834952157714409883457341840772196610733345904971/10000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (10000000735342875561463172880128604063021/10000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000036767143778073158644006430203151/500000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 10000000735342875561463172880128604063021/10000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (958738004178544425728887804315455279170162386287/5000000000000000000000000000000000000000000000000000 : ℚ) ≤ 3834952157714409883457341840772196610731279643563/10000000000000000000000000000000000000000000000000000 / (10000000735342875561463172880128604063021/10000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 3834952157714409883457341840772196610733345904971/10000000000000000000000000000000000000000000000000000 / (500000036767143778073158644006430203151/500000000000000000000000000000000000000 + 1) ≤ (958738004178544425728887804315455279170726888519/5000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap13 : ((958737995366030400461480465725730542124593320831/10000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 13 ∧ tanSeq 13 ≤ ((479368997683015200230740232862865271062602879979/5000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 13 = tanSeq 12 / (Real.sqrt (1 + tanSeq 12 ^ 2) + 1) := tanSeq_succ 12
  rw [h2]
  exact tan_trap_step (ulo := ((10000000183835710441473312069770691066787/10000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((2500000045958927610368328017442672766697/2500000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap12
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 958738004178544425728887804315455279170162386287/5000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (10000000183835710441473312069770691066787/10000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (958738004178544425728887804315455279170162386287/5000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (958738004178544425728887804315455279170726888519/5000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (2500000045958927610368328017442672766697/2500000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 10000000183835710441473312069770691066787/10000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 2500000045958927610368328017442672766697/2500000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (958737995366030400461480465725730542124593320831/10000000000000000000000000000000000000000000000000000 : ℚ) ≤ 958738004178544425728887804315455279170162386287/5000000000000000000000000000000000000000000000000000 / (2500000045958927610368328017442672766697/2500000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 958738004178544425728887804315455279170726888519/5000000000000000000000000000000000000000000000000000 / (10000000183835710441473312069770691066787/10000000000000000000000000000000000000000 + 1) ≤ (479368997683015200230740232862865271062602879979/5000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap14 : ((14980281143170342570635238469940603257967778863/312500000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 14 ∧ tanSeq 14 ≤ ((47936899658145096226032763103809930425529911163/1000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 14 = tanSeq 13 / (Real.sqrt (1 + tanSeq 13 ^ 2) + 1) := tanSeq_succ 13
  rw [h2]
  exact tan_trap_step (ulo := ((5000000022979463541156288776790686855899/5000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((10000000045958927082312577553581373711799/10000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap13
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 958737995366030400461480465725730542124593320831/10000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (5000000022979463541156288776790686855899/5000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (958737995366030400461480465725730542124593320831/10000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (479368997683015200230740232862865271062602879979/5000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (10000000045958927082312577553581373711799/10000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 5000000022979463541156288776790686855899/5000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 10000000045958927082312577553581373711799/10000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (14980281143170342570635238469940603257967778863/312500000000000000000000000000000000000000000000000 : ℚ) ≤ 958737995366030400461480465725730542124593320831/10000000000000000000000000000000000000000000000000000 / (10000000045958927082312577553581373711799/10000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 479368997683015200230740232862865271062602879979/5000000000000000000000000000000000000000000000000000 / (5000000022979463541156288776790686855899/5000000000000000000000000000000000000000 + 1) ≤ (47936899658145096226032763103809930425529911163/1000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap15 : ((239684498153029951858487649447314735612819620307/10000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 15 ∧ tanSeq 15 ≤ ((11984224907651497592924382472365736780649834927/500000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 15 = tanSeq 14 / (Real.sqrt (1 + tanSeq 14 ^ 2) + 1) := tanSeq_succ 14
  rw [h2]
  exact tan_trap_step (ulo := ((5000000005744865868787330223514727245881/5000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((10000000011489731737574660447029454491763/10000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap14
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 14980281143170342570635238469940603257967778863/312500000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (5000000005744865868787330223514727245881/5000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (14980281143170342570635238469940603257967778863/312500000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (47936899658145096226032763103809930425529911163/1000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (10000000011489731737574660447029454491763/10000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 5000000005744865868787330223514727245881/5000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 10000000011489731737574660447029454491763/10000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (239684498153029951858487649447314735612819620307/10000000000000000000000000000000000000000000000000000 : ℚ) ≤ 14980281143170342570635238469940603257967778863/312500000000000000000000000000000000000000000000000 / (10000000011489731737574660447029454491763/10000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 47936899658145096226032763103809930425529911163/1000000000000000000000000000000000000000000000000000 / (5000000005744865868787330223514727245881/5000000000000000000000000000000000000000 + 1) ≤ (11984224907651497592924382472365736780649834927/500000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap16 : ((59921124529651517392558173973253306597904750057/5000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 16 ∧ tanSeq 16 ≤ ((7490140566206439674069771746656663324744001959/625000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 16 = tanSeq 15 / (Real.sqrt (1 + tanSeq 15 ^ 2) + 1) := tanSeq_succ 15
  rw [h2]
  exact tan_trap_step (ulo := ((10000000002872432932330947372650517993587/10000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((2500000000718108233082736843162629498397/2500000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap15
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 239684498153029951858487649447314735612819620307/10000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (10000000002872432932330947372650517993587/10000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (239684498153029951858487649447314735612819620307/10000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (11984224907651497592924382472365736780649834927/500000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (2500000000718108233082736843162629498397/2500000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 10000000002872432932330947372650517993587/10000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 2500000000718108233082736843162629498397/2500000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (59921124529651517392558173973253306597904750057/5000000000000000000000000000000000000000000000000000 : ℚ) ≤ 239684498153029951858487649447314735612819620307/10000000000000000000000000000000000000000000000000000 / (2500000000718108233082736843162629498397/2500000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 11984224907651497592924382472365736780649834927/500000000000000000000000000000000000000000000000000 / (10000000002872432932330947372650517993587/10000000000000000000000000000000000000000 + 1) ≤ (7490140566206439674069771746656663324744001959/625000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap17 : ((14980281131875006187501435187529209853155352579/2500000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 17 ∧ tanSeq 17 ≤ ((14980281131875006187501435187529209853167917997/2500000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 17 = tanSeq 16 / (Real.sqrt (1 + tanSeq 16 ^ 2) + 1) := tanSeq_succ 16
  rw [h2]
  exact tan_trap_step (ulo := ((10000000000718108232953816984581397309103/10000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((625000000044881764559613561536337331819/625000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap16
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 59921124529651517392558173973253306597904750057/5000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (10000000000718108232953816984581397309103/10000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (59921124529651517392558173973253306597904750057/5000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (7490140566206439674069771746656663324744001959/625000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (625000000044881764559613561536337331819/625000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 10000000000718108232953816984581397309103/10000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 625000000044881764559613561536337331819/625000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (14980281131875006187501435187529209853155352579/2500000000000000000000000000000000000000000000000000 : ℚ) ≤ 59921124529651517392558173973253306597904750057/5000000000000000000000000000000000000000000000000000 / (625000000044881764559613561536337331819/625000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 7490140566206439674069771746656663324744001959/625000000000000000000000000000000000000000000000000 / (10000000000718108232953816984581397309103/10000000000000000000000000000000000000000 + 1) ≤ (14980281131875006187501435187529209853167917997/2500000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap18 : ((5992112452696215158939660128020155280801160531/2000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 18 ∧ tanSeq 18 ≤ ((29960562263481075794698300640100776404032431521/10000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 18 = tanSeq 17 / (Real.sqrt (1 + tanSeq 17 ^ 2) + 1) := tanSeq_succ 17
  rw [h2]
  exact tan_trap_step (ulo := ((500000000008976352911519837749289354571/500000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((10000000000179527058230396754985787091421/10000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap17
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 14980281131875006187501435187529209853155352579/2500000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (500000000008976352911519837749289354571/500000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (14980281131875006187501435187529209853155352579/2500000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (14980281131875006187501435187529209853167917997/2500000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (10000000000179527058230396754985787091421/10000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000008976352911519837749289354571/500000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 10000000000179527058230396754985787091421/10000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (5992112452696215158939660128020155280801160531/2000000000000000000000000000000000000000000000000000 : ℚ) ≤ 14980281131875006187501435187529209853155352579/2500000000000000000000000000000000000000000000000000 / (10000000000179527058230396754985787091421/10000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 14980281131875006187501435187529209853167917997/2500000000000000000000000000000000000000000000000000 / (500000000008976352911519837749289354571/500000000000000000000000000000000000000 + 1) ≤ (29960562263481075794698300640100776404032431521/10000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap19 : ((14980281131706920824811531741241107359086772197/10000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 19 ∧ tanSeq 19 ≤ ((2996056226341384164962306348248221471820167129/2000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 19 = tanSeq 18 / (Real.sqrt (1 + tanSeq 18 ^ 2) + 1) := tanSeq_succ 18
  rw [h2]
  exact tan_trap_step (ulo := ((5000000000022440882278547797774500853869/5000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((10000000000044881764557095595549001707739/10000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap18
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 5992112452696215158939660128020155280801160531/2000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (5000000000022440882278547797774500853869/5000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (5992112452696215158939660128020155280801160531/2000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (29960562263481075794698300640100776404032431521/10000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (10000000000044881764557095595549001707739/10000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 5000000000022440882278547797774500853869/5000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 10000000000044881764557095595549001707739/10000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (14980281131706920824811531741241107359086772197/10000000000000000000000000000000000000000000000000000 : ℚ) ≤ 5992112452696215158939660128020155280801160531/2000000000000000000000000000000000000000000000000000 / (10000000000044881764557095595549001707739/10000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 29960562263481075794698300640100776404032431521/10000000000000000000000000000000000000000000000000000 / (5000000000022440882278547797774500853869/5000000000000000000000000000000000000000 + 1) ≤ (2996056226341384164962306348248221471820167129/2000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap20 : ((7490140565849258278338577693208781639628793639/10000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 20 ∧ tanSeq 20 ≤ ((7490140565849258278338577693208781639636199871/10000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 20 = tanSeq 19 / (Real.sqrt (1 + tanSeq 19 ^ 2) + 1) := tanSeq_succ 19
  rw [h2]
  exact tan_trap_step (ulo := ((5000000000005610220569621212156205270609/5000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((10000000000011220441139242424312410541219/10000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap19
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 14980281131706920824811531741241107359086772197/10000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (5000000000005610220569621212156205270609/5000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (14980281131706920824811531741241107359086772197/10000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (2996056226341384164962306348248221471820167129/2000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (10000000000011220441139242424312410541219/10000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 5000000000005610220569621212156205270609/5000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 10000000000011220441139242424312410541219/10000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (7490140565849258278338577693208781639628793639/10000000000000000000000000000000000000000000000000000 : ℚ) ≤ 14980281131706920824811531741241107359086772197/10000000000000000000000000000000000000000000000000000 / (10000000000011220441139242424312410541219/10000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 2996056226341384164962306348248221471820167129/2000000000000000000000000000000000000000000000000000 / (5000000000005610220569621212156205270609/5000000000000000000000000000000000000000 + 1) ≤ (7490140565849258278338577693208781639636199871/10000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap21 : ((3745070282924103872410890766457275190289383403/10000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 21 ∧ tanSeq 21 ≤ ((1872535141462051936205445383228637595146636887/5000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 21 = tanSeq 20 / (Real.sqrt (1 + tanSeq 20 ^ 2) + 1) := tanSeq_succ 20
  rw [h2]
  exact tan_trap_step (ulo := ((10000000000002805110284808638917175149179/10000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((500000000000140255514240431945858757459/500000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap20
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 7490140565849258278338577693208781639628793639/10000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (10000000000002805110284808638917175149179/10000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (7490140565849258278338577693208781639628793639/10000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (7490140565849258278338577693208781639636199871/10000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (500000000000140255514240431945858757459/500000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 10000000000002805110284808638917175149179/10000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000000140255514240431945858757459/500000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (3745070282924103872410890766457275190289383403/10000000000000000000000000000000000000000000000000000 : ℚ) ≤ 7490140565849258278338577693208781639628793639/10000000000000000000000000000000000000000000000000000 / (500000000000140255514240431945858757459/500000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 7490140565849258278338577693208781639636199871/10000000000000000000000000000000000000000000000000000 / (10000000000002805110284808638917175149179/10000000000000000000000000000000000000000 + 1) ≤ (1872535141462051936205445383228637595146636887/5000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap22 : ((468133785365496569465161409255916378137479207/2500000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 22 ∧ tanSeq 22 ≤ ((1872535141461986277860645637023665512551955641/10000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 22 = tanSeq 21 / (Real.sqrt (1 + tanSeq 21 ^ 2) + 1) := tanSeq_succ 21
  rw [h2]
  exact tan_trap_step (ulo := ((10000000000000701277571202036781735819517/10000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((5000000000000350638785601018390867909759/5000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap21
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 3745070282924103872410890766457275190289383403/10000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (10000000000000701277571202036781735819517/10000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (3745070282924103872410890766457275190289383403/10000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (1872535141462051936205445383228637595146636887/5000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (5000000000000350638785601018390867909759/5000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 10000000000000701277571202036781735819517/10000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 5000000000000350638785601018390867909759/5000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (468133785365496569465161409255916378137479207/2500000000000000000000000000000000000000000000000000 : ℚ) ≤ 3745070282924103872410890766457275190289383403/10000000000000000000000000000000000000000000000000000 / (5000000000000350638785601018390867909759/5000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 1872535141462051936205445383228637595146636887/5000000000000000000000000000000000000000000000000000 / (10000000000000701277571202036781735819517/10000000000000000000000000000000000000000 + 1) ≤ (1872535141461986277860645637023665512551955641/10000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap23 : ((936267570730984931637222850667880538797264227/10000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 23 ∧ tanSeq 23 ≤ ((58516723170686558227326428166742533674895653/625000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 23 = tanSeq 22 / (Real.sqrt (1 + tanSeq 22 ^ 2) + 1) := tanSeq_succ 22
  rw [h2]
  exact tan_trap_step (ulo := ((5000000000000087659696400250755605790947/5000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((2000000000000035063878560100302242316379/2000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap22
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 468133785365496569465161409255916378137479207/2500000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (5000000000000087659696400250755605790947/5000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (468133785365496569465161409255916378137479207/2500000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (1872535141461986277860645637023665512551955641/10000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (2000000000000035063878560100302242316379/2000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 5000000000000087659696400250755605790947/5000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 2000000000000035063878560100302242316379/2000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (936267570730984931637222850667880538797264227/10000000000000000000000000000000000000000000000000000 : ℚ) ≤ 468133785365496569465161409255916378137479207/2500000000000000000000000000000000000000000000000000 / (2000000000000035063878560100302242316379/2000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 1872535141461986277860645637023665512551955641/10000000000000000000000000000000000000000000000000000 / (5000000000000087659696400250755605790947/5000000000000000000000000000000000000000 + 1) ≤ (58516723170686558227326428166742533674895653/625000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap24 : ((117033446341372859976743482341733976903839949/2500000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 24 ∧ tanSeq 24 ≤ ((93626757073098287981394785873387181523183263/2000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 24 = tanSeq 23 / (Real.sqrt (1 + tanSeq 23 ^ 2) + 1) := tanSeq_succ 23
  rw [h2]
  exact tan_trap_step (ulo := ((5000000000000021914924100062448769498581/5000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((10000000000000043829848200124897538997163/10000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap23
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 936267570730984931637222850667880538797264227/10000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (5000000000000021914924100062448769498581/5000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (936267570730984931637222850667880538797264227/10000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (58516723170686558227326428166742533674895653/625000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (10000000000000043829848200124897538997163/10000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 5000000000000021914924100062448769498581/5000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 10000000000000043829848200124897538997163/10000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (117033446341372859976743482341733976903839949/2500000000000000000000000000000000000000000000000000 : ℚ) ≤ 936267570730984931637222850667880538797264227/10000000000000000000000000000000000000000000000000000 / (10000000000000043829848200124897538997163/10000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 58516723170686558227326428166742533674895653/625000000000000000000000000000000000000000000000000 / (5000000000000021914924100062448769498581/5000000000000000000000000000000000000000 + 1) ≤ (93626757073098287981394785873387181523183263/2000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap25 : ((234066892682745591714532277688013960628557977/10000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 25 ∧ tanSeq 25 ≤ ((11703344634137279585726613884400698031442397/500000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 25 = tanSeq 24 / (Real.sqrt (1 + tanSeq 24 ^ 2) + 1) := tanSeq_succ 24
  rw [h2]
  exact tan_trap_step (ulo := ((5000000000000005478731025015597184127823/5000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((10000000000000010957462050031194368255647/10000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap24
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 117033446341372859976743482341733976903839949/2500000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (5000000000000005478731025015597184127823/5000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (117033446341372859976743482341733976903839949/2500000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (93626757073098287981394785873387181523183263/2000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (10000000000000010957462050031194368255647/10000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 5000000000000005478731025015597184127823/5000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 10000000000000010957462050031194368255647/10000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (234066892682745591714532277688013960628557977/10000000000000000000000000000000000000000000000000000 : ℚ) ≤ 117033446341372859976743482341733976903839949/2500000000000000000000000000000000000000000000000000 / (10000000000000010957462050031194368255647/10000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 93626757073098287981394785873387181523183263/2000000000000000000000000000000000000000000000000000 / (5000000000000005478731025015597184127823/5000000000000000000000000000000000000000 + 1) ≤ (11703344634137279585726613884400698031442397/500000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap26 : ((117033446341372779827396802969588404668257187/10000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 26 ∧ tanSeq 26 ≤ ((117033446341372779827396802969588404668408021/10000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 26 = tanSeq 25 / (Real.sqrt (1 + tanSeq 25 ^ 2) + 1) := tanSeq_succ 25
  rw [h2]
  exact tan_trap_step (ulo := ((5000000000000001369682756253898358016529/5000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((10000000000000002739365512507796716033059/10000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap25
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 234066892682745591714532277688013960628557977/10000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (5000000000000001369682756253898358016529/5000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (234066892682745591714532277688013960628557977/10000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (11703344634137279585726613884400698031442397/500000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (10000000000000002739365512507796716033059/10000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 5000000000000001369682756253898358016529/5000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 10000000000000002739365512507796716033059/10000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (117033446341372779827396802969588404668257187/10000000000000000000000000000000000000000000000000000 : ℚ) ≤ 234066892682745591714532277688013960628557977/10000000000000000000000000000000000000000000000000000 / (10000000000000002739365512507796716033059/10000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 11703344634137279585726613884400698031442397/500000000000000000000000000000000000000000000000000 / (5000000000000001369682756253898358016529/5000000000000000000000000000000000000000 + 1) ≤ (117033446341372779827396802969588404668408021/10000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap27 : ((58516723170686387909964734500492292050292031/10000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 27 ∧ tanSeq 27 ≤ ((468133785365491103279717876003938336402963/80000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 27 = tanSeq 26 / (Real.sqrt (1 + tanSeq 26 ^ 2) + 1) := tanSeq_succ 26
  rw [h2]
  exact tan_trap_step (ulo := ((625000000000000042802586132934316359771/625000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((10000000000000000684841378126949061756337/10000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap26
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 117033446341372779827396802969588404668257187/10000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (625000000000000042802586132934316359771/625000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (117033446341372779827396802969588404668257187/10000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (117033446341372779827396802969588404668408021/10000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (10000000000000000684841378126949061756337/10000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 625000000000000042802586132934316359771/625000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 10000000000000000684841378126949061756337/10000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (58516723170686387909964734500492292050292031/10000000000000000000000000000000000000000000000000000 : ℚ) ≤ 117033446341372779827396802969588404668257187/10000000000000000000000000000000000000000000000000000 / (10000000000000000684841378126949061756337/10000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 117033446341372779827396802969588404668408021/10000000000000000000000000000000000000000000000000000 / (625000000000000042802586132934316359771/625000000000000000000000000000000000000 + 1) ≤ (468133785365491103279717876003938336402963/80000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap28 : ((14629180792671596852257829438604210052206741/5000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 28 ∧ tanSeq 28 ≤ ((14629180792671596852257829438604210052227059/5000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 28 = tanSeq 27 / (Real.sqrt (1 + tanSeq 27 ^ 2) + 1) := tanSeq_succ 27
  rw [h2]
  exact tan_trap_step (ulo := ((5000000000000000085605172265868629055419/5000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((10000000000000000171210344531737258110839/10000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap27
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 58516723170686387909964734500492292050292031/10000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (5000000000000000085605172265868629055419/5000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (58516723170686387909964734500492292050292031/10000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (468133785365491103279717876003938336402963/80000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (10000000000000000171210344531737258110839/10000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 5000000000000000085605172265868629055419/5000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 10000000000000000171210344531737258110839/10000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (14629180792671596852257829438604210052206741/5000000000000000000000000000000000000000000000000000 : ℚ) ≤ 58516723170686387909964734500492292050292031/10000000000000000000000000000000000000000000000000000 / (10000000000000000171210344531737258110839/10000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 468133785365491103279717876003938336402963/80000000000000000000000000000000000000000000000000 / (5000000000000000085605172265868629055419/5000000000000000000000000000000000000000 + 1) ≤ (14629180792671596852257829438604210052227059/5000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap29 : ((914323799541974801309343180748405919633631/625000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 29 ∧ tanSeq 29 ≤ ((7314590396335798410474745445987247357079573/5000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 29 = tanSeq 28 / (Real.sqrt (1 + tanSeq 28 ^ 2) + 1) := tanSeq_succ 28
  rw [h2]
  exact tan_trap_step (ulo := ((5000000000000000021401293066467157034847/5000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((2000000000000000008560517226586862813939/2000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap28
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 14629180792671596852257829438604210052206741/5000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (5000000000000000021401293066467157034847/5000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (14629180792671596852257829438604210052206741/5000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (14629180792671596852257829438604210052227059/5000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (2000000000000000008560517226586862813939/2000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 5000000000000000021401293066467157034847/5000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 2000000000000000008560517226586862813939/2000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (914323799541974801309343180748405919633631/625000000000000000000000000000000000000000000000000 : ℚ) ≤ 14629180792671596852257829438604210052206741/5000000000000000000000000000000000000000000000000000 / (2000000000000000008560517226586862813939/2000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 14629180792671596852257829438604210052227059/5000000000000000000000000000000000000000000000000000 / (5000000000000000021401293066467157034847/5000000000000000000000000000000000000000 + 1) ≤ (7314590396335798410474745445987247357079573/5000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap30 : ((365729519816789920328060156382926647618681/500000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 30 ∧ tanSeq 30 ≤ ((7143154683921678131407424929354036086313/9765625000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 30 = tanSeq 29 / (Real.sqrt (1 + tanSeq 29 ^ 2) + 1) := tanSeq_succ 29
  rw [h2]
  exact tan_trap_step (ulo := ((10000000000000000010700646533233578488797/10000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((5000000000000000005350323266616789244399/5000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap29
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 914323799541974801309343180748405919633631/625000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (10000000000000000010700646533233578488797/10000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (914323799541974801309343180748405919633631/625000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (7314590396335798410474745445987247357079573/5000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (5000000000000000005350323266616789244399/5000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 10000000000000000010700646533233578488797/10000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 5000000000000000005350323266616789244399/5000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (365729519816789920328060156382926647618681/500000000000000000000000000000000000000000000000000 : ℚ) ≤ 914323799541974801309343180748405919633631/625000000000000000000000000000000000000000000000000 / (5000000000000000005350323266616789244399/5000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 7314590396335798410474745445987247357079573/5000000000000000000000000000000000000000000000000000 / (10000000000000000010700646533233578488797/10000000000000000000000000000000000000000 + 1) ≤ (7143154683921678131407424929354036086313/9765625000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap31 : ((228580949885493700174463048377386073499523/625000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 31 ∧ tanSeq 31 ≤ ((1828647599083949601395704387019088587998999/5000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 31 = tanSeq 30 / (Real.sqrt (1 + tanSeq 30 ^ 2) + 1) := tanSeq_succ 30
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000000000000267516163330839462041/1000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((10000000000000000002675161633308394620411/10000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap30
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 365729519816789920328060156382926647618681/500000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000000000000267516163330839462041/1000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (365729519816789920328060156382926647618681/500000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (7143154683921678131407424929354036086313/9765625000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (10000000000000000002675161633308394620411/10000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000267516163330839462041/1000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 10000000000000000002675161633308394620411/10000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (228580949885493700174463048377386073499523/625000000000000000000000000000000000000000000000000 : ℚ) ≤ 365729519816789920328060156382926647618681/500000000000000000000000000000000000000000000000000 / (10000000000000000002675161633308394620411/10000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 7143154683921678131407424929354036086313/9765625000000000000000000000000000000000000000000 / (1000000000000000000267516163330839462041/1000000000000000000000000000000000000000 + 1) ≤ (1828647599083949601395704387019088587998999/5000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap32 : ((1828647599083949601334555288295202425484141/10000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 32 ∧ tanSeq 32 ≤ ((228580949885493700166819411036900303185881/1250000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 32 = tanSeq 31 / (Real.sqrt (1 + tanSeq 31 ^ 2) + 1) := tanSeq_succ 31
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000000000000066879040832709865499/1000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((10000000000000000000668790408327098654991/10000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap31
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 228580949885493700174463048377386073499523/625000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000000000000066879040832709865499/1000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (228580949885493700174463048377386073499523/625000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (1828647599083949601395704387019088587998999/5000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (10000000000000000000668790408327098654991/10000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000066879040832709865499/1000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 10000000000000000000668790408327098654991/10000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1828647599083949601334555288295202425484141/10000000000000000000000000000000000000000000000000000 : ℚ) ≤ 228580949885493700174463048377386073499523/625000000000000000000000000000000000000000000000000 / (10000000000000000000668790408327098654991/10000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 1828647599083949601395704387019088587998999/5000000000000000000000000000000000000000000000000000 / (1000000000000000000066879040832709865499/1000000000000000000000000000000000000000 + 1) ≤ (228580949885493700166819411036900303185881/1250000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap33 : ((914323799541974800659634006807115442428437/10000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 33 ∧ tanSeq 33 ≤ ((914323799541974800659634006807115442429937/10000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 33 = tanSeq 32 / (Real.sqrt (1 + tanSeq 32 ^ 2) + 1) := tanSeq_succ 32
  rw [h2]
  exact tan_trap_step (ulo := ((500000000000000000008359880104088733187/500000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((10000000000000000000167197602081774663741/10000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap32
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 1828647599083949601334555288295202425484141/10000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (500000000000000000008359880104088733187/500000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (1828647599083949601334555288295202425484141/10000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (228580949885493700166819411036900303185881/1250000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (10000000000000000000167197602081774663741/10000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000000000000008359880104088733187/500000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 10000000000000000000167197602081774663741/10000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (914323799541974800659634006807115442428437/10000000000000000000000000000000000000000000000000000 : ℚ) ≤ 1828647599083949601334555288295202425484141/10000000000000000000000000000000000000000000000000000 / (10000000000000000000167197602081774663741/10000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 228580949885493700166819411036900303185881/1250000000000000000000000000000000000000000000000000 / (500000000000000000008359880104088733187/500000000000000000000000000000000000000 + 1) ≤ (914323799541974800659634006807115442429937/10000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap34 : ((228580949885493700164430774367998499962511/5000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 34 ∧ tanSeq 34 ≤ ((91432379954197480065772309747199399985159/2000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 34 = tanSeq 33 / (Real.sqrt (1 + tanSeq 33 ^ 2) + 1) := tanSeq_succ 33
  rw [h2]
  exact tan_trap_step (ulo := ((5000000000000000000020899700260221832967/5000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((2000000000000000000008359880104088733187/2000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap33
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 914323799541974800659634006807115442428437/10000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (5000000000000000000020899700260221832967/5000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (914323799541974800659634006807115442428437/10000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (914323799541974800659634006807115442429937/10000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (2000000000000000000008359880104088733187/2000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 5000000000000000000020899700260221832967/5000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 2000000000000000000008359880104088733187/2000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (228580949885493700164430774367998499962511/5000000000000000000000000000000000000000000000000000 : ℚ) ≤ 914323799541974800659634006807115442428437/10000000000000000000000000000000000000000000000000000 / (2000000000000000000008359880104088733187/2000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 914323799541974800659634006807115442429937/10000000000000000000000000000000000000000000000000000 / (5000000000000000000020899700260221832967/5000000000000000000000000000000000000000 + 1) ≤ (91432379954197480065772309747199399985159/2000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap35 : ((114290474942746850082155671267276704900679/5000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 35 ∧ tanSeq 35 ≤ ((228580949885493700164311342534553409801757/10000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 35 = tanSeq 34 / (Real.sqrt (1 + tanSeq 34 ^ 2) + 1) := tanSeq_succ 34
  rw [h2]
  exact tan_trap_step (ulo := ((10000000000000000000010449850130110916483/10000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((2500000000000000000002612462532527729121/2500000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap34
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 228580949885493700164430774367998499962511/5000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (10000000000000000000010449850130110916483/10000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (228580949885493700164430774367998499962511/5000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (91432379954197480065772309747199399985159/2000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (2500000000000000000002612462532527729121/2500000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 10000000000000000000010449850130110916483/10000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 2500000000000000000002612462532527729121/2500000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (114290474942746850082155671267276704900679/5000000000000000000000000000000000000000000000000000 : ℚ) ≤ 228580949885493700164430774367998499962511/5000000000000000000000000000000000000000000000000000 / (2500000000000000000002612462532527729121/2500000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 91432379954197480065772309747199399985159/2000000000000000000000000000000000000000000000000000 / (10000000000000000000010449850130110916483/10000000000000000000000000000000000000000 + 1) ≤ (228580949885493700164311342534553409801757/10000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap36 : ((57145237471373425041070371144048034315267/5000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 36 ∧ tanSeq 36 ≤ ((114290474942746850082140742288096068630741/10000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 36 = tanSeq 35 / (Real.sqrt (1 + tanSeq 35 ^ 2) + 1) := tanSeq_succ 35
  rw [h2]
  exact tan_trap_step (ulo := ((62500000000000000000016327890828298307/62500000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((10000000000000000000002612462532527729121/10000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap35
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 114290474942746850082155671267276704900679/5000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (62500000000000000000016327890828298307/62500000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (114290474942746850082155671267276704900679/5000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (228580949885493700164311342534553409801757/10000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (10000000000000000000002612462532527729121/10000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 62500000000000000000016327890828298307/62500000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 10000000000000000000002612462532527729121/10000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (57145237471373425041070371144048034315267/5000000000000000000000000000000000000000000000000000 : ℚ) ≤ 114290474942746850082155671267276704900679/5000000000000000000000000000000000000000000000000000 / (10000000000000000000002612462532527729121/10000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 228580949885493700164311342534553409801757/10000000000000000000000000000000000000000000000000000 / (62500000000000000000016327890828298307/62500000000000000000000000000000000000 + 1) ≤ (114290474942746850082140742288096068630741/10000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap37 : ((7143154683921678130133563127706306847687/1250000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 37 ∧ tanSeq 37 ≤ ((14286309367843356260267126255412613695401/2500000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 37 = tanSeq 36 / (Real.sqrt (1 + tanSeq 36 ^ 2) + 1) := tanSeq_succ 36
  rw [h2]
  exact tan_trap_step (ulo := ((250000000000000000000016327890828298307/250000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((10000000000000000000000653115633131932281/10000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap36
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 57145237471373425041070371144048034315267/5000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (250000000000000000000016327890828298307/250000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (57145237471373425041070371144048034315267/5000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (114290474942746850082140742288096068630741/10000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (10000000000000000000000653115633131932281/10000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250000000000000000000016327890828298307/250000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 10000000000000000000000653115633131932281/10000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (7143154683921678130133563127706306847687/1250000000000000000000000000000000000000000000000000 : ℚ) ≤ 57145237471373425041070371144048034315267/5000000000000000000000000000000000000000000000000000 / (10000000000000000000000653115633131932281/10000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 114290474942746850082140742288096068630741/10000000000000000000000000000000000000000000000000000 / (250000000000000000000016327890828298307/250000000000000000000000000000000000000 + 1) ≤ (14286309367843356260267126255412613695401/2500000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap38 : ((1142904749427468500821360769821021197961/400000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 38 ∧ tanSeq 38 ≤ ((14286309367843356260267009622762764974541/5000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 38 = tanSeq 37 / (Real.sqrt (1 + tanSeq 37 ^ 2) + 1) := tanSeq_succ 37
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000000000000000016327890828298307/1000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((10000000000000000000000163278908282983071/10000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap37
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 7143154683921678130133563127706306847687/1250000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000000000000000016327890828298307/1000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (7143154683921678130133563127706306847687/1250000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (14286309367843356260267126255412613695401/2500000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (10000000000000000000000163278908282983071/10000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000016327890828298307/1000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 10000000000000000000000163278908282983071/10000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1142904749427468500821360769821021197961/400000000000000000000000000000000000000000000000000 : ℚ) ≤ 7143154683921678130133563127706306847687/1250000000000000000000000000000000000000000000000000 / (10000000000000000000000163278908282983071/10000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 14286309367843356260267126255412613695401/2500000000000000000000000000000000000000000000000000 / (1000000000000000000000016327890828298307/1000000000000000000000000000000000000000 + 1) ≤ (14286309367843356260267009622762764974541/5000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap39 : ((14286309367843356260266980464600302794297/10000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 39 ∧ tanSeq 39 ≤ ((14286309367843356260266980464600302794327/10000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 39 = tanSeq 38 / (Real.sqrt (1 + tanSeq 38 ^ 2) + 1) := tanSeq_succ 38
  rw [h2]
  exact tan_trap_step (ulo := ((10000000000000000000000040819727070745767/10000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1250000000000000000000005102465883843221/1250000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap38
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 1142904749427468500821360769821021197961/400000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (10000000000000000000000040819727070745767/10000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (1142904749427468500821360769821021197961/400000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (14286309367843356260267009622762764974541/5000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1250000000000000000000005102465883843221/1250000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 10000000000000000000000040819727070745767/10000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1250000000000000000000005102465883843221/1250000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (14286309367843356260266980464600302794297/10000000000000000000000000000000000000000000000000000 : ℚ) ≤ 1142904749427468500821360769821021197961/400000000000000000000000000000000000000000000000000 / (1250000000000000000000005102465883843221/1250000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 14286309367843356260267009622762764974541/5000000000000000000000000000000000000000000000000000 / (10000000000000000000000040819727070745767/10000000000000000000000000000000000000000 + 1) ≤ (14286309367843356260266980464600302794327/10000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap40 : ((7143154683921678130133486587529843624621/10000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 40 ∧ tanSeq 40 ≤ ((7143154683921678130133486587529843624637/10000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 40 = tanSeq 39 / (Real.sqrt (1 + tanSeq 39 ^ 2) + 1) := tanSeq_succ 39
  rw [h2]
  exact tan_trap_step (ulo := ((10000000000000000000000010204931767686441/10000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((5000000000000000000000005102465883843221/5000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap39
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 14286309367843356260266980464600302794297/10000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (10000000000000000000000010204931767686441/10000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (14286309367843356260266980464600302794297/10000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (14286309367843356260266980464600302794327/10000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (5000000000000000000000005102465883843221/5000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 10000000000000000000000010204931767686441/10000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 5000000000000000000000005102465883843221/5000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (7143154683921678130133486587529843624621/10000000000000000000000000000000000000000000000000000 : ℚ) ≤ 14286309367843356260266980464600302794297/10000000000000000000000000000000000000000000000000000 / (5000000000000000000000005102465883843221/5000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 14286309367843356260266980464600302794327/10000000000000000000000000000000000000000000000000000 / (10000000000000000000000010204931767686441/10000000000000000000000000000000000000000 + 1) ≤ (7143154683921678130133486587529843624637/10000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap41 : ((446447167745104883133342854771079167593/1250000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 41 ∧ tanSeq 41 ≤ ((3571577341960839065066742838168633340753/10000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 41 = tanSeq 40 / (Real.sqrt (1 + tanSeq 40 ^ 2) + 1) := tanSeq_succ 40
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000000000000000000255123294192161/1000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((10000000000000000000000002551232941921611/10000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap40
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 7143154683921678130133486587529843624621/10000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000000000000000000255123294192161/1000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (7143154683921678130133486587529843624621/10000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (7143154683921678130133486587529843624637/10000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (10000000000000000000000002551232941921611/10000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000000255123294192161/1000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 10000000000000000000000002551232941921611/10000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (446447167745104883133342854771079167593/1250000000000000000000000000000000000000000000000000 : ℚ) ≤ 7143154683921678130133486587529843624621/10000000000000000000000000000000000000000000000000000 / (10000000000000000000000002551232941921611/10000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 7143154683921678130133486587529843624637/10000000000000000000000000000000000000000000000000000 / (1000000000000000000000000255123294192161/1000000000000000000000000000000000000000 + 1) ≤ (3571577341960839065066742838168633340753/10000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap42 : ((tLo42 : ℚ) : ℝ) ≤ tanSeq 42 ∧ tanSeq 42 ≤ ((tHi42 : ℚ) : ℝ) := by
  have h2 : tanSeq 42 = tanSeq 41 / (Real.sqrt (1 + tanSeq 41 ^ 2) + 1) := tanSeq_succ 41
  rw [h2]
  exact tan_trap_step (ulo := ((5000000000000000000000000318904117740201/5000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((10000000000000000000000000637808235480403/10000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap41
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 446447167745104883133342854771079167593/1250000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (5000000000000000000000000318904117740201/5000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (446447167745104883133342854771079167593/1250000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (3571577341960839065066742838168633340753/10000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (10000000000000000000000000637808235480403/10000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 5000000000000000000000000318904117740201/5000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 10000000000000000000000000637808235480403/10000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (892894335490209766266685681067390305713/5000000000000000000000000000000000000000000000000000 : ℚ) ≤ 446447167745104883133342854771079167593/1250000000000000000000000000000000000000000000000000 / (10000000000000000000000000637808235480403/10000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 3571577341960839065066742838168633340753/10000000000000000000000000000000000000000000000000000 / (5000000000000000000000000318904117740201/5000000000000000000000000000000000000000 + 1) ≤ (1785788670980419532533371362134780611431/10000000000000000000000000000000000000000000000000000 : ℚ)))

theorem pi_trap : (piLo : ℝ) ≤ π ∧ π ≤ (piHi : ℝ) := by
  have ht := tan_trap42
  have hθpos : (0 : ℝ) < π / 2 ^ (42 + 2) :=
    div_pos Real.pi_pos (by positivity)
  have hθlt : π / 2 ^ (42 + 2) < π / 2 := by
    have h1 : (π : ℝ) / 2 ^ (42 + 2) ≤ π / 4 := by
      rw [div_le_div_iff (by positivity : (0 : ℝ) < 2 ^ (42 + 2))
        (by norm_num : (0 : ℝ) < 4)]
      have h4 : (4 : ℝ) ≤ 2 ^ (42 + 2) := by norm_num [pow_succ]
      nlinarith [Real.pi_pos, h4]
    linarith [Real.pi_pos]
  have hcos : 0 < Real.cos (π / 2 ^ (42 + 2)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθlt⟩
  have hsin : Real.sin (π / 2 ^ (42 + 2))
      = tanSeq 42 / Real.sqrt (1 + tanSeq 42 ^ 2) := by
    have h1 : tanSeq 42 = Real.tan (π / 2 ^ (42 + 2)) := rfl
    rw [h1, sqrt_one_add_tan_sq (θ := π / 2 ^ (42 + 2))
      ⟨by linarith [Real.pi_pos], hθlt⟩, Real.tan_eq_sin_div_cos]
    field_simp [hcos.ne']
  have huF : Real.sqrt (1 + tanSeq 42 ^ 2) ≤ (uHiF : ℝ) := by
    apply sqrt_le_of_le_sq (y := (uHiF : ℝ))
    · have h : (0 : ℚ) ≤ uHiF := by norm_num [tLo42, tHi42, uHiF, piLo, piHi, MLo, MHi, rLo, rHi]
      exact_mod_cast h
    · have hnn : (0 : ℝ) ≤ tanSeq 42 := le_trans (by
        have h : (0 : ℚ) ≤ tLo42 := by norm_num [tLo42, tHi42, uHiF, piLo, piHi, MLo, MHi, rLo, rHi]
        exact_mod_cast h) ht.1
      have hsq : 1 + tanSeq 42 ^ 2 ≤ 1 + (tHi42 : ℝ) ^ 2 := by
        have h := pow_le_pow_left hnn ht.2 2
        linarith
      have h2 : ((1 + tHi42 ^ 2 : ℚ) : ℝ) = 1 + (tHi42 : ℝ) ^ 2 := by push_cast; ring
      have h3 : (1 : ℚ) + tHi42 ^ 2 ≤ uHiF ^ 2 := by
        norm_num [tLo42, tHi42, uHiF, piLo, piHi, MLo, MHi, rLo, rHi]
      have h4 : ((1 + tHi42 ^ 2 : ℚ) : ℝ) ≤ ((uHiF ^ 2 : ℚ) : ℝ) := by exact_mod_cast h3
      have h5 : ((uHiF ^ 2 : ℚ) : ℝ) = (uHiF : ℝ) ^ 2 := by push_cast; ring
      exact le_trans hsq (le_trans (le_of_eq h2.symm) (le_trans h4 (le_of_eq h5)))
  have hsin_lo : ((tLo42 : ℚ) : ℝ) / ((uHiF : ℚ) : ℝ)
      ≤ Real.sin (π / 2 ^ (42 + 2)) := by
    rw [hsin]
    exact div_le_div (le_trans (by
      have h : (0 : ℚ) ≤ tLo42 := by norm_num [tLo42, tHi42, uHiF, piLo, piHi, MLo, MHi, rLo, rHi]
      exact_mod_cast h) ht.1) ht.1
      (Real.sqrt_pos_of_pos (by linarith [sq_nonneg (tanSeq 42)])) huF
  have hpi_eq : (2 : ℝ) ^ (42 + 2) * (π / 2 ^ (42 + 2)) = π := by
    field_simp
  constructor
  · have e1 : (piLo : ℝ)
        = (2 : ℝ) ^ (42 + 2) * (((tLo42 : ℚ) : ℝ) / ((uHiF : ℚ) : ℝ)) := by
      have h : piLo = 2 ^ (42 + 2) * (tLo42 / uHiF) := by norm_num [tLo42, tHi42, uHiF, piLo, piHi, MLo, MHi, rLo, rHi]
      have h2 : ((piLo : ℚ) : ℝ)
          = ((2 ^ (42 + 2) * (tLo42 / uHiF) : ℚ) : ℝ) := by rw [h]
      rw [h2]; push_cast; ring
    have s1 : (2 : ℝ) ^ (42 + 2) * (((tLo42 : ℚ) : ℝ) / ((uHiF : ℚ) : ℝ))
        ≤ (2 : ℝ) ^ (42 + 2) * Real.sin (π / 2 ^ (42 + 2)) :=
      mul_le_mul_of_nonneg_left hsin_lo (by positivity)
    have s2 : (2 : ℝ) ^ (42 + 2) * Real.sin (π / 2 ^ (42 + 2))
        ≤ (2 : ℝ) ^ (42 + 2) * (π / 2 ^ (42 + 2)) :=
      mul_le_mul_of_nonneg_left (le_of_lt (Real.sin_lt hθpos)) (by positivity)
    exact le_trans (le_of_eq e1) (le_trans s1 (le_trans s2 (le_of_eq hpi_eq)))
  · have e2 : (piHi : ℝ)
        = (2 : ℝ) ^ (42 + 2) * ((tHi42 : ℚ) : ℝ) := by
      have h : piHi = 2 ^ (42 + 2) * tHi42 := by norm_num [tLo42, tHi42, uHiF, piLo, piHi, MLo, MHi, rLo, rHi]
      have h2 : ((piHi : ℚ) : ℝ)
          = ((2 ^ (42 + 2) * tHi42 : ℚ) : ℝ) := by rw [h]
      rw [h2]; push_cast; ring
    have s1 : (2 : ℝ) ^ (42 + 2) * (π / 2 ^ (42 + 2))
        ≤ (2 : ℝ) ^ (42 + 2) * tanSeq 42 :=
      mul_le_mul_of_nonneg_left (le_of_lt (Real.lt_tan hθpos hθlt)) (by positivity)
    have s2 : (2 : ℝ) ^ (42 + 2) * tanSeq 42
        ≤ (2 : ℝ) ^ (42 + 2) * ((tHi42 : ℚ) : ℝ) :=
      mul_le_mul_of_nonneg_left ht.2 (by positivity)
    exact le_trans (le_of_eq hpi_eq.symm)
      (le_trans s1 (le_trans s2 (le_of_eq e2.symm)))

section Assembly

def omLoDec : ℚ := 196992316457207040302168482 / 100000000000000000000000000

def omHiDec : ℚ := 196992316457207040302168486 / 100000000000000000000000000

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
    have h : (0 : ℚ) < MLo := by norm_num [tLo42, tHi42, uHiF, piLo, piHi, MLo, MHi, rLo, rHi, omLoDec, omHiDec]
    exact_mod_cast h
  have hrlo0 : (0 : ℝ) < (rLo : ℝ) := by
    have h : (0 : ℚ) < rLo := by norm_num [tLo42, tHi42, uHiF, piLo, piHi, MLo, MHi, rLo, rHi, omLoDec, omHiDec]
    exact_mod_cast h
  have hMpos : 0 < agmLimit := lt_of_lt_of_le hMlo0 hMlo
  have hrpos : 0 < rReal := lt_of_lt_of_le hrlo0 hrlo
  have hpiHi0 : (0 : ℝ) ≤ (piHi : ℝ) := by
    have h : (0 : ℚ) ≤ piHi := by norm_num [tLo42, tHi42, uHiF, piLo, piHi, MLo, MHi, rLo, rHi, omLoDec, omHiDec]
    exact_mod_cast h
  have h1 : ((piLo : ℚ) : ℝ) / ((MHi : ℝ) * (rHi : ℝ)) ≤ omegaExpr := by
    unfold omegaExpr
    exact div_le_div Real.pi_pos.le hplo (mul_pos hMpos hrpos)
      (mul_le_mul hMhi hrhi hrpos.le (le_trans hMlo0.le (le_trans hMlo hMhi)))
  have h2 : omegaExpr ≤ ((piHi : ℚ) : ℝ) / ((MLo : ℝ) * (rLo : ℝ)) := by
    unfold omegaExpr
    exact div_le_div hpiHi0 hphi (mul_pos hMlo0 hrlo0)
      (mul_le_mul hMlo hrlo hrlo0.le hMpos.le)
  refine ⟨le_trans ?_ h1, le_trans h2 ?_⟩
  · have h : omLoDec ≤ piLo / (MHi * rHi) := by norm_num [tLo42, tHi42, uHiF, piLo, piHi, MLo, MHi, rLo, rHi, omLoDec, omHiDec]
    exact_mod_cast h
  · have h : piHi / (MLo * rLo) ≤ omHiDec := by norm_num [tLo42, tHi42, uHiF, piLo, piHi, MLo, MHi, rLo, rHi, omLoDec, omHiDec]
    exact_mod_cast h

/-- The certified interval has width below 10⁻²⁴ — tighter than the
Stage 2 L'(E,1) interval width (2.8·10⁻²²), so the tolerance target
is met, not widened. -/
theorem omega_width : (omHiDec : ℝ) - (omLoDec : ℝ) ≤ 1 / 10 ^ 24 := by
  have h : omHiDec - omLoDec ≤ (1 : ℚ) / 10 ^ 24 := by norm_num [tLo42, tHi42, uHiF, piLo, piHi, MLo, MHi, rLo, rHi, omLoDec, omHiDec]
  have h2 : ((omHiDec - omLoDec : ℚ) : ℝ) ≤ ((1 / 10 ^ 24 : ℚ) : ℝ) := by
    exact_mod_cast h
  push_cast at h2
  exact h2

end Assembly

end OmegaCert

#print axioms OmegaCert.omega_trap
#print axioms OmegaCert.agmLimit_trap
#print axioms OmegaCert.pi_trap
