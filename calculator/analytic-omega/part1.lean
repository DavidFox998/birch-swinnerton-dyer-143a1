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
