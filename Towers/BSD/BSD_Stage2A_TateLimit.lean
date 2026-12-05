import Mathlib.NumberTheory.Height.EllipticCurve
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Northcott
import Mathlib.Analysis.SpecificLimits.Basic
import Towers.BSD.BSD_Stage0_Grounded
import Towers.BSD.BSD_Stage2a_NonTorsion

/-!
# BSD_Stage2A_TateLimit — Stage 2A (narrowed): the Néron–Tate height on E(K) by Tate's limit

Fired under David's FIRE STAGE 2A NARROWED (2026-12-05), Phase 1 of
the forward plan "one formalization, two problems". Base: the Act 1
pin-move head `5f76477f…` (Mathlib v4.36.0), fresh scratch tree on
the Vast box. ONE module; no push on this fire.

## What this module is

The Tate-limit construction of the Néron–Tate canonical height for
the grounded curve `E143K` over `K43 = ℚ(√−43)`, from the three
inputs the signed plan names — all verified present in the pinned
Mathlib v4.36.0 (Michael Stoll's height package,
`Mathlib/NumberTheory/Height/`), which the v4.12.0 pin did not have
(Stage 2a links H1/H2 of 2026-12-03):

* (a) the naive height `WeierstrassCurve.Affine.Point.naiveHeight`
  (`Mathlib.NumberTheory.Height.EllipticCurve`), the logarithmic
  Weil height of the x-coordinate representative — available for
  `K43` because a number field carries
  `Height.AdmissibleAbsValues` and the Northcott property
  (`Mathlib.NumberTheory.Height.NumberField` / `.Northcott`), and
  `WeierstrassCurve.Affine` is an abbreviation for
  `WeierstrassCurve`, so the height applies to `E143KPoints`
  directly, no transport;
* (b) the approximate parallelogram law
  `WeierstrassCurve.Affine.approx_parallelogram_law`;
* (c) the bounded-difference (duplication) estimate
  `|h(2P) − 4h(P)| ≤ C`, derived here from (b) at `Q = P` with
  `h(0) = 0` — the classical derivation (Silverman, AEC VIII.9).

From these, the classical Tate argument: the sequence
`4⁻ⁿ · h(2ⁿP)` is Cauchy (geometric step bound), and

    `canonicalHeight P = lim 4⁻ⁿ · h(2ⁿP)`

is the Néron–Tate height. NORMALISATION PINNED: this is the
logarithmic canonical height attached to the x-coordinate naive
height of the given Weierstrass model — the standard normalisation
the GZ socket's `ĥ(y_K)` carries.

Proved here: the parallelogram identity for `canonicalHeight`
(exact, by taking the limit in (b)), evenness, `ĥ(0) = 0`,
quadraticity `ĥ(n • P) = n² ĥ(P)`, positivity `ĥ(P) ≥ 0`, and the
torsion detection `ĥ(P) = 0 ↔ ∃ n ≠ 0, n • P = 0` (the forward
direction via the Northcott finiteness of bounded-naive-height
points). These are exactly the height facts the GZ-S socket
(`GZ_S_143a1`, whose `hY` is `ĥ(y_K)`) and
`ASM_STEP_RankFromSelmer` (whose height hypothesis is `hY ≠ 0`)
consume.

## The one named open input

`ĥ(y_K) > 0` needs, beyond the height theory above, the single
fact `y_K` is not torsion. That fact is NOT in this tree: the
pushed tree carries `E2_trivial`, `K6` and `yK_not_four_mul`
(Stage 1) but neither `E3_trivial` nor `yK_not_torsion`. (Both are
proved, trio-only, in the Tate seat's Stage 2a modules
`BSD_Stage2a_E3` / `BSD_Stage2a_NonTorsion`, 2026-12-03 — built in
`stage2a-scratch` at the old pin and never pushed; landing them is
David's separate word, and this module does not absorb them.)
Accordingly the final theorems are stated in conditional form,
with the hypothesis in exactly Stage 2a's proved shape
(`∀ n : ℕ, n • yK = 0 → n = 0`): the moment that declaration lands
in the tree, `canonicalHeight_yK_pos` closes with no further
height work. No interval bound for `ĥ(y_K)` is cited anywhere in
this module; positivity comes from the height machinery plus
non-torsion, per gate 8.

No `axiom`, no `opaque`, no `sorry`, no `native_decide` in this
file.
-/

namespace Towers.BSD

open Filter Topology

/-! ### The curve is elliptic: Δ(E143K) = −1859 ≠ 0 -/

/-- The discriminant of 143a1 over K: Δ = −1859 = −11 · 13²,
    computed from the b-invariants of the model [0, −1, 1, −1, −2]. -/
theorem E143K_Δ : E143K.Δ = -1859 := by
  norm_num [E143K, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem E143K_Δ_ne_zero : E143K.Δ ≠ 0 := by
  rw [E143K_Δ]
  norm_num

/-- 143a1 over K is an elliptic curve (Δ is a unit in the field K43). -/
instance : E143K.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr E143K_Δ_ne_zero⟩

/-! ### The naive height on E(K): basic facts -/

/-- The naive height of the zero point is 0. -/
theorem naiveHeight_zero : (0 : E143KPoints).naiveHeight = 0 := by
  rw [WeierstrassCurve.Affine.Point.naiveHeight_eq_logHeight₁]
  simp [WeierstrassCurve.Affine.Point.xRep]

/-- The naive height is nonnegative (it is a logarithmic Weil height). -/
theorem naiveHeight_nonneg (P : E143KPoints) : 0 ≤ P.naiveHeight := by
  rw [WeierstrassCurve.Affine.Point.naiveHeight_eq_logHeight]
  exact Height.logHeight_nonneg _

/-! ### Input (c): the duplication bound, derived from input (b) -/

/-- **Bounded-difference estimate** (input (c) of the Tate-limit
    argument): there is a constant `C` with
    `|h(2P) − 4h(P)| ≤ C` for all `P ∈ E(K)`. Derived from the
    approximate parallelogram law at `Q = P`, using `h(0) = 0` —
    the classical derivation. -/
theorem exists_naiveHeight_dup_bound :
    ∃ C : ℝ, ∀ P : E143KPoints, |(2 • P).naiveHeight - 4 * P.naiveHeight| ≤ C := by
  obtain ⟨C, hC⟩ := WeierstrassCurve.Affine.approx_parallelogram_law E143K
  refine ⟨C, fun P ↦ ?_⟩
  have h := hC P P
  rw [sub_self, naiveHeight_zero, ← two_nsmul] at h
  have e : (2 • P).naiveHeight + 0 - 2 * (P.naiveHeight + P.naiveHeight)
      = (2 • P).naiveHeight - 4 * P.naiveHeight := by ring
  rwa [e] at h

/-- The duplication-bound constant for E(K), chosen once. -/
noncomputable def naiveHeightDupBound : ℝ :=
  Classical.choose exists_naiveHeight_dup_bound

theorem naiveHeight_dup_bound (P : E143KPoints) :
    |(2 • P).naiveHeight - 4 * P.naiveHeight| ≤ naiveHeightDupBound :=
  Classical.choose_spec exists_naiveHeight_dup_bound P

theorem naiveHeightDupBound_nonneg : 0 ≤ naiveHeightDupBound := by
  have h := naiveHeight_dup_bound 0
  have e1 : (2 : ℕ) • (0 : E143KPoints) = 0 := by
    rw [two_nsmul]
    exact add_zero (0 : E143KPoints)
  rw [e1, naiveHeight_zero] at h
  simpa using h

/-! ### The Tate sequence and the canonical height -/

/-- The Tate sequence: `4⁻ⁿ · h(2ⁿ P)`. -/
noncomputable def tateSeq (P : E143KPoints) (n : ℕ) : ℝ :=
  (2 ^ n • P).naiveHeight / (4 : ℝ) ^ n

theorem two_pow_succ_nsmul (P : E143KPoints) (n : ℕ) :
    (2 ^ (n + 1)) • P = 2 • (2 ^ n • P) := by
  have h : (2 : ℕ) ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
  rw [h, mul_nsmul]

/-- One step of the Tate sequence moves by at most
    `(C/4) · (1/4)ⁿ`, by the duplication bound at `2ⁿ • P`. -/
theorem tateSeq_step (P : E143KPoints) (n : ℕ) :
    dist (tateSeq P n) (tateSeq P (n + 1))
      ≤ (naiveHeightDupBound / 4) * (1 / 4) ^ n := by
  have h4n1 : (0 : ℝ) < (4 : ℝ) ^ (n + 1) := by positivity
  have hb := naiveHeight_dup_bound (2 ^ n • P)
  rw [Real.dist_eq]
  simp only [tateSeq]
  rw [two_pow_succ_nsmul]
  have key : (2 ^ n • P).naiveHeight / (4 : ℝ) ^ n
        - (2 • (2 ^ n • P)).naiveHeight / (4 : ℝ) ^ (n + 1)
      = (4 * (2 ^ n • P).naiveHeight - (2 • (2 ^ n • P)).naiveHeight)
        / (4 : ℝ) ^ (n + 1) := by
    have h4n' : (4 : ℝ) ^ n ≠ 0 := by positivity
    have h4n1' : (4 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    field_simp
    ring
  rw [key, abs_div, abs_of_pos h4n1,
    show (4 * (2 ^ n • P).naiveHeight - (2 • (2 ^ n • P)).naiveHeight)
        = -((2 • (2 ^ n • P)).naiveHeight - 4 * (2 ^ n • P).naiveHeight) by ring,
    abs_neg, div_pow, one_pow]
  have e : (naiveHeightDupBound / 4) * (1 / (4 : ℝ) ^ n)
      = naiveHeightDupBound / (4 : ℝ) ^ (n + 1) := by
    rw [pow_succ]
    field_simp
  rw [e]
  gcongr

/-- The Tate sequence is Cauchy: the step bound is geometric with
    ratio `1/4`. This is the existence of the Tate limit. -/
theorem tateSeq_cauchy (P : E143KPoints) : CauchySeq (tateSeq P) :=
  cauchySeq_of_le_geometric (1 / 4) (naiveHeightDupBound / 4) (by norm_num)
    (tateSeq_step P)

/-- **The Néron–Tate canonical height on E(K)**, as Tate's limit
    `ĥ(P) = lim 4⁻ⁿ · h(2ⁿ P)` of the naive height. The
    normalisation is the one pinned in the module header. -/
noncomputable def canonicalHeight (P : E143KPoints) : ℝ :=
  Filter.limUnder atTop (tateSeq P)

theorem canonicalHeight_tendsto (P : E143KPoints) :
    Tendsto (tateSeq P) atTop (nhds (canonicalHeight P)) :=
  (tateSeq_cauchy P).tendsto_limUnder

/-- The Tate limit is approached at the geometric rate:
    `|ĥ(P) − 4⁻ⁿ h(2ⁿ P)| ≤ (C/3) · (1/4)ⁿ`. -/
theorem dist_tateSeq_canonicalHeight (P : E143KPoints) (n : ℕ) :
    dist (tateSeq P n) (canonicalHeight P)
      ≤ (naiveHeightDupBound / 3) * (1 / 4) ^ n := by
  have h := dist_le_of_le_geometric_of_tendsto (1 / 4) (naiveHeightDupBound / 4)
    (by norm_num) (tateSeq_step P) (canonicalHeight_tendsto P) n
  have e : (naiveHeightDupBound / 4) * (1 / 4) ^ n / (1 - 1 / 4)
      = (naiveHeightDupBound / 3) * (1 / 4) ^ n := by ring
  rwa [e] at h

/-- If `ĥ(P) = 0`, the doubled points `2ⁿ • P` have naive height
    bounded by `C/3`, uniformly in `n` — the input to Northcott. -/
theorem naiveHeight_two_pow_nsmul_le (P : E143KPoints)
    (hP : canonicalHeight P = 0) (n : ℕ) :
    (2 ^ n • P).naiveHeight ≤ naiveHeightDupBound / 3 := by
  have h := dist_tateSeq_canonicalHeight P n
  rw [hP, dist_zero_right, Real.norm_eq_abs] at h
  have hnn : 0 ≤ tateSeq P n :=
    div_nonneg (naiveHeight_nonneg _) (by positivity)
  rw [abs_of_nonneg hnn] at h
  have h4 : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  have e : (1 / 4 : ℝ) ^ n * (4 : ℝ) ^ n = 1 := by
    rw [div_pow, one_pow, one_div_mul_cancel (ne_of_gt h4)]
  have h' : (2 ^ n • P).naiveHeight
      ≤ (naiveHeightDupBound / 3) * ((1 / 4) ^ n * (4 : ℝ) ^ n) := by
    have hh : (2 ^ n • P).naiveHeight / (4 : ℝ) ^ n
        ≤ (naiveHeightDupBound / 3) * (1 / 4) ^ n := h
    rw [div_le_iff₀ h4] at hh
    have hrw : (naiveHeightDupBound / 3) * (1 / 4) ^ n * (4 : ℝ) ^ n
        = (naiveHeightDupBound / 3) * ((1 / 4) ^ n * (4 : ℝ) ^ n) := by ring
    rwa [hrw] at hh
  rwa [e, mul_one] at h'

/-! ### The exact parallelogram identity and quadraticity -/

/-- **Parallelogram identity for the canonical height** (exact):
    the limit of the approximate law, the error `C · 4⁻ⁿ` dying. -/
theorem canonicalHeight_parallelogram (P Q : E143KPoints) :
    canonicalHeight (P + Q) + canonicalHeight (P - Q)
      = 2 * (canonicalHeight P + canonicalHeight Q) := by
  obtain ⟨C, hC⟩ := WeierstrassCurve.Affine.approx_parallelogram_law E143K
  have hlim : Tendsto (fun n : ℕ => tateSeq (P + Q) n + tateSeq (P - Q) n
        - 2 * (tateSeq P n + tateSeq Q n)) atTop
      (nhds (canonicalHeight (P + Q) + canonicalHeight (P - Q)
        - 2 * (canonicalHeight P + canonicalHeight Q))) :=
    ((canonicalHeight_tendsto (P + Q)).add (canonicalHeight_tendsto (P - Q))).sub
      (((canonicalHeight_tendsto P).add (canonicalHeight_tendsto Q)).const_mul 2)
  have hlim0 : Tendsto (fun n : ℕ => tateSeq (P + Q) n + tateSeq (P - Q) n
        - 2 * (tateSeq P n + tateSeq Q n)) atTop (nhds 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (g := fun n : ℕ => C * (1 / 4) ^ n)
      (fun n ↦ dist_nonneg) (fun n ↦ ?_) ?_
    · -- |combination| ≤ C · (1/4)ⁿ, from the approximate law at (2ⁿP, 2ⁿQ)
      have key : |tateSeq (P + Q) n + tateSeq (P - Q) n
            - 2 * (tateSeq P n + tateSeq Q n)| ≤ C * (1 / 4) ^ n := by
        have h := hC (2 ^ n • P) (2 ^ n • Q)
        rw [← nsmul_add, ← nsmul_sub] at h
        have h4 : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
        have e : tateSeq (P + Q) n + tateSeq (P - Q) n - 2 * (tateSeq P n + tateSeq Q n)
            = ((2 ^ n • (P + Q)).naiveHeight + (2 ^ n • (P - Q)).naiveHeight
              - 2 * ((2 ^ n • P).naiveHeight + (2 ^ n • Q).naiveHeight)) / (4 : ℝ) ^ n := by
          have h4' : (4 : ℝ) ^ n ≠ 0 := by positivity
          simp only [tateSeq]
          field_simp
        rw [e, abs_div, abs_of_pos h4]
        have e2 : C * (1 / 4) ^ n = C / (4 : ℝ) ^ n := by
          rw [div_pow, one_pow, mul_one_div]
        rw [e2]
        gcongr
      rwa [Real.dist_eq, sub_zero]
    · have hgg : Tendsto (fun n : ℕ => C * (1 / 4) ^ n) atTop (nhds (C * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (by norm_num : (1 / 4 : ℝ) < 1)).const_mul C
      simpa using hgg
  have := tendsto_nhds_unique hlim hlim0
  linarith

/-- `ĥ(0) = 0`: the Tate sequence at `0` is constantly `0`. -/
theorem canonicalHeight_zero : canonicalHeight 0 = 0 := by
  apply tendsto_nhds_unique (canonicalHeight_tendsto 0)
  have hseq : tateSeq 0 = fun _ => (0 : ℝ) := by
    funext n
    show (2 ^ n • (0 : E143KPoints)).naiveHeight / (4 : ℝ) ^ n = 0
    have h0 : (2 ^ n) • (0 : E143KPoints) = 0 := by
      induction n with
      | zero => rw [pow_zero, one_nsmul]
      | succ k ih =>
        have h : (2 : ℕ) ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
        rw [h, mul_nsmul, ih, two_nsmul]
        exact add_zero (0 : E143KPoints)
    rw [h0, naiveHeight_zero, zero_div]
  rw [hseq]
  exact tendsto_const_nhds

/-- The canonical height is even: `ĥ(−P) = ĥ(P)`. -/
theorem canonicalHeight_neg (P : E143KPoints) :
    canonicalHeight (-P) = canonicalHeight P := by
  have h := canonicalHeight_parallelogram 0 P
  have e1 : (0 : E143KPoints) + P = P := zero_add P
  have e2 : (0 : E143KPoints) - P = -P := zero_sub P
  rw [e1, e2, canonicalHeight_zero, zero_add] at h
  linarith

/-- **Quadraticity**: `ĥ(n • P) = n² · ĥ(P)`, by induction from the
    parallelogram identity (the standard two-step induction). -/
theorem canonicalHeight_nsmul (P : E143KPoints) (n : ℕ) :
    canonicalHeight (n • P) = (n : ℝ) ^ 2 * canonicalHeight P := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h0 : n = 0
    · subst h0
      simp [canonicalHeight_zero]
    by_cases h1 : n = 1
    · subst h1
      rw [one_nsmul, Nat.cast_one, one_pow, one_mul]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hpar := canonicalHeight_parallelogram ((m + 1) • P) P
    have e1 : (m + 1) • P + P = (m + 2) • P := (succ_nsmul P (m + 1)).symm
    have e2 : (m + 1) • P - P = m • P := by
      rw [show (m + 1) • P = m • P + P from succ_nsmul P m]
      exact add_sub_cancel_right (m • P) P
    rw [e1, e2, ih (m + 1) (by omega), ih m (by omega)] at hpar
    have hcast : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
    have hcast1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hcast1] at hpar
    rw [hcast]
    have key : canonicalHeight ((m + 2) • P)
        = 2 * (((m : ℝ) + 1) ^ 2 * canonicalHeight P + canonicalHeight P)
          - (m : ℝ) ^ 2 * canonicalHeight P := by linarith [hpar]
    rw [key]
    ring

/-- **Positivity**: `ĥ(P) ≥ 0`, as a limit of nonnegative terms. -/
theorem canonicalHeight_nonneg (P : E143KPoints) : 0 ≤ canonicalHeight P :=
  le_of_tendsto_of_tendsto tendsto_const_nhds (canonicalHeight_tendsto P)
    (Filter.Eventually.of_forall fun n ↦
      div_nonneg (naiveHeight_nonneg _) (by positivity))

/-! ### Torsion detection -/

/-- From two equal doubled points `2ᵃ • P = 2ᵇ • P` (`a < b`), a
    nonzero multiple of `P` vanishes. -/
theorem torsion_witness {a b : ℕ} (P : E143KPoints) (h : a < b)
    (heq : (2 ^ a • P) = 2 ^ b • P) : ∃ n : ℕ, n ≠ 0 ∧ n • P = 0 := by
  refine ⟨2 ^ a * (2 ^ (b - a) - 1), ?_, ?_⟩
  · have h2a : (0 : ℕ) < 2 ^ a := Nat.pow_pos (by norm_num)
    have h2ba : (2 : ℕ) ≤ 2 ^ (b - a) := by
      calc (2 : ℕ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (b - a) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact Nat.mul_ne_zero (by omega) (by omega)
  · rw [mul_nsmul]
    -- goal: (2^(b-a) - 1) • (2^a • P) = 0; set T := 2^a • P
    set T := 2 ^ a • P with hT
    have hT2 : (2 ^ (b - a)) • T = T := by
      have hab : a + (b - a) = b := by omega
      have e : (2 : ℕ) ^ a * 2 ^ (b - a) = 2 ^ b := by
        rw [← pow_add, hab]
      calc (2 ^ (b - a)) • T = (2 ^ a * 2 ^ (b - a)) • P :=
            (mul_nsmul P (2 ^ a) (2 ^ (b - a))).symm
      _ = 2 ^ b • P := by rw [e]
      _ = T := heq.symm
    have hk1 : (2 ^ (b - a) - 1) + 1 = 2 ^ (b - a) :=
      Nat.sub_add_cancel (by
        have : (0 : ℕ) < 2 ^ (b - a) := by positivity
        omega)
    have hsum : (2 ^ (b - a) - 1) • T + T = T := by
      have h2 : ((2 ^ (b - a) - 1) + 1) • T = (2 ^ (b - a) - 1) • T + T := by
        rw [add_nsmul, one_nsmul]
      rw [hk1, hT2] at h2
      exact h2.symm
    calc (2 ^ (b - a) - 1) • T
        = (2 ^ (b - a) - 1) • T + T - T := (add_sub_cancel_right _ _).symm
    _ = T - T := by rw [hsum]
    _ = 0 := sub_self T

/-- **Torsion detection**: `ĥ(P) = 0` iff `P` is torsion. The
    forward direction is Northcott: `ĥ(P) = 0` bounds the naive
    heights of all `2ⁿ • P`, a finite set, so two of them agree.
    The backward direction is quadraticity. -/
theorem canonicalHeight_eq_zero_iff (P : E143KPoints) :
    canonicalHeight P = 0 ↔ ∃ n : ℕ, n ≠ 0 ∧ n • P = 0 := by
  constructor
  · intro hP
    haveI : Finite {Q : E143KPoints // Q.naiveHeight ≤ naiveHeightDupBound / 3} :=
      WeierstrassCurve.Affine.finite_naiveHeight_le E143K (naiveHeightDupBound / 3)
    obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun n : ℕ => (⟨2 ^ n • P, naiveHeight_two_pow_nsmul_le P hP n⟩ :
        {Q : E143KPoints // Q.naiveHeight ≤ naiveHeightDupBound / 3}))
    have heq' : (2 ^ a • P) = 2 ^ b • P := by
      have := congrArg Subtype.val heq
      simpa using this
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact torsion_witness P hlt heq'
    · exact torsion_witness P hgt heq'.symm
  · rintro ⟨n, hn0, hn⟩
    have h := canonicalHeight_nsmul P n
    rw [hn, canonicalHeight_zero] at h
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
    have hmul : (n : ℝ) ^ 2 * canonicalHeight P = 0 := h.symm
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact absurd h1 (pow_ne_zero 2 hnR)
    · exact h2

/-! ### The interface to GZ-S and ASM_STEP_RankFromSelmer -/

/-- **Interface lemma (ASM form)**: the height input of
    `ASM_STEP_RankFromSelmer` is `hY ≠ 0` for `hY = ĥ(y_K)`. Given
    `y_K` non-torsion (the one named open input, see the module
    header), `ĥ(y_K) ≠ 0`. -/
theorem canonicalHeight_yK_ne_zero_of_not_torsion
    (h : ∀ n : ℕ, n • yK = 0 → n = 0) : canonicalHeight yK ≠ 0 := by
  intro h0
  obtain ⟨n, hn0, hn⟩ := (canonicalHeight_eq_zero_iff yK).mp h0
  exact hn0 (h n hn)

/-- **Interface lemma (GZ-S form)**: `ĥ(y_K) > 0` — the positivity
    the Gross–Zagier socket's `hY` carries — from the height
    machinery plus `y_K` non-torsion (the one named open input,
    see the module header). No interval bound is used. -/
theorem canonicalHeight_yK_pos_of_not_torsion
    (h : ∀ n : ℕ, n • yK = 0 → n = 0) : 0 < canonicalHeight yK :=
  lt_of_le_of_ne (canonicalHeight_nonneg yK)
    (Ne.symm (canonicalHeight_yK_ne_zero_of_not_torsion h))

/-- **ĥ(y_K) > 0, unconditionally** (landing of the Tate seat's
    Stage 2a, 2026-12-05): the one named open input of this module
    is discharged by `yK_not_torsion` (Tate seat work product,
    `BSD_Stage2a_NonTorsion`, re-gated at v4.36.0), applied
    directly to the GZ-S interface lemma above. No interval bound
    is used. -/
theorem canonicalHeight_yK_pos : 0 < canonicalHeight yK :=
  canonicalHeight_yK_pos_of_not_torsion yK_not_torsion

end Towers.BSD
